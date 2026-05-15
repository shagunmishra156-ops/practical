from flask import Flask, render_template, request, redirect, session, flash, jsonify, make_response
from werkzeug.security import generate_password_hash, check_password_hash
import mysql.connector
from mysql.connector import pooling, Error
import os
import sqlite3
import random
import time
import datetime
import requests
from mysql.connector import errorcode
import json
import smtplib
from email.message import EmailMessage
from google.oauth2 import id_token as google_id_token
from google.auth.transport import requests as google_auth_requests
from dotenv import load_dotenv
from urllib.parse import quote_plus

# Load .env so local keys (OpenAI, Google, DB) are picked up in dev.
load_dotenv()

# Serve CSS from the existing "static design" folder.
app = Flask(__name__, static_folder="static design", static_url_path="/static")
app.secret_key = "health_secret"

# ---------- CONFIG ----------
GOOGLE_API_KEY = os.getenv("GOOGLE_API_KEY")
LOCATION_LAT = os.getenv("LOCATION_LAT")
LOCATION_LNG = os.getenv("LOCATION_LNG")

# Open Router API
OPENROUTER_API_KEY = os.getenv("OPENROUTER_API_KEY")
OPENROUTER_MODEL = os.getenv("OPENROUTER_MODEL", "mistral-7b-instruct")

REMINDER_CRON_TOKEN = os.getenv("REMINDER_CRON_TOKEN")
TWILIO_ACCOUNT_SID = os.getenv("TWILIO_ACCOUNT_SID")
TWILIO_AUTH_TOKEN = os.getenv("TWILIO_AUTH_TOKEN")
TWILIO_PHONE_NUMBER = os.getenv("TWILIO_PHONE_NUMBER")
FIREBASE_API_KEY = os.getenv("FIREBASE_API_KEY")
FIREBASE_AUTH_DOMAIN = os.getenv("FIREBASE_AUTH_DOMAIN")
FIREBASE_PROJECT_ID = os.getenv("FIREBASE_PROJECT_ID")
FIREBASE_APP_ID = os.getenv("FIREBASE_APP_ID")

SMTP_HOST = os.getenv("SMTP_HOST")
SMTP_PORT = int(os.getenv("SMTP_PORT", "587"))
SMTP_USERNAME = os.getenv("SMTP_USERNAME")
SMTP_PASSWORD = os.getenv("SMTP_PASSWORD")
SMTP_FROM_EMAIL = os.getenv("SMTP_FROM_EMAIL") or SMTP_USERNAME

DB_ENGINE = os.getenv("DB_ENGINE", "mysql").lower()
USE_SQLITE = DB_ENGINE == "sqlite"
SQLITE_PATH = os.getenv("SQLITE_PATH", "database.db")

PLAN_CONFIG = {
    "free": {
        "chat_weekly_limit": 10,
        "diet_monthly_limit": 1,
    },
    "premium": {
        "chat_weekly_limit": 100,
        "diet_monthly_limit": None,
    },
    "pro": {
        "chat_weekly_limit": None,
        "diet_monthly_limit": None,
    },
}

# ---------- HELPERS ----------
def is_hashed(value: str) -> bool:
    """Detect whether a stored password looks like a Werkzeug hash."""
    return isinstance(value, str) and value.startswith(("pbkdf2:", "scrypt:"))

def q(sql: str) -> str:
    """Translate parameter placeholders when using sqlite."""
    return sql.replace("%s", "?") if USE_SQLITE else sql

def exec_query(cur, sql: str, params=None):
    params = () if params is None else params
    # Lightweight retry to soften occasional SQLite "database is locked" during concurrent requests.
    if USE_SQLITE:
        for attempt in range(3):
            try:
                cur.execute(q(sql), params)
                return
            except sqlite3.OperationalError as exc:
                if "locked" in str(exc).lower() and attempt < 2:
                    time.sleep(0.2 * (attempt + 1))
                    continue
                raise
    else:
        cur.execute(sql, params)

def get_cursor(conn):
    return conn.cursor(dictionary=True) if not USE_SQLITE else conn.cursor()

# ---------- DATABASE ----------
# MySQL connection settings come from environment variables so you can point to
# any server without code changes.
MYSQL_CHARSET = os.getenv("MYSQL_CHARSET", "utf8")
MYSQL_CONFIG = {
    "host": os.getenv("MYSQL_HOST", "localhost"),
    "user": os.getenv("MYSQL_USER", "root"),
    "password": os.getenv("MYSQL_PASSWORD", "12345"),
    "database": os.getenv("MYSQL_DB", "health"),
    "port": int(os.getenv("MYSQL_PORT", "3306")),
    "charset": MYSQL_CHARSET,
}
POOL_SIZE = int(os.getenv("MYSQL_POOL_SIZE", "5"))
_POOL = None


def _ensure_pool():
    """Create the MySQL pool (and database if missing) once per process."""
    if USE_SQLITE:
        return None
    global _POOL
    if _POOL:
        return _POOL

    cfg = MYSQL_CONFIG.copy()
    db_name = cfg["database"]

    # Use a per-process pool name to avoid conflicts when the dev server reloads.
    pool_name = f"health_pool_{os.getpid()}"

    try:
        _POOL = pooling.MySQLConnectionPool(
            pool_name=pool_name,
            pool_size=POOL_SIZE,
            pool_reset_session=True,
            **cfg,
        )
        return _POOL
    except Error:
        # Likely the database does not exist; create it then retry.
        base_cfg = cfg.copy()
        base_cfg.pop("database")
        bootstrap = mysql.connector.connect(**base_cfg)
        cur = bootstrap.cursor()
        cur.execute(f"CREATE DATABASE IF NOT EXISTS `{db_name}` DEFAULT CHARACTER SET {MYSQL_CHARSET}")
        bootstrap.commit()
        cur.close()
        bootstrap.close()

        _POOL = pooling.MySQLConnectionPool(
            pool_name=pool_name,
            pool_size=POOL_SIZE,
            pool_reset_session=True,
            **cfg,
        )
        return _POOL


def get_db():
    if USE_SQLITE:
        # Increase timeout so brief write locks don't fail and allow cross-thread use in dev server.
        conn = sqlite3.connect(
            SQLITE_PATH,
            timeout=30,           # wait longer before giving up on a lock
            check_same_thread=False,
            isolation_level=None  # autocommit reduces transaction hold time
        )
        conn.row_factory = sqlite3.Row
        # Use WAL + busy_timeout to reduce writer blocking reader and enforce FKs.
        conn.execute("PRAGMA journal_mode=WAL")
        conn.execute("PRAGMA busy_timeout=10000")
        conn.execute("PRAGMA foreign_keys = ON")
        return conn
    return _ensure_pool().get_connection()


def _ensure_logged_on_column(cur):
    """
    For older MySQL deployments where health table exists without logged_on.
    Avoids unsupported syntax and handles existing rows safely.
    """
    cur.execute("""
        SELECT COUNT(*) FROM information_schema.COLUMNS
        WHERE TABLE_SCHEMA = DATABASE()
          AND TABLE_NAME = 'health'
          AND COLUMN_NAME = 'logged_on'
    """)
    exists = cur.fetchone()[0]
    if exists == 0:
        # Add as nullable, backfill, then enforce NOT NULL
        cur.execute("ALTER TABLE health ADD COLUMN logged_on DATE NULL")
        cur.execute("UPDATE health SET logged_on = CURDATE() WHERE logged_on IS NULL")
        cur.execute("ALTER TABLE health MODIFY logged_on DATE NOT NULL")


def _ensure_heart_rate_column(cur):
    """Add heart_rate column to existing health tables."""
    if USE_SQLITE:
        # SQLite: Check if column exists
        cur.execute("PRAGMA table_info(health)")
        columns = [row[1] for row in cur.fetchall()]
        if "heart_rate" not in columns:
            cur.execute("ALTER TABLE health ADD COLUMN heart_rate INTEGER")
    else:
        # MySQL: Check if column exists
        cur.execute("""
            SELECT COUNT(*)
            FROM information_schema.COLUMNS
            WHERE TABLE_SCHEMA = DATABASE()
            AND TABLE_NAME = 'health'
            AND COLUMN_NAME = 'heart_rate'
        """)
        exists = cur.fetchone()[0]
        if exists == 0:
            cur.execute("ALTER TABLE health ADD COLUMN heart_rate INT")


def _ensure_user_phone_column(cur):
    """Add phone_number column for legacy contact storage."""
    if USE_SQLITE:
        cur.execute("PRAGMA table_info(users)")
        columns = [row[1] for row in cur.fetchall()]
        if "phone_number" not in columns:
            cur.execute("ALTER TABLE users ADD COLUMN phone_number TEXT")
    else:
        cur.execute("""
            SELECT COUNT(*)
            FROM information_schema.COLUMNS
            WHERE TABLE_SCHEMA = DATABASE()
              AND TABLE_NAME = 'users'
              AND COLUMN_NAME = 'phone_number'
        """)
        exists = cur.fetchone()[0]
        if exists == 0:
            cur.execute("ALTER TABLE users ADD COLUMN phone_number VARCHAR(30) NULL")


def _ensure_user_reminder_email_column(cur):
    """Store an email address dedicated to reminder delivery."""
    if USE_SQLITE:
        cur.execute("PRAGMA table_info(users)")
        columns = [row[1] for row in cur.fetchall()]
        if "reminder_email" not in columns:
            cur.execute("ALTER TABLE users ADD COLUMN reminder_email TEXT")
    else:
        cur.execute("""
            SELECT COUNT(*)
            FROM information_schema.COLUMNS
            WHERE TABLE_SCHEMA = DATABASE()
              AND TABLE_NAME = 'users'
              AND COLUMN_NAME = 'reminder_email'
        """)
        exists = cur.fetchone()[0]
        if exists == 0:
            cur.execute("ALTER TABLE users ADD COLUMN reminder_email VARCHAR(255) NULL")


def _ensure_user_reminder_channel_column(cur):
    """Store a single active reminder channel: sms or email."""
    if USE_SQLITE:
        cur.execute("PRAGMA table_info(users)")
        columns = [row[1] for row in cur.fetchall()]
        if "reminder_channel" not in columns:
            cur.execute("ALTER TABLE users ADD COLUMN reminder_channel TEXT DEFAULT 'sms'")
        cur.execute(
            "UPDATE users SET reminder_channel='sms' WHERE reminder_channel IS NULL OR TRIM(reminder_channel)=''"
        )
    else:
        cur.execute("""
            SELECT COUNT(*)
            FROM information_schema.COLUMNS
            WHERE TABLE_SCHEMA = DATABASE()
              AND TABLE_NAME = 'users'
              AND COLUMN_NAME = 'reminder_channel'
        """)
        exists = cur.fetchone()[0]
        if exists == 0:
            cur.execute("ALTER TABLE users ADD COLUMN reminder_channel VARCHAR(10) NOT NULL DEFAULT 'sms'")
        cur.execute(
            "UPDATE users SET reminder_channel='sms' WHERE reminder_channel IS NULL OR TRIM(reminder_channel)=''"
        )


def _ensure_user_google_fit_columns(cur):
    """Persist Google Fit refresh token so wearable sync survives browser restarts."""
    if USE_SQLITE:
        cur.execute("PRAGMA table_info(users)")
        columns = [row[1] for row in cur.fetchall()]
        if "google_fit_refresh_token" not in columns:
            cur.execute("ALTER TABLE users ADD COLUMN google_fit_refresh_token TEXT")
        if "google_fit_connected_at" not in columns:
            cur.execute("ALTER TABLE users ADD COLUMN google_fit_connected_at TEXT")
        if "google_fit_last_sync_at" not in columns:
            cur.execute("ALTER TABLE users ADD COLUMN google_fit_last_sync_at TEXT")
    else:
        cur.execute("""
            SELECT COUNT(*)
            FROM information_schema.COLUMNS
            WHERE TABLE_SCHEMA = DATABASE()
              AND TABLE_NAME = 'users'
              AND COLUMN_NAME = 'google_fit_refresh_token'
        """)
        has_refresh = cur.fetchone()[0]
        if has_refresh == 0:
            cur.execute("ALTER TABLE users ADD COLUMN google_fit_refresh_token TEXT NULL")

        cur.execute("""
            SELECT COUNT(*)
            FROM information_schema.COLUMNS
            WHERE TABLE_SCHEMA = DATABASE()
              AND TABLE_NAME = 'users'
              AND COLUMN_NAME = 'google_fit_connected_at'
        """)
        has_connected_at = cur.fetchone()[0]
        if has_connected_at == 0:
            cur.execute("ALTER TABLE users ADD COLUMN google_fit_connected_at DATETIME NULL")
        cur.execute("""
            SELECT COUNT(*)
            FROM information_schema.COLUMNS
            WHERE TABLE_SCHEMA = DATABASE()
              AND TABLE_NAME = 'users'
              AND COLUMN_NAME = 'google_fit_last_sync_at'
        """)
        has_last_sync = cur.fetchone()[0]
        if has_last_sync == 0:
            cur.execute("ALTER TABLE users ADD COLUMN google_fit_last_sync_at DATETIME NULL")


def _ensure_user_firebase_columns(cur):
    """Persist Firebase phone verification metadata."""
    if USE_SQLITE:
        cur.execute("PRAGMA table_info(users)")
        columns = [row[1] for row in cur.fetchall()]
        if "firebase_uid" not in columns:
            cur.execute("ALTER TABLE users ADD COLUMN firebase_uid TEXT")
        if "phone_verified_at" not in columns:
            cur.execute("ALTER TABLE users ADD COLUMN phone_verified_at TEXT")
    else:
        cur.execute("""
            SELECT COUNT(*)
            FROM information_schema.COLUMNS
            WHERE TABLE_SCHEMA = DATABASE()
              AND TABLE_NAME = 'users'
              AND COLUMN_NAME = 'firebase_uid'
        """)
        has_uid = cur.fetchone()[0]
        if has_uid == 0:
            cur.execute("ALTER TABLE users ADD COLUMN firebase_uid VARCHAR(255) NULL")

        cur.execute("""
            SELECT COUNT(*)
            FROM information_schema.COLUMNS
            WHERE TABLE_SCHEMA = DATABASE()
              AND TABLE_NAME = 'users'
              AND COLUMN_NAME = 'phone_verified_at'
        """)
        has_verified_at = cur.fetchone()[0]
        if has_verified_at == 0:
            cur.execute("ALTER TABLE users ADD COLUMN phone_verified_at DATETIME NULL")


def _ensure_user_plan_column(cur):
    """Persist the currently active subscription plan for each user."""
    if USE_SQLITE:
        cur.execute("PRAGMA table_info(users)")
        columns = [row[1] for row in cur.fetchall()]
        if "plan" not in columns:
            cur.execute("ALTER TABLE users ADD COLUMN plan TEXT DEFAULT 'free'")
        cur.execute("UPDATE users SET plan='free' WHERE plan IS NULL OR TRIM(plan)=''")
    else:
        cur.execute("""
            SELECT COUNT(*)
            FROM information_schema.COLUMNS
            WHERE TABLE_SCHEMA = DATABASE()
              AND TABLE_NAME = 'users'
              AND COLUMN_NAME = 'plan'
        """)
        exists = cur.fetchone()[0]
        if exists == 0:
            cur.execute("ALTER TABLE users ADD COLUMN plan VARCHAR(20) NOT NULL DEFAULT 'free'")
        cur.execute("UPDATE users SET plan='free' WHERE plan IS NULL OR TRIM(plan)=''")


def _ensure_usage_events_table(cur):
    """Track plan-restricted events like chat and diet-plan refreshes."""
    if USE_SQLITE:
        cur.execute("""
        CREATE TABLE IF NOT EXISTS usage_events(
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            user_id INTEGER NOT NULL,
            event_type TEXT NOT NULL,
            created_at TEXT NOT NULL,
            FOREIGN KEY(user_id) REFERENCES users(id) ON DELETE CASCADE
        )
        """)
    else:
        cur.execute(f"""
        CREATE TABLE IF NOT EXISTS usage_events(
            id INT AUTO_INCREMENT PRIMARY KEY,
            user_id INT NOT NULL,
            event_type VARCHAR(50) NOT NULL,
            created_at DATETIME NOT NULL,
            INDEX idx_usage_user_type_time (user_id, event_type, created_at),
            CONSTRAINT fk_usage_user FOREIGN KEY (user_id) REFERENCES users(id) ON DELETE CASCADE
        ) ENGINE=InnoDB DEFAULT CHARSET={MYSQL_CHARSET}
        """)


def _ensure_medicine_last_sent_column(cur):
    """Track the last SMS send time to avoid duplicate reminders."""
    if USE_SQLITE:
        cur.execute("PRAGMA table_info(medicines)")
        columns = [row[1] for row in cur.fetchall()]
        if "last_sent_on" not in columns:
            cur.execute("ALTER TABLE medicines ADD COLUMN last_sent_on TEXT")
    else:
        cur.execute("""
            SELECT COUNT(*)
            FROM information_schema.COLUMNS
            WHERE TABLE_SCHEMA = DATABASE()
              AND TABLE_NAME = 'medicines'
              AND COLUMN_NAME = 'last_sent_on'
        """)
        exists = cur.fetchone()[0]
        if exists == 0:
            cur.execute("ALTER TABLE medicines ADD COLUMN last_sent_on DATETIME NULL")


def _openrouter_generate(prompt: str, max_tokens: int = 320, temperature: float = 0.4) -> str | None:
    """
    Call Open Router API for text generation.
    Returns generated text or None on failure.
    """
    if not OPENROUTER_API_KEY:
        return None
    try:
        resp = requests.post(
            "https://openrouter.ai/api/v1/chat/completions",
            headers={
                "Authorization": f"Bearer {OPENROUTER_API_KEY}",
                "HTTP-Referer": "http://localhost",
                "X-Title": "Vitalify Health App",
            },
            json={
                "model": OPENROUTER_MODEL,
                "messages": [{"role": "user", "content": prompt}],
                "max_tokens": max_tokens,
                "temperature": temperature,
            },
            timeout=20,
        )
        resp.raise_for_status()
        data = resp.json()
        if "choices" in data and data["choices"] and "message" in data["choices"][0]:
            return data["choices"][0]["message"]["content"]
        return None
    except Exception as exc:
        print(f"[openrouter] generation failed: {exc}")
        return None


def generate_ai_diet(latest, context=None):
    """
    Generate diet plan via Open Router; otherwise local fallback.
    """
    context = context or {}
    goals = context.get("goals", {})
    trends = context.get("trends", {})
    medicines = context.get("medicines", [])

    prompt = (
        "You are a nutrition coach. Reply with JSON only, no markdown. "
        "Schema: {"
        "\"meals\": {\"breakfast\": [items], \"lunch\": [items], \"dinner\": [items], \"snacks\": [items]}, "
        "\"avoid\": [foods_to_limit], "
        "\"hydration\": [tips], "
        "\"exercise\": [3-5 short workout suggestions], "
        "\"notes\": [1-2 short reminders]"
        "}. "
        f"Snapshot: Steps {latest.get('steps')}, Water ml {latest.get('water')}, Sleep hrs {latest.get('sleep')}, "
        f"Weight kg {latest.get('weight')}, BP {latest.get('bp')}, Heart Rate {latest.get('heart_rate', 'N/A')} bpm, Diet notes {latest.get('diet')}. "
        f"User goals: steps {goals.get('steps', 'not set')}, water {goals.get('water', 'not set')} ml. "
        f"7-day trend avg: steps {trends.get('avg_steps', 'N/A')}, water {trends.get('avg_water', 'N/A')} ml, sleep {trends.get('avg_sleep', 'N/A')} h. "
        f"Weight trend in 7 days: {trends.get('weight_delta', 'N/A')} kg. "
        f"Medicines currently tracked: {', '.join(medicines) if medicines else 'none'}."
    )
    
    content = _openrouter_generate(prompt, max_tokens=260, temperature=0.45)
    if not content:
        plan = _local_ai_plan(latest, reason="Open Router unavailable", context=context)
        return _personalize_plan(plan, latest, context)
    
    try:
        parsed = json.loads(content)
        return _personalize_plan(parsed, latest, context)
    except json.JSONDecodeError:
        start = content.find("{")
        end = content.rfind("}")
        if start != -1 and end != -1 and end > start:
            try:
                parsed = json.loads(content[start : end + 1])
                return _personalize_plan(parsed, latest, context)
            except Exception:
                pass
    plan = _local_ai_plan(latest, reason="AI parse error", context=context)
    return _personalize_plan(plan, latest, context)


def generate_medical_advice(symptoms: str) -> str:
    """Generate general medical advice based on symptoms (non-diagnostic)."""
    prompt = (
        "You are a medical wellness assistant. Provide general, safe suggestions for non-emergency care. "
        "Remind users to seek professional medical advice for any serious or worsening concerns. "
        "Format the response as 3-5 short bullet-point suggestions." 
        f"User symptoms: {symptoms}"
    )

    content = _openrouter_generate(prompt, max_tokens=220, temperature=0.6)
    if content:
        return content.strip()

    # Fallback (basic suggestions)
    lower = symptoms.lower()
    advice = []
    if "headache" in lower or "migraine" in lower:
        advice.append("Stay hydrated and rest in a quiet, dark room; consider a mild pain reliever.")
    if "stomach" in lower or "nausea" in lower:
        advice.append("Eat small, bland meals, avoid spicy foods, and sip water slowly.")
    if "sleep" in lower or "insomnia" in lower:
        advice.append("Keep a consistent bedtime, avoid screens 45 minutes before bed, and try calming breathing.")
    if "stress" in lower or "anxiety" in lower:
        advice.append("Practice deep breathing, short walks, and talk to someone you trust.")
    if not advice:
        advice.append("Monitor how you feel, rest if needed, and contact a healthcare professional if symptoms worsen.")

    return "\n".join(advice)


def _local_ai_plan(latest, reason="fallback", context=None):
    """
    Deterministic but data-aware fallback when OpenAI is unreachable.
    Adjusts meals and tips based on the latest stats so edits change the plan.
    """
    context = context or {}
    goals = context.get("goals", {})
    trends = context.get("trends", {})
    medicines = context.get("medicines", [])

    steps = latest.get("steps") or 0
    water = latest.get("water") or 0
    sleep = latest.get("sleep") or 0
    weight = latest.get("weight") or 0
    heart_rate = latest.get("heart_rate") or 0
    bp_text = (latest.get("bp") or "").lower()
    diet_pref = (latest.get("diet") or "").lower()

    veg = _is_vegetarian_pref(diet_pref)
    high_bp = "140" in bp_text or "150" in bp_text or "high" in bp_text
    low_steps = steps < 6000
    low_water = water < 2000
    low_sleep = sleep < 7

    protein_option = "paneer" if veg else "egg"
    lunch_protein = "dal + mixed veg" if veg else "grilled chicken + veggies"
    dinner_base = "tofu stir fry" if veg else "fish curry (light oil)"

    breakfast = [
        f"Overnight oats with chia + {protein_option} for protein",
        "1 fruit (banana/guava) + handful of nuts",
    ]
    if low_sleep:
        breakfast.append("Warm milk with turmeric to aid recovery")
    else:
        breakfast.append("Green tea or black coffee (no sugar)")

    lunch = [
        lunch_protein,
        "2 whole-wheat rotis or 1 cup brown rice",
        "Curd/raita and raw salad (cucumber, carrot, tomato)",
    ]
    if high_bp:
        lunch.append("Use less salt; add lemon + herbs for flavor")

    dinner = [
        f"{dinner_base} with leafy greens",
        "Small portion of millet/khichdi; keep carbs lighter than lunch",
        "Stop eating 2.5 hours before bed",
    ]
    if low_sleep:
        dinner.append("Skip caffeine after 2 pm")

    snacks = [
        "Roasted chana or almonds (handful)",
        "Fruit: apple / berries / orange",
    ]
    if low_steps:
        snacks.append("Veg sticks + hummus (low calorie)")
    else:
        snacks.append("Greek yogurt with seeds (post-activity)")

    hydration = [
        f"Drink {max(2200, water + 400)} ml today; sip ~200 ml/hour",
        "Start morning with 1 glass of water",
    ]
    if low_water:
        hydration.append("Pair each meal with 1 full glass of water")
    else:
        hydration.append("Add electrolyte once if you sweat heavily")

    user_steps_goal = goals.get("steps") if isinstance(goals.get("steps"), (int, float)) else None
    user_water_goal = goals.get("water") if isinstance(goals.get("water"), (int, float)) else None
    steps_goal = int(user_steps_goal or max(8000, steps + 1000))
    water_goal = int(user_water_goal or max(2200, water + 400))
    exercise = [
        f"Brisk walk {max(25, steps_goal // 120)} minutes total today",
        "8 minutes mobility (hips/ankles/shoulders)",
        "2 sets x 12 bodyweight squats + pushups (or wall pushups)",
    ]

    avoid = ["Sugary drinks", "Deep fried foods", "Ultra-processed snacks"]
    if high_bp:
        avoid.append("Excess salt / packaged soups")
    if heart_rate and heart_rate > 95:
        avoid.append("High-caffeine energy drinks")

    notes = [
        f"Sleep logged: {sleep:.1f} h; aim 7-8 h.",
        f"Steps logged: {steps}; target {steps_goal}.",
        f"Water logged: {water} ml; target {water_goal} ml.",
        f"(Fallback used: {reason})",
    ]
    if trends:
        notes.append(
            f"7-day avg -> steps {trends.get('avg_steps', 'N/A')}, water {trends.get('avg_water', 'N/A')} ml, sleep {trends.get('avg_sleep', 'N/A')} h."
        )
    if medicines:
        notes.append("Keep medicine timing consistent with your reminder list.")

    return {
        "meals": {
            "breakfast": breakfast,
            "lunch": lunch,
            "dinner": dinner,
            "snacks": snacks,
        },
        "avoid": avoid,
        "hydration": hydration,
        "exercise": exercise,
        "notes": notes,
    }


def _parse_bp_value(bp_text: str):
    raw = str(bp_text or "").strip()
    if "/" in raw:
        parts = raw.split("/", 1)
        try:
            sys = int(parts[0].strip())
            dia = int(parts[1].strip())
            return sys, dia
        except Exception:
            return None, None
    return None, None


def _is_vegetarian_pref(diet_pref_text: str) -> bool:
    text = str(diet_pref_text or "").lower()
    if not text:
        return False
    non_veg_markers = ["non veg", "non-veg", "egg", "chicken", "fish", "mutton", "meat"]
    if any(marker in text for marker in non_veg_markers):
        return False
    return "vegetarian" in text or "veg" in text


def _personalize_plan(plan, latest, context=None):
    """
    Force user-specific adjustments so the visible plan changes with user input,
    even when upstream AI output is generic.
    """
    context = context or {}
    goals = context.get("goals", {}) or {}
    trends = context.get("trends", {}) or {}

    steps = int(latest.get("steps") or 0)
    water = int(latest.get("water") or 0)
    sleep = float(latest.get("sleep") or 0)
    heart_rate = int(latest.get("heart_rate") or 0)
    weight = float(latest.get("weight") or 0)
    diet_pref = str(latest.get("diet") or "").lower()
    bp_text = str(latest.get("bp") or "")
    sys_bp, dia_bp = _parse_bp_value(bp_text)

    low_steps = steps < 6000
    low_water = water < 2000
    low_sleep = sleep < 7
    high_bp = (sys_bp is not None and sys_bp >= 135) or (dia_bp is not None and dia_bp >= 85) or ("high" in bp_text.lower())
    high_hr = heart_rate >= 95
    veg = _is_vegetarian_pref(diet_pref)
    very_low_activity = steps < 3000
    high_activity = steps >= 12000
    very_low_sleep = sleep < 5
    very_low_water = water < 1200

    meals = plan.get("meals", {})
    breakfast = list(meals.get("breakfast", []))
    lunch = list(meals.get("lunch", []))
    dinner = list(meals.get("dinner", []))
    snacks = list(meals.get("snacks", []))
    hydration = list(plan.get("hydration", []))
    exercise = list(plan.get("exercise", []))
    avoid = list(plan.get("avoid", []))
    notes = list(plan.get("notes", []))

    # Meal personalization
    if low_sleep:
        breakfast.insert(0, "Recovery breakfast: oats + nuts + banana + curd")
        dinner.insert(0, "Early dinner and no caffeine after 2 PM")
    if very_low_sleep:
        breakfast.insert(0, "Low-sleep recovery: add protein + complex carbs at breakfast")
        snacks.insert(0, "Evening calm snack: banana + warm milk")
    if low_water:
        snacks.insert(0, "Hydrating snack: cucumber + orange + coconut water")
    if very_low_water:
        hydration.insert(0, "Urgent hydration: drink 300 ml every hour for next 4 hours")
    if high_bp:
        lunch.insert(0, "Low-sodium lunch: dal, greens, and lemon-based seasoning")
        avoid.extend(["Extra salt", "Packaged soups", "Pickles and salty snacks"])
    if high_hr:
        avoid.append("Energy drinks / high-caffeine beverages")

    if veg:
        lunch.insert(0, "Plant protein focus: paneer/tofu/chickpeas with vegetables")
        dinner.insert(0, "Vegetarian protein bowl with sprouts or tofu")
    else:
        lunch.insert(0, "Lean protein lunch: eggs/chicken/fish + fiber-rich vegetables")

    # Activity-based meal pattern so plan visibly changes with steps input.
    if very_low_activity:
        breakfast.insert(0, "Lower-activity day: reduce sugar and refined carbs at breakfast")
        lunch.insert(0, "Portion control lunch: 1 roti + large salad + protein")
        dinner.insert(0, "Light dinner: soup + sauteed vegetables + protein")
    elif high_activity:
        breakfast.insert(0, "High-activity fuel: add peanut butter toast + fruit")
        lunch.insert(0, "Performance lunch: extra whole-grain carbs + protein")
        dinner.insert(0, "Recovery dinner: protein + complex carbs + vegetables")

    # Goal-aware hydration/exercise
    steps_goal = int(goals.get("steps") or max(8000, steps + 1000))
    water_goal = int(goals.get("water") or max(2200, water + 400))
    hydration.insert(0, f"Today's water target: {water_goal} ml (logged: {water} ml)")
    if low_steps:
        exercise.insert(0, f"Priority: add a 20-30 min brisk walk to reach {steps_goal} steps")
    else:
        exercise.insert(0, "Maintain momentum: mobility + light strength session")

    # Clear, user-facing notes
    notes.insert(0, f"Personalized from your inputs: {steps} steps, {water} ml water, {sleep:.1f} h sleep, {weight:.1f} kg, BP {bp_text}.")
    if "junk" in diet_pref:
        notes.insert(1, "Diet note detected: junk food. Plan is shifted toward gut-friendly, low-processed meals.")
        avoid.extend(["Fried fast food", "Packaged sweets", "Sugary beverages"])
    if "high protein" in diet_pref:
        notes.insert(1, "Diet preference detected: high protein. Meals include added protein portions.")
        breakfast.insert(0, "Protein target breakfast: eggs/paneer + oats + fruit")
    if "diabetes" in diet_pref or "sugar" in diet_pref:
        notes.insert(1, "Glucose-care mode: low GI carbs and no sugar drinks added.")
        avoid.extend(["White bread", "Sugary desserts", "Sweetened juices"])
    if trends:
        notes.insert(1, f"7-day trend context: avg steps {trends.get('avg_steps', 'N/A')}, avg sleep {trends.get('avg_sleep', 'N/A')} h.")

    # De-duplicate while preserving order and keep each section tidy.
    def _dedupe(items, max_items=6):
        seen = set()
        out = []
        for item in items:
            key = str(item).strip().lower()
            if not key or key in seen:
                continue
            seen.add(key)
            out.append(str(item).strip())
            if len(out) >= max_items:
                break
        return out

    meals["breakfast"] = _dedupe(breakfast, max_items=6)
    meals["lunch"] = _dedupe(lunch, max_items=6)
    meals["dinner"] = _dedupe(dinner, max_items=6)
    meals["snacks"] = _dedupe(snacks, max_items=6)

    plan["meals"] = meals
    plan["hydration"] = _dedupe(hydration, max_items=6)
    plan["exercise"] = _dedupe(exercise, max_items=6)
    plan["avoid"] = _dedupe(avoid, max_items=8)
    plan["notes"] = _dedupe(notes, max_items=6)
    return plan


def _diet_generation_context(user_id: int | None):
    """Build personalization context for diet generation from DB-backed user data."""
    if not user_id:
        return {}

    conn = get_db()
    cur = get_cursor(conn)
    context = {"goals": {}, "trends": {}, "medicines": []}

    try:
        exec_query(cur, "SELECT type, target FROM goals WHERE user_id=%s", (user_id,))
        goals_rows = cur.fetchall()
        goals_rows = [dict(g) for g in goals_rows] if USE_SQLITE else goals_rows
        context["goals"] = {g.get("type"): g.get("target") for g in goals_rows if g.get("type")}

        exec_query(
            cur,
            "SELECT steps, water, sleep, weight FROM health WHERE user_id=%s ORDER BY logged_on DESC, id DESC LIMIT 7",
            (user_id,),
        )
        trend_rows = cur.fetchall()
        trend_rows = [dict(r) for r in trend_rows] if USE_SQLITE else trend_rows
        if trend_rows:
            def _avg(key):
                vals = [float(r.get(key) or 0) for r in trend_rows]
                return round(sum(vals) / len(vals), 1) if vals else 0

            weights = [float(r.get("weight") or 0) for r in trend_rows if r.get("weight") is not None]
            weight_delta = round(weights[0] - weights[-1], 1) if len(weights) >= 2 else 0
            context["trends"] = {
                "avg_steps": _avg("steps"),
                "avg_water": _avg("water"),
                "avg_sleep": _avg("sleep"),
                "weight_delta": weight_delta,
            }

        exec_query(cur, "SELECT name FROM medicines WHERE user_id=%s", (user_id,))
        med_rows = cur.fetchall()
        med_rows = [dict(m) for m in med_rows] if USE_SQLITE else med_rows
        context["medicines"] = [m.get("name") for m in med_rows if m.get("name")]
    finally:
        cur.close()
        conn.close()

    return context


def _diet_change_flags(latest, context=None):
    """Return short labels explaining why the current plan is personalized this way."""
    context = context or {}
    goals = context.get("goals", {}) or {}
    flags = []

    steps = int(latest.get("steps") or 0)
    water = int(latest.get("water") or 0)
    sleep = float(latest.get("sleep") or 0)
    heart_rate = int(latest.get("heart_rate") or 0)
    bp_text = str(latest.get("bp") or "")
    sys_bp, dia_bp = _parse_bp_value(bp_text)
    diet_pref = str(latest.get("diet") or "").lower()

    if sleep < 7:
        flags.append("Low sleep recovery mode")
    if water < 2000:
        flags.append("Hydration boost needed")
    if steps < 6000:
        flags.append("Low activity plan")
    if steps >= 12000:
        flags.append("High activity fueling")
    if (sys_bp is not None and sys_bp >= 135) or (dia_bp is not None and dia_bp >= 85) or ("high" in bp_text.lower()):
        flags.append("BP-friendly low sodium")
    if heart_rate >= 95:
        flags.append("High heart-rate caution")
    if _is_vegetarian_pref(diet_pref):
        flags.append("Vegetarian protein focus")
    elif diet_pref:
        flags.append("Non-veg lean protein focus")
    if "junk" in diet_pref:
        flags.append("Processed food reset")
    if sleep < 5:
        flags.append("Severe sleep recovery")
    if water < 1200:
        flags.append("Aggressive hydration recovery")

    if goals.get("steps"):
        flags.append(f"Steps goal: {goals.get('steps')}")
    if goals.get("water"):
        flags.append(f"Water goal: {goals.get('water')} ml")

    if not flags:
        flags.append("Balanced maintenance plan")
    return flags[:8]


def init_db():
    conn = get_db()
    cur = conn.cursor()

    if USE_SQLITE:
        cur.execute("""
        CREATE TABLE IF NOT EXISTS users(
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            username TEXT UNIQUE,
            password TEXT,
            phone_number TEXT,
            firebase_uid TEXT,
            phone_verified_at TEXT,
            reminder_email TEXT,
            reminder_channel TEXT DEFAULT 'sms',
            plan TEXT DEFAULT 'free',
            google_fit_refresh_token TEXT,
            google_fit_connected_at TEXT,
            google_fit_last_sync_at TEXT
        )
        """)
        cur.execute("""
        CREATE TABLE IF NOT EXISTS health(
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            user_id INTEGER,
            logged_on DATE NOT NULL,
            steps INTEGER,
            water INTEGER,
            sleep REAL,
            weight REAL,
            bp TEXT,
            heart_rate INTEGER,
            diet TEXT,
            FOREIGN KEY(user_id) REFERENCES users(id) ON DELETE CASCADE
        )
        """)
        cur.execute("""
        CREATE TABLE IF NOT EXISTS medicines(
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            user_id INTEGER,
            name TEXT,
            dosage TEXT,
            frequency TEXT,
            time TIME,
            last_sent_on TEXT,
            FOREIGN KEY(user_id) REFERENCES users(id) ON DELETE CASCADE
        )
        """)
        cur.execute("""
        CREATE TABLE IF NOT EXISTS goals(
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            user_id INTEGER,
            type TEXT,
            target INTEGER,
            FOREIGN KEY(user_id) REFERENCES users(id) ON DELETE CASCADE
        )
        """)
        cur.execute("""
        CREATE TABLE IF NOT EXISTS usage_events(
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            user_id INTEGER NOT NULL,
            event_type TEXT NOT NULL,
            created_at TEXT NOT NULL,
            FOREIGN KEY(user_id) REFERENCES users(id) ON DELETE CASCADE
        )
        """)
    else:
        cur.execute(f"""
        CREATE TABLE IF NOT EXISTS users(
            id INT AUTO_INCREMENT PRIMARY KEY,
            username VARCHAR(255) UNIQUE,
            password VARCHAR(255),
            phone_number VARCHAR(30) NULL,
            firebase_uid VARCHAR(255) NULL,
            phone_verified_at DATETIME NULL,
            reminder_email VARCHAR(255) NULL,
            reminder_channel VARCHAR(10) NOT NULL DEFAULT 'sms',
            plan VARCHAR(20) NOT NULL DEFAULT 'free',
            google_fit_refresh_token TEXT NULL,
            google_fit_connected_at DATETIME NULL,
            google_fit_last_sync_at DATETIME NULL
        ) ENGINE=InnoDB DEFAULT CHARSET={MYSQL_CHARSET}
        """)
        cur.execute(f"""
        CREATE TABLE IF NOT EXISTS health(
            id INT AUTO_INCREMENT PRIMARY KEY,
            user_id INT,
            logged_on DATE NOT NULL,
            steps INT,
            water INT,
            sleep FLOAT,
            weight FLOAT,
            bp VARCHAR(50),
            heart_rate INT,
            diet TEXT,
            CONSTRAINT fk_user FOREIGN KEY (user_id) REFERENCES users(id) ON DELETE CASCADE
        ) ENGINE=InnoDB DEFAULT CHARSET={MYSQL_CHARSET}
        """)
        cur.execute(f"""
        CREATE TABLE IF NOT EXISTS medicines(
            id INT AUTO_INCREMENT PRIMARY KEY,
            user_id INT,
            name VARCHAR(255),
            dosage VARCHAR(255),
            frequency VARCHAR(255),
            time TIME,
            last_sent_on DATETIME NULL,
            CONSTRAINT fk_med_user FOREIGN KEY (user_id) REFERENCES users(id) ON DELETE CASCADE
        ) ENGINE=InnoDB DEFAULT CHARSET={MYSQL_CHARSET}
        """)
        cur.execute(f"""
        CREATE TABLE IF NOT EXISTS goals(
            id INT AUTO_INCREMENT PRIMARY KEY,
            user_id INT,
            type VARCHAR(50),
            target INT,
            CONSTRAINT fk_goal_user FOREIGN KEY (user_id) REFERENCES users(id) ON DELETE CASCADE
        ) ENGINE=InnoDB DEFAULT CHARSET={MYSQL_CHARSET}
        """)
        cur.execute(f"""
        CREATE TABLE IF NOT EXISTS usage_events(
            id INT AUTO_INCREMENT PRIMARY KEY,
            user_id INT NOT NULL,
            event_type VARCHAR(50) NOT NULL,
            created_at DATETIME NOT NULL,
            INDEX idx_usage_user_type_time (user_id, event_type, created_at),
            CONSTRAINT fk_usage_user FOREIGN KEY (user_id) REFERENCES users(id) ON DELETE CASCADE
        ) ENGINE=InnoDB DEFAULT CHARSET={MYSQL_CHARSET}
        """)
        _ensure_logged_on_column(cur)
        _ensure_heart_rate_column(cur)
    _ensure_user_phone_column(cur)
    _ensure_user_reminder_email_column(cur)
    _ensure_user_reminder_channel_column(cur)
    _ensure_user_google_fit_columns(cur)
    _ensure_user_firebase_columns(cur)
    _ensure_user_plan_column(cur)
    _ensure_medicine_last_sent_column(cur)
    _ensure_usage_events_table(cur)
    conn.commit()
    cur.close()
    conn.close()


init_db()


def _normalize_phone_number(phone_number: str | None) -> str:
    """Keep a phone number in international-format style when possible."""
    raw = (phone_number or "").strip()
    if not raw:
        return ""
    if raw.startswith("+"):
        return "+" + "".join(ch for ch in raw[1:] if ch.isdigit())
    digits = "".join(ch for ch in raw if ch.isdigit())
    if len(digits) == 10:
        return f"+91{digits}"
    return f"+{digits}" if digits else ""


def _normalize_email_address(email_value: str | None) -> str:
    return (email_value or "").strip().lower()


def _normalize_plan(plan_value: str | None) -> str:
    plan = (plan_value or "free").strip().lower()
    return plan if plan in PLAN_CONFIG else "free"


def _extract_heart_rate(form_data, default: int = 0) -> int:
    """
    Read BPM from form payload using either 'heart_rate' or 'bpm'.
    Returns a safe integer in a realistic range; invalid input falls back to default.
    """
    raw = form_data.get("heart_rate", form_data.get("bpm", default))
    try:
        value = int(raw)
    except (TypeError, ValueError):
        return default
    if value < 0:
        return default
    if value > 240:
        return 240
    return value


def _firebase_auth_ready() -> bool:
    return bool(FIREBASE_API_KEY and FIREBASE_AUTH_DOMAIN and FIREBASE_PROJECT_ID and FIREBASE_APP_ID)


def _firebase_public_config() -> dict:
    return {
        "apiKey": FIREBASE_API_KEY or "",
        "authDomain": FIREBASE_AUTH_DOMAIN or "",
        "projectId": FIREBASE_PROJECT_ID or "",
        "appId": FIREBASE_APP_ID or "",
    }


def _verify_firebase_phone_token(id_token_value: str) -> tuple[dict | None, str | None]:
    if not _firebase_auth_ready():
        return None, "Firebase phone auth is not configured."
    raw_token = (id_token_value or "").strip()
    if not raw_token:
        return None, "Missing Firebase ID token."
    try:
        request_adapter = google_auth_requests.Request()
        claims = google_id_token.verify_firebase_token(
            raw_token,
            request_adapter,
            audience=FIREBASE_PROJECT_ID,
        )
    except Exception:
        return None, "Could not verify Firebase ID token."

    if not claims:
        return None, "Could not verify Firebase ID token."
    phone_number = _normalize_phone_number(claims.get("phone_number"))
    firebase_uid = str(claims.get("user_id") or claims.get("sub") or "").strip()
    if not phone_number:
        return None, "Firebase token does not contain a verified phone number."
    if not firebase_uid:
        return None, "Firebase token is missing user identity."
    return {"phone_number": phone_number, "firebase_uid": firebase_uid}, None


def _week_start(today=None):
    today = today or datetime.date.today()
    return today - datetime.timedelta(days=today.weekday())


def _month_start(today=None):
    today = today or datetime.date.today()
    return today.replace(day=1)


def _current_user_plan(user_id: int | None):
    if not user_id:
        return "free"
    if session.get("user") == user_id and session.get("plan"):
        return _normalize_plan(session.get("plan"))

    conn = get_db()
    cur = get_cursor(conn)
    try:
        exec_query(cur, "SELECT plan FROM users WHERE id=%s", (user_id,))
        row = cur.fetchone()
    finally:
        cur.close()
        conn.close()
    row_data = dict(row) if row and USE_SQLITE else row
    plan = _normalize_plan(row_data.get("plan") if row_data else "free")
    if session.get("user") == user_id:
        session["plan"] = plan
    return plan


def _set_user_plan(user_id: int, plan: str):
    plan = _normalize_plan(plan)
    conn = get_db()
    cur = get_cursor(conn)
    try:
        exec_query(cur, "UPDATE users SET plan=%s WHERE id=%s", (plan, user_id))
        conn.commit()
    finally:
        cur.close()
        conn.close()
    if session.get("user") == user_id:
        session["plan"] = plan


def _usage_count_since(user_id: int, event_type: str, since: datetime.datetime):
    conn = get_db()
    cur = get_cursor(conn)
    since_text = since.strftime("%Y-%m-%d %H:%M:%S")
    try:
        exec_query(
            cur,
            "SELECT COUNT(*) AS cnt FROM usage_events WHERE user_id=%s AND event_type=%s AND created_at>=%s",
            (user_id, event_type, since_text),
        )
        row = cur.fetchone()
    finally:
        cur.close()
        conn.close()
    row_data = dict(row) if row and USE_SQLITE else row
    return int((row_data or {}).get("cnt") or 0)


def _record_usage(user_id: int, event_type: str):
    conn = get_db()
    cur = get_cursor(conn)
    created_at = datetime.datetime.now().strftime("%Y-%m-%d %H:%M:%S")
    try:
        exec_query(
            cur,
            "INSERT INTO usage_events(user_id, event_type, created_at) VALUES (%s, %s, %s)",
            (user_id, event_type, created_at),
        )
        conn.commit()
    finally:
        cur.close()
        conn.close()


def _plan_limit_status(user_id: int, plan: str, event_type: str):
    plan = _normalize_plan(plan)
    config = PLAN_CONFIG.get(plan, PLAN_CONFIG["free"])

    if event_type == "chat":
        limit = config["chat_weekly_limit"]
        if limit is None:
            return {"allowed": True, "used": 0, "limit": None}
        since = datetime.datetime.combine(_week_start(), datetime.time.min)
        used = _usage_count_since(user_id, "chat", since)
        return {"allowed": used < limit, "used": used, "limit": limit}

    if event_type == "diet_plan":
        limit = config["diet_monthly_limit"]
        if limit is None:
            return {"allowed": True, "used": 0, "limit": None}
        since = datetime.datetime.combine(_month_start(), datetime.time.min)
        used = _usage_count_since(user_id, "diet_plan", since)
        return {"allowed": used < limit, "used": used, "limit": limit}

    return {"allowed": True, "used": 0, "limit": None}


def _plan_usage_badge(user_id: int, plan: str):
    """Short usage summary displayed on pricing cards."""
    status_chat = _plan_limit_status(user_id, plan, "chat")
    status_diet = _plan_limit_status(user_id, plan, "diet_plan")

    if status_chat["limit"] is None:
        chat_text = "Chat: unlimited"
    else:
        chat_left = max(status_chat["limit"] - status_chat["used"], 0)
        chat_text = f"Chat left this week: {chat_left}/{status_chat['limit']}"

    if status_diet["limit"] is None:
        diet_text = "Diet plans: unlimited"
    else:
        diet_left = max(status_diet["limit"] - status_diet["used"], 0)
        diet_text = f"Diet plans left this month: {diet_left}/{status_diet['limit']}"

    return {"chat_text": chat_text, "diet_text": diet_text}


def _compress_daily_health_rows(rows):
    """
    Keep only the latest row per date for dashboard display.
    This prevents repeated same-day test entries from flooding the UI.
    """
    if not rows:
        return []

    by_day = {}
    for row in rows:
        logged_on = row.get("logged_on")
        key = str(logged_on or "unknown")
        by_day[key] = row

    # Return in chronological order for charts and "latest" calculations.
    return sorted(
        by_day.values(),
        key=lambda r: (str(r.get("logged_on") or ""), int(r.get("id") or 0)),
    )


def _send_email(recipient: str, subject: str, body: str) -> tuple[bool, str]:
    """Send email reminders through standard SMTP settings."""
    if not (SMTP_HOST and SMTP_USERNAME and SMTP_PASSWORD and SMTP_FROM_EMAIL):
        return False, "Email gateway is not configured yet."
    recipient = _normalize_email_address(recipient)
    if not recipient:
        return False, "Reminder email address is missing."

    try:
        message = EmailMessage()
        message["Subject"] = subject
        message["From"] = SMTP_FROM_EMAIL
        message["To"] = recipient
        message.set_content(body)

        with smtplib.SMTP(SMTP_HOST, SMTP_PORT, timeout=20) as smtp:
            smtp.starttls()
            smtp.login(SMTP_USERNAME, SMTP_PASSWORD)
            smtp.send_message(message)
        return True, "Email sent."
    except Exception as exc:
        return False, str(exc)


def _parse_time_value(raw_time):
    if isinstance(raw_time, datetime.timedelta):
        total_seconds = int(raw_time.total_seconds()) % (24 * 3600)
        hours, remainder = divmod(total_seconds, 3600)
        minutes, seconds = divmod(remainder, 60)
        return datetime.time(hour=hours, minute=minutes, second=seconds)
    if isinstance(raw_time, datetime.time):
        return raw_time
    raw = str(raw_time or "").strip()
    for fmt in ("%H:%M:%S", "%H:%M"):
        try:
            return datetime.datetime.strptime(raw, fmt).time()
        except ValueError:
            continue
    return None


def _parse_last_sent(raw_value):
    if not raw_value:
        return None
    if isinstance(raw_value, datetime.datetime):
        return raw_value
    text = str(raw_value).strip()
    for fmt in ("%Y-%m-%d %H:%M:%S.%f", "%Y-%m-%d %H:%M:%S", "%Y-%m-%dT%H:%M:%S"):
        try:
            return datetime.datetime.strptime(text, fmt)
        except ValueError:
            continue
    return None


def _collect_due_medicines(medicines, now=None):
    """Return medicines due now and not already texted recently."""
    now = now or datetime.datetime.now()
    due = []
    for med in medicines:
        med_time = _parse_time_value(med.get("time"))
        if not med_time:
            continue
        scheduled = datetime.datetime.combine(now.date(), med_time)
        diff_minutes = (now - scheduled).total_seconds() / 60
        if diff_minutes < 0 or diff_minutes > 30:
            continue

        last_sent = _parse_last_sent(med.get("last_sent_on"))
        if last_sent and last_sent.date() == now.date() and abs((now - last_sent).total_seconds()) < 3600:
            continue
        due.append(med)
    return due


def _build_reminder_message(username, due_medicines):
    items = ", ".join(f"{med['name']} ({med['dosage']})" for med in due_medicines)
    name = username or "there"
    return f"Vitalify reminder for {name}: time to take {items}. Please follow your prescribed schedule."


def _build_reminder_email(username, due_medicines):
    items = "\n".join(f"- {med['name']} ({med['dosage']})" for med in due_medicines)
    name = username or "there"
    subject = "Vitalify medicine reminder"
    body = (
        f"Hello {name},\n\n"
        "This is your Vitalify reminder to take the following medicine(s):\n"
        f"{items}\n\n"
        "Please follow your prescribed schedule.\n"
        "- Vitalify"
    )
    return subject, body


def _generate_checkout_otp() -> str:
    return f"{random.randint(100000, 999999)}"


def _set_checkout_otp(plan: str, contact: str = "") -> str:
    otp = _generate_checkout_otp()
    expires_at = datetime.datetime.now() + datetime.timedelta(minutes=5)
    session["checkout_otp"] = otp
    session["checkout_otp_plan"] = plan
    session["checkout_otp_contact"] = (contact or "").strip()
    session["checkout_otp_expires"] = expires_at.strftime("%Y-%m-%d %H:%M:%S")
    return otp


def _verify_checkout_otp(plan: str, otp_input: str) -> tuple[bool, str]:
    saved = str(session.get("checkout_otp") or "")
    saved_plan = str(session.get("checkout_otp_plan") or "")
    expires_raw = session.get("checkout_otp_expires")
    expires_at = _parse_last_sent(expires_raw)
    entered = str(otp_input or "").strip()

    if not saved:
        return False, "Request OTP first."
    if plan != saved_plan:
        return False, "OTP is linked to a different plan. Please request OTP again."
    if not entered:
        return False, "Enter OTP to complete payment."
    if expires_at and datetime.datetime.now() > expires_at:
        return False, "OTP expired. Please request a new OTP."
    if entered != saved:
        return False, "Invalid OTP."

    session.pop("checkout_otp", None)
    session.pop("checkout_otp_plan", None)
    session.pop("checkout_otp_contact", None)
    session.pop("checkout_otp_expires", None)
    return True, "OTP verified."


def _twilio_ready() -> bool:
    return bool(TWILIO_ACCOUNT_SID and TWILIO_AUTH_TOKEN and TWILIO_PHONE_NUMBER)


def _send_sms_message(phone_number: str, body: str) -> tuple[bool, str]:
    """Send SMS via Twilio for reminders and OTP."""
    if not _twilio_ready():
        return False, "SMS gateway is not configured."

    to_number = _normalize_phone_number(phone_number)
    if not to_number:
        return False, "Phone number is missing."

    try:
        resp = requests.post(
            f"https://api.twilio.com/2010-04-01/Accounts/{TWILIO_ACCOUNT_SID}/Messages.json",
            data={
                "To": to_number,
                "From": TWILIO_PHONE_NUMBER,
                "Body": body,
            },
            auth=(TWILIO_ACCOUNT_SID, TWILIO_AUTH_TOKEN),
            timeout=20,
        )
        if resp.ok:
            return True, "SMS sent."
        return False, f"SMS failed: {resp.text[:180]}"
    except Exception as exc:
        return False, str(exc)


def _send_sms_otp(phone_number: str, otp: str) -> tuple[bool, str]:
    body = f"Your Vitalify OTP is {otp}. It is valid for 5 minutes."
    ok, detail = _send_sms_message(phone_number, body)
    if ok:
        return True, "OTP sent to your phone."
    return False, detail


def _mark_medicines_sent(cur, medicine_ids, sent_at):
    if not medicine_ids:
        return
    stamp = sent_at.strftime("%Y-%m-%d %H:%M:%S")
    placeholders = ", ".join(["%s"] * len(medicine_ids))
    exec_query(
        cur,
        f"UPDATE medicines SET last_sent_on=%s WHERE id IN ({placeholders})",
        (stamp, *medicine_ids),
    )


def _get_due_medicine_summary(user_id, username, mark_sent=True):
    """Return a short reminder summary for medicines due right now."""
    conn = get_db()
    cur = get_cursor(conn)
    exec_query(cur, "SELECT * FROM medicines WHERE user_id=%s", (user_id,))
    medicines = cur.fetchall()
    medicines = [dict(m) for m in medicines] if USE_SQLITE else medicines

    now = datetime.datetime.now()
    due_medicines = _collect_due_medicines(medicines, now=now)
    if not due_medicines:
        cur.close()
        conn.close()
        return None, "No medicine reminders are due right now."

    summary = _build_reminder_message(username, due_medicines)
    if mark_sent:
        _mark_medicines_sent(cur, [med["id"] for med in due_medicines], now)
        conn.commit()
    cur.close()
    conn.close()
    return summary, None


def _send_due_medicine_sms(user_id, username, phone_number):
    """Send one SMS with all currently due medicines for a single user."""
    conn = get_db()
    cur = get_cursor(conn)
    exec_query(cur, "SELECT * FROM medicines WHERE user_id=%s", (user_id,))
    medicines = cur.fetchall()
    medicines = [dict(m) for m in medicines] if USE_SQLITE else medicines

    now = datetime.datetime.now()
    due_medicines = _collect_due_medicines(medicines, now=now)
    if not due_medicines:
        cur.close()
        conn.close()
        return False, "No medicine reminders are due right now."

    message = _build_reminder_message(username, due_medicines)
    ok, detail = _send_sms_message(phone_number, message)
    if ok:
        _mark_medicines_sent(cur, [med["id"] for med in due_medicines], now)
        conn.commit()
    cur.close()
    conn.close()
    return ok, detail

def fetch_weather_and_air(lat: float | None = None, lng: float | None = None):
    """
    Pulls weather + air quality from Google Maps Platform APIs when configured.
    Falls back to randomized values if the API key/coordinates are missing or a request fails.
    """
    # Resolve coordinates: prefer explicit lat/lng from a query, else configured defaults.
    if lat is None or lng is None:
        if not (GOOGLE_API_KEY and LOCATION_LAT and LOCATION_LNG):
            return _fallback_weather()
        lat = float(LOCATION_LAT)
        lng = float(LOCATION_LNG)

    if not GOOGLE_API_KEY:
        return _fallback_weather()

    try:
        lat = float(lat)
        lng = float(lng)

        # Air Quality
        air_url = "https://airquality.googleapis.com/v1/currentConditions:lookup"
        air_payload = {"location": {"latitude": lat, "longitude": lng}}
        air_resp = requests.post(air_url, params={"key": GOOGLE_API_KEY}, json=air_payload, timeout=5)
        air_resp.raise_for_status()
        air_json = air_resp.json()
        pollution = air_json.get("indexes", [{}])[0].get("category", "Unknown")

        # Weather (current conditions)
        weather_url = "https://weather.googleapis.com/v1/weather:lookup"
        weather_payload = {"location": {"latitude": lat, "longitude": lng}, "fields": "currentWeather"}
        w_resp = requests.post(weather_url, params={"key": GOOGLE_API_KEY}, json=weather_payload, timeout=5)
        w_resp.raise_for_status()
        w_json = w_resp.json()
        weather = w_json.get("currentWeather", {}).get("conditionCode", "Unknown")

        return weather, pollution
    except Exception:
        return _fallback_weather()


def geocode_place(place: str):
    """
    Use Google Geocoding API to convert a place string into coordinates.
    Returns (lat, lng, formatted_address) or None on failure.
    """
    if not (place and GOOGLE_API_KEY):
        return None
    try:
        resp = requests.get(
            "https://maps.googleapis.com/maps/api/geocode/json",
            params={"address": place, "key": GOOGLE_API_KEY},
            timeout=5,
        )
        resp.raise_for_status()
        data = resp.json()
        first = data.get("results", [])[0]
        loc = first.get("geometry", {}).get("location", {})
        return loc.get("lat"), loc.get("lng"), first.get("formatted_address")
    except Exception:
        return None


def _fallback_weather():
    return (
        random.choice(["Sunny", "Cloudy", "Rainy"]),
        random.choice(["Low", "Moderate", "High"]),
    )


def fetch_weather_details(lat: float | None = None, lng: float | None = None, location_label: str | None = None):
    """
    Wrapper that also returns temperature and humidity (mock when fallback).
    """
    weather, pollution = fetch_weather_and_air(lat, lng)
    temp_c = random.randint(18, 34)
    humidity = random.randint(35, 75)
    return {
        "weather": weather,
        "pollution": pollution,
        "temp_c": temp_c,
        "humidity": humidity,
        "location_label": location_label,
    }


def _auto_seed_health(user_id: int):
    """
    Create one synthetic health row for the user if they currently have none.
    This keeps the dashboard from looking empty on first login.
    """
    conn = get_db()
    cur = get_cursor(conn)
    exec_query(cur, "SELECT COUNT(*) AS cnt FROM health WHERE user_id=%s", (user_id,))
    row = cur.fetchone()
    cnt = row["cnt"] if row else 0
    if cnt == 0:
        # Simple randomized but reasonable vitals
        steps = random.randint(5000, 12000)
        water = random.randint(1800, 3200)
        sleep = round(random.uniform(6.0, 8.5), 1)
        weight = round(random.uniform(55.0, 85.0), 1)
        bp_sys = random.randint(110, 125)
        bp_dia = random.randint(70, 82)
        diet = random.choice([
            "balanced meals, plenty of greens",
            "high protein + veggies",
            "light day with salads",
            "some junk snacks today",
            "hydration focus, clean eating",
        ])
        exec_query(
            cur,
            """
            INSERT INTO health(user_id, logged_on, steps, water, sleep, weight, bp, diet)
            VALUES (%s, %s, %s, %s, %s, %s, %s, %s)
            """,
            (
                user_id,
                datetime.date.today(),
                steps,
                water,
                sleep,
                weight,
                f"{bp_sys}/{bp_dia}",
                diet,
            ),
        )
        conn.commit()
    cur.close()
    conn.close()

# ---------- HOME / LOGIN ----------
@app.route("/", methods=["GET", "POST"])
@app.route("/login", methods=["GET", "POST"])
def login():
    if request.path == "/" and request.method == "GET":
        return render_template("index.html")

    if request.method == "POST":
        username = request.form.get("username", "").strip()
        password = request.form.get("password", "")

        conn = get_db()
        cur = get_cursor(conn)
        if USE_SQLITE:
            exec_query(
                cur,
                "SELECT * FROM users WHERE LOWER(TRIM(username))=LOWER(TRIM(?)) ORDER BY id DESC LIMIT 1",
                (username,),
            )
        else:
            exec_query(
                cur,
                "SELECT * FROM users WHERE LOWER(TRIM(username))=LOWER(TRIM(%s)) ORDER BY id DESC LIMIT 1",
                (username,),
            )
        row = cur.fetchone()
        user = dict(row) if row and USE_SQLITE else row

        if user:
            stored = user["password"]
            provided = password

            # Support legacy plaintext rows by falling back to direct compare.
            ok = False
            if is_hashed(stored):
                ok = check_password_hash(stored, provided)
            else:
                ok = stored == provided
                # If a legacy plaintext password matched, upgrade it to a hash.
                if ok:
                    hashed = generate_password_hash(provided)
                    exec_query(cur, "UPDATE users SET password=%s WHERE id=%s", (hashed, user["id"]))
                    conn.commit()

            if ok:
                session["user"] = user["id"]
                session["username"] = user["username"]
                session["plan"] = _normalize_plan(user.get("plan") if isinstance(user, dict) else user["plan"])
                _auto_seed_health(user["id"])
                cur.close()
                conn.close()
                next_url = request.form.get("next") or request.args.get("next")
                # Simple safety: allow only local relative paths starting with "/"
                if next_url and isinstance(next_url, str) and next_url.startswith("/"):
                    return redirect(next_url)
                return redirect("/dashboard")

        cur.close()
        conn.close()
        return render_template(
            "login.html",
            error="Invalid username or password. Please try again.",
            username=username,
            next_url=request.form.get("next", ""),
        )

    next_url = request.args.get("next", "")
    return render_template("login.html", next_url=next_url, username="")

# ---------- REGISTER ----------
@app.route("/register", methods=["GET","POST"])
def register():
    error = None
    username = ""
    if request.method == "POST":
        username = request.form.get("username", "").strip()
        password = request.form.get("password", "")
        password_confirm = request.form.get("password_confirm", "")

        if not username:
            error = "Username is required."
        elif len(password) < 6:
            error = "Password must be at least 6 characters."
        elif password != password_confirm:
            error = "Passwords do not match."

        if error:
            return render_template("register.html", error=error, username=username)

        conn = get_db()
        cur = get_cursor(conn)
        try:
            if USE_SQLITE:
                exec_query(
                    cur,
                    "SELECT id FROM users WHERE LOWER(TRIM(username))=LOWER(TRIM(?)) LIMIT 1",
                    (username,),
                )
            else:
                exec_query(
                    cur,
                    "SELECT id FROM users WHERE LOWER(TRIM(username))=LOWER(TRIM(%s)) LIMIT 1",
                    (username,),
                )
            if cur.fetchone():
                cur.close()
                conn.close()
                return render_template("register.html", error="Username already exists.", username=username)

            exec_query(
                cur,
                "INSERT INTO users(username,password,plan) VALUES (%s,%s,%s)",
                (username, generate_password_hash(password), "free"),
            )
            conn.commit()
        except (mysql.connector.IntegrityError, sqlite3.IntegrityError):
            cur.close()
            conn.close()
            return render_template("register.html", error="Username already exists.", username=username)
        except Exception:
            cur.close()
            conn.close()
            return render_template("register.html", error="Unable to create account right now.", username=username)

        # Auto-sign in the freshly created user
        session["user"] = cur.lastrowid
        session["username"] = username
        session["plan"] = "free"
        _auto_seed_health(cur.lastrowid)
        cur.close()
        conn.close()
        return redirect("/dashboard")

    return render_template("register.html", error=error, username=username)

# ---------- DASHBOARD ----------
@app.route("/dashboard")
@app.route("/health-dashboard")
def dashboard():
    if "user" not in session:
        return redirect("/login?next=/dashboard")

    # Auto-sync wearable values periodically so dashboard stays fresh.
    _sync_google_fit_for_user(session["user"], force=False, min_interval_minutes=1)

    conn = get_db()
    cur = get_cursor(conn)

    # If the user id in session no longer exists (e.g., DB reset), clear session and ask to log in.
    exec_query(
        cur,
        "SELECT id, google_fit_refresh_token, google_fit_connected_at, google_fit_last_sync_at FROM users WHERE id=%s",
        (session["user"],),
    )
    user_exists = cur.fetchone()
    if not user_exists:
        cur.close()
        conn.close()
        session.clear()
        flash("Session expired. Please sign in again.")
        return redirect("/login")
    user_row = dict(user_exists) if USE_SQLITE else user_exists
    fit_connected = bool(user_row.get("google_fit_refresh_token"))
    fit_connected_at = user_row.get("google_fit_connected_at")
    fit_last_sync_at = user_row.get("google_fit_last_sync_at")

    exec_query(
        cur,
        "SELECT * FROM health WHERE user_id=%s ORDER BY logged_on ASC, id ASC",
        (session["user"],)
    )
    rows = cur.fetchall()
    data = [dict(r) for r in rows] if USE_SQLITE else rows
    raw_count = len(data)
    data = _compress_daily_health_rows(data)

    # If the user has no data yet (e.g., new DB or reset), auto-seed a starter row then refetch.
    if not data:
        cur.close()
        conn.close()
        _auto_seed_health(session["user"])
        conn = get_db()
        cur = get_cursor(conn)
        exec_query(
            cur,
            "SELECT * FROM health WHERE user_id=%s ORDER BY logged_on ASC, id ASC",
            (session["user"],)
        )
        rows = cur.fetchall()
        data = [dict(r) for r in rows] if USE_SQLITE else rows
        raw_count = len(data)
        data = _compress_daily_health_rows(data)

    # Get latest health data
    latest = data[-1] if data else {}

    # Get goals
    exec_query(cur, "SELECT * FROM goals WHERE user_id=%s", (session["user"],))
    goals = cur.fetchall()
    goals = [dict(g) for g in goals] if USE_SQLITE else goals
    goals_dict = {g['type']: g['target'] for g in goals}

    # Get medicines
    exec_query(cur, "SELECT * FROM medicines WHERE user_id=%s", (session["user"],))
    medicines = cur.fetchall()
    medicines = [dict(m) for m in medicines] if USE_SQLITE else medicines

    cur.close()
    conn.close()

    # Fetch weather
    weather_details = fetch_weather_details()
    pollution = weather_details["pollution"]

    # Check reminders
    reminders = []
    current_time = datetime.datetime.now().time()

    for med in medicines:
        med_time = _parse_time_value(med.get("time"))
        if not med_time:
            continue
        if abs((datetime.datetime.combine(datetime.date.today(), med_time) - datetime.datetime.combine(datetime.date.today(), current_time)).total_seconds()) < 3600:
            reminders.append(f"Time to take {med['name']} ({med['dosage']})")

    response = make_response(render_template(
        "dashboard.html",
        data=data,
        raw_count=raw_count,
        username=session.get("username"),
        reminders=reminders,
        pollution=pollution,
        fit_connected=fit_connected,
        fit_connected_at=fit_connected_at,
        fit_last_sync_at=fit_last_sync_at,
    ))
    # Prevent browser caching so each open reflects newest DB values.
    response.headers["Cache-Control"] = "no-store, no-cache, must-revalidate, max-age=0"
    response.headers["Pragma"] = "no-cache"
    response.headers["Expires"] = "0"
    return response

# ---------- ADD HEALTH ----------
@app.route("/add", methods=["GET","POST"])
def add_health():
    # Logging via this page is deprecated; keep route for backward compatibility.
    return redirect("/dashboard")

# ---------- LOGOUT ----------
@app.route("/logout")
def logout():
    session.clear()
    return redirect("/")


@app.route("/why")
def why():
    return redirect("/medical-ai")


@app.route("/use-cases")
def use_cases():
    user_id = session.get("user")
    latest = _diet_latest_for_user(user_id)
    return render_template("use_cases.html", latest=latest)


@app.route("/medical-ai", methods=["GET", "POST"])
def medical_ai():
    # Temporarily remove login requirement for testing
    # if "user" not in session:
    #     return redirect("/login")

    response = None
    query = ""
    if request.method == "POST":
        query = request.form.get("symptoms", "").strip()
        if query:
            response = generate_medical_advice(query)

    return render_template("medical_ai.html", query=query, response=response)


@app.route("/pricing")
def pricing():
    user_id = session.get("user")
    current_plan = _current_user_plan(user_id) if user_id else "free"
    usage_badge = _plan_usage_badge(user_id, current_plan) if user_id else None
    return render_template("pricing.html", current_plan=current_plan, usage_badge=usage_badge)


@app.route("/select-plan", methods=["POST"])
def select_plan():
    """Activate a plan for logged-in users."""
    if "user" not in session:
        return redirect("/login?next=/pricing")
    plan = (request.form.get("plan") or "free").lower()
    if plan not in {"free", "premium", "pro"}:
        plan = "free"
    _set_user_plan(session["user"], plan)
    flash(f"{plan.title()} plan activated.")
    return redirect("/dashboard")


@app.route("/pay", methods=["GET", "POST"])
def pay():
    plan = request.values.get("plan", "premium")
    plans = {
        "free": {"name": "Free", "price": 0},
        "premium": {"name": "Premium", "price": 599},
        "pro": {"name": "Pro", "price": 1499},
    }
    if plan not in plans:
        plan = "premium"

    plan_data = plans[plan]

    if request.method == "POST":
        payer = request.form.get("payer", "Guest")
        method = request.form.get("method", "upi")
        email = request.form.get("email", "").strip()
        contact = request.form.get("contact", "").strip()
        upi_id = request.form.get("upi_id", "").strip()
        card_holder = request.form.get("card_holder", "").strip()
        card_number = "".join(ch for ch in request.form.get("card_number", "") if ch.isdigit())
        wallet_name = request.form.get("wallet_name", "").strip()
        timestamp = datetime.datetime.now()

        method_labels = {
            "upi": "UPI",
            "card": "Credit / Debit Card",
            "wallet": "Mobile Wallet",
        }

        if method == "card" and card_number:
            paid_with = f"Card ending {card_number[-4:]}"
        elif method == "upi" and upi_id:
            paid_with = upi_id
        elif method == "wallet" and wallet_name:
            paid_with = wallet_name
        else:
            paid_with = method_labels.get(method, "Online Payment")

        payment_id = f"VTY{timestamp.strftime('%Y%m%d%H%M%S')}"
        if "user" in session:
            _set_user_plan(session["user"], plan)
        else:
            session["plan"] = plan
        # In a real integration, you would create a payment session here (Razorpay, Stripe, etc.)
        return render_template(
            "payment_success.html",
            plan_name=plan_data["name"],
            plan_price=plan_data["price"],
            payer=payer,
            method=method,
            method_label=method_labels.get(method, "Online Payment"),
            email=email,
            contact=contact,
            paid_with=paid_with,
            payment_id=payment_id,
            paid_on=timestamp.strftime("%d %b %Y, %I:%M %p"),
        )

    return render_template(
        "payment.html",
        plan=plan,
        plan_name=plan_data["name"],
        plan_price=plan_data["price"],
    )


@app.route("/forgot", methods=["GET", "POST"])
def forgot():
    """
    Simple password reset by username. No email delivery; intended for demo/local use.
    """
    message = None
    error = None

    if request.method == "POST":
        username = request.form["username"].strip()
        new_pw = request.form["password"]
        confirm = request.form["confirm"]

        if len(new_pw) < 6:
            error = "Password must be at least 6 characters."
        elif new_pw != confirm:
            error = "Passwords do not match."
        else:
            conn = get_db()
            cur = get_cursor(conn)
            if USE_SQLITE:
                exec_query(cur, "SELECT id FROM users WHERE LOWER(TRIM(username))=LOWER(TRIM(?))", (username,))
            else:
                exec_query(cur, "SELECT id FROM users WHERE LOWER(TRIM(username))=LOWER(TRIM(%s))", (username,))
            row = cur.fetchone()

            if row:
                # Row is dict when using MySQL dict cursor or sqlite Row; fall back to index for tuples.
                if isinstance(row, dict):
                    user_id = row.get("id")
                else:
                    try:
                        user_id = row["id"]
                    except Exception:
                        user_id = row[0]
                hashed = generate_password_hash(new_pw)
                exec_query(cur, "UPDATE users SET password=%s WHERE id=%s", (hashed, user_id))
                conn.commit()
                message = "Password updated. You can log in now."
            else:
                error = "User not found."

            cur.close()
            conn.close()

    return render_template("forgot.html", message=message, error=error)


@app.route("/diet-plan", methods=["GET", "POST"])
def diet_plan():
    user_id = session.get("user")
    username = session.get("username")
    saved_flag = request.args.get("saved") == "1"
    diet_context = _diet_generation_context(user_id) if user_id else {}

    # POST: always use submitted snapshot (works for guests and signed-in users)
    if request.method == "POST":
        if user_id:
            current_plan = _current_user_plan(user_id)
            diet_status = _plan_limit_status(user_id, current_plan, "diet_plan")
            if not diet_status["allowed"]:
                flash(
                    "You've reached your monthly diet-plan limit on Free. Upgrade to Premium or Pro for unlimited plans."
                )
                return redirect("/pricing")

        def _get_float(name, default=0.0):
            try:
                return float(request.form.get(name, default) or default)
            except ValueError:
                return default

        def _get_int(name, default=0):
            try:
                return int(request.form.get(name, default) or default)
            except ValueError:
                return default

        latest = {
            "steps": _get_int("steps"),
            "water": _get_int("water"),
            "sleep": _get_float("sleep"),
            "weight": _get_float("weight"),
            "bp": request.form.get("bp", "120/80").strip() or "120/80",
            "heart_rate": _extract_heart_rate(request.form),
            "diet": request.form.get("diet", "").strip(),
        }
        
        # Save to database if user is logged in
        if user_id:
            conn = get_db()
            cur = get_cursor(conn)
            if USE_SQLITE:
                exec_query(
                    cur,
                    "INSERT INTO health (user_id, logged_on, steps, water, sleep, weight, bp, heart_rate, diet) VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?)",
                    (user_id, datetime.date.today(), latest["steps"], latest["water"], latest["sleep"], latest["weight"], latest["bp"], latest["heart_rate"], latest["diet"])
                )
            else:
                exec_query(
                    cur,
                    "INSERT INTO health (user_id, logged_on, steps, water, sleep, weight, bp, heart_rate, diet) VALUES (%s, CURDATE(), %s, %s, %s, %s, %s, %s, %s)",
                    (user_id, latest["steps"], latest["water"], latest["sleep"], latest["weight"], latest["bp"], latest["heart_rate"], latest["diet"])
                )
            conn.commit()
            cur.close()
            conn.close()
            _record_usage(user_id, "diet_plan")

            # Redirect so the page reloads with the freshly saved row
            return redirect("/diet-plan?saved=1")

        # Guest: show plan directly without redirect
        ai_plan = generate_ai_diet(latest, context=diet_context)
        is_post = True
    else:
        # GET: use latest DB row if logged in; otherwise show sample
        if not user_id:
            latest = {
                "steps": 8200,
                "water": 2300,
                "sleep": 7.5,
                "weight": 70.0,
                "bp": "120/80",
                "diet": "sample day for preview",
            }
            ai_plan = generate_ai_diet(latest)
        else:
            conn = get_db()
            cur = get_cursor(conn)
            exec_query(
                cur,
                "SELECT * FROM health WHERE user_id=%s ORDER BY logged_on DESC, id DESC LIMIT 1",
                (user_id,)
            )
            row = cur.fetchone()
            latest = dict(row) if row and USE_SQLITE else row
            cur.close()
            conn.close()

            if not latest:
                latest = {
                    "steps": 0,
                    "water": 0,
                    "sleep": 0,
                    "weight": 0,
                    "bp": "N/A",
                    "diet": "Add your first entry to personalize this plan",
                }
            ai_plan = generate_ai_diet(latest, context=diet_context)

    return render_template(
        "diet.html",
        latest=latest,
        ai_plan=ai_plan,
        plan_flags=_diet_change_flags(latest, diet_context),
        username=username,
        is_post=saved_flag if request.method == "GET" else is_post
    )


def _diet_latest_for_user(user_id):
    """Load the latest saved health row or a safe default."""
    if not user_id:
        return {
            "steps": 8200,
            "water": 2300,
            "sleep": 7.5,
            "weight": 70.0,
            "bp": "120/80",
            "heart_rate": 72,
            "diet": "sample day for preview",
        }

    conn = get_db()
    cur = get_cursor(conn)
    try:
        exec_query(
            cur,
            "SELECT * FROM health WHERE user_id=%s ORDER BY logged_on DESC, id DESC LIMIT 1",
            (user_id,),
        )
        row = cur.fetchone()
    finally:
        cur.close()
        conn.close()

    latest = dict(row) if row and USE_SQLITE else row
    if latest:
        return latest
    return {
        "steps": 0,
        "water": 0,
        "sleep": 0,
        "weight": 0,
        "bp": "N/A",
        "heart_rate": 0,
        "diet": "Add your first entry to personalize this plan",
    }


def _diet_payload(latest, user_id):
    """Build JSON-safe diet response for dynamic UI updates."""
    diet_context = _diet_generation_context(user_id) if user_id else {}
    plan = generate_ai_diet(latest, context=diet_context)
    return {
        "latest": latest,
        "plan": plan,
        "flags": _diet_change_flags(latest, diet_context),
        "updated_at": datetime.datetime.now().strftime("%d %b %Y, %I:%M %p"),
    }


@app.route("/diet-plan/live", methods=["GET"])
def diet_plan_live():
    """Return latest personalized diet data so UI can auto-refresh."""
    user_id = session.get("user")
    latest = _diet_latest_for_user(user_id)
    payload = _diet_payload(latest, user_id)
    return jsonify({"ok": True, **payload})


@app.route("/diet-plan/refresh", methods=["POST"])
def diet_plan_refresh():
    """Handle dynamic form refresh without full page reload."""
    user_id = session.get("user")

    def _get_float(name, default=0.0):
        try:
            return float(request.form.get(name, default) or default)
        except ValueError:
            return default

    def _get_int(name, default=0):
        try:
            return int(request.form.get(name, default) or default)
        except ValueError:
            return default

    latest = {
        "steps": _get_int("steps"),
        "water": _get_int("water"),
        "sleep": _get_float("sleep"),
        "weight": _get_float("weight"),
        "bp": request.form.get("bp", "120/80").strip() or "120/80",
        "heart_rate": _extract_heart_rate(request.form),
        "diet": request.form.get("diet", "").strip(),
    }

    if user_id:
        current_plan = _current_user_plan(user_id)
        diet_status = _plan_limit_status(user_id, current_plan, "diet_plan")
        if not diet_status["allowed"]:
            return jsonify(
                {
                    "ok": False,
                    "message": "You've reached your monthly diet-plan limit on Free.",
                    "redirect": "/pricing",
                }
            ), 403

        conn = get_db()
        cur = get_cursor(conn)
        try:
            if USE_SQLITE:
                exec_query(
                    cur,
                    "INSERT INTO health (user_id, logged_on, steps, water, sleep, weight, bp, heart_rate, diet) VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?)",
                    (
                        user_id,
                        datetime.date.today(),
                        latest["steps"],
                        latest["water"],
                        latest["sleep"],
                        latest["weight"],
                        latest["bp"],
                        latest["heart_rate"],
                        latest["diet"],
                    ),
                )
            else:
                exec_query(
                    cur,
                    "INSERT INTO health (user_id, logged_on, steps, water, sleep, weight, bp, heart_rate, diet) VALUES (%s, CURDATE(), %s, %s, %s, %s, %s, %s, %s)",
                    (
                        user_id,
                        latest["steps"],
                        latest["water"],
                        latest["sleep"],
                        latest["weight"],
                        latest["bp"],
                        latest["heart_rate"],
                        latest["diet"],
                    ),
                )
            conn.commit()
        finally:
            cur.close()
            conn.close()

        _record_usage(user_id, "diet_plan")

    payload = _diet_payload(latest, user_id)
    return jsonify({"ok": True, **payload})


@app.route("/diet-ai", methods=["GET", "POST"])
def diet_ai():
    # Single page experience: forward everything to /diet-plan
    return diet_plan()

# ---------- CHAT PAGE ----------
def _chat_reply(user_text: str) -> str:
    """Open Router-backed tips when available; otherwise deterministic."""
    user_text = (user_text or '').strip()
    if not user_text:
        return "Hi! Ask me about steps, sleep, hydration, diet, or weather."

    lower = user_text.lower()
    weather, pollution = fetch_weather_and_air()
    
    # Try Open Router if configured
    if OPENROUTER_API_KEY:
        ai_prompt = (
            "You are Vitalify, a concise health copilot. "
            "Give one or two short, actionable suggestions. "
            "Keep it under 60 words. "
            f"Weather: {weather}; Air: {pollution}. "
            f"User: {user_text}"
        )
        ai_reply = _openrouter_generate(ai_prompt, max_tokens=120, temperature=0.5)
        if ai_reply:
            return ai_reply.strip()

    # Fallback to deterministic response
    parts = []
    parts.append("Got it. Here's a quick suggestion:")
    if 'sleep' in lower:
        parts.append('Wind down 45 min before bed; aim lights out by 10:30 PM.')
    elif 'water' in lower or 'hydration' in lower:
        parts.append('Sip 200-250 ml each hour while awake.')
    elif 'diet' in lower or 'meal' in lower:
        parts.append('Add a handful of protein + fiber to your next meal.')
    elif 'workout' in lower or 'exercise' in lower:
        parts.append('Try 20 min brisk walk plus 8 min mobility today.')
    else:
        parts.append('Keep steady: small consistent habits beat intensity.')
    parts.append(f"Weather looks {weather}, air is {pollution}. Plan outdoor moves when air is Moderate/Low.")
    return ' '.join(parts)


@app.route("/chat", methods=["GET", "POST"])
def chat():
    """
    Chat UI with AI replies.
    Works for guests; logged-in users keep the same experience.
    """
    logged_in = "user" in session
    username = session.get("username", "Guest")

    if "chat_messages" not in session:
        session["chat_messages"] = [
            {"role": "bot", "text": "Hi! I'm Vitalify. Ask me about your health habits."}
        ]

    if request.method == "POST":
        msg = request.form.get("message", "").strip()
        if msg:
            msgs = session["chat_messages"]
            msgs.append({"role": "user", "text": msg})
            if logged_in:
                current_plan = _current_user_plan(session.get("user"))
                chat_status = _plan_limit_status(session.get("user"), current_plan, "chat")
                if not chat_status["allowed"]:
                    msgs.append(
                        {
                            "role": "bot",
                            "text": "You've used all chat messages for this week on Free. Upgrade your plan to continue instantly.",
                        }
                    )
                else:
                    reply = _chat_reply(msg)
                    msgs.append({"role": "bot", "text": reply})
                    _record_usage(session.get("user"), "chat")
            else:
                reply = _chat_reply(msg)
                msgs.append({"role": "bot", "text": reply})

            # Keep the session payload reasonable to avoid cookie size issues.
            session["chat_messages"] = msgs[-20:]
            session.modified = True
        return redirect("/chat")

    return render_template(
        "chat.html",
        messages=session.get("chat_messages", []),
        username=username,
        logged_in=logged_in,
    )

@app.route("/demo")
def demo():
    # If you place a recording at static design/demo.mp4, the demo page will play it.
    demo_path = os.path.join(os.path.dirname(__file__), "static design", "demo.mp4")
    demo_exists = os.path.exists(demo_path)
    return render_template("demo.html", demo_exists=demo_exists)

@app.route("/reminders", methods=["GET", "POST"])
def reminders():
    if "user" not in session:
        return redirect("/login")
    
    user_id = session["user"]
    conn = get_db()
    cur = get_cursor(conn)

    # Safety: make sure the user still exists (avoids FK failures if DB was reset)
    exec_query(
        cur,
        "SELECT id, phone_number FROM users WHERE id=%s",
        (user_id,),
    )
    exists = cur.fetchone()
    if not exists:
        cur.close()
        conn.close()
        session.clear()
        flash("Session expired. Please sign in again.")
        return redirect("/login")
    user_record = dict(exists) if USE_SQLITE else exists
    saved_phone_number = user_record.get("phone_number") or ""
    
    if request.method == "POST":
        action = request.form.get("action")
        if action == "add_medicine":
            name = request.form.get("name")
            dosage = request.form.get("dosage")
            frequency = request.form.get("frequency")
            time = request.form.get("time")
            exec_query(
                cur,
                "INSERT INTO medicines (user_id, name, dosage, frequency, time) VALUES (%s, %s, %s, %s, %s)",
                (user_id, name, dosage, frequency, time)
            )
        elif action == "save_phone":
            saved_phone_number = _normalize_phone_number(request.form.get("phone_number"))
            if not saved_phone_number:
                flash("Enter a valid phone number in international format, like +919876543210.")
            else:
                exec_query(
                    cur,
                    "UPDATE users SET phone_number=%s WHERE id=%s",
                    (saved_phone_number, user_id)
                )
                flash("Phone number saved.")
        elif action == "send_due":
            cur.close()
            conn.close()
            ok, detail = _send_due_medicine_sms(
                user_id,
                session.get("username"),
                saved_phone_number,
            )
            flash("SMS sent")
            return redirect("/reminders")
        elif action == "send_test_sms":
            cur.close()
            conn.close()
            if not saved_phone_number:
                flash("Save your phone number first.")
                return redirect("/reminders")
            ok, detail = _send_sms_message(
                saved_phone_number,
                "Vitalify test reminder: your SMS setup is working.",
            )
            flash("Test SMS sent." if ok else f"SMS test failed: {detail}")
            return redirect("/reminders")
        conn.commit()
        if action == "add_medicine":
            flash("Medicine reminder saved.")
        cur.close()
        conn.close()
        return redirect("/reminders")
    
    # Get medicines
    exec_query(cur, "SELECT * FROM medicines WHERE user_id=%s", (user_id,))
    medicines = cur.fetchall()
    medicines = [dict(m) for m in medicines] if USE_SQLITE else medicines

    cur.close()
    conn.close()
    
    return render_template(
        "reminders.html",
        medicines=medicines,
        phone_number=saved_phone_number,
        sms_ready=_twilio_ready(),
        due_preview=_get_due_medicine_summary(user_id, session.get("username"), mark_sent=False)[0],
    )


@app.route("/jobs/send-phone-reminders")
def send_phone_reminders_job():
    """Server-to-server endpoint for a scheduler to trigger due SMS reminders."""
    token = request.args.get("token", "")
    if not REMINDER_CRON_TOKEN or token != REMINDER_CRON_TOKEN:
        return {"ok": False, "error": "Unauthorized"}, 401

    conn = get_db()
    cur = get_cursor(conn)
    exec_query(
        cur,
        """
        SELECT u.id AS user_id, u.username, u.phone_number
        FROM users u
        WHERE u.phone_number IS NOT NULL AND u.phone_number <> ''
        """
    )
    rows = cur.fetchall()
    users = [dict(row) for row in rows] if USE_SQLITE else rows
    cur.close()
    conn.close()

    sent_count = 0
    results = []
    for user in users:
        ok, detail = _send_due_medicine_sms(
            user["user_id"],
            user.get("username"),
            user.get("phone_number"),
        )
        if ok:
            sent_count += 1
        results.append({
            "user_id": user["user_id"],
            "ok": ok,
            "detail": detail,
        })

    return {"ok": True, "sent_count": sent_count, "results": results}


# ---------- GOOGLE FIT INTEGRATION ----------
GOOGLE_FIT_CLIENT_ID = os.getenv("GOOGLE_FIT_CLIENT_ID")
GOOGLE_FIT_CLIENT_SECRET = os.getenv("GOOGLE_FIT_CLIENT_SECRET")
GOOGLE_FIT_REDIRECT_URI = os.getenv("GOOGLE_FIT_REDIRECT_URI", "http://localhost:5000/google-fit/callback")


def _google_fit_oauth_ready():
    return bool(GOOGLE_FIT_CLIENT_ID and GOOGLE_FIT_CLIENT_SECRET and GOOGLE_FIT_REDIRECT_URI)


def _google_fit_tokens_for_user(user_id: int):
    """Get access/refresh tokens from session + database for the logged-in user."""
    tokens = session.get("google_fit_tokens") or {}
    refresh_token = tokens.get("refresh_token")

    conn = get_db()
    cur = get_cursor(conn)
    try:
        exec_query(
            cur,
            "SELECT google_fit_refresh_token FROM users WHERE id=%s",
            (user_id,),
        )
        row = cur.fetchone()
    finally:
        cur.close()
        conn.close()

    row_data = dict(row) if row and USE_SQLITE else row
    db_refresh = (row_data or {}).get("google_fit_refresh_token")
    if not refresh_token and db_refresh:
        tokens["refresh_token"] = db_refresh

    return tokens


def _store_google_fit_refresh_token(user_id: int, refresh_token: str | None):
    if not refresh_token:
        return
    conn = get_db()
    cur = get_cursor(conn)
    try:
        connected_at = datetime.datetime.now().strftime("%Y-%m-%d %H:%M:%S")
        exec_query(
            cur,
            "UPDATE users SET google_fit_refresh_token=%s, google_fit_connected_at=%s WHERE id=%s",
            (refresh_token, connected_at, user_id),
        )
        conn.commit()
    finally:
        cur.close()
        conn.close()


def _refresh_google_fit_access_token(refresh_token: str):
    token_url = "https://oauth2.googleapis.com/token"
    token_data = {
        "client_id": GOOGLE_FIT_CLIENT_ID,
        "client_secret": GOOGLE_FIT_CLIENT_SECRET,
        "refresh_token": refresh_token,
        "grant_type": "refresh_token",
    }
    resp = requests.post(token_url, data=token_data, timeout=20)
    resp.raise_for_status()
    payload = resp.json()
    payload["refresh_token"] = refresh_token
    return payload


def _sync_google_fit_for_user(user_id: int, force: bool = False, min_interval_minutes: int = 30):
    """
    Sync Google Fit data for a user.
    Returns (ok, detail, payload) where payload includes synced values when available.
    """
    if not _google_fit_oauth_ready():
        return False, "Google Fit config missing.", None

    conn = get_db()
    cur = get_cursor(conn)
    try:
        exec_query(
            cur,
            "SELECT google_fit_last_sync_at FROM users WHERE id=%s",
            (user_id,),
        )
        row = cur.fetchone()
    finally:
        cur.close()
        conn.close()
    row_data = dict(row) if row and USE_SQLITE else row
    last_sync_raw = (row_data or {}).get("google_fit_last_sync_at")
    last_sync = _parse_last_sent(last_sync_raw)
    if (
        not force
        and last_sync
        and (datetime.datetime.now() - last_sync).total_seconds() < (min_interval_minutes * 60)
    ):
        return False, "Skipped: synced recently.", None

    tokens = _google_fit_tokens_for_user(user_id)
    if not tokens or (not tokens.get("access_token") and not tokens.get("refresh_token")):
        return False, "Google Fit is not connected.", None

    try:
        # If only refresh token is present, fetch a fresh access token for this request.
        if not tokens.get("access_token") and tokens.get("refresh_token"):
            tokens = _refresh_google_fit_access_token(tokens["refresh_token"])
        session["google_fit_tokens"] = tokens
    except Exception as exc:
        return False, f"Token refresh failed: {exc}", None

    steps_data = get_google_fit_data(tokens, "steps")
    heart_rate_data = get_google_fit_data(tokens, "heart_rate")
    water_data = get_google_fit_data(tokens, "hydration")
    if steps_data is None and heart_rate_data is None:
        return False, "No wearable data found for today.", None

    steps_data = steps_data or {"value": 0}
    heart_rate_data = heart_rate_data or {"value": 0}
    water_data = water_data or {"value": 0}

    conn = get_db()
    cur = get_cursor(conn)
    try:
        today = datetime.date.today()
        if USE_SQLITE:
            exec_query(
                cur,
                "SELECT id FROM health WHERE user_id=%s AND logged_on=%s ORDER BY id DESC LIMIT 1",
                (user_id, today),
            )
        else:
            exec_query(
                cur,
                "SELECT id FROM health WHERE user_id=%s AND logged_on=CURDATE() ORDER BY id DESC LIMIT 1",
                (user_id,),
            )
        existing = cur.fetchone()

        if existing:
            if USE_SQLITE:
                existing_id = existing["id"] if isinstance(existing, dict) else existing[0]
                exec_query(
                    cur,
                    "UPDATE health SET steps=?, heart_rate=?, water=? WHERE id=?",
                    (
                        steps_data.get("value", 0),
                        heart_rate_data.get("value", 0),
                        water_data.get("value", 0),
                        existing_id,
                    ),
                )
            else:
                exec_query(
                    cur,
                    "UPDATE health SET steps=%s, heart_rate=%s, water=%s WHERE id=%s",
                    (
                        steps_data.get("value", 0),
                        heart_rate_data.get("value", 0),
                        water_data.get("value", 0),
                        existing["id"],
                    ),
                )
        else:
            if USE_SQLITE:
                exec_query(
                    cur,
                    "INSERT INTO health (user_id, logged_on, steps, heart_rate, water) VALUES (?, ?, ?, ?, ?)",
                    (
                        user_id,
                        datetime.date.today(),
                        steps_data.get("value", 0),
                        heart_rate_data.get("value", 0),
                        water_data.get("value", 0),
                    ),
                )
            else:
                exec_query(
                    cur,
                    "INSERT INTO health (user_id, logged_on, steps, heart_rate, water) VALUES (%s, CURDATE(), %s, %s, %s)",
                    (
                        user_id,
                        steps_data.get("value", 0),
                        heart_rate_data.get("value", 0),
                        water_data.get("value", 0),
                    ),
                )

        last_sync_text = datetime.datetime.now().strftime("%Y-%m-%d %H:%M:%S")
        exec_query(
            cur,
            "UPDATE users SET google_fit_last_sync_at=%s WHERE id=%s",
            (last_sync_text, user_id),
        )
        conn.commit()
    finally:
        cur.close()
        conn.close()

    payload = {
        "steps": steps_data.get("value", 0),
        "heart_rate": heart_rate_data.get("value", 0),
        "water": water_data.get("value", 0),
    }
    return True, "Sync complete.", payload

@app.route("/google-fit/connect")
def google_fit_connect():
    """Initiate Google Fit OAuth flow."""
    if "user" not in session:
        return redirect("/login")
    
    if not _google_fit_oauth_ready():
        flash("Google Fit is not configured yet. Add GOOGLE_FIT_CLIENT_ID, GOOGLE_FIT_CLIENT_SECRET and GOOGLE_FIT_REDIRECT_URI in .env.")
        return redirect("/dashboard")
    
    state = str(session["user"])
    session["google_fit_state"] = state
    username_hint = (session.get("username") or "").strip()
    login_hint = quote_plus(username_hint) if "@" in username_hint else ""
    auth_url = (
        "https://accounts.google.com/o/oauth2/v2/auth?"
        f"client_id={GOOGLE_FIT_CLIENT_ID}&"
        f"redirect_uri={GOOGLE_FIT_REDIRECT_URI}&"
        "scope=https://www.googleapis.com/auth/fitness.activity.read%20https://www.googleapis.com/auth/fitness.heart_rate.read%20https://www.googleapis.com/auth/fitness.nutrition.read&"
        "response_type=code&"
        "access_type=offline&"
        "prompt=select_account%20consent&"
    )
    if login_hint:
        auth_url += f"login_hint={login_hint}&"
    auth_url += f"state={state}"
    return redirect(auth_url)

@app.route("/google-fit/callback")
def google_fit_callback():
    """Handle Google Fit OAuth callback."""
    if "user" not in session:
        return redirect("/login")

    expected_state = session.get("google_fit_state")
    got_state = request.args.get("state")
    if expected_state and got_state != expected_state:
        flash("Google Fit auth failed due to state mismatch. Please try again.")
        return redirect("/dashboard")
    
    code = request.args.get("code")
    if not code:
        flash("Google Fit authorization failed.")
        return redirect("/dashboard")
    
    # Exchange code for tokens
    token_url = "https://oauth2.googleapis.com/token"
    token_data = {
        "client_id": GOOGLE_FIT_CLIENT_ID,
        "client_secret": GOOGLE_FIT_CLIENT_SECRET,
        "code": code,
        "grant_type": "authorization_code",
        "redirect_uri": GOOGLE_FIT_REDIRECT_URI,
    }
    
    try:
        resp = requests.post(token_url, data=token_data, timeout=20)
        resp.raise_for_status()
        tokens = resp.json()
        
        # Save session tokens + refresh token in DB so sync still works after restart.
        session["google_fit_tokens"] = tokens
        _store_google_fit_refresh_token(session["user"], tokens.get("refresh_token"))
        flash("Google Fit connected. You can sync steps and BPM now.")
        return redirect("/dashboard")
        
    except Exception as e:
        flash(f"Google Fit token exchange failed: {e}")
        return redirect("/dashboard")

@app.route("/google-fit/sync")
def google_fit_sync():
    """Sync latest health data from Google Fit."""
    if "user" not in session:
        return redirect("/login")

    ok, detail, payload = _sync_google_fit_for_user(session["user"], force=True, min_interval_minutes=0)
    if ok and payload:
        flash(
            f"Sync complete. Steps: {payload.get('steps', 0)}, "
            f"Heart rate: {payload.get('heart_rate', 0)} bpm, Water: {payload.get('water', 0)} ml."
        )
    else:
        if "not connected" in (detail or "").lower():
            flash("Connect Google Fit first to sync steps and BPM.")
            return redirect("/google-fit/connect")
        flash(f"Google Fit sync failed: {detail}")
    return redirect("/dashboard")


@app.route("/google-fit/disconnect", methods=["POST"])
def google_fit_disconnect():
    if "user" not in session:
        return redirect("/login")

    conn = get_db()
    cur = get_cursor(conn)
    try:
        exec_query(
            cur,
            "UPDATE users SET google_fit_refresh_token=NULL, google_fit_connected_at=NULL, google_fit_last_sync_at=NULL WHERE id=%s",
            (session["user"],),
        )
        conn.commit()
    finally:
        cur.close()
        conn.close()
    session.pop("google_fit_tokens", None)
    flash("Google Fit disconnected.")
    return redirect("/dashboard")

def get_google_fit_data(tokens, data_type):
    """Fetch data from Google Fit API."""
    try:
        from google.oauth2.credentials import Credentials
        from google.auth.transport.requests import Request
        from googleapiclient.discovery import build
        import datetime

        # Create credentials from tokens
        creds = Credentials(
            token=tokens.get('access_token'),
            refresh_token=tokens.get('refresh_token'),
            token_uri="https://oauth2.googleapis.com/token",
            client_id=GOOGLE_FIT_CLIENT_ID,
            client_secret=GOOGLE_FIT_CLIENT_SECRET
        )
        if not creds.valid and creds.refresh_token:
            creds.refresh(Request())

        # Build the Fitness API service
        service = build('fitness', 'v1', credentials=creds)

        # Get today's date range
        now = datetime.datetime.utcnow()
        start_of_day = datetime.datetime(now.year, now.month, now.day).replace(hour=0, minute=0, second=0, microsecond=0)
        end_of_day = start_of_day + datetime.timedelta(days=1)

        # Convert to nanoseconds since epoch (required by Google Fit)
        start_time_ns = int(start_of_day.timestamp() * 1000000000)
        end_time_ns = int(end_of_day.timestamp() * 1000000000)

        if data_type == "steps":
            dataset_id = f"{start_time_ns}-{end_time_ns}"
            step_sources = [
                "derived:com.google.step_count.delta:com.google.android.gms:estimated_steps",
                "derived:com.google.step_count.delta:com.google.android.gms:merge_step_deltas",
            ]

            total_steps = 0
            for data_source_id in step_sources:
                try:
                    response = service.users().dataSources().datasets().get(
                        userId="me",
                        dataSourceId=data_source_id,
                        datasetId=dataset_id
                    ).execute()
                except Exception:
                    continue

                if 'point' not in response:
                    continue
                for point in response['point']:
                    if 'value' in point and point['value']:
                        for value in point['value']:
                            if 'intVal' in value:
                                total_steps += value['intVal']

                if total_steps > 0:
                    break

            # Fallback for devices/accounts where datasource IDs differ.
            if total_steps <= 0:
                agg = service.users().dataset().aggregate(
                    userId="me",
                    body={
                        "aggregateBy": [{"dataTypeName": "com.google.step_count.delta"}],
                        "bucketByTime": {"durationMillis": 24 * 60 * 60 * 1000},
                        "startTimeMillis": int(start_of_day.timestamp() * 1000),
                        "endTimeMillis": int(end_of_day.timestamp() * 1000),
                    },
                ).execute()
                for bucket in agg.get("bucket", []):
                    for dataset in bucket.get("dataset", []):
                        for point in dataset.get("point", []):
                            for value in point.get("value", []):
                                if "intVal" in value:
                                    total_steps += value["intVal"]

            return {"value": int(total_steps), "unit": "steps"}

        elif data_type == "heart_rate":
            # Get heart rate data
            data_source_id = "derived:com.google.heart_rate.bpm:com.google.android.gms:merge_heart_rate_bpm"
            dataset_id = f"{start_time_ns}-{end_time_ns}"

            response = service.users().dataSources().datasets().get(
                userId="me",
                dataSourceId=data_source_id,
                datasetId=dataset_id
            ).execute()

            # Get the most recent heart rate reading
            latest_hr = 0
            if 'point' in response:
                for point in response['point']:
                    if 'value' in point and point['value']:
                        for value in point['value']:
                            if 'fpVal' in value:
                                latest_hr = max(latest_hr, value['fpVal'])

            return {"value": int(latest_hr), "unit": "bpm"}

        elif data_type == "hydration":
            # Get hydration data
            data_source_id = "derived:com.google.hydration:com.google.android.gms:merged"
            dataset_id = f"{start_time_ns}-{end_time_ns}"

            response = service.users().dataSources().datasets().get(
                userId="me",
                dataSourceId=data_source_id,
                datasetId=dataset_id
            ).execute()

            total_water = 0.0
            if 'point' in response:
                for point in response['point']:
                    if 'value' in point and point['value']:
                        for value in point['value']:
                            if 'fpVal' in value:
                                total_water += value['fpVal']

            # Convert to ml (assuming fpVal is in liters)
            total_water_ml = int(total_water * 1000)
            return {"value": total_water_ml, "unit": "ml"}

    except Exception as e:
        print(f"Google Fit API error: {e}")
        return None

    return {"value": 0, "unit": ""}


if __name__ == "__main__":
    app.run(debug=True)
