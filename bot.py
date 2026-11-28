#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
ZINDAGI · платёжный бот «Премиум»

Как это работает
  1. В приложении пользователь жмёт «Оформить подписку» и попадает в этого бота.
  2. Бот присылает реквизиты (карта, сумма, комментарий) и ждёт чек 10 минут.
  3. Нет чека за 10 минут → «запрос отменён» + кнопка «Повторить».
  4. Пришёл чек → пользователю «платёж обрабатывается», админу — чек, имя, номер
     и кнопки «Подтвердить» / «Отказать».
  5. Админ подтвердил → бот пишет в Firebase  premium/<telegram-id> = {until: мс},
     пользователю приходит сообщение об успешной подписке, а приложение
     разблокируется само (оно читает эту запись).

В этот же файл встроен Cartoon-бот (2.5D-мультфильмы). Он стартует сам, если задана переменная
CARTOON_BOT_TOKEN (подойдёт и cartoon_bot_TOKEN) — отдельный токен третьего бота из @BotFather.
Для него нужны numpy, opencv-python-headless и ffmpeg; без них платёжный бот и бот входа работают как раньше.

Запуск:  pip install -r requirements.txt  →  заполнить .env  →  python bot.py
На хостинге (Bothost и т. п.): переменные — в панели хостинга или в файле .env рядом с bot.py;
ключ Firebase — переменной FIREBASE_CREDENTIALS_JSON (ключ проекта ZINDAGI, не другого проекта!);
база заявок хранится в DATA_DIR, если такая переменная есть.
"""
from __future__ import annotations

import ast
import base64
import hashlib
import hmac
import html
import io
import itertools
import json
import logging
import math
import os
import queue
import random
import re
import secrets
import shutil
import sqlite3
import struct
import subprocess
import sys
import tempfile
import threading
import time
import traceback
import urllib.parse
import wave
import zipfile
from datetime import datetime, timedelta, timezone
from typing import Any, Callable, Optional

import requests

# numpy / OpenCV нужны только Cartoon-боту. Если их нет — платёжный бот и бот входа всё равно запустятся.
try:
    import numpy as np
    import cv2
    CARTOON_DEPS_OK = True
except Exception as _e:  # noqa: BLE001
    CARTOON_DEPS_OK = False
    CARTOON_DEPS_ERR = str(_e)

    class _Missing:
        """Заглушка вместо numpy/cv2: даёт модулю импортироваться, а любое реальное использование — падает с понятной ошибкой."""
        def __getattr__(self, name):
            if name.startswith("__"):
                raise AttributeError(name)
            return self
        def __call__(self, *a, **k):
            return self
    np = cv2 = _Missing()

log = logging.getLogger("zindagi-pay")
TZ = timezone(timedelta(hours=5))  # Таджикистан, UTC+5
DAY_MS = 86_400_000

# ZINDAGI BUSINESS: код тарифа из start-параметра → (месяцев, цена за месяц, дней доступа)
BIZ_PLANS = {"1": (1, 299, 30), "6": (6, 249, 183), "Y": (12, 199, 365)}
BIZ_CODE = {1: "1", 6: "6", 12: "Y"}
BIZ_LABEL = {1: "1 месяц", 6: "6 месяцев", 12: "1 год"}


# ───────────────────────────── настройки ─────────────────────────────
def load_env(path: str = ".env") -> None:
    """Мини-загрузчик .env (без внешних библиотек)."""
    if not os.path.exists(path):
        return
    with open(path, encoding="utf-8") as f:
        for line in f:
            line = line.strip()
            if not line or line.startswith("#") or "=" not in line:
                continue
            k, v = line.split("=", 1)
            os.environ.setdefault(k.strip(), v.strip().strip('"').strip("'"))


class Cfg:
    def __init__(self, env=os.environ):
        self.token = env.get("BOT_TOKEN", "").strip()
        self.admins = [int(x) for x in re.split(r"[,\s]+", env.get("ADMIN_IDS", "")) if re.fullmatch(r"-?\d+", x or "")]
        self.db_url = env.get("FIREBASE_DB_URL", "https://zindagi-1c81c-default-rtdb.firebaseio.com").strip().rstrip("/")
        self.cred_path = env.get("GOOGLE_APPLICATION_CREDENTIALS", "serviceAccount.json").strip()
        # Ключ Firebase можно передать не файлом, а переменной (удобно для Railway): JSON целиком или его base64
        self.cred_json = env.get("FIREBASE_CREDENTIALS_JSON", "").strip()
        self.price = int(env.get("PRICE_TJS", "20"))
        self.card = env.get("CARD_NUMBER", "4444 8888 1227 1025").strip()
        self.holder = env.get("CARD_HOLDER", "EHSON IDIEV").strip()
        self.note = env.get("PAY_NOTE", "Подписка премиума на 1 месяц").strip()
        self.wallet = env.get("PAY_WALLET", "+992 978117811 DCnext / Alif mobi").strip()
        self.wait_min = float(env.get("WAIT_MINUTES", "10"))
        self.days = int(env.get("PREMIUM_DAYS", "30"))
        self.app_url = env.get("APP_URL", "").strip()
        # Подарок «30 дней за подписку на канал». Бот входа должен быть АДМИНИСТРАТОРОМ этого канала (иначе не проверить подписку).
        self.channel = env.get("CHANNEL", "").strip()            # @username канала или числовой id (-100…)
        self.channel_url = env.get("CHANNEL_URL", "").strip()    # ссылка на канал; если CHANNEL = @username — не нужна
        self.trial_days = int(env.get("TRIAL_DAYS", "30"))
        # Второй бот — бот ВХОДА (@zindagiRObot): присылает коды и привязывает номер к Telegram. Нужен ОТДЕЛЬНЫЙ токен.
        self.login_token = env.get("LOGIN_BOT_TOKEN", "").strip()
        # База заявок и подписок (SQLite). На хостингах с постоянной папкой (Bothost: DATA_DIR=/app/data) кладём её туда,
        # иначе при пересоздании контейнера файл пропадёт вместе с заявками и сроками подписок.
        data_dir = env.get("DATA_DIR", "").strip()
        default_db = os.path.join(data_dir, "premium.sqlite3") if data_dir else "premium.sqlite3"
        self.sqlite = (env.get("SQLITE_PATH", "").strip() or default_db)
        # Заявки «нет доступа к Telegram» — отдельный файл рядом с основной базой
        self.access_sqlite = (env.get("ACCESS_SQLITE_PATH", "").strip()
                              or os.path.join(os.path.dirname(os.path.abspath(self.sqlite)), "access.sqlite3"))

    def check(self) -> None:
        if not self.token:
            raise SystemExit("Не задан BOT_TOKEN (токен платёжного бота из @BotFather).")
        if not self.admins:
            raise SystemExit("Не задан ADMIN_IDS (Telegram ID админа; узнать можно у @userinfobot).")


# ───────────────────────────── утилиты ─────────────────────────────
def fmt_dt(ts: float) -> str:
    return datetime.fromtimestamp(ts, TZ).strftime("%d.%m.%Y %H:%M")


def fmt_d(ms: int) -> str:
    return datetime.fromtimestamp(ms / 1000, TZ).strftime("%d.%m.%Y")


def canon_phone(p: Any) -> str:
    """Любой ввод → цифры С кодом страны (99290…, 99890…, 7999…) или '' если номер не поддерживается.

    Поддерживаются Таджикистан (+992, 9 цифр), Узбекистан (+998, 9 цифр) и Россия (+7, 10 цифр, мобильные 9XX).
    Старые номера из базы и от старой версии приложения — ровно 9 цифр без кода — считаются таджикскими."""
    d = re.sub(r"\D", "", str(p or ""))
    if len(d) == 9:
        return "992" + d
    if len(d) == 12 and d[:3] in ("992", "998"):
        return d
    if len(d) == 11 and d[0] == "7" and d[1] == "9":
        return d
    return ""


def split_phone(p: Any) -> tuple[str, str]:
    """→ (код страны, национальный номер); ('', '') для неподдерживаемого номера."""
    c = canon_phone(p)
    if not c:
        return "", ""
    cc = "7" if c[0] == "7" else c[:3]
    return cc, c[len(cc):]


def phone_keys(phone: str) -> list[str]:
    """Ключи узла phones/ для номера: новый (с кодом страны) и, для таджикских, старый 9-значный."""
    return [phone] + ([phone[3:]] if phone.startswith("992") else [])


def fmt_phone(p: str | None) -> str:
    cc, n = split_phone(p)
    if not cc:
        d = re.sub(r"\D", "", str(p or ""))
        return f"+{d}" if d else "не указан"
    g = (3, 3, 2, 2) if cc == "7" else (2, 3, 2, 2)
    parts, i = [], 0
    for k in g:
        parts.append(n[i:i + k])
        i += k
    return f"+{cc} " + " ".join(parts)


def parse_any_phone(text: str) -> str:
    """Телефон, который человек набрал в чате (любой страны): +7 999…, 8 999…, 90 123 45 67 … → '+<цифры>' или ''."""
    d = re.sub(r"\D", "", text or "")
    if len(d) == 11 and d[0] == "8" and d[1] == "9":      # российский «8 9xx…»
        d = "7" + d[1:]
    if not 8 <= len(d) <= 15:
        return ""
    c = canon_phone(d)
    return fmt_phone(c) if c else "+" + d


def parse_payload(payload: str) -> tuple[str, str]:
    """start-параметр из приложения: 'p' + base64url('<телефон>|<имя>') → (телефон с кодом страны, имя)."""
    if not payload or payload[0] != "p":
        return "", ""
    raw = payload[1:]
    try:
        text = base64.urlsafe_b64decode(raw + "=" * (-len(raw) % 4)).decode("utf-8", "ignore")
    except Exception:
        return "", ""
    phone, _, name = text.partition("|")
    digits = re.sub(r"\D", "", phone)
    return canon_phone(digits) or digits[-9:], name.strip()[:60]


def kb(rows: list[list[tuple[str, str]]]) -> dict:
    """Инлайн-клавиатура: (текст, callback_data | 'url:https://…')."""
    def btn(t: str, d: str) -> dict:
        return {"text": t, "url": d[4:]} if d.startswith("url:") else {"text": t, "callback_data": d}
    return {"inline_keyboard": [[btn(t, d) for t, d in row] for row in rows]}


# ───────────────────────────── Telegram API ─────────────────────────────
class Telegram:
    def __init__(self, token: str, base: str = "https://api.telegram.org"):
        self.url = f"{base}/bot{token}/"
        self.s = requests.Session()

    def call(self, method: str, _t: int = 30, **params: Any) -> Any:
        """Вызов метода. Ошибки не роняют бота: вернётся None."""
        for _ in range(3):
            try:
                r = self.s.post(self.url + method, json=params, timeout=_t)
                j = r.json()
            except (requests.RequestException, ValueError) as e:
                log.warning("Telegram %s: %s", method, e)
                return None
            if j.get("ok"):
                return j["result"]
            if r.status_code == 429:
                time.sleep(min(int(j.get("parameters", {}).get("retry_after", 1)), 10))
                continue
            log.warning("Telegram %s → %s %s", method, r.status_code, j.get("description"))
            return None
        return None

    def send_photo_file(self, path: str, **params: Any) -> Any:
        """sendPhoto с загрузкой файла (multipart). Возвращает result или None."""
        try:
            with open(path, "rb") as f:
                r = self.s.post(self.url + "sendPhoto", data=params, files={"photo": f}, timeout=60)
            j = r.json()
        except (OSError, requests.RequestException, ValueError) as e:
            log.warning("Telegram sendPhoto(file): %s", e)
            return None
        if j.get("ok"):
            return j["result"]
        log.warning("Telegram sendPhoto(file) → %s %s", r.status_code, j.get("description"))
        return None

    def get_updates(self, offset: Optional[int], timeout: int) -> list[dict]:
        body: dict[str, Any] = {"timeout": timeout, "allowed_updates": ["message", "callback_query"]}
        if offset is not None:
            body["offset"] = offset
        r = self.s.post(self.url + "getUpdates", timeout=timeout + 15, json=body)
        j = r.json()
        if not j.get("ok"):
            raise RuntimeError(f"getUpdates: {j.get('description')}")
        return j["result"]


# ───────────────────────────── Firebase ─────────────────────────────
class Firebase:
    """Запись статуса подписки в Realtime Database (через service account)."""

    def __init__(self, db_url: str, cred_path: str, cred_json: str = ""):
        import firebase_admin
        from firebase_admin import credentials, db

        if cred_json:
            raw = cred_json if cred_json.lstrip().startswith("{") else base64.b64decode(cred_json).decode("utf-8")
            cred = credentials.Certificate(json.loads(raw))
        else:
            cred = credentials.Certificate(cred_path)
        firebase_admin.initialize_app(cred, {"databaseURL": db_url})
        self._db = db

    # --- общие операции (для бота входа) ---
    def get(self, path: str) -> Any:
        return self._db.reference(path).get()

    def keys(self, path: str) -> list[str]:
        """Только имена дочерних узлов (без загрузки данных)."""
        res = self._db.reference(path).get(shallow=True)
        return list(res.keys()) if isinstance(res, dict) else []

    def set(self, path: str, value: Any) -> None:
        self._db.reference(path).set(value)

    def delete(self, path: str) -> None:
        self._db.reference(path).delete()

    def claim(self, path: str, value: Any) -> bool:
        """Атомарно занять ключ: True, если после операции там лежит именно value."""
        res = self._db.reference(path).transaction(lambda cur: value if cur is None else cur)
        return res == value

    def custom_token(self, uid: int) -> str:
        """Токен входа в Firebase Auth для приложения: uid = Telegram-ID. Нужен, чтобы данные пользователя
        (users/<uid>) могли читать и писать только он сам, и чтобы на новом телефоне они подтянулись."""
        from firebase_admin import auth
        t = auth.create_custom_token(str(uid))
        return t.decode() if isinstance(t, bytes) else str(t)

    def revoke(self, uid: int) -> None:
        """Завершить все входы пользователя в Firebase Auth (после блокировки)."""
        from firebase_admin import auth
        auth.revoke_refresh_tokens(str(uid))

    def set_premium(self, uid: int, until_ms: int) -> None:
        self._db.reference(f"premium/{uid}").set(
            {"until": int(until_ms), "plan": "month", "updatedAt": int(time.time() * 1000)})

    def clear_premium(self, uid: int) -> None:
        self._db.reference(f"premium/{uid}").delete()

    def set_business(self, uid: int, until_ms: int, plan: str = "biz") -> None:
        val = {"until": int(until_ms), "plan": plan, "updatedAt": int(time.time() * 1000)}
        self._db.reference(f"business/{uid}").set(val)
        # Копия в узле premium/b<id>: его приложение читает по уже опубликованному правилу premium/$uid,
        # поэтому подписка Business открывается, даже если в Rules нет блока business.
        self._db.reference(f"premium/b{uid}").set(val)


# ───────────────────────────── хранилище ─────────────────────────────
class Store:
    def __init__(self, path: str):
        folder = os.path.dirname(os.path.abspath(path))
        os.makedirs(folder, exist_ok=True)
        self.c = sqlite3.connect(path, check_same_thread=False)
        self.c.row_factory = sqlite3.Row
        self.c.executescript("""
        CREATE TABLE IF NOT EXISTS users(
            id INTEGER PRIMARY KEY, name TEXT, phone TEXT, username TEXT, tg_name TEXT);
        CREATE TABLE IF NOT EXISTS payments(
            id INTEGER PRIMARY KEY AUTOINCREMENT, user_id INTEGER NOT NULL, chat_id INTEGER NOT NULL,
            status TEXT NOT NULL,                -- awaiting | review | approved | rejected | expired
            created REAL NOT NULL, expires REAL NOT NULL,
            prompt_msg INTEGER, file_id TEXT, file_type TEXT, extras INTEGER DEFAULT 0,
            decided_by INTEGER, decided REAL);
        CREATE TABLE IF NOT EXISTS admin_msgs(
            payment_id INTEGER, admin_id INTEGER, message_id INTEGER);
        CREATE TABLE IF NOT EXISTS premium(
            user_id INTEGER PRIMARY KEY, until INTEGER NOT NULL,      -- миллисекунды
            warned INTEGER DEFAULT 0, ended INTEGER DEFAULT 0);
        CREATE TABLE IF NOT EXISTS biz(user_id INTEGER PRIMARY KEY, until INTEGER NOT NULL);
        """)
        for col in ("kind TEXT DEFAULT 'prem'", "months INTEGER DEFAULT 1", "amount INTEGER"):
            try:
                self.c.execute(f"ALTER TABLE payments ADD COLUMN {col}")
            except sqlite3.OperationalError:
                pass  # колонка уже есть
        self.c.commit()

    # users
    def upsert_user(self, uid: int, name: str, phone: str, username: str, tg_name: str) -> None:
        old = self.user(uid)
        self.c.execute(
            "INSERT INTO users(id,name,phone,username,tg_name) VALUES(?,?,?,?,?) "
            "ON CONFLICT(id) DO UPDATE SET name=?, phone=?, username=?, tg_name=?",
            (uid, name or (old["name"] if old else ""), phone or (old["phone"] if old else ""), username, tg_name,
             name or (old["name"] if old else ""), phone or (old["phone"] if old else ""), username, tg_name))
        self.c.commit()

    def user(self, uid: int) -> Optional[sqlite3.Row]:
        return self.c.execute("SELECT * FROM users WHERE id=?", (uid,)).fetchone()

    # payments
    def payment(self, pid: int) -> Optional[sqlite3.Row]:
        return self.c.execute("SELECT * FROM payments WHERE id=?", (pid,)).fetchone()

    def active_request(self, uid: int, now: float) -> Optional[sqlite3.Row]:
        return self.c.execute(
            "SELECT * FROM payments WHERE user_id=? AND status='awaiting' AND expires>? ORDER BY id DESC LIMIT 1",
            (uid, now)).fetchone()

    def review_request(self, uid: int) -> Optional[sqlite3.Row]:
        return self.c.execute(
            "SELECT * FROM payments WHERE user_id=? AND status='review' ORDER BY id DESC LIMIT 1", (uid,)).fetchone()

    def all_review(self) -> list[sqlite3.Row]:
        return self.c.execute("SELECT * FROM payments WHERE status='review' ORDER BY id").fetchall()

    def create_request(self, uid: int, chat_id: int, now: float, wait_s: float,
                       kind: str = "prem", months: int = 1, amount: Optional[int] = None) -> int:
        cur = self.c.execute(
            "INSERT INTO payments(user_id,chat_id,status,created,expires,kind,months,amount) VALUES(?,?,?,?,?,?,?,?)",
            (uid, chat_id, "awaiting", now, now + wait_s, kind, months, amount))
        self.c.commit()
        return int(cur.lastrowid)

    def retarget(self, pid: int, kind: str, months: int, amount: Optional[int]) -> None:
        self.c.execute("UPDATE payments SET kind=?, months=?, amount=? WHERE id=?", (kind, months, amount, pid))
        self.c.commit()

    def all_biz(self) -> list:
        return self.c.execute("SELECT user_id, until FROM biz").fetchall()

    def biz_until(self, uid: int) -> int:
        r = self.c.execute("SELECT until FROM biz WHERE user_id=?", (uid,)).fetchone()
        return int(r["until"]) if r else 0

    def set_biz(self, uid: int, until_ms: int) -> None:
        self.c.execute("INSERT INTO biz(user_id,until) VALUES(?,?) ON CONFLICT(user_id) DO UPDATE SET until=?",
                       (uid, until_ms, until_ms))
        self.c.commit()

    def set_prompt(self, pid: int, msg_id: int) -> None:
        self.c.execute("UPDATE payments SET prompt_msg=? WHERE id=?", (msg_id, pid))
        self.c.commit()

    def set_receipt(self, pid: int, file_id: str, file_type: str) -> None:
        self.c.execute("UPDATE payments SET status='review', file_id=?, file_type=? WHERE id=?", (file_id, file_type, pid))
        self.c.commit()

    def add_extra(self, pid: int) -> int:
        self.c.execute("UPDATE payments SET extras=extras+1 WHERE id=?", (pid,))
        self.c.commit()
        return int(self.payment(pid)["extras"])

    def set_status(self, pid: int, status: str, by: Optional[int] = None, now: Optional[float] = None) -> None:
        self.c.execute("UPDATE payments SET status=?, decided_by=?, decided=? WHERE id=?", (status, by, now, pid))
        self.c.commit()

    def expire_due(self, now: float) -> list[sqlite3.Row]:
        rows = self.c.execute("SELECT * FROM payments WHERE status='awaiting' AND expires<=?", (now,)).fetchall()
        for r in rows:
            self.c.execute("UPDATE payments SET status='expired' WHERE id=?", (r["id"],))
        self.c.commit()
        return rows

    def next_expiry(self) -> Optional[float]:
        r = self.c.execute("SELECT MIN(expires) m FROM payments WHERE status='awaiting'").fetchone()
        return r["m"] if r and r["m"] is not None else None

    def add_admin_msg(self, pid: int, admin_id: int, message_id: int) -> None:
        self.c.execute("INSERT INTO admin_msgs VALUES(?,?,?)", (pid, admin_id, message_id))
        self.c.commit()

    def admin_msgs(self, pid: int) -> list[sqlite3.Row]:
        return self.c.execute("SELECT * FROM admin_msgs WHERE payment_id=?", (pid,)).fetchall()

    # premium
    def premium(self, uid: int) -> Optional[sqlite3.Row]:
        return self.c.execute("SELECT * FROM premium WHERE user_id=?", (uid,)).fetchone()

    def set_premium(self, uid: int, until_ms: int) -> None:
        self.c.execute(
            "INSERT INTO premium(user_id,until,warned,ended) VALUES(?,?,0,0) "
            "ON CONFLICT(user_id) DO UPDATE SET until=?, warned=0, ended=0", (uid, until_ms, until_ms))
        self.c.commit()

    def del_premium(self, uid: int) -> None:
        self.c.execute("DELETE FROM premium WHERE user_id=?", (uid,))
        self.c.commit()

    def expiring(self, now_ms: int, within_ms: int) -> list[sqlite3.Row]:
        return self.c.execute(
            "SELECT * FROM premium WHERE warned=0 AND until>? AND until<=?", (now_ms, now_ms + within_ms)).fetchall()

    def ended(self, now_ms: int) -> list[sqlite3.Row]:
        return self.c.execute("SELECT * FROM premium WHERE ended=0 AND until<=?", (now_ms,)).fetchall()

    def mark(self, uid: int, col: str) -> None:
        assert col in ("warned", "ended")
        self.c.execute(f"UPDATE premium SET {col}=1 WHERE user_id=?", (uid,))
        self.c.commit()

    def premium_until(self, uid: int) -> int:
        r = self.premium(uid)
        return int(r["until"]) if r else 0

    def move_premium(self, old_uid: int, new_uid: int, until_ms: int) -> None:
        """Перенос подписки на другой Telegram (вызывается из потока бота входа): одной транзакцией."""
        with self.c:  # commit/rollback целиком
            self.c.execute("DELETE FROM premium WHERE user_id=?", (old_uid,))
            if until_ms:
                self.c.execute(
                    "INSERT INTO premium(user_id,until,warned,ended) VALUES(?,?,0,0) "
                    "ON CONFLICT(user_id) DO UPDATE SET until=?, warned=0, ended=0", (new_uid, until_ms, until_ms))


class AccessStore:
    """Заявки «нет доступа к Telegram» и шаги диалога. Отдельный файл SQLite — не мешает базе платёжного бота."""

    def __init__(self, path: str):
        os.makedirs(os.path.dirname(os.path.abspath(path)), exist_ok=True)
        self.lock = threading.RLock()
        self.c = sqlite3.connect(path, check_same_thread=False)
        self.c.row_factory = sqlite3.Row
        self.c.executescript("""
        CREATE TABLE IF NOT EXISTS access_flow(
            user_id INTEGER PRIMARY KEY, step TEXT NOT NULL,   -- name | tgphone | receipt
            phone TEXT NOT NULL, chat_id INTEGER NOT NULL, name TEXT, tg_phone TEXT, updated REAL NOT NULL);
        CREATE TABLE IF NOT EXISTS access_req(
            id INTEGER PRIMARY KEY AUTOINCREMENT, user_id INTEGER NOT NULL, chat_id INTEGER NOT NULL,
            username TEXT, tg_name TEXT, phone TEXT NOT NULL,   -- phone: номер из приложения, с кодом страны
            name TEXT, tg_phone TEXT, file_id TEXT, file_type TEXT,
            status TEXT NOT NULL,                               -- new | pending | approved | rejected
            reason TEXT, old_uid INTEGER, created REAL NOT NULL, decided_by INTEGER, decided REAL);
        CREATE TABLE IF NOT EXISTS access_admin_msgs(req_id INTEGER, admin_id INTEGER, message_id INTEGER);
        CREATE TABLE IF NOT EXISTS support(
            uid INTEGER PRIMARY KEY, chat_id INTEGER NOT NULL, name TEXT, username TEXT, phone TEXT,
            state TEXT NOT NULL,                                -- open | closed
            last_admin REAL NOT NULL DEFAULT 0, last_user REAL NOT NULL DEFAULT 0, closed_sent INTEGER NOT NULL DEFAULT 0);
        CREATE TABLE IF NOT EXISTS support_msgs(admin_id INTEGER, message_id INTEGER, uid INTEGER);
        CREATE TABLE IF NOT EXISTS sec_resp(rid INTEGER PRIMARY KEY, answer TEXT NOT NULL, ts REAL NOT NULL);
        """)
        self.c.commit()

    def _run(self, sql: str, args: tuple = ()) -> sqlite3.Cursor:
        with self.lock, self.c:
            return self.c.execute(sql, args)

    # диалог
    def flow(self, uid: int) -> Optional[sqlite3.Row]:
        with self.lock:
            return self.c.execute("SELECT * FROM access_flow WHERE user_id=?", (uid,)).fetchone()

    def flow_start(self, uid: int, chat_id: int, phone: str, now: float) -> None:
        self._run("INSERT OR REPLACE INTO access_flow(user_id,step,phone,chat_id,updated) VALUES(?,?,?,?,?)",
                  (uid, "name", phone, chat_id, now))

    def flow_set(self, uid: int, now: float, **cols: Any) -> None:
        keys = [k for k in cols if k in ("step", "name", "tg_phone")]
        sets = ",".join(f"{k}=?" for k in keys)
        self._run(f"UPDATE access_flow SET {sets + ',' if sets else ''}updated=? WHERE user_id=?",
                  (*[cols[k] for k in keys], now, uid))

    def flow_del(self, uid: int) -> None:
        self._run("DELETE FROM access_flow WHERE user_id=?", (uid,))

    # заявки
    def req(self, rid: int) -> Optional[sqlite3.Row]:
        with self.lock:
            return self.c.execute("SELECT * FROM access_req WHERE id=?", (rid,)).fetchone()

    def req_create(self, f: sqlite3.Row, username: str, tg_name: str, file_id: str, file_type: str, now: float) -> int:
        cur = self._run(
            "INSERT INTO access_req(user_id,chat_id,username,tg_name,phone,name,tg_phone,file_id,file_type,status,created) "
            "VALUES(?,?,?,?,?,?,?,?,?,'new',?)",
            (f["user_id"], f["chat_id"], username, tg_name, f["phone"], f["name"], f["tg_phone"], file_id, file_type, now))
        return int(cur.lastrowid)

    def req_delete(self, rid: int) -> None:
        self._run("DELETE FROM access_req WHERE id=?", (rid,))

    def req_set(self, rid: int, **cols: Any) -> None:
        keys = [k for k in cols if k in ("status", "old_uid")]
        self._run(f"UPDATE access_req SET {','.join(f'{k}=?' for k in keys)} WHERE id=?", (*[cols[k] for k in keys], rid))

    def req_decide(self, rid: int, status: str, by: int, reason: Optional[str], now: float) -> None:
        self._run("UPDATE access_req SET status=?, decided_by=?, reason=?, decided=? WHERE id=?",
                  (status, by, reason, now, rid))

    def pending_of(self, uid: int, phone: str) -> Optional[sqlite3.Row]:
        with self.lock:
            return self.c.execute("SELECT * FROM access_req WHERE user_id=? AND phone=? AND status='pending' LIMIT 1",
                                  (uid, phone)).fetchone()

    def recent_count(self, uid: int, since: float) -> int:
        with self.lock:
            return int(self.c.execute("SELECT COUNT(*) n FROM access_req WHERE user_id=? AND created>? AND status!='new'",
                                      (uid, since)).fetchone()["n"])

    def others_pending(self, phone: str, exclude: int) -> list[int]:
        with self.lock:
            return [r["id"] for r in self.c.execute(
                "SELECT id FROM access_req WHERE phone=? AND status='pending' AND id!=?", (phone, exclude)).fetchall()]

    def add_admin_msg(self, rid: int, admin_id: int, message_id: int) -> None:
        self._run("INSERT INTO access_admin_msgs VALUES(?,?,?)", (rid, admin_id, message_id))

    def admin_msgs(self, rid: int) -> list[sqlite3.Row]:
        with self.lock:
            return self.c.execute("SELECT * FROM access_admin_msgs WHERE req_id=?", (rid,)).fetchall()

    # служба поддержки: диалоги «пользователь ↔ админ»
    def sup(self, uid: int) -> Optional[sqlite3.Row]:
        with self.lock:
            return self.c.execute("SELECT * FROM support WHERE uid=?", (uid,)).fetchone()

    def sup_open(self, uid: int, chat_id: int, name: str, username: str, phone: str) -> None:
        self._run(
            "INSERT INTO support(uid,chat_id,name,username,phone,state) VALUES(?,?,?,?,?,'open') "
            "ON CONFLICT(uid) DO UPDATE SET chat_id=excluded.chat_id, name=excluded.name, username=excluded.username, "
            "phone=CASE WHEN excluded.phone!='' THEN excluded.phone ELSE support.phone END, state='open', closed_sent=0",
            (uid, chat_id, name, username, phone))

    def sup_touch(self, uid: int, who: str, now: float) -> None:
        if who == "admin":
            self._run("UPDATE support SET last_admin=?, state='open', closed_sent=0 WHERE uid=?", (now, uid))
        else:
            self._run("UPDATE support SET last_user=? WHERE uid=?", (now, uid))

    def sup_due(self, now: float, wait: float) -> list[sqlite3.Row]:
        """Админ ответил, а пользователь молчит дольше wait секунд."""
        with self.lock:
            return self.c.execute(
                "SELECT * FROM support WHERE state='open' AND last_admin>0 AND last_user<last_admin "
                "AND closed_sent=0 AND ?-last_admin>=?", (now, wait)).fetchall()

    def sup_close(self, uid: int) -> None:
        self._run("UPDATE support SET state='closed', closed_sent=1 WHERE uid=?", (uid,))

    def sup_map_add(self, admin_id: int, message_id: int, uid: int) -> None:
        self._run("INSERT INTO support_msgs VALUES(?,?,?)", (admin_id, message_id, uid))

    def sup_map_get(self, admin_id: int, message_id: int) -> Optional[int]:
        with self.lock:
            r = self.c.execute("SELECT uid FROM support_msgs WHERE admin_id=? AND message_id=?",
                               (admin_id, message_id)).fetchone()
        return int(r["uid"]) if r else None

    def sec(self, rid: int) -> Optional[str]:
        with self.lock:
            r = self.c.execute("SELECT answer FROM sec_resp WHERE rid=?", (rid,)).fetchone()
        return r["answer"] if r else None

    def sec_set(self, rid: int, answer: str, now: float) -> None:
        self._run("INSERT OR REPLACE INTO sec_resp VALUES(?,?,?)", (rid, answer, now))


# ───────────────────────────── логика бота ─────────────────────────────
class PremiumBot:
    def __init__(self, cfg: Cfg, tg: Telegram, store: Store, fb, clock: Callable[[], float] = time.time):
        self.cfg, self.tg, self.store, self.fb, self.now = cfg, tg, store, fb, clock
        self._last_notice = 0.0

    # --- отправка ---
    def send(self, chat_id: int, text: str, markup: Optional[dict] = None) -> Optional[dict]:
        p: dict[str, Any] = {"chat_id": chat_id, "text": text, "parse_mode": "HTML", "disable_web_page_preview": True}
        if markup:
            p["reply_markup"] = markup
        return self.tg.call("sendMessage", **p)

    def answer(self, cq_id: str, text: str = "", alert: bool = False) -> None:
        self.tg.call("answerCallbackQuery", callback_query_id=cq_id, text=text, show_alert=alert)

    # --- тексты ---
    def plan_of(self, pay) -> tuple[str, str, int, int]:
        """(тип, название тарифа, сумма, месяцев) для заявки."""
        biz = pay["kind"] == "biz"
        months = int(pay["months"] or 1)
        amount = int(pay["amount"] or (0 if biz else self.cfg.price))
        label = f"ZINDAGI BUSINESS — {BIZ_LABEL.get(months, str(months) + ' мес.')}" if biz else "Премиум на 1 месяц"
        return pay["kind"] or "prem", label, amount or self.cfg.price, months

    def requisites_text(self, pay, premium_until_ms: Optional[int]) -> str:
        c = self.cfg
        kind, label, amount, months = self.plan_of(pay)
        left = max(1, math.ceil((pay["expires"] - self.now()) / 60))
        extra = ""
        if kind == "biz":
            until = self.store.biz_until(pay["user_id"])
            if until > self.now() * 1000:
                extra = (f"У вас уже есть ZINDAGI BUSINESS до <b>{fmt_d(until)}</b>. "
                         f"Оплата продлит подписку.\n\n")
        elif premium_until_ms and premium_until_ms > self.now() * 1000:
            extra = (f"У вас уже есть Премиум до <b>{fmt_d(premium_until_ms)}</b>. "
                     f"Оплата продлит подписку ещё на 1 месяц.\n\n")
        icon = "💼" if kind == "biz" else "💎"
        # комментарий к переводу зависит от выбранного тарифа (1 месяц / 6 месяцев / 1 год)
        note = f"Подписка ZINDAGI BUSINESS на {BIZ_LABEL.get(months, str(months) + ' мес.')}" if kind == "biz" else c.note
        return (
            f"{icon} <b>{label} — {amount} сомони</b>\n\n{extra}"
            f"Оплатите на карту:\n<code>{html.escape(c.card)}</code>\n"
            f"Оплата на электронный кошелёк\n<code>{html.escape(c.wallet)}</code>\n"
            f"Получатель: <b>{html.escape(c.holder)}</b>\n"
            f"Сумма: <b>{amount} сомони</b>\n"
            f"Комментарий к переводу: <code>{html.escape(note)}</code>\n\n"
            f"После оплаты отправьте сюда чек — фото или скриншот.\n"
            f"⏳ Время ожидания — <b>{left} мин.</b>")

    def admin_caption(self, pay, suffix: str = "") -> str:
        u = self.store.user(pay["user_id"])
        name = html.escape((u["name"] if u and u["name"] else "") or (u["tg_name"] if u else "") or "—")
        uname = f"@{html.escape(u['username'])}" if u and u["username"] else "без username"
        kind, label, amount, months = self.plan_of(pay)
        return (
            f"🧾 <b>Чек: {label}</b> · заявка #{pay['id']}\n"
            f"👤 Имя: <b>{name}</b>\n"
            f"📞 Номер: <b>{fmt_phone(u['phone'] if u else '')}</b>\n"
            f"✈️ Telegram: {uname} · ID <code>{pay['user_id']}</code> · "
            f"<a href=\"tg://user?id={pay['user_id']}\">открыть чат</a>\n"
            f"💰 {amount} сомони · {BIZ_LABEL.get(months, str(months) + ' мес.') if kind == 'biz' else '1 месяц'}\n"
            f"🕒 {fmt_dt(pay['created'])}{suffix}")

    def retry_kb(self, pay=None) -> dict:
        if pay is not None and pay["kind"] == "biz":
            return kb([[("🔄 Повторить", "retryb:" + BIZ_CODE.get(int(pay["months"] or 1), "1"))]])
        return kb([[("🔄 Повторить", "retry")]])

    # --- входящие ---
    def handle_update(self, u: dict) -> None:
        if "callback_query" in u:
            return self.on_callback(u["callback_query"])
        m = u.get("message")
        if m and m.get("chat", {}).get("type") == "private" and m.get("from"):
            self.on_message(m)

    def on_message(self, m: dict) -> None:
        frm, chat_id = m["from"], m["chat"]["id"]
        text = (m.get("text") or "").strip()
        if text.startswith("/"):
            cmd, _, arg = text.partition(" ")
            cmd = cmd.split("@")[0].lower()
            arg = arg.strip()
            if cmd == "/start":
                return self.cmd_start(m, arg)
            if cmd == "/status":
                return self.cmd_status(frm["id"], chat_id)
            if cmd == "/help":
                return self.send(chat_id, "Нажмите /start, чтобы оформить Премиум, или /status, чтобы узнать срок подписки.")
            if frm["id"] in self.cfg.admins:
                if cmd == "/grant":
                    return self.cmd_grant(chat_id, arg)
                if cmd == "/revoke":
                    return self.cmd_revoke(chat_id, arg)
                if cmd == "/pending":
                    return self.cmd_pending(chat_id)
            return
        if m.get("photo") or (m.get("document") or {}).get("mime_type", "").startswith(("image/", "application/pdf")):
            return self.on_receipt(m)
        if self.store.active_request(frm["id"], self.now()):
            self.send(chat_id, "Отправьте чек об оплате <b>фото или скриншотом</b>.")
        else:
            self.send(chat_id, "Чтобы оформить Премиум, нажмите /start.")

    def remember_user(self, frm: dict, phone: str = "", name: str = "") -> None:
        full = " ".join(x for x in (frm.get("first_name"), frm.get("last_name")) if x)
        self.store.upsert_user(frm["id"], name, phone, frm.get("username") or "", full)

    def cmd_start(self, m: dict, payload: str) -> None:
        code = ""
        if len(payload) > 2 and payload[0] == "b" and payload[1] in BIZ_PLANS:  # b<код тарифа><тот же payload, что и 'p…'>
            code, payload = payload[1], "p" + payload[2:]
        phone, name = parse_payload(payload)
        self.remember_user(m["from"], phone, name)
        if code:
            return self.offer(m["from"]["id"], m["chat"]["id"], "biz", code)
        self.offer(m["from"]["id"], m["chat"]["id"])

    def cmd_status(self, uid: int, chat_id: int) -> None:
        bu = self.store.biz_until(uid)
        if bu > self.now() * 1000:
            self.send(chat_id, f"💼 ZINDAGI BUSINESS активен до <b>{fmt_d(bu)}</b>.")
        p = self.store.premium(uid)
        if p and p["until"] > self.now() * 1000:
            self.send(chat_id, f"✅ Премиум активен до <b>{fmt_d(p['until'])}</b>.",
                      kb([[("➕ Продлить на 1 месяц", "retry")]]))
        else:
            self.send(chat_id, "Премиум не активен.", kb([[("💎 Оформить подписку", "retry")]]))

    def offer(self, uid: int, chat_id: int, kind: str = "prem", code: str = "1") -> None:
        """Показать реквизиты (создать заявку на оплату, если активной ещё нет)."""
        if self.store.review_request(uid):
            return self._processing(chat_id)
        now = self.now()
        if kind == "biz":
            months, per, _days = BIZ_PLANS[code]
            months_, amount = months, per * months
        else:
            months_, amount = 1, self.cfg.price
        pay = self.store.active_request(uid, now)
        if not pay:
            pid = self.store.create_request(uid, chat_id, now, self.cfg.wait_min * 60, kind, months_, amount)
            pay = self.store.payment(pid)
        elif (pay["kind"] or "prem") != kind or int(pay["months"] or 1) != months_:
            self.store.retarget(pay["id"], kind, months_, amount)  # пользователь выбрал другой тариф
            pay = self.store.payment(pay["id"])
        prem = self.store.premium(uid)
        sent = self.send(chat_id, self.requisites_text(pay, prem["until"] if prem else None))
        if sent:
            self.store.set_prompt(pay["id"], sent["message_id"])

    def _processing(self, chat_id: int) -> None:
        self.send(chat_id, "⏳ Ваш платёж обрабатывается, пожалуйста, подождите.")

    # --- чек ---
    @staticmethod
    def _file_of(m: dict) -> tuple[str, str]:
        if m.get("photo"):
            return m["photo"][-1]["file_id"], "photo"
        return m["document"]["file_id"], "document"

    def _to_admins(self, pay, file_id: str, ftype: str, caption: str, markup: Optional[dict]) -> list[tuple[int, int]]:
        out = []
        for admin in self.cfg.admins:
            method, key = ("sendPhoto", "photo") if ftype == "photo" else ("sendDocument", "document")
            params: dict[str, Any] = {"chat_id": admin, key: file_id, "caption": caption, "parse_mode": "HTML"}
            if markup:
                params["reply_markup"] = markup
            r = self.tg.call(method, **params)
            if r:
                out.append((admin, r["message_id"]))
            else:
                log.error("Не удалось отправить чек админу %s (он должен нажать /start у этого бота)", admin)
        return out

    def _review_kb(self, pid: int) -> dict:
        return kb([[("✅ Подтвердить", f"ok:{pid}"), ("❌ Отказать", f"no:{pid}")]])

    def on_receipt(self, m: dict) -> None:
        uid, chat_id = m["from"]["id"], m["chat"]["id"]
        self.remember_user(m["from"])
        file_id, ftype = self._file_of(m)
        pay = self.store.active_request(uid, self.now())
        if pay:
            sent = self._to_admins(pay, file_id, ftype, self.admin_caption(pay), self._review_kb(pay["id"]))
            if not sent:
                self.send(chat_id, "⚠️ Не удалось передать чек администратору. Отправьте его ещё раз чуть позже.")
                return
            self.store.set_receipt(pay["id"], file_id, ftype)
            for admin, mid in sent:
                self.store.add_admin_msg(pay["id"], admin, mid)
            return self._processing(chat_id)
        rev = self.store.review_request(uid)
        if rev:  # дополнительный чек к уже поданной заявке
            if self.store.add_extra(rev["id"]) <= 3:
                self._to_admins(rev, file_id, ftype, f"📎 Дополнительный чек к заявке #{rev['id']}", None)
            return self._processing(chat_id)
        self.send(chat_id, "Запрос на подписку не найден или уже отменён. Если вы уже оплатили — нажмите «Повторить» "
                           "и отправьте чек ещё раз.", self.retry_kb())

    # --- кнопки ---
    def on_callback(self, cq: dict) -> None:
        data, frm = cq.get("data") or "", cq["from"]
        msg = cq.get("message") or {}
        chat_id = (msg.get("chat") or {}).get("id", frm["id"])
        if data == "retry":
            self.answer(cq["id"])
            self.remember_user(frm)
            return self.offer(frm["id"], chat_id)
        if data.startswith("retryb:") and data[7:] in BIZ_PLANS:
            self.answer(cq["id"])
            self.remember_user(frm)
            return self.offer(frm["id"], chat_id, "biz", data[7:])
        m = re.fullmatch(r"(ok|no):(\d+)", data)
        if not m:
            return self.answer(cq["id"])
        if frm["id"] not in self.cfg.admins:
            return self.answer(cq["id"], "Нет доступа", True)
        self.decide(int(m.group(2)), m.group(1) == "ok", frm, cq["id"])

    def decide(self, pid: int, approve: bool, admin: dict, cq_id: str) -> None:
        pay = self.store.payment(pid)
        if not pay:
            return self.answer(cq_id, "Заявка не найдена", True)
        if pay["status"] != "review":
            labels = {"approved": "уже подтверждена", "rejected": "уже отклонена", "awaiting": "чек ещё не получен", "expired": "запрос отменён"}
            return self.answer(cq_id, f"Заявка #{pid}: {labels.get(pay['status'], pay['status'])}", True)
        uid, now = pay["user_id"], self.now()
        who = html.escape(admin.get("first_name") or admin.get("username") or str(admin["id"]))
        if approve and pay["kind"] == "biz":
            months = int(pay["months"] or 1)
            days = next((d for m_, _p, d in BIZ_PLANS.values() if m_ == months), 30 * months)
            until = max(int(now * 1000), self.store.biz_until(uid)) + days * DAY_MS
            try:
                self.fb.set_business(uid, until, BIZ_CODE.get(months, "biz"))
            except Exception:
                log.exception("Firebase: не удалось записать подписку BUSINESS %s", uid)
                return self.answer(cq_id, "❌ Не удалось записать подписку в Firebase. Проверьте настройки и нажмите ещё раз.", True)
            self.store.set_biz(uid, until)
            self.store.set_status(pid, "approved", admin["id"], now)
            self.answer(cq_id, "Подтверждено")
            markup = kb([[("📱 Открыть приложение", "url:" + self.cfg.app_url)]]) if self.cfg.app_url.startswith("http") else None
            self.send(pay["chat_id"],
                      f"🎉 <b>Подписка ZINDAGI BUSINESS оформлена!</b>\n💼 Тариф: {BIZ_LABEL.get(months, str(months) + ' мес.')}\nДействует до <b>{fmt_d(until)}</b>.\n"
                      f"Откройте ZINDAGI и перейдите в режим «Бизнес».", markup)
            self._mark_admin_cards(pid, f"\n\n✅ <b>Подтверждено</b> · {who} · {fmt_dt(now)}")
        elif approve:
            cur = self.store.premium(uid)
            base = max(int(now * 1000), cur["until"] if cur else 0)
            until = base + self.cfg.days * DAY_MS
            try:
                self.fb.set_premium(uid, until)
            except Exception:
                log.exception("Firebase: не удалось записать подписку %s", uid)
                return self.answer(cq_id, "❌ Не удалось записать подписку в Firebase. Проверьте настройки и нажмите ещё раз.", True)
            self.store.set_premium(uid, until)
            self.store.set_status(pid, "approved", admin["id"], now)
            self.answer(cq_id, "Подтверждено")
            markup = kb([[("📱 Открыть приложение", "url:" + self.cfg.app_url)]]) if self.cfg.app_url.startswith("http") else None
            self.send(pay["chat_id"],
                      f"🎉 <b>Подписка Премиум оформлена!</b>\nДействует до <b>{fmt_d(until)}</b>.\n"
                      f"Ваш профиль в приложении разблокирован — откройте ZINDAGI.", markup)
            self._mark_admin_cards(pid, f"\n\n✅ <b>Подтверждено</b> · {who} · {fmt_dt(now)}")
        else:
            self.store.set_status(pid, "rejected", admin["id"], now)
            self.answer(cq_id, "Отклонено")
            self.send(pay["chat_id"],
                      "❌ <b>Платёж не подтверждён.</b>\nПроверьте сумму и карту, затем нажмите «Повторить» и отправьте чек ещё раз.",
                      self.retry_kb(pay))
            self._mark_admin_cards(pid, f"\n\n❌ <b>Отказано</b> · {who} · {fmt_dt(now)}")

    def _mark_admin_cards(self, pid: int, suffix: str) -> None:
        pay = self.store.payment(pid)
        caption = self.admin_caption(pay, suffix)
        for r in self.store.admin_msgs(pid):
            self.tg.call("editMessageCaption", chat_id=r["admin_id"], message_id=r["message_id"], caption=caption,
                         parse_mode="HTML", reply_markup={"inline_keyboard": []})

    # --- команды админа ---
    def cmd_grant(self, chat_id: int, arg: str) -> None:
        parts = arg.split()
        if not parts or not parts[0].isdigit():
            return self.send(chat_id, "Формат: /grant <telegram_id> [дней]")
        uid, days = int(parts[0]), int(parts[1]) if len(parts) > 1 and parts[1].isdigit() else self.cfg.days
        cur = self.store.premium(uid)
        until = max(int(self.now() * 1000), cur["until"] if cur else 0) + days * DAY_MS
        try:
            self.fb.set_premium(uid, until)
        except Exception:
            log.exception("Firebase grant")
            return self.send(chat_id, "❌ Не удалось записать в Firebase, см. журнал бота.")
        self.store.set_premium(uid, until)
        self.send(uid, f"🎁 Вам активирован Премиум до <b>{fmt_d(until)}</b>. Откройте приложение ZINDAGI.")
        self.send(chat_id, f"✅ Премиум для <code>{uid}</code> до {fmt_d(until)}.")

    def cmd_revoke(self, chat_id: int, arg: str) -> None:
        if not arg.strip().isdigit():
            return self.send(chat_id, "Формат: /revoke <telegram_id>")
        uid = int(arg.strip())
        try:
            self.fb.clear_premium(uid)
        except Exception:
            log.exception("Firebase revoke")
            return self.send(chat_id, "❌ Не удалось удалить запись в Firebase, см. журнал бота.")
        self.store.del_premium(uid)
        self.send(chat_id, f"Премиум для <code>{uid}</code> отключён.")

    def cmd_pending(self, chat_id: int) -> None:
        rows = self.store.all_review()
        if not rows:
            return self.send(chat_id, "Заявок на проверке нет.")
        for pay in rows:
            r = self._to_admins_one(chat_id, pay)
            if not r:
                self.send(chat_id, f"Заявка #{pay['id']} (чек не удалось показать)")

    def _to_admins_one(self, admin_id: int, pay) -> bool:
        method, key = ("sendPhoto", "photo") if pay["file_type"] == "photo" else ("sendDocument", "document")
        r = self.tg.call(method, chat_id=admin_id, **{key: pay["file_id"]}, caption=self.admin_caption(pay),
                         parse_mode="HTML", reply_markup=self._review_kb(pay["id"]))
        if r:
            self.store.add_admin_msg(pay["id"], admin_id, r["message_id"])
        return bool(r)

    # --- таймеры ---
    def tick(self) -> None:
        now = self.now()
        for pay in self.store.expire_due(now):
            if pay["prompt_msg"]:
                self.tg.call("editMessageText", chat_id=pay["chat_id"], message_id=pay["prompt_msg"],
                             text="⌛ Запрос на оплату отменён.")
            self.send(pay["chat_id"],
                      "⌛ Время ожидания истекло. Ваш запрос на подписку премиума отменён.\n"
                      "Если вы уже оплатили — нажмите «Повторить» и отправьте чек.", self.retry_kb())
        if now - self._last_notice >= 60:
            self._last_notice = now
            self.subscription_notices()

    def subscription_notices(self) -> None:
        now_ms = int(self.now() * 1000)
        for r in self.store.expiring(now_ms, 3 * DAY_MS):
            self.send(r["user_id"], f"⏰ Ваш Премиум заканчивается <b>{fmt_d(r['until'])}</b>. "
                                    f"Продлите заранее — новый месяц добавится к текущему сроку.",
                      kb([[("➕ Продлить на 1 месяц", "retry")]]))
            self.store.mark(r["user_id"], "warned")
        for r in self.store.ended(now_ms):
            self.send(r["user_id"], "Срок вашего Премиума закончился. Функции приложения снова заблокированы.",
                      kb([[("💎 Оформить подписку", "retry")]]))
            self.store.mark(r["user_id"], "ended")
            try:
                self.fb.clear_premium(r["user_id"])
            except Exception:
                log.exception("Firebase clear")

    def poll_timeout(self) -> int:
        nxt = self.store.next_expiry()
        return 25 if nxt is None else max(1, min(25, math.ceil(nxt - self.now())))

    # --- главный цикл ---
    def run(self) -> None:
        me = self.tg.call("getMe")
        log.info("Бот запущен: @%s · админы: %s", (me or {}).get("username", "?"), self.cfg.admins)
        offset: Optional[int] = None
        while True:
            try:
                self.tick()
                for u in self.tg.get_updates(offset, self.poll_timeout()):
                    offset = u["update_id"] + 1
                    try:
                        self.handle_update(u)
                    except Exception:
                        log.exception("Ошибка при обработке обновления %s", u.get("update_id"))
            except KeyboardInterrupt:
                raise
            except Exception as e:
                log.error("Цикл опроса: %s", e)
                time.sleep(3)


# ───────────────────────────── бот входа ─────────────────────────────
# r|l + телефон (9 цифр у старой версии приложения, 11–12 с кодом страны у новой) + токен сессии
PAYLOAD_RE = re.compile(r"([rlp])(\d{9,15})([0-9a-f]{32})")   # r — регистрация, l — вход, p — сброс пароля

# Причины отказа: (кнопка для админа, текст для пользователя)
REJECT_REASONS: list[tuple[str, str]] = [
    ("🪪 ФИО не совпадает", "ФИО не совпадает с данными аккаунта."),
    ("🧾 Чек не подходит", "Чек нечитаемый или не относится к этому аккаунту."),
    ("📵 Неверный номер Telegram", "Указан неверный номер Telegram, на который вы регистрировались."),
    ("📝 Недостаточно данных", "Недостаточно данных, чтобы подтвердить аккаунт."),
    ("🚫 Не удалось подтвердить владельца", "Не удалось подтвердить, что аккаунт принадлежит вам."),
]
ACCESS_FLOW_TTL = 3600          # диалог «нет доступа» сбрасывается, если человек молчит час
ACCESS_MAX_PER_DAY = 3          # не больше трёх заявок в сутки от одного Telegram


def mask_phone(p: str) -> str:
    """+992 90****123 — первые 2 и последние 3 цифры номера (код страны виден целиком)."""
    cc, n = split_phone(p)
    return f"+{cc} {n[:2]}****{n[-3:]}" if cc else ""


def wrap_token(token: str, code: str, secret: str) -> dict:
    """Шифрует Firebase-токен ключом из (токен сессии + код из Telegram): расшифровать его в приложении
    можно только введя верный код. Ключ = SHA-256("zk" + token + code), шифр AES-256-GCM."""
    from cryptography.hazmat.primitives.ciphers.aead import AESGCM
    key = hashlib.sha256(("zk" + token + code).encode()).digest()
    iv = secrets.token_bytes(12)
    data = AESGCM(key).encrypt(iv, secret.encode(), None)
    return {"iv": base64.b64encode(iv).decode(), "d": base64.b64encode(data).decode()}


class AccessConflict(Exception):
    """Подключить номер нельзя — причина показывается админу."""


class LoginBot:
    """
    Бот входа/регистрации ZINDAGI. Вся логика — на сервере, токена бота в приложении больше нет.

    Приложение открывает t.me/<бот>?start=<r|l><телефон><токен>. Бот:
      • смотрит, к какому Telegram привязан этот номер (Firebase: phones/<номер> = tg-id; tgusers/<tg-id> = {...});
      • при регистрации привязывает номер к этому Telegram (один номер ↔ один Telegram);
      • шлёт код в чат и кладёт его хэш в sessions/<токен> — приложение читает этот узел и сверяет код;
      • если номер привязан к другому Telegram — сообщает об этом и показывает маску: +992 90****123,
        и даёт кнопку «Нет доступа к Telegram» (см. ниже).
    Номер хранится с кодом страны (992…, 998…, 7…). Старые таджикские ключи phones/<9 цифр> читаются как раньше.

    «Нет доступа к Telegram»: бот по очереди спрашивает ФИО, номер, на который регистрировался Telegram, и фото
    последнего платежа → заявка уходит админам с кнопками «Подключить» / «Отказ». «Подключить» переносит номер,
    подписку и профиль на новый Telegram (новый аккаунт не создаётся), «Отказ» — на выбор причины.
    Приложение просит отправить уведомления через outbox/ — бот пересылает их только зарегистрированным чатам.
    """
    CODE_TTL_MS = 5 * 60_000
    RESEND_MS = 30_000

    def __init__(self, cfg: Cfg, tg: Telegram, fb: Firebase, store: Optional[Store] = None,
                 access: Optional[AccessStore] = None, clock: Callable[[], float] = time.time):
        self.cfg, self.tg, self.fb, self.store, self.a, self.now = cfg, tg, fb, store, access, clock
        self._sent: dict[str, list[float]] = {}

    def send(self, chat_id: int, text: str, markup: Optional[dict] = None, html_mode: bool = False) -> Optional[dict]:
        p: dict[str, Any] = {"chat_id": chat_id, "text": text, "disable_web_page_preview": True}
        if markup:
            p["reply_markup"] = markup
        if html_mode:
            p["parse_mode"] = "HTML"
        return self.tg.call("sendMessage", **p)

    def answer(self, cq_id: str, text: str = "", alert: bool = False) -> None:
        self.tg.call("answerCallbackQuery", callback_query_id=cq_id, text=text, show_alert=alert)

    # --- кто владеет номером ---
    def owner_of(self, phone: str) -> tuple[Optional[int], str]:
        """→ (tg-id владельца | None, ключ узла phones/, где он лежит)."""
        for key in phone_keys(phone):
            v = self.fb.get(f"phones/{key}")
            if v is not None:
                return int(v), key
        return None, ""

    # --- решение: можно ли выдать код ---
    def decide(self, mode: str, phone: str, uid: int, frm: dict) -> tuple[str, str, bool]:
        """→ (status, hint, returning). status: ok | phone_taken | tg_has_other | not_found."""
        if self.fb.get(f"blocked/phone/{phone}") is not None or self.fb.get(f"blocked/uid/{uid}") is not None:
            return "blocked", "", False
        owner, _ = self.owner_of(phone)
        mine = self.fb.get(f"tgusers/{uid}") or {}
        my_phone = canon_phone(mine.get("phone"))
        if owner is not None and owner == uid:
            return "ok", "", True
        if owner is not None:
            return "phone_taken", mask_phone(my_phone), False
        if my_phone and my_phone != phone:
            return "tg_has_other", mask_phone(my_phone), False
        if mode in ("l", "p"):
            return "not_found", "", False
        if not self.fb.claim(f"phones/{phone}", uid):  # кто-то успел раньше
            return "phone_taken", "", False
        full = " ".join(x for x in (frm.get("first_name"), frm.get("last_name")) if x)
        self.fb.set(f"tgusers/{uid}", {"phone": phone, "name": full, "username": frm.get("username") or "",
                                       "chat": uid, "ts": int(time.time() * 1000)})
        who = f"{full} · {fmt_phone(phone)}" + (f" · @{frm['username']}" if frm.get("username") else "")
        for admin in self.cfg.admins:
            self.send(admin, f"🆕 Новая регистрация: {who} · id {uid}")
        try:
            self.ref_reward(uid, phone)
        except Exception:
            log.exception("реферал %s", uid)
        return "ok", "", False

    WELCOME_URL = "https://del1vo.github.io/ZINDAGI/"
    WELCOME_IMG = os.environ.get("WELCOME_IMAGE", "welcome.jpg")
    WELCOME_TEXT = (
        "<b>ZINDAGI — ваш финансовый помощник жизни</b> 💚\n\n"
        "Все ваши деньги — под контролем, а цели — ближе, чем кажется.\n\n"
        "📊 <b>Доходы и расходы</b> — записывайте траты по категориям за пару касаний\n"
        "🧾 <b>Сканер чеков</b> — сфотографируйте чек, и сумма с категорией заполнятся сами\n"
        "🤖 <b>ZINDAGI AI</b> — умный помощник ответит на вопросы о ваших финансах, "
        "голосом и текстом, на русском, таджикском, узбекском и английском\n"
        "📈 <b>Недельные отчёты</b> — понятная картина, куда уходят деньги\n"
        "💱 <b>Мультивалюта</b> — сомони, рубли, доллары, сумы\n"
        "🔔 <b>Напоминания</b> — важные платежи не будут забыты\n"
        "💎 <b>Премиум</b> — все возможности без ограничений\n\n"
        "🇹🇯 Всё важное — в одном приложении.\n"
        "Нажмите «Посмотреть» и откройте ZINDAGI 👇")

    _welcome_file_id: Optional[str] = None

    def send_welcome(self, chat: int, name: str = "") -> None:
        """Приветствие для тех, кто нажал /start без ссылки из приложения: фото + описание + кнопка."""
        markup = kb([[("👀 Посмотреть", "url:" + self.WELCOME_URL)]])
        params: dict[str, Any] = {"chat_id": chat, "caption": self.WELCOME_TEXT, "parse_mode": "HTML",
                                  "reply_markup": json.dumps(markup)}
        sent = None
        if LoginBot._welcome_file_id:   # уже загружали — шлём по file_id, быстрее
            sent = self.tg.call("sendPhoto", photo=LoginBot._welcome_file_id, chat_id=chat,
                                caption=self.WELCOME_TEXT, parse_mode="HTML", reply_markup=markup)
        if not sent and os.path.exists(self.WELCOME_IMG):
            sent = self.tg.send_photo_file(self.WELCOME_IMG, **params)
            if sent and sent.get("photo"):
                LoginBot._welcome_file_id = sent["photo"][-1]["file_id"]
        if not sent:   # нет файла/ошибка — хотя бы текст с кнопкой
            self.send(chat, self.WELCOME_TEXT, markup, html_mode=True)

    def on_start(self, m: dict, payload: str) -> None:
        frm, chat = m["from"], m["chat"]["id"]
        uid = frm["id"]
        if self.a:
            self.a.flow_del(uid)  # /start из приложения прерывает незаконченную заявку
        if payload == "gift":
            return self.gift_offer(chat, frm)
        if payload.startswith("ref") and payload[3:].isdigit():
            self.ref_register(uid, int(payload[3:]))
            self.send_welcome(chat, frm.get("first_name") or "")
            return
        mt = PAYLOAD_RE.fullmatch(payload or "")
        if not mt:
            self.send_welcome(chat, frm.get("first_name") or "")
            return
        mode, raw_phone, token = mt.groups()
        phone = canon_phone(raw_phone)
        if not phone:
            self.send(chat, "Номер указан неверно. Вернитесь в приложение и введите его ещё раз.")
            return
        key = f"sessions/{token}"
        now = int(time.time() * 1000)
        cur = self.fb.get(key)
        if isinstance(cur, dict):
            if cur.get("tgId") not in (None, uid):
                self.send(chat, "Эта ссылка уже использована другим пользователем. Вернитесь в приложение и начните заново.")
                return
            if cur.get("status") == "ok" and now < int(cur.get("resendAt") or 0):
                return  # защита от двойного нажатия Start
        status, hint, returning = self.decide(mode, phone, uid, frm)
        base = {"status": status, "hint": hint, "tgId": uid, "chatId": chat, "tgName": frm.get("first_name") or "",
                "tgUser": frm.get("username") or "", "returning": returning, "ts": now}
        if status != "ok":
            self.fb.set(key, base)
            markup = None
            if status == "phone_taken":
                text = f"❌ Номер {mask_phone(phone)} уже зарегистрирован на другом Telegram-аккаунте.\nВойдите с того Telegram."
                if hint:
                    text += f"\nЭтот Telegram привязан к номеру {hint}."
                elif self.a:
                    text += "\n\nЕсли у вас больше нет доступа к тому Telegram — нажмите кнопку ниже."
                    markup = kb([[("🚫 Нет доступа к Telegram", f"na:{phone}")]])
            elif status == "blocked":
                text = ("🔒 Аккаунт ZINDAGI заблокирован по запросу владельца.\n"
                        "Чтобы разобраться и вернуть доступ, нажмите кнопку ниже.")
                markup = kb([[("📞 Связаться со службой поддержки", "sp:go")]])
            elif status == "tg_has_other":
                text = f"❌ Этот Telegram уже привязан к номеру {hint}. Укажите именно этот номер."
            else:
                text = f"Аккаунт ZINDAGI с номером {mask_phone(phone)} не найден. Вернитесь в приложение и зарегистрируйтесь."
            self.send(chat, text, markup)
            return
        code = str(secrets.randbelow(900_000) + 100_000)
        u = self.fb.get(f"tgusers/{uid}") or {}
        base.update({"codeHash": hashlib.sha256((token + code).encode()).hexdigest(),
                     "expiresAt": now + self.CODE_TTL_MS, "resendAt": now + self.RESEND_MS,
                     "name": u.get("name") or frm.get("first_name") or ""})
        try:
            base["ct"] = wrap_token(token, code, self.fb.custom_token(uid))
        except Exception:
            log.exception("custom token не создан — синхронизация данных с облаком недоступна")
        name = frm.get("first_name") or ""
        title = "Код для сброса пароля ZINDAGI" if mode == "p" else "Ваш код для входа в ZINDAGI"
        sent = self.send(chat, f"👋 {name + ', здравствуйте!' if name else 'Здравствуйте!'}\n"
                               f"🔐 {title}: {code}\n\nДействует 5 минут. Никому не сообщайте.")
        if sent:
            self.fb.set(key, base)

    # ───────────── Подарок: 30 дней Премиума за подписку на канал ─────────────
    GIFT_TEXT = (
        "🎁 <b>Подарок от ZINDAGI — 30 дней Премиума бесплатно!</b>\n\n"
        "1️⃣ Нажмите «Подписаться на канал» и подпишитесь.\n"
        "2️⃣ Вернитесь сюда и нажмите «Я подписался».\n\n"
        "Подарок можно получить один раз.")
    SHARE_TEXT = (
        "💚 <b>Поделитесь ZINDAGI с друзьями!</b>\n\n"
        "Чем больше людей наводят порядок в своих финансах, тем быстрее мы развиваемся. "
        "Отправьте приложение тем, кому оно пригодится, — это очень поможет нам. Спасибо!")
    SHARE_MSG = "ZINDAGI — финансовый помощник: расходы, цели, сканер чеков и AI в одном приложении 💚"

    def channel_link(self) -> str:
        c = self.cfg
        if c.channel_url.startswith("http"):
            return c.channel_url
        return "https://t.me/" + c.channel[1:] if c.channel.startswith("@") else ""

    def gift_state(self, uid: int) -> tuple[str, str]:
        """→ (ok | blocked | unreg | used, номер телефона). Подарок один на номер (а не на Telegram)."""
        if self.fb.get(f"blocked/uid/{uid}") is not None:
            return "blocked", ""
        phone = canon_phone((self.fb.get(f"tgusers/{uid}") or {}).get("phone"))
        if not phone:
            return "unreg", ""
        if self.fb.get(f"trial/{phone}") is not None:
            return "used", phone
        return "ok", phone

    GIFT_NO = {
        "blocked": "🔒 Аккаунт заблокирован. Обратитесь в службу поддержки: /support",
        "unreg": "Аккаунт ZINDAGI для этого Telegram не найден. Сначала зарегистрируйтесь в приложении, затем нажмите «Подписаться» ещё раз.",
        "used": "🎁 Вы уже получили бесплатный месяц. Продлить Премиум можно в приложении — кнопка «Оформить подписку».",
    }

    def gift_offer(self, chat: int, frm: dict) -> None:
        link = self.channel_link()
        if not self.cfg.channel or not link:
            log.error("CHANNEL не задан — подарок за подписку на канал недоступен")
            return self.send(chat, "Акция сейчас недоступна. Попробуйте позже.")
        state, _ = self.gift_state(frm["id"])
        if state != "ok":
            return self.send(chat, self.GIFT_NO[state])
        self.send(chat, self.GIFT_TEXT, kb([[("📢 Подписаться на канал", "url:" + link)],
                                           [("✅ Я подписался", "gf")]]), html_mode=True)

    def gift_check(self, cq: dict) -> None:
        frm = cq["from"]
        uid = frm["id"]
        msg = cq.get("message") or {}
        chat, mid = msg.get("chat", {}).get("id", uid), msg.get("message_id")
        state, phone = self.gift_state(uid)
        if state != "ok":
            return self.answer(cq["id"], self.GIFT_NO[state].replace("<b>", "").replace("</b>", ""), True)
        member = self.tg.call("getChatMember", chat_id=self.cfg.channel, user_id=uid)
        if member is None:
            log.error("getChatMember не сработал: бот должен быть админом канала %s", self.cfg.channel)
            return self.answer(cq["id"], "Не удалось проверить подписку. Попробуйте чуть позже.", True)
        status = member.get("status")
        if status not in ("member", "administrator", "creator") and not (status == "restricted" and member.get("is_member")):
            return self.answer(cq["id"], "Подписка не найдена. Подпишитесь на канал и нажмите кнопку ещё раз.", True)
        now_ms = int(time.time() * 1000)
        key = f"trial/{phone}"
        if not self.fb.claim(key, {"uid": uid, "ts": now_ms}):      # атомарно: подарок выдаётся только один раз
            return self.answer(cq["id"], "Подарок уже получен.", True)
        try:
            cur = int((self.fb.get(f"premium/{uid}") or {}).get("until") or 0)
            if self.store:
                cur = max(cur, self.store.premium_until(uid))
            until = max(now_ms, cur) + self.cfg.trial_days * DAY_MS
            self.fb.set_premium(uid, until)                           # приложение само увидит запись и откроется
        except Exception:
            log.exception("Подарок: не удалось записать подписку %s", uid)
            try:
                self.fb.delete(key)
            except Exception:
                log.exception("Подарок: не удалось снять отметку %s", key)
            return self.answer(cq["id"], "❌ Не удалось активировать подписку. Попробуйте ещё раз чуть позже.", True)
        if self.store:
            self.store.set_premium(uid, until)                        # чтобы работали напоминания о сроке
        self.answer(cq["id"], "Готово!")
        if mid:
            self.tg.call("deleteMessage", chat_id=chat, message_id=mid)   # убираем сообщение с предложением
        app = self.cfg.app_url if self.cfg.app_url.startswith("http") else self.WELCOME_URL
        self.send(chat, f"🎉 <b>Поздравляем!</b>\nВаша подписка на 1 месяц активирована.\n"
                        f"Действует до <b>{fmt_d(until)}</b>. Приложение откроется автоматически.",
                  kb([[("📱 Открыть приложение", "url:" + app)]]), html_mode=True)
        share = "https://t.me/share/url?" + urllib.parse.urlencode({"url": app, "text": self.SHARE_MSG}, quote_via=urllib.parse.quote)
        self.send(chat, self.SHARE_TEXT, kb([[("📤 Поделиться", "url:" + share)]]), html_mode=True)
        for admin in self.cfg.admins:
            self.send(admin, f"🎁 Подарок выдан: {frm.get('first_name') or ''} · {fmt_phone(phone)} · id {uid} · до {fmt_d(until)}")

    # ───────────── Бонус за приглашённого друга: +REF_DAYS дней Premium обоим ─────────────
    REF_DAYS = int(os.environ.get("REF_DAYS", "7") or 7)
    REF_MONTH_CAP = int(os.environ.get("REF_MONTH_CAP", "20") or 20)

    def ref_register(self, uid: int, inviter: int) -> None:
        """Друг открыл бота по ссылке ref<id>: запоминаем, но только если у него ещё нет аккаунта."""
        if inviter == uid or self.fb.get(f"tgusers/{uid}") is not None or self.fb.get(f"tgusers/{inviter}") is None:
            return
        if self.fb.get(f"ref/pending/{uid}") is None:
            self.fb.set(f"ref/pending/{uid}", inviter)

    def _add_days(self, uid: int, days: int) -> int:
        now_ms = int(time.time() * 1000)
        cur = int((self.fb.get(f"premium/{uid}") or {}).get("until") or 0)
        if self.store:
            cur = max(cur, self.store.premium_until(uid))
        until = max(now_ms, cur) + days * DAY_MS
        self.fb.set_premium(uid, until)
        if self.store:
            self.store.set_premium(uid, until)
        return until

    def ref_reward(self, uid: int, phone: str) -> None:
        """Вызывается сразу после регистрации нового аккаунта (номер подтверждён)."""
        inviter = self.fb.get(f"ref/pending/{uid}")
        if not isinstance(inviter, int) or inviter == uid:
            return
        self.fb.delete(f"ref/pending/{uid}")
        month = datetime.now(TZ).strftime("%Y-%m")
        cnt_path = f"ref/count/{inviter}/{month}"
        if int(self.fb.get(cnt_path) or 0) >= self.REF_MONTH_CAP or self.fb.get(f"blocked/uid/{inviter}") is not None:
            return
        if not self.fb.claim(f"refbonus/{phone}", {"inviter": inviter, "uid": uid, "ts": int(time.time() * 1000)}):
            return                                                 # этот номер уже приводил бонус
        self.fb.set(cnt_path, int(self.fb.get(cnt_path) or 0) + 1)
        for who, other, text in ((uid, inviter, "🎉 Вы пришли по приглашению друга — дарим вам {d} дней подписки! Действует до {u}."),
                                 (inviter, uid, "🎉 Ваш друг зарегистрировался в ZINDAGI — дарим вам {d} дней подписки! Действует до {u}.")):
            until = self._add_days(who, self.REF_DAYS)
            self.send(who, text.format(d=self.REF_DAYS, u=fmt_d(until)))
        for admin in self.cfg.admins:
            self.send(admin, f"🤝 Реферал: {inviter} → {uid} · {fmt_phone(phone)}")

    # --- голос → текст → быстрый расход ---
    NUM_W = {**{w: i for i, w in enumerate("ноль один два три четыре пять шесть семь восемь девять десять одиннадцать двенадцать тринадцать четырнадцать пятнадцать шестнадцать семнадцать восемнадцать девятнадцать".split())},
             "одна": 1, "две": 2, **{w: 20 + 10 * i for i, w in enumerate("двадцать тридцать сорок пятьдесят шестьдесят семьдесят восемьдесят девяносто".split())},
             **{w: 100 * (i + 1) for i, w in enumerate("сто двести триста четыреста пятьсот шестьсот семьсот восемьсот девятьсот".split())}}

    def words_to_digits(self, text: str) -> str:
        out, cur, total, seen = [], 0, 0, False
        def flush() -> None:
            nonlocal cur, total, seen
            if seen:
                out.append(str(total + cur))
            cur = total = 0
            seen = False
        for w in text.replace(",", " ").split():
            lw = w.lower().strip(".!?")
            if lw in self.NUM_W:
                cur += self.NUM_W[lw]
                seen = True
            elif lw.startswith("тысяч") and seen:
                total += (cur or 1) * 1000
                cur = 0
            elif lw.startswith("тысяч"):
                cur, seen = 1000, True
            else:
                flush()
                out.append(w)
        flush()
        return " ".join(out)

    def voice_to_text(self, m: dict) -> bool:
        uid, v = m["from"]["id"], m["voice"]
        if (int(v.get("duration") or 0) > 30 or not os.environ.get("OPENROUTER_API_KEY", "").strip()
                or self.fb.get(f"tgusers/{uid}") is None or (self.a and (self.a.flow(uid) or ((s := self.a.sup(uid)) and s["state"] == "open")))):
            return False
        try:
            info = self.tg.call("getFile", file_id=v["file_id"]) or {}
            raw = requests.get(self.tg.url.replace("/bot", "/file/bot", 1) + info["file_path"], timeout=30).content
            r = requests.post("https://openrouter.ai/api/v1/audio/transcriptions", timeout=60, headers=self._or_headers(),
                              json={"model": os.environ.get("OPENROUTER_STT_MODEL", "openai/whisper-large-v3"),
                                    "input_audio": {"data": base64.b64encode(raw).decode(), "format": "ogg"}})
            r.raise_for_status()
            text = str((r.json() or {}).get("text") or "").strip()
        except Exception:
            log.exception("голос %s", uid)
            return False
        m["text"] = self.words_to_digits(text.strip(" .!?"))
        return bool(text)

    # ───────────── Быстрый ввод расхода сообщением: «такси 25» → очередь inbox/<uid> → приложение ─────────────
    QE_AMT = re.compile(r"^(?P<a1>\d+(?:[.,]\d+)?)\s+(?P<n1>[^\d].{0,39})$|^(?P<n2>[^\d].{0,39}?)\s+(?P<a2>\d+(?:[.,]\d+)?)\s*(?:с|сом|сомони|с\.|tjs)?$", re.I)
    QE_CATS = (("transport", ("такси", "метро", "бензин", "автобус", "маршрут", "проезд", "заправ")),
               ("food", ("еда", "магазин", "кафе", "обед", "ужин", "завтрак", "хлеб", "продукт", "рестор", "базар", "вода", "лепёш", "лепеш")),
               ("communication", ("связь", "телефон", "интернет", "мобильн", "пополнен")),
               ("health", ("аптек", "лекарств", "врач", "больниц")),
               ("home", ("аренд", "квартир", "коммунал", "свет", "газ")),
               ("education", ("учёб", "учеб", "курс", "школ", "книг")),
               ("entertainment", ("кино", "игр", "досуг", "концерт")),
               ("technology", ("техник", "зарядк", "наушник")),
               ("shopping", ("одежд", "обув", "покупк", "подарок")))

    def quick_expense(self, m: dict) -> bool:
        text = (m.get("text") or "").strip()
        uid = m["from"]["id"]
        if (not text or text.startswith("/") or m.get("reply_to_message") or m.get("forward_date")
                or self.fb.get(f"tgusers/{uid}") is None or self.fb.get(f"blocked/uid/{uid}") is not None):
            return False
        if self.a and (s := self.a.sup(uid)) and s["state"] == "open":
            return False
        mt = self.QE_AMT.match(text)
        if not mt:
            return False
        amount = float((mt.group("a1") or mt.group("a2")).replace(",", "."))
        note = (mt.group("n1") or mt.group("n2")).strip(" .,-")
        if not 0 < amount <= 10_000_000 or not note:
            return False
        low = note.lower()
        cat = next((c for c, kws in self.QE_CATS if any(k in low for k in kws)), "other")
        if len(self.fb.keys(f"inbox/{uid}")) >= 50:
            self.send(m["chat"]["id"], "Откройте приложение — там ещё не записаны прошлые траты, потом пришлите новые.")
            return True
        ts = int(time.time() * 1000)
        self.fb.set(f"inbox/{uid}/{ts}{m['message_id']}", {"amount": amount, "category": cat, "note": note[:1].upper() + note[1:], "ts": ts})
        self.send(m["chat"]["id"], f"✅ Записано: {note[:1].upper() + note[1:]} — {int(amount) if amount == int(amount) else amount} с. "
                                   f"({self.CAT_NAMES.get(cat, 'Другое')})\nПоявится в приложении при следующем открытии.")
        return True

    # ───────────── «Нет доступа к Telegram»: заявка в поддержку ─────────────
    def _cancel_kb(self) -> dict:
        return kb([[("✖️ Отмена", "nac")]])

    def start_access_flow(self, cq: dict, phone: str) -> None:
        frm = cq["from"]
        uid = frm["id"]
        chat = (cq.get("message") or {}).get("chat", {}).get("id", uid)
        if not self.a:
            return self.answer(cq["id"])
        # кнопка работает только пока номер и правда занят ДРУГИМ Telegram, а этот Telegram свободен
        owner, _ = self.owner_of(phone)
        mine = canon_phone((self.fb.get(f"tgusers/{uid}") or {}).get("phone"))
        if owner is None or owner == uid or (mine and mine != phone):
            self.answer(cq["id"], "Эта заявка сейчас недоступна. Вернитесь в приложение и начните заново.", True)
            return
        if self.a.pending_of(uid, phone):
            self.answer(cq["id"])
            self.send(chat, "⏳ Ваша заявка уже отправлена в службу поддержки. Ожидайте ответа.")
            return
        if self.a.recent_count(uid, self.now() - 86400) >= ACCESS_MAX_PER_DAY:
            self.answer(cq["id"])
            self.send(chat, "Вы уже отправляли несколько заявок за сутки. Попробуйте позже или дождитесь ответа поддержки.")
            return
        self.answer(cq["id"])
        self.a.flow_start(uid, chat, phone, self.now())
        self.send(chat, "🔐 Подтвердите, что это вы. Я задам 3 вопроса по очереди: ФИО, номер Telegram, на который "
                        "вы регистрировались, и фото последнего платежа.")
        self.send(chat, "1️⃣ Отправьте ваше ФИО (фамилия, имя, отчество).", self._cancel_kb())

    def cancel_access_flow(self, cq: dict) -> None:
        if self.a:
            self.a.flow_del(cq["from"]["id"])
        self.answer(cq["id"], "Отменено")
        self.send((cq.get("message") or {}).get("chat", {}).get("id", cq["from"]["id"]),
                  "Заявка отменена. Откройте приложение, если захотите попробовать снова.")

    @staticmethod
    def _valid_name(text: str) -> bool:
        words = text.split()
        letters = len(re.findall(r"[^\W\d_]", text))
        return 2 <= len(words) <= 6 and letters >= 4 and not re.search(r"\d", text) and len(text) <= 100

    def on_flow_message(self, m: dict, flow: sqlite3.Row) -> None:
        uid, chat = m["from"]["id"], m["chat"]["id"]
        now = self.now()
        if now - flow["updated"] > ACCESS_FLOW_TTL:
            self.a.flow_del(uid)
            return self.send(chat, "Время ожидания истекло. Откройте приложение и начните заново.")
        text = (m.get("text") or "").strip()
        step = flow["step"]
        if step == "name":
            if not self._valid_name(text):
                return self.send(chat, "Пожалуйста, отправьте ФИО текстом — минимум фамилия и имя, без цифр.",
                                 self._cancel_kb())
            self.a.flow_set(uid, now, name=" ".join(text.split()), step="tgphone")
            return self.send(chat, "2️⃣ Отправьте номер телефона, на который был зарегистрирован ваш Telegram "
                                   "(с кодом страны, например +992 90 123 45 67).", self._cancel_kb())
        if step == "tgphone":
            phone = parse_any_phone(text)
            if not phone:
                return self.send(chat, "Не похоже на номер телефона. Отправьте его с кодом страны, "
                                       "например +992 90 123 45 67.", self._cancel_kb())
            self.a.flow_set(uid, now, tg_phone=phone, step="receipt")
            return self.send(chat, "3️⃣ Отправьте фото чека последнего платежа.", self._cancel_kb())
        if step == "receipt":
            doc = m.get("document") or {}
            if m.get("photo"):
                file_id, ftype = m["photo"][-1]["file_id"], "photo"
            elif doc.get("mime_type", "").startswith(("image/", "application/pdf")):
                file_id, ftype = doc["file_id"], "document"
            else:
                return self.send(chat, "Отправьте именно фото (или скриншот) чека последнего платежа.", self._cancel_kb())
            self.finish_access_flow(m["from"], flow, file_id, ftype)

    def _owner_summary(self, phone: str) -> tuple[Optional[int], str]:
        """Для карточки админа: кто сейчас владеет номером и есть ли у него подписка."""
        try:
            owner, _ = self.owner_of(phone)
            if owner is None:
                return None, "—"
            until = int((self.fb.get(f"premium/{owner}") or {}).get("until") or 0)
            prem = f"💎 Премиум до {fmt_d(until)}" if until > self.now() * 1000 else "без подписки"
            return owner, prem
        except Exception:
            log.exception("Firebase: владелец номера")
            return None, "—"

    def access_caption(self, req: sqlite3.Row, suffix: str = "") -> str:
        owner, prem = self._owner_summary(req["phone"])
        uname = f"@{html.escape(req['username'])}" if req["username"] else "без username"
        others = self.a.others_pending(req["phone"], req["id"])
        warn = (f"\n⚠️ Есть другие заявки на этот номер: {', '.join('#' + str(i) for i in others)}" if others else "")
        return (
            f"🆘 <b>Нет доступа к Telegram</b> · заявка #{req['id']}\n"
            f"👤 ФИО: <b>{html.escape(req['name'] or '—')}</b>\n"
            f"📞 Номер в приложении: <b>{fmt_phone(req['phone'])}</b>\n"
            f"📱 Telegram был зарегистрирован на: <b>{html.escape(req['tg_phone'] or '—')}</b>\n"
            f"✈️ Новый Telegram: {uname} · ID <code>{req['user_id']}</code> · "
            f"<a href=\"tg://user?id={req['user_id']}\">открыть чат</a>\n"
            f"🔗 Сейчас номер привязан к ID <code>{owner if owner is not None else '—'}</code> · {prem}"
            f"{warn}\n🕒 {fmt_dt(req['created'])}{suffix}")

    @staticmethod
    def _decision_kb(rid: int) -> dict:
        return kb([[("✅ Подключить", f"ap:{rid}"), ("❌ Отказ", f"rj:{rid}")]])

    def finish_access_flow(self, frm: dict, flow: sqlite3.Row, file_id: str, ftype: str) -> None:
        uid, chat = frm["id"], flow["chat_id"]
        full = " ".join(x for x in (frm.get("first_name"), frm.get("last_name")) if x)
        rid = self.a.req_create(flow, frm.get("username") or "", full, file_id, ftype, self.now())
        req = self.a.req(rid)
        method, key = ("sendPhoto", "photo") if ftype == "photo" else ("sendDocument", "document")
        caption = self.access_caption(req)
        delivered = 0
        for admin in self.cfg.admins:
            r = self.tg.call(method, chat_id=admin, **{key: file_id}, caption=caption, parse_mode="HTML",
                             reply_markup=self._decision_kb(rid))
            if r:
                self.a.add_admin_msg(rid, admin, r["message_id"])
                delivered += 1
            else:
                log.error("Не удалось отправить заявку админу %s (он должен нажать /start у бота входа)", admin)
        if not delivered:
            self.a.req_delete(rid)
            return self.send(chat, "⚠️ Не удалось передать заявку в службу поддержки. Отправьте фото чека ещё раз чуть позже.",
                             self._cancel_kb())
        self.a.req_set(rid, status="pending")
        self.a.flow_del(uid)
        self.send(chat, "✅ Ваша заявка принята и отправлена в службу поддержки.\n"
                        "Ожидайте ответа службы поддержки. Спасибо за обращение!")

    # --- решение админа ---
    def _mark_cards(self, rid: int, suffix: str) -> None:
        caption = self.access_caption(self.a.req(rid), suffix)
        for r in self.a.admin_msgs(rid):
            self.tg.call("editMessageCaption", chat_id=r["admin_id"], message_id=r["message_id"], caption=caption,
                         parse_mode="HTML", reply_markup={"inline_keyboard": []})

    def connect_phone(self, req: sqlite3.Row) -> int:
        """Привязать номер из заявки к новому Telegram. Возвращает tg-id прежнего владельца (0 — не было).

        Новый аккаунт не создаётся: тот же номер → тот же профиль и та же подписка, только Telegram другой.
        Можно безопасно повторить после сбоя: прежний владелец запоминается в заявке."""
        phone, new_uid, rid = req["phone"], req["user_id"], req["id"]
        mine = self.fb.get(f"tgusers/{new_uid}") or {}
        if canon_phone(mine.get("phone")) not in ("", phone):
            raise AccessConflict("Этот Telegram уже привязан к другому номеру.")
        old_uid = req["old_uid"]
        if old_uid is None:
            owner, _ = self.owner_of(phone)
            old_uid = owner if owner not in (None, new_uid) else 0
            self.a.req_set(rid, old_uid=old_uid)
        old = (self.fb.get(f"tgusers/{old_uid}") or {}) if old_uid else {}
        now_ms = int(self.now() * 1000)

        # подписка: переносим на новый Telegram (если на новом уже есть — берём более позднюю дату)
        until = 0
        if old_uid:
            until = max(int((self.fb.get(f"premium/{old_uid}") or {}).get("until") or 0),
                        self.store.premium_until(old_uid) if self.store else 0)
        until = max(until, int((self.fb.get(f"premium/{new_uid}") or {}).get("until") or 0),
                    self.store.premium_until(new_uid) if self.store else 0)
        if until > now_ms:
            self.fb.set_premium(new_uid, until)
        else:
            until = 0
        if old_uid:
            self.fb.clear_premium(old_uid)
        if self.store and old_uid:
            self.store.move_premium(old_uid, new_uid, until)

        # номер и профиль
        self.fb.set(f"phones/{phone}", new_uid)
        for key in phone_keys(phone)[1:]:           # старый 9-значный ключ больше не нужен
            self.fb.delete(f"phones/{key}")
        self.fb.set(f"tgusers/{new_uid}", {
            "phone": phone, "name": old.get("name") or req["name"] or req["tg_name"] or "",
            "username": req["username"] or "", "chat": new_uid, "ts": now_ms, "movedFrom": old_uid or None})
        if old_uid:
            self.fb.delete(f"tgusers/{old_uid}")     # старый Telegram больше не получает уведомлений аккаунта
            # данные приложения (users/<tg-id>) переезжают вместе с номером — на новом Telegram всё будет на месте
            saved = self.fb.get(f"users/{old_uid}")
            if saved and self.fb.get(f"users/{new_uid}") is None:
                self.fb.set(f"users/{new_uid}", saved)
            self.fb.delete(f"users/{old_uid}")
        return int(old_uid or 0)

    def approve_access(self, rid: int, admin: dict, cq_id: str) -> None:
        req = self.a.req(rid)
        if not req:
            return self.answer(cq_id, "Заявка не найдена", True)
        if req["status"] != "pending":
            return self.answer(cq_id, f"Заявка #{rid} уже обработана", True)
        try:
            old_uid = self.connect_phone(req)
        except AccessConflict as e:
            return self.answer(cq_id, f"{e} Отклоните заявку.", True)
        except Exception:
            log.exception("Подключение номера по заявке #%s", rid)
            return self.answer(cq_id, "❌ Не удалось записать в Firebase. Проверьте настройки и нажмите ещё раз.", True)
        now = self.now()
        self.a.req_decide(rid, "approved", admin["id"], None, now)
        self.answer(cq_id, "Подключено")
        markup = kb([[("📱 Открыть приложение", "url:" + self.cfg.app_url)]]) if self.cfg.app_url.startswith("http") else None
        self.send(req["chat_id"], f"✅ Ваш аккаунт подтверждён!\nЗаходите заново в приложение ZINDAGI.\n\n"
                                  f"Номер вашего аккаунта: {fmt_phone(req['phone'])}", markup)
        if old_uid and old_uid != req["user_id"]:
            self.send(old_uid, f"⚠️ Аккаунт ZINDAGI {mask_phone(req['phone'])} перенесён на другой Telegram по заявке "
                               f"в службу поддержки. Если это были не вы — срочно обратитесь в поддержку.",
                      kb([[("✅ Это я", f"me:{rid}"), ("🚫 Это не я", f"ne:{rid}")]]))
        who = html.escape(admin.get("first_name") or admin.get("username") or str(admin["id"]))
        self._mark_cards(rid, f"\n\n✅ <b>Подключено</b> · {who} · {fmt_dt(now)}")

    def ask_reason(self, rid: int, admin: dict, cq: dict) -> None:
        req = self.a.req(rid)
        if not req or req["status"] != "pending":
            return self.answer(cq["id"], "Заявка уже обработана", True)
        rows = [[(label, f"rr:{rid}:{i}")] for i, (label, _) in enumerate(REJECT_REASONS)]
        rows.append([("↩️ Назад", f"rb:{rid}")])
        msg = cq.get("message") or {}
        self.answer(cq["id"], "Выберите причину отказа")
        self.tg.call("editMessageReplyMarkup", chat_id=msg.get("chat", {}).get("id", admin["id"]),
                     message_id=msg.get("message_id"), reply_markup=kb(rows))

    def back_from_reason(self, rid: int, cq: dict) -> None:
        msg = cq.get("message") or {}
        self.answer(cq["id"])
        self.tg.call("editMessageReplyMarkup", chat_id=msg.get("chat", {}).get("id", cq["from"]["id"]),
                     message_id=msg.get("message_id"), reply_markup=self._decision_kb(rid))

    def reject_access(self, rid: int, idx: int, admin: dict, cq_id: str) -> None:
        req = self.a.req(rid)
        if not req:
            return self.answer(cq_id, "Заявка не найдена", True)
        if req["status"] != "pending":
            return self.answer(cq_id, f"Заявка #{rid} уже обработана", True)
        if not 0 <= idx < len(REJECT_REASONS):
            return self.answer(cq_id)
        label, text = REJECT_REASONS[idx]
        now = self.now()
        self.a.req_decide(rid, "rejected", admin["id"], text, now)
        self.answer(cq_id, "Отказано")
        self.send(req["chat_id"], f"❌ Заявка отклонена.\nПричина: {text}\n\n"
                                  f"Если вы считаете, что это ошибка, откройте приложение и подайте заявку заново.")
        who = html.escape(admin.get("first_name") or admin.get("username") or str(admin["id"]))
        self._mark_cards(rid, f"\n\n❌ <b>Отказ</b> · {who} · {fmt_dt(now)}\nПричина: {html.escape(text)}")

    def on_callback(self, cq: dict) -> None:
        data, frm = cq.get("data") or "", cq["from"]
        if data == "gf":
            return self.gift_check(cq)
        if (mt := re.fullmatch(r"na:(\d{11,12})", data)):
            return self.start_access_flow(cq, mt.group(1))
        if data == "nac":
            return self.cancel_access_flow(cq)
        if data == "sp:go":
            self.answer(cq["id"])
            return self.start_support((cq.get("message") or {}).get("chat", {}).get("id", frm["id"]), frm)
        if (mt := re.fullmatch(r"(me|ne):(\d+)", data)) and self.a:
            return self.security_answer(cq, mt.group(1) == "me", int(mt.group(2)))
        if (mt := re.fullmatch(r"(ub|rv):(\d+)", data)) and self.a:
            if frm["id"] not in self.cfg.admins:
                return self.answer(cq["id"], "Нет доступа", True)
            return self.block_admin_action(cq, mt.group(1), int(mt.group(2)))
        mt = re.fullmatch(r"(ap|rj|rb|rr):(\d+)(?::(\d+))?", data)
        if not mt or not self.a:
            return self.answer(cq["id"])
        if frm["id"] not in self.cfg.admins:
            return self.answer(cq["id"], "Нет доступа", True)
        kind, rid = mt.group(1), int(mt.group(2))
        if kind == "ap":
            self.approve_access(rid, frm, cq["id"])
        elif kind == "rj":
            self.ask_reason(rid, frm, cq)
        elif kind == "rb":
            self.back_from_reason(rid, cq)
        else:
            self.reject_access(rid, int(mt.group(3) or -1), frm, cq["id"])

    # ───────────── «Это я / Это не я»: защита от угона аккаунта ─────────────
    def block_account(self, req: sqlite3.Row) -> None:
        now_ms = int(self.now() * 1000)
        info = {"rid": req["id"], "by": req["old_uid"], "ts": now_ms}
        self.fb.set(f"blocked/phone/{req['phone']}", {**info, "uid": req["user_id"]})
        self.fb.set(f"blocked/uid/{req['user_id']}", {**info, "phone": req["phone"]})
        try:
            self.fb.revoke(req["user_id"])
        except Exception:
            log.exception("Не удалось завершить сессии Firebase пользователя %s", req["user_id"])

    def unblock_account(self, req: sqlite3.Row) -> None:
        self.fb.delete(f"blocked/phone/{req['phone']}")
        self.fb.delete(f"blocked/uid/{req['user_id']}")

    def security_answer(self, cq: dict, yes: bool, rid: int) -> None:
        frm, req = cq["from"], self.a.req(rid)
        if not req or not req["old_uid"] or frm["id"] != int(req["old_uid"]):
            return self.answer(cq["id"], "Недоступно", True)
        if self.a.sec(rid):
            return self.answer(cq["id"], "Вы уже ответили", True)
        self.a.sec_set(rid, "yes" if yes else "no", self.now())
        msg = cq.get("message") or {}
        chat = msg.get("chat", {}).get("id", frm["id"])
        self.answer(cq["id"])
        self.tg.call("editMessageReplyMarkup", chat_id=chat, message_id=msg.get("message_id"))  # убрать кнопки
        if yes:
            return self.send(chat, "✅ Спасибо, подтвердили. Если понадобится помощь — команда /support.")
        try:
            self.block_account(req)
        except Exception:
            log.exception("Блокировка по заявке #%s", rid)
            return self.send(chat, "⚠️ Не удалось заблокировать автоматически. Мы уже передали сигнал в службу поддержки.")
        full = " ".join(x for x in (frm.get("first_name"), frm.get("last_name")) if x)
        self.a.sup_open(frm["id"], chat, full, frm.get("username") or "", req["phone"])
        self.send(chat, "🔒 Не переживайте! Вашего аккаунта я заблокировал и отправил запрос в службу поддержки.\n"
                        "В ближайшее время мы свяжемся с вами и поможем вернуть доступ.\n\n"
                        "Можете сразу написать сюда подробности — сообщения получит служба поддержки.")
        old_n = f"@{frm['username']}" if frm.get("username") else "без username"
        new_n = f"@{req['username']}" if req["username"] else "без username"
        text = (f"🚨 <b>«Это не я»</b> · заявка #{rid}\n"
                f"📞 Номер: <b>{fmt_phone(req['phone'])}</b>\n"
                f"👤 Пожаловался (прежний владелец): {html.escape(full or '—')} · {old_n} · ID <code>{frm['id']}</code> · "
                f"<a href=\"tg://user?id={frm['id']}\">чат</a>\n"
                f"✈️ Новый Telegram: {html.escape(req['tg_name'] or '—')} · {new_n} · ID <code>{req['user_id']}</code> · "
                f"<a href=\"tg://user?id={req['user_id']}\">чат</a>\n"
                f"🔒 Аккаунт заблокирован: вход и облако закрыты.\n\n"
                f"↩️ Ответьте <b>реплаем</b> на это сообщение — ответ уйдёт прежнему владельцу, и диалог начнётся.")
        mk = kb([[("🔓 Разблокировать", f"ub:{rid}"), ("↩️ Вернуть владельцу", f"rv:{rid}")]])
        for admin in self.cfg.admins:
            r = self.tg.call("sendMessage", chat_id=admin, text=text, parse_mode="HTML",
                             disable_web_page_preview=True, reply_markup=mk)
            if r:
                self.a.sup_map_add(admin, r["message_id"], frm["id"])

    def revert_phone(self, req: sqlite3.Row) -> None:
        """Вернуть номер, профиль, данные и подписку прежнему владельцу."""
        old_uid, new_uid, phone = int(req["old_uid"]), int(req["user_id"]), req["phone"]
        now_ms = int(self.now() * 1000)
        cur = self.fb.get(f"tgusers/{new_uid}") or {}
        until = max(int((self.fb.get(f"premium/{new_uid}") or {}).get("until") or 0),
                    self.store.premium_until(new_uid) if self.store else 0)
        self.fb.set(f"phones/{phone}", old_uid)
        self.fb.set(f"tgusers/{old_uid}", {"phone": phone, "name": cur.get("name") or "", "username": "",
                                           "chat": old_uid, "ts": now_ms})
        self.fb.delete(f"tgusers/{new_uid}")
        saved = self.fb.get(f"users/{new_uid}")
        if saved and self.fb.get(f"users/{old_uid}") is None:
            self.fb.set(f"users/{old_uid}", saved)
        self.fb.delete(f"users/{new_uid}")
        if until > now_ms:
            self.fb.set_premium(old_uid, until)
        else:
            until = 0
        self.fb.clear_premium(new_uid)
        if self.store:
            self.store.move_premium(new_uid, old_uid, until)
        self.unblock_account(req)

    def block_admin_action(self, cq: dict, kind: str, rid: int) -> None:
        req = self.a.req(rid)
        if not req or not req["old_uid"]:
            return self.answer(cq["id"], "Заявка не найдена", True)
        msg = cq.get("message") or {}
        try:
            if kind == "ub":
                self.unblock_account(req)
                note, done = "🔓 Разблокировано", "🔓 <b>Разблокировано</b>"
            else:
                self.revert_phone(req)
                note, done = "↩️ Возвращено владельцу", "↩️ <b>Номер возвращён прежнему владельцу</b>"
                markup = kb([[("📱 Открыть приложение", "url:" + self.cfg.app_url)]]) if self.cfg.app_url.startswith("http") else None
                self.send(int(req["old_uid"]), "✅ Доступ к вашему аккаунту ZINDAGI возвращён. Заходите в приложение — все данные на месте.", markup)
                self.send(int(req["user_id"]), "ℹ️ Аккаунт ZINDAGI возвращён прежнему владельцу по решению службы поддержки.")
        except Exception:
            log.exception("Действие %s по заявке #%s", kind, rid)
            return self.answer(cq["id"], "❌ Не удалось выполнить. Проверьте Firebase и повторите.", True)
        self.answer(cq["id"], note)
        who = html.escape(cq["from"].get("first_name") or str(cq["from"]["id"]))
        self.tg.call("editMessageText", chat_id=msg.get("chat", {}).get("id", cq["from"]["id"]), message_id=msg.get("message_id"),
                     text=(msg.get("text") or "") + f"\n\n{re.sub('<[^>]+>', '', done)} · {who}", disable_web_page_preview=True)

    # ───────────── Служба поддержки ─────────────
    SUPPORT_WAIT = 600  # 10 минут тишины после ответа админа → «разговор завершён»

    def start_support(self, chat: int, frm: dict) -> None:
        uid = frm["id"]
        if not self.a:
            return
        u = self.fb.get(f"tgusers/{uid}") or {}
        full = " ".join(x for x in (frm.get("first_name"), frm.get("last_name")) if x)
        self.a.sup_open(uid, chat, full, frm.get("username") or "", canon_phone(u.get("phone")) or "")
        self.send(chat, "💬 Вы на связи со службой поддержки.\n"
                        "Напишите сообщение (можно приложить фото) — мы передадим его специалисту, ответ придёт сюда.\n"
                        "Завершить диалог: /cancel")

    def _sup_head(self, s: sqlite3.Row) -> str:
        who = f"@{s['username']}" if s["username"] else "без username"
        return (f"💬 <b>Служба поддержки</b>\n👤 {html.escape(s['name'] or '—')} · {who} · ID <code>{s['uid']}</code>"
                + (f"\n📞 {fmt_phone(s['phone'])}" if s["phone"] else "") + "\n↩️ Ответьте реплаем на это сообщение.")

    def user_to_support(self, m: dict) -> None:
        uid, chat = m["from"]["id"], m["chat"]["id"]
        s = self.a.sup(uid)
        if not s or s["state"] != "open":
            return self.send(chat, "Чтобы написать в службу поддержки, нажмите кнопку ниже.",
                             kb([[("📞 Связаться", "sp:go")]]))
        head, text, delivered = self._sup_head(s), m.get("text"), 0
        for admin in self.cfg.admins:
            if text:
                sent = [self.tg.call("sendMessage", chat_id=admin, parse_mode="HTML",
                                     text=head + "\n\n" + html.escape(text[:3500]))]
            else:
                sent = [self.tg.call("sendMessage", chat_id=admin, parse_mode="HTML", text=head),
                        self.tg.call("copyMessage", chat_id=admin, from_chat_id=chat, message_id=m["message_id"])]
            for r in sent:
                if r:
                    self.a.sup_map_add(admin, r["message_id"], uid)
                    delivered += 1
        if not delivered:
            return self.send(chat, "⚠️ Не удалось передать сообщение. Попробуйте чуть позже.")
        self.a.sup_touch(uid, "user", self.now())

    def admin_to_user(self, m: dict, uid: int) -> None:
        s = self.a.sup(uid)
        if not s:
            return self.send(m["chat"]["id"], "Диалог с этим пользователем не найден.")
        chat = s["chat_id"]
        if m.get("text"):
            ok = self.send(chat, "💬 <b>Служба поддержки:</b>\n" + html.escape(m["text"]), html_mode=True)
        else:
            self.send(chat, "💬 Служба поддержки отправила вам файл:")
            ok = self.tg.call("copyMessage", chat_id=chat, from_chat_id=m["chat"]["id"], message_id=m["message_id"])
        if not ok:
            return self.send(m["chat"]["id"], "⚠️ Не доставлено: пользователь закрыл бота или заблокировал его.")
        self.a.sup_touch(uid, "admin", self.now())
        self.tg.call("sendMessage", chat_id=m["chat"]["id"], reply_to_message_id=m["message_id"],
                     text="✅ Доставлено. Если пользователь не ответит 10 минут — диалог закроется сам.")

    def support_loop(self) -> None:
        while True:
            try:
                for s in self.a.sup_due(self.now(), self.SUPPORT_WAIT):
                    self.a.sup_close(s["uid"])
                    self.send(s["chat_id"], "✅ Разговор завершён.\nДля обратной связи со службой поддержки нажмите кнопку ниже.",
                              kb([[("📞 Связаться", "sp:go")]]))
            except Exception:
                log.exception("support_loop")
            time.sleep(15)

    # --- уведомления из приложения ---
    def drain_outbox(self) -> None:
        box = self.fb.get("outbox")
        if not isinstance(box, dict):
            return
        now = time.time()
        for k, item in box.items():
            self.fb.delete(f"outbox/{k}")
            if not isinstance(item, dict):
                continue
            chat, text = str(item.get("chat", "")), str(item.get("text", ""))[:500]
            if not chat.isdigit() or not text.strip() or self.fb.get(f"tgusers/{chat}") is None:
                continue  # писать можно только зарегистрированным
            hist = [t for t in self._sent.get(chat, []) if now - t < 3600]
            if len(hist) >= 30:
                continue
            hist.append(now)
            self._sent[chat] = hist
            p: dict[str, Any] = {"chat_id": int(chat), "text": text, "disable_web_page_preview": True}
            btn = item.get("btn")
            app = self.cfg.app_url
            if isinstance(btn, dict) and app.startswith("http"):   # кнопка только на наше приложение
                label = str(btn.get("t", ""))[:40].strip()
                if label:
                    p["reply_markup"] = kb([[(label, "url:" + app)]])
            self.tg.call("sendMessage", **p)

    # --- вход по паролю: приложение кладёт authreq/<токен> = {phone, k}; ответ бот пишет в sessions/<токен> ---
    # k — ключ, который приложение выводит из пароля (PBKDF2). Сам пароль на сервер не попадает.
    # В pw/<tg-id> хранится только SHA-256(k). Если ключ верный, бот шифрует им Firebase-токен (как кодом из Telegram).
    PW_MAX_FAILS = 5
    PW_LOCK_MS = 15 * 60_000

    def drain_authreq(self) -> None:
        for tok in self.fb.keys("authreq"):
            req = self.fb.get(f"authreq/{tok}")
            self.fb.delete(f"authreq/{tok}")
            if not isinstance(req, dict) or not re.fullmatch(r"[0-9a-f]{32}", tok):
                continue
            try:
                self.handle_authreq(tok, req)
            except Exception:
                log.exception("authreq")
                self.fb.set(f"sessions/{tok}", {"status": "error", "ts": int(time.time() * 1000)})

    def handle_authreq(self, tok: str, req: dict) -> None:
        now = int(time.time() * 1000)

        def out(d: dict) -> None:
            self.fb.set(f"sessions/{tok}", {**d, "ts": now})

        phone = canon_phone(str(req.get("phone") or ""))
        k = str(req.get("k") or "")
        if not phone or not re.fullmatch(r"[0-9a-f]{64}", k):
            return out({"status": "bad_request"})
        if self.fb.get(f"blocked/phone/{phone}") is not None:
            return out({"status": "blocked"})
        owner, _ = self.owner_of(phone)
        if owner is None:
            return out({"status": "not_found"})
        if self.fb.get(f"blocked/uid/{owner}") is not None:
            return out({"status": "blocked"})
        fail = self.fb.get(f"authfail/{owner}") or {}
        until = int(fail.get("until") or 0)
        if until > now:
            return out({"status": "locked", "wait": (until - now) // 60_000 + 1})
        pw = self.fb.get(f"pw/{owner}")
        if not isinstance(pw, dict) or not pw.get("v"):
            return out({"status": "nopw"})
        if not hmac.compare_digest(hashlib.sha256(k.encode()).hexdigest(), str(pw["v"])):
            n = int(fail.get("n") or 0) + 1
            if n >= self.PW_MAX_FAILS:
                self.fb.set(f"authfail/{owner}", {"n": 0, "until": now + self.PW_LOCK_MS})
                return out({"status": "locked", "wait": self.PW_LOCK_MS // 60_000})
            self.fb.set(f"authfail/{owner}", {"n": n, "until": 0})
            return out({"status": "bad", "left": self.PW_MAX_FAILS - n})
        self.fb.delete(f"authfail/{owner}")
        u = self.fb.get(f"tgusers/{owner}") or {}
        out({"status": "ok", "tgId": owner, "chatId": int(u.get("chat") or owner),
             "tgName": (u.get("name") or "").split(" ")[0], "tgUser": u.get("username") or "",
             "name": u.get("name") or "", "returning": True,
             "ct": wrap_token(tok, k, self.fb.custom_token(owner))})

    def cleanup(self) -> None:
        sess = self.fb.get("sessions")
        if isinstance(sess, dict):
            limit = int((time.time() - 86400) * 1000)
            for k, v in sess.items():
                if not isinstance(v, dict) or int(v.get("ts") or 0) < limit:
                    self.fb.delete(f"sessions/{k}")

    def outbox_loop(self) -> None:
        last_clean = 0.0
        while True:
            try:
                self.drain_outbox()
                self.drain_authreq()
                if time.time() - last_clean > 600:
                    last_clean = time.time()
                    self.cleanup()
            except Exception:
                log.exception("outbox")
            time.sleep(2)

    # --- главный цикл ---
    def handle(self, u: dict) -> None:
        if "callback_query" in u:
            return self.on_callback(u["callback_query"])
        m = u.get("message")
        if not m or m.get("chat", {}).get("type") != "private" or not m.get("from"):
            return
        if m.get("voice") and self.voice_to_text(m):
            if not self.quick_expense(m):
                self.send(m["chat"]["id"], f"🎙 Услышала: «{m['text'][:100]}»\nНе поняла сумму. Скажите, например: «такси двадцать пять».")
            return
        text = (m.get("text") or "").strip()
        if text.startswith("/start"):
            self.on_start(m, text.partition(" ")[2].strip())
            return
        uid = m["from"]["id"]
        flow = self.a.flow(uid) if self.a else None
        cmd = text.split()[0].split("@")[0].lower() if text.startswith("/") else ""
        if cmd == "/support" and self.a:
            if flow:
                self.a.flow_del(uid)
            self.start_support(m["chat"]["id"], m["from"])
        elif cmd == "/cancel":
            if flow:
                self.a.flow_del(uid)
                self.send(m["chat"]["id"], "Заявка отменена.")
            elif self.a and (s := self.a.sup(uid)) and s["state"] == "open":
                self.a.sup_close(uid)
                self.send(m["chat"]["id"], "Диалог со службой поддержки завершён. Чтобы написать снова — /support.")
        elif cmd:
            self.send(m["chat"]["id"], "Откройте приложение ZINDAGI — код входа придёт сюда.\n"
                                       "Связаться со службой поддержки: /support")
        elif flow:
            self.on_flow_message(m, flow)
        elif self.quick_expense(m):
            pass
        elif self.a and uid in self.cfg.admins:
            rt = m.get("reply_to_message")
            target = self.a.sup_map_get(uid, rt["message_id"]) if rt else None
            if target:
                self.admin_to_user(m, target)
            else:
                self.send(m["chat"]["id"], "Чтобы ответить пользователю, ответьте реплаем на его сообщение.")
        elif self.a:
            self.user_to_support(m)

    # --- недельный отчёт: понедельник, 09:00 (Таджикистан) ---
    CAT_NAMES = {"food": "Еда", "transport": "Транспорт", "shopping": "Покупки", "home": "Дом",
                 "communication": "Связь", "technology": "Техника", "education": "Учёба",
                 "health": "Здоровье", "entertainment": "Досуг", "other": "Другое"}

    def read_section(self, uid: str, key: str) -> Any:
        """Раздел приложения из облака: users/<uid>/d/<key>/c/<n> — JSON, разрезанный на куски."""
        node = self.fb.get(f"users/{uid}/d/{key}")
        if not isinstance(node, dict):
            return None
        c = node.get("c")
        n = int(node.get("n") or 0)
        if isinstance(c, list):
            parts = c
        elif isinstance(c, dict):
            parts = [c.get(str(i)) for i in range(n)]
        else:
            return None
        if not parts or any(not isinstance(x, str) for x in parts):
            return None
        return json.loads("".join(parts))

    def week_report_text(self, uid: str) -> Optional[str]:
        if self.read_section(uid, "notif") is False:
            return None                              # человек отключил уведомления
        exp = self.read_section(uid, "expenses") or []
        inc = self.read_section(uid, "incomes") or []
        now = int(time.time() * 1000)
        w0, w1 = now - 7 * DAY_MS, now - 14 * DAY_MS
        cur = [e for e in exp if isinstance(e, dict) and int(e.get("ts") or 0) >= w0]
        prev = [e for e in exp if isinstance(e, dict) and w1 <= int(e.get("ts") or 0) < w0]
        if not cur and not prev:
            return None
        amt = lambda L: sum(float(e.get("amount") or 0) for e in L)
        tot, ptot = amt(cur), amt(prev)
        earned = amt([e for e in inc if isinstance(e, dict) and int(e.get("ts") or 0) >= w0])
        money = lambda v: f"{int(round(v)):,}".replace(",", " ") + " с."
        lines = ["📊 Итоги недели", f"Потрачено: {money(tot)}"]
        if ptot > 0:
            d = round((tot - ptot) / ptot * 100)
            lines.append(("📈 на " if d > 0 else "📉 на ") + f"{abs(d)}% {'больше' if d > 0 else 'меньше'}, чем на прошлой неделе ({money(ptot)})"
                         if d else f"Столько же, сколько на прошлой неделе ({money(ptot)})")
        if earned:
            lines.append(f"Доходы: +{money(earned)}")
        by: dict[str, float] = {}
        for e in cur:
            k = str(e.get("category") or "other")
            by[k] = by.get(k, 0) + float(e.get("amount") or 0)
        top = sorted(by.items(), key=lambda x: -x[1])[:3]
        if top:
            lines.append("\nБольше всего ушло на:")
            lines += [f"{i}. {self.CAT_NAMES.get(k, 'Другое')} — {money(v)}" for i, (k, v) in enumerate(top, 1)]
        # бюджеты по категориям: предупредим, если за месяц уже 80%+
        budgets = self.read_section(uid, "budgets") or {}
        if isinstance(budgets, dict) and budgets:
            ms = datetime.now(TZ).replace(day=1, hour=0, minute=0, second=0, microsecond=0)
            m0 = int(ms.timestamp() * 1000)
            spent: dict[str, float] = {}
            for e in exp:
                if isinstance(e, dict) and int(e.get("ts") or 0) >= m0:
                    k = str(e.get("category") or "other")
                    spent[k] = spent.get(k, 0) + float(e.get("amount") or 0)
            warn = [f"⚠️ {self.CAT_NAMES.get(k, k)}: {round(spent.get(k, 0) / lim * 100)}% бюджета"
                    for k, lim in budgets.items() if isinstance(lim, (int, float)) and lim > 0 and spent.get(k, 0) >= lim * 0.8]
            if warn:
                lines.append("\nБюджеты месяца:")
                lines += warn
        return "\n".join(lines)

    def weekly_reports(self) -> None:
        now = datetime.now(TZ)
        if now.weekday() != 0 or now.hour < 9:
            return
        week = now.strftime("%G-W%V")
        for uid in self.fb.keys("tgusers"):
            if not uid.isdigit() or self.fb.get(f"reports/{uid}/last") == week:
                continue
            try:
                if self.fb.get(f"blocked/uid/{uid}") is not None:
                    continue
                text = self.week_report_text(uid)
                self.fb.set(f"reports/{uid}/last", week)   # отметка ставится всегда: раз в неделю
                if text:
                    self.send(int(uid), text)
                    time.sleep(0.1)
            except Exception:
                log.exception("недельный отчёт %s", uid)

    # --- ежедневные напоминания: платежи и бюджеты (09:00 Таджикистан) ---
    def due_text(self, uid: str) -> Optional[str]:
        if self.read_section(uid, "notif") is False:
            return None
        now = datetime.now(TZ)
        cur = now.strftime("%Y-%m")
        money = lambda v: f"{int(round(v)):,}".replace(",", " ") + " с."
        lines: list[str] = []
        for r in self.read_section(uid, "recurring") or []:
            if not isinstance(r, dict) or r.get("paidMonth") == cur:
                continue
            day = min(int(r.get("day") or 1), 28)
            left = day - now.day
            name, amt = str(r.get("name") or "Платёж"), float(r.get("amount") or 0)
            if left == 0:
                lines.append(f"🔔 Сегодня: {name} — {money(amt)}")
            elif left == 1:
                lines.append(f"⏰ Завтра: {name} — {money(amt)}")
            elif left < 0:
                lines.append(f"❗ Просрочено: {name} — {money(amt)}")
        budgets = self.read_section(uid, "budgets") or {}
        if isinstance(budgets, dict) and budgets:
            m0 = int(now.replace(day=1, hour=0, minute=0, second=0, microsecond=0).timestamp() * 1000)
            spent: dict[str, float] = {}
            for e in self.read_section(uid, "expenses") or []:
                if isinstance(e, dict) and int(e.get("ts") or 0) >= m0:
                    k = str(e.get("category") or "other")
                    spent[k] = spent.get(k, 0) + float(e.get("amount") or 0)
            for k, lim in budgets.items():
                if not isinstance(lim, (int, float)) or lim <= 0:
                    continue
                lvl = 100 if spent.get(k, 0) >= lim else 80 if spent.get(k, 0) >= lim * 0.8 else 0
                mark = f"reports/{uid}/b/{cur}_{k}"
                if lvl and (self.fb.get(mark) or 0) < lvl:
                    self.fb.set(mark, lvl)
                    lines.append(("🚫 Бюджет исчерпан: " if lvl == 100 else "⚠️ Почти исчерпан бюджет: ")
                                 + f"{self.CAT_NAMES.get(k, k)} ({money(spent[k])} из {money(lim)})")
        return "\n".join(lines) if lines else None

    def due_reminders(self) -> None:
        now = datetime.now(TZ)
        if now.hour < 9:
            return
        today = now.strftime("%Y-%m-%d")
        for uid in self.fb.keys("tgusers"):
            if not uid.isdigit() or self.fb.get(f"reports/{uid}/due") == today:
                continue
            try:
                if self.fb.get(f"blocked/uid/{uid}") is not None:
                    continue
                text = self.due_text(uid)
                self.fb.set(f"reports/{uid}/due", today)
                if text:
                    self.send(int(uid), "📅 Напоминание ZINDAGI\n\n" + text)
                    time.sleep(0.1)
            except Exception:
                log.exception("напоминания %s", uid)

    def evening_nudges(self) -> None:
        now = datetime.now(TZ)
        if not 20 <= now.hour < 22:
            return
        today = now.strftime("%Y-%m-%d")
        t0 = int(now.replace(hour=0, minute=0, second=0, microsecond=0).timestamp() * 1000)
        app = self.cfg.app_url if self.cfg.app_url.startswith("http") else self.WELCOME_URL
        for uid in self.fb.keys("tgusers"):
            if not uid.isdigit() or self.fb.get(f"reports/{uid}/eve") == today:
                continue
            try:
                if self.fb.get(f"blocked/uid/{uid}") is not None or self.read_section(uid, "notif") is False:
                    continue
                items = (self.read_section(uid, "expenses") or []) + (self.read_section(uid, "incomes") or [])
                self.fb.set(f"reports/{uid}/eve", today)
                if items and not any(isinstance(e, dict) and int(e.get("ts") or 0) >= t0 for e in items):
                    self.send(int(uid), "🌙 Сколько сегодня потратили? Запишите за пару секунд — и серия дней не прервётся 🔥",
                              kb([[("📱 Записать траты", "url:" + app)]]))
                    time.sleep(0.1)
            except Exception:
                log.exception("вечерний вопрос %s", uid)

    def due_loop(self) -> None:
        while True:
            try:
                self.due_reminders()
                self.evening_nudges()
            except Exception:
                log.exception("due_loop")
            time.sleep(900)

    def report_loop(self) -> None:
        while True:
            try:
                self.weekly_reports()
            except Exception:
                log.exception("report_loop")
            time.sleep(600)

    # --- AI через OpenRouter: приложение кладёт запрос в aireq/<uid>/<id>, ответ — в airesp/<uid>/<id> ---
    AI_SYSTEM = ("Ты — ZINDAGI AI, личный финансовый помощник в приложении. Валюта по умолчанию — сомони (с.). "
                 "Всегда отвечай на том языке, на котором написан или сказан последний вопрос пользователя (русский, таджикский, узбекский, английский и т. д.), дружелюбно и коротко: не больше 5 предложений, без списков, markdown и эмодзи — ответ будет озвучен. "
                 "Опирайся только на данные из блока «Данные пользователя», ничего не выдумывай: если данных не хватает — скажи об этом. "
                 "Давай конкретные расчёты и практичные советы. Ты не юрист и не финансовый консультант; не обещай доходность.")
    RECEIPT_PROMPT = ("На фото кассовый чек. Верни ТОЛЬКО JSON без пояснений: "
                      '{"amount": итоговая сумма числом, "currency": "TJS|RUB|USD|UZS", '
                      '"category": одно из food|transport|shopping|home|communication|technology|education|health|entertainment|other, '
                      '"note": краткое описание покупки до 40 символов}. Если это не чек или сумму не видно — {"amount": 0}.')

    TTS_VOICES = ("nova", "shimmer", "alloy", "onyx", "echo", "fable", "coral", "sage", "ash")

    def _or_headers(self) -> dict:
        key = os.environ.get("OPENROUTER_API_KEY", "").strip()
        if not key:
            raise RuntimeError("no_key")
        return {"Authorization": f"Bearer {key}", "Content-Type": "application/json",
                "HTTP-Referer": self.cfg.app_url or "https://zindagi.app", "X-Title": "ZINDAGI"}

    def llm(self, messages: list, model: str, max_tokens: int = 500, temperature: float = 0.4) -> str:
        key = os.environ.get("OPENROUTER_API_KEY", "").strip()
        if not key:
            raise RuntimeError("no_key")
        r = requests.post("https://openrouter.ai/api/v1/chat/completions", timeout=60,
                          headers={"Authorization": f"Bearer {key}", "Content-Type": "application/json",
                                   "HTTP-Referer": self.cfg.app_url or "https://zindagi.app", "X-Title": "ZINDAGI"},
                          json={"model": model, "messages": messages, "max_tokens": max_tokens, "temperature": temperature})
        r.raise_for_status()
        return str(r.json()["choices"][0]["message"]["content"] or "").strip()

    def ai_handle(self, uid: str, rid: str, req: dict) -> None:
        out: dict[str, Any] = {"ok": False, "err": "error"}
        try:
            now = time.time()
            prem = self.fb.get(f"premium/{uid}")
            if not (isinstance(prem, dict) and int(prem.get("until") or 0) > now * 1000):
                out = {"ok": False, "err": "Нужна активная подписка."}
            elif self.fb.get(f"blocked/uid/{uid}") is not None:
                out = {"ok": False, "err": "Доступ закрыт."}
            else:
                kind0 = req.get("kind")
                bucket = uid if kind0 in ("chat", "receipt") else f"{uid}:{kind0}"
                limit = {"stt": 80, "tts": 200}.get(kind0, 40)
                hist = [t for t in self._ai_hist.get(bucket, []) if now - t < 3600]
                if len(hist) >= limit:
                    out = {"ok": False, "err": "Слишком много запросов, попробуйте через час."}
                else:
                    hist.append(now)
                    self._ai_hist[bucket] = hist
                    model = os.environ.get("OPENROUTER_MODEL", "openai/gpt-4o-mini")
                    kind = req.get("kind")
                    if kind == "chat":
                        msgs = [{"role": "system", "content": self.AI_SYSTEM}]
                        for m in (req.get("hist") or [])[-8:]:
                            if isinstance(m, dict) and m.get("role") in ("user", "assistant"):
                                msgs.append({"role": m["role"], "content": str(m.get("content", ""))[:400]})
                        msgs.append({"role": "user", "content":
                                     f"Данные пользователя: {str(req.get('ctx', ''))[:1800]}\n\nВопрос: {str(req.get('q', ''))[:500]}"})
                        out = {"ok": True, "text": self.llm(msgs, model)[:1500]}
                    elif kind == "stt":
                        data = str(req.get("audio", ""))
                        if len(data) < 200:
                            raise ValueError("bad_audio")
                        r = requests.post("https://openrouter.ai/api/v1/audio/transcriptions", timeout=60,
                                          headers=self._or_headers(),
                                          json={"model": os.environ.get("OPENROUTER_STT_MODEL", "openai/whisper-large-v3"),
                                                "input_audio": {"data": data, "format": "wav"}})
                        r.raise_for_status()
                        text = str((r.json() or {}).get("text") or "").strip()
                        out = ({"ok": True, "text": text[:500]} if text
                               else {"ok": False, "err": "Не расслышал, повторите, пожалуйста."})
                    elif kind == "tts":
                        txt = str(req.get("text", "")).strip()[:600]
                        if not txt:
                            raise ValueError("empty")
                        voice = req.get("voice") if req.get("voice") in self.TTS_VOICES else "nova"
                        r = requests.post("https://openrouter.ai/api/v1/audio/speech", timeout=60,
                                          headers=self._or_headers(),
                                          json={"model": os.environ.get("OPENROUTER_TTS_MODEL", "openai/gpt-4o-mini-tts-2025-12-15"),
                                                "input": txt, "voice": voice, "response_format": "mp3",
                                                "instructions": "Speak naturally and warmly, like a friendly assistant. "
                                                                "Speak in the same language as the text, with a natural accent."})
                        r.raise_for_status()
                        out = {"ok": True, "audio": base64.b64encode(r.content).decode()}
                    elif kind == "receipt":
                        img = str(req.get("img", ""))
                        if not img.startswith("data:image/"):
                            raise ValueError("bad_image")
                        raw = self.llm([{"role": "user", "content": [
                            {"type": "text", "text": self.RECEIPT_PROMPT},
                            {"type": "image_url", "image_url": {"url": img}}]}],
                            os.environ.get("OPENROUTER_VISION_MODEL", model), max_tokens=200, temperature=0)
                        m = re.search(r"\{.*\}", raw, re.S)
                        d = json.loads(m.group(0)) if m else {}
                        amount = float(d.get("amount") or 0)
                        cat = d.get("category") if d.get("category") in self.CAT_NAMES else "other"
                        cur = d.get("currency") if d.get("currency") in ("TJS", "RUB", "USD", "UZS") else "TJS"
                        out = ({"ok": True, "amount": round(amount, 2), "category": cat, "currency": cur,
                                "note": str(d.get("note") or "")[:40]} if amount > 0
                               else {"ok": False, "err": "Не удалось прочитать чек. Сфотографируйте ближе и при хорошем свете."})
        except RuntimeError as e:
            out = {"ok": False, "err": "AI ещё не настроен администратором." if str(e) == "no_key" else "Ошибка AI."}
        except Exception:
            log.exception("ai_handle")
            out = {"ok": False, "err": "AI сейчас недоступен. Попробуйте позже."}
        try:
            self.fb.set(f"airesp/{uid}/{rid}", out)
        except Exception:
            log.exception("airesp")

    def ai_loop(self) -> None:
        while True:
            try:
                for uid in self.fb.keys("aireq"):
                    reqs = self.fb.get(f"aireq/{uid}")
                    if isinstance(reqs, dict):
                        for rid, r in reqs.items():
                            self.fb.delete(f"aireq/{uid}/{rid}")
                            if uid.isdigit() and isinstance(r, dict) and int(r.get("ts") or 0) > (time.time() - 120) * 1000:
                                threading.Thread(target=self.ai_handle, args=(uid, rid, r), daemon=True).start()
                    else:
                        self.fb.delete(f"aireq/{uid}")
            except Exception:
                log.exception("ai_loop")
            time.sleep(0.8)

    def run(self) -> None:
        me = self.tg.call("getMe")
        self.tg.call("deleteWebhook", drop_pending_updates=False)
        log.info("Бот входа запущен: @%s", (me or {}).get("username", "?"))
        threading.Thread(target=self.outbox_loop, daemon=True).start()
        threading.Thread(target=self.report_loop, daemon=True).start()
        threading.Thread(target=self.due_loop, daemon=True).start()
        self._ai_hist: dict[str, list[float]] = {}
        threading.Thread(target=self.ai_loop, daemon=True).start()
        if self.a:
            threading.Thread(target=self.support_loop, daemon=True).start()
            self.tg.call("setMyCommands", commands=[
                {"command": "support", "description": "Связаться со службой поддержки"},
                {"command": "cancel", "description": "Отменить заявку или закрыть диалог"}])
        offset: Optional[int] = None
        while True:
            try:
                for u in self.tg.get_updates(offset, 25):
                    offset = u["update_id"] + 1
                    try:
                        self.handle(u)
                    except Exception:
                        log.exception("Ошибка входа в обновлении %s", u.get("update_id"))
            except Exception as e:
                log.error("Цикл бота входа: %s", e)
                time.sleep(3)


# ════════════════════════════════════════════════════════════════════════
#  CARTOON 2.5D BOT — встроенный бот 2.5D-мультфильмов (numpy + OpenCV + ffmpeg)
#  Токен: CARTOON_BOT_TOKEN (или cartoon_bot_TOKEN). Админы: общий ADMIN_IDS.
#  Данные: CARTOON_DATA, иначе $DATA_DIR/cartoon_data (постоянная папка хостинга), иначе ./cartoon_data
# ════════════════════════════════════════════════════════════════════════
try:
    cv2.setNumThreads(1)
except Exception:
    pass

CLOG = logging.getLogger("cartoon")

BASE_DIR = os.path.dirname(os.path.abspath(__file__)) if "__file__" in globals() else os.getcwd()
CARTOON_DATA_DIR = (os.environ.get("CARTOON_DATA", "").strip()
                    or (os.path.join(os.environ["DATA_DIR"].strip(), "cartoon_data") if os.environ.get("DATA_DIR", "").strip() else "")
                    or os.path.join(BASE_DIR, "cartoon_data"))

# ════════════════════════════════════════════════════════════════════════
#  МАТЕМАТИКА
# ════════════════════════════════════════════════════════════════════════
F32 = np.float32


def v3(x, y=None, z=None):
    if y is None:
        return np.array(x, dtype=np.float64).reshape(3)
    return np.array([x, y, z], dtype=np.float64)


def normalize(v, eps=1e-9):
    v = np.asarray(v, dtype=np.float64)
    n = np.linalg.norm(v)
    return v / n if n > eps else v * 0.0


def rot_x(a):
    c, s = math.cos(a), math.sin(a)
    return np.array([[1, 0, 0], [0, c, -s], [0, s, c]], dtype=np.float64)


def rot_y(a):
    c, s = math.cos(a), math.sin(a)
    return np.array([[c, 0, s], [0, 1, 0], [-s, 0, c]], dtype=np.float64)


def rot_z(a):
    c, s = math.cos(a), math.sin(a)
    return np.array([[c, -s, 0], [s, c, 0], [0, 0, 1]], dtype=np.float64)


def euler_mat(rx=0.0, ry=0.0, rz=0.0):
    """Blender XYZ euler: R = Rz @ Ry @ Rx"""
    return rot_z(rz) @ rot_y(ry) @ rot_x(rx)


def axis_angle(axis, a):
    axis = normalize(axis)
    x, y, z = axis
    c, s = math.cos(a), math.sin(a)
    C = 1 - c
    return np.array([[c + x * x * C, x * y * C - z * s, x * z * C + y * s],
                     [y * x * C + z * s, c + y * y * C, y * z * C - x * s],
                     [z * x * C - y * s, z * y * C + x * s, c + z * z * C]], dtype=np.float64)


def rot_between(a, b):
    """Поворот, переводящий направление a в b."""
    a, b = normalize(a), normalize(b)
    c = float(np.dot(a, b))
    if c > 0.999999:
        return np.eye(3)
    if c < -0.999999:
        perp = normalize(np.cross(a, [1, 0, 0]) if abs(a[0]) < 0.9 else np.cross(a, [0, 1, 0]))
        return axis_angle(perp, math.pi)
    ax = np.cross(a, b)
    return axis_angle(ax, math.acos(max(-1.0, min(1.0, c))))


def lerp(a, b, t):
    return a + (b - a) * t


def clamp(x, lo=0.0, hi=1.0):
    return lo if x < lo else hi if x > hi else x


def smoothstep(e0, e1, x):
    t = clamp((x - e0) / (e1 - e0 + 1e-12))
    return t * t * (3 - 2 * t)


def ease(t, kind="inout"):
    t = clamp(t)
    if kind == "in":
        return t * t
    if kind == "out":
        return 1 - (1 - t) * (1 - t)
    if kind == "linear":
        return t
    return t * t * (3 - 2 * t)


def angle_lerp(a, b, t):
    d = (b - a + math.pi) % (2 * math.pi) - math.pi
    return a + d * t


def look_at_matrix(eye, target, up=(0, 0, 1)):
    """Возвращает (R, eye): строки R = right, up, -forward (камера смотрит вдоль -Z камеры)."""
    eye, target = v3(eye), v3(target)
    f = normalize(target - eye)
    if abs(f[2]) > 0.999:
        up = (0, 1, 0)
    r = normalize(np.cross(f, v3(up)))
    u = np.cross(r, f)
    return np.stack([r, u, -f]), eye


# ════════════════════════════════════════════════════════════════════════
#  МАТЕРИАЛЫ И МЕШИ
# ════════════════════════════════════════════════════════════════════════
class Material:
    __slots__ = ("name", "color", "emit", "emit_strength", "rough", "metal", "glass")

    def __init__(self, name="mat", color=(0.7, 0.7, 0.7), emit=None, emit_strength=0.0,
                 rough=0.7, metal=0.0, glass=False):
        self.name = name
        self.color = tuple(float(c) for c in color[:3])
        self.emit = tuple(float(c) for c in (emit if emit is not None else (0, 0, 0))[:3])
        self.emit_strength = float(emit_strength)
        self.rough = float(rough)
        self.metal = float(metal)
        self.glass = bool(glass)

    @property
    def glow(self):
        return self.emit_strength > 0.05 and max(self.emit) > 0.05


def compute_normals(V, F):
    V = np.asarray(V, dtype=np.float64)
    F = np.asarray(F, dtype=np.int64)
    if len(F) == 0:
        return np.zeros((len(V), 3), dtype=np.float32)
    a, b, c = V[F[:, 0]], V[F[:, 1]], V[F[:, 2]]
    fn = np.cross(b - a, c - a)  # площадь-взвешенные нормали
    N = np.zeros_like(V)
    for k in range(3):
        np.add.at(N, F[:, k], fn)
    ln = np.linalg.norm(N, axis=1, keepdims=True)
    ln[ln < 1e-12] = 1.0
    return (N / ln).astype(np.float32)


class Mesh:
    """Один объект с одним материалом. V — вершины, F — треугольники, N — нормали вершин."""

    def __init__(self, name, V, F, mat=None, N=None, cull=False, cast=True, tag=""):
        self.name = name
        self.V = np.asarray(V, dtype=np.float32).reshape(-1, 3)
        self.F = np.asarray(F, dtype=np.int32).reshape(-1, 3)
        self.mat = mat or Material(name)
        self.N = np.asarray(N, dtype=np.float32) if N is not None else compute_normals(self.V, self.F)
        self.cull = cull
        self.cast = cast
        self.tag = tag  # "ground", "solid", "car", "tree", ...

    def copy(self):
        m = Mesh(self.name, self.V.copy(), self.F.copy(), self.mat, self.N.copy(), self.cull, self.cast, self.tag)
        return m

    def bounds(self):
        return self.V.min(0).astype(np.float64), self.V.max(0).astype(np.float64)

    def transformed(self, R=None, t=None, s=None):
        V = self.V.astype(np.float64)
        N = self.N.astype(np.float64)
        if s is not None:
            V = V * np.asarray(s, dtype=np.float64)
        if R is not None:
            V = V @ np.asarray(R).T
            N = N @ np.asarray(R).T
        if t is not None:
            V = V + np.asarray(t, dtype=np.float64)
        m = Mesh(self.name, V, self.F, self.mat, N, self.cull, self.cast, self.tag)
        return m


def _fix_winding(V, F):
    """Для выпуклых примитивов: развернуть треугольники так, чтобы нормали смотрели наружу."""
    V = np.asarray(V, dtype=np.float64)
    F = np.array(F, dtype=np.int32)
    c = V.mean(0)
    a, b, d = V[F[:, 0]], V[F[:, 1]], V[F[:, 2]]
    fn = np.cross(b - a, d - a)
    cen = (a + b + d) / 3.0
    flip = np.einsum("ij,ij->i", fn, cen - c) < 0
    F[flip] = F[flip][:, ::-1]
    return F


def make_box(dims, center=(0, 0, 0)):
    dx, dy, dz = [d / 2 for d in dims]
    cx, cy, cz = center
    corners = np.array([[-1, -1, -1], [1, -1, -1], [1, 1, -1], [-1, 1, -1],
                        [-1, -1, 1], [1, -1, 1], [1, 1, 1], [-1, 1, 1]], dtype=np.float64)
    faces = [(0, 3, 2, 1), (4, 5, 6, 7), (0, 1, 5, 4), (2, 3, 7, 6), (1, 2, 6, 5), (3, 0, 4, 7)]
    V, F, N = [], [], []
    normals = [(0, 0, -1), (0, 0, 1), (0, -1, 0), (0, 1, 0), (1, 0, 0), (-1, 0, 0)]
    for fi, q in enumerate(faces):
        base = len(V)
        for k in q:
            V.append(corners[k] * [dx, dy, dz] + [cx, cy, cz])
            N.append(normals[fi])
        F += [(base, base + 1, base + 2), (base, base + 2, base + 3)]
    return np.array(V), np.array(F, dtype=np.int32), np.array(N, dtype=np.float32)


def make_cylinder(radius, depth, n=16, caps=True):
    """Ось Z, центр в нуле. Гладкие бока, плоские крышки."""
    ang = np.linspace(0, 2 * math.pi, n, endpoint=False)
    cs, sn = np.cos(ang), np.sin(ang)
    h = depth / 2
    V, N, F = [], [], []
    for i in range(n):
        V.append((radius * cs[i], radius * sn[i], -h)); N.append((cs[i], sn[i], 0))
    for i in range(n):
        V.append((radius * cs[i], radius * sn[i], h)); N.append((cs[i], sn[i], 0))
    for i in range(n):
        j = (i + 1) % n
        F += [(i, j, n + j), (i, n + j, n + i)]
    if caps:
        for z, nz in ((-h, -1), (h, 1)):
            base = len(V)
            V.append((0, 0, z)); N.append((0, 0, nz))
            for i in range(n):
                V.append((radius * cs[i], radius * sn[i], z)); N.append((0, 0, nz))
            for i in range(n):
                j = (i + 1) % n
                F.append((base, base + 1 + i, base + 1 + j) if nz > 0 else (base, base + 1 + j, base + 1 + i))
    V = np.array(V); F = _fix_winding(V, F)
    return V, F, np.array(N, dtype=np.float32)


def make_sphere(seg=16, rings=10):
    V, F = [], []
    for r in range(rings + 1):
        th = math.pi * r / rings
        for s in range(seg):
            ph = 2 * math.pi * s / seg
            V.append((math.sin(th) * math.cos(ph), math.sin(th) * math.sin(ph), math.cos(th)))
    for r in range(rings):
        for s in range(seg):
            a = r * seg + s; b = r * seg + (s + 1) % seg
            c = (r + 1) * seg + s; d = (r + 1) * seg + (s + 1) % seg
            F += [(a, c, d), (a, d, b)]
    V = np.array(V); F = _fix_winding(V, F)
    return V, F, V.astype(np.float32)


def merge_meshes(meshes, name="merged"):
    Vs, Fs, Ns, off = [], [], [], 0
    for m in meshes:
        Vs.append(m.V); Fs.append(m.F + off); Ns.append(m.N); off += len(m.V)
    return Mesh(name, np.concatenate(Vs), np.concatenate(Fs), meshes[0].mat, np.concatenate(Ns))


# ════════════════════════════════════════════════════════════════════════
#  ФАЙЛЫ: безопасная распаковка, GLB, OBJ
# ════════════════════════════════════════════════════════════════════════
def safe_unzip(zip_path, dest, max_files=4000, max_total=800 * 1024 * 1024):
    """Распаковка без zip-slip; возвращает список файлов."""
    os.makedirs(dest, exist_ok=True)
    out, total = [], 0
    dest_real = os.path.realpath(dest)
    with zipfile.ZipFile(zip_path) as z:
        infos = z.infolist()
        if len(infos) > max_files:
            raise ValueError("В архиве слишком много файлов")
        for info in infos:
            if info.is_dir():
                continue
            total += info.file_size
            if total > max_total:
                raise ValueError("Архив слишком большой после распаковки")
            name = info.filename.replace("\\", "/")
            target = os.path.realpath(os.path.join(dest, name))
            if not (target == dest_real or target.startswith(dest_real + os.sep)):
                continue  # zip-slip
            os.makedirs(os.path.dirname(target), exist_ok=True)
            with z.open(info) as src, open(target, "wb") as dst:
                shutil.copyfileobj(src, dst)
            out.append(target)
    return out


_GLB_DT = {5126: "<f4", 5125: "<u4", 5123: "<u2", 5121: "u1", 5122: "<i2", 5120: "i1"}
_GLB_NC = {"SCALAR": 1, "VEC2": 2, "VEC3": 3, "VEC4": 4, "MAT4": 16}


def load_glb(path):
    """Читает ВСЕ меши GLB/GLTF (даже те, на которые не ссылаются узлы) → list[Mesh]."""
    with open(path, "rb") as f:
        data = f.read()
    binbuf = None
    if data[:4] == b"glTF":
        clen, ctype = struct.unpack("<II", data[12:20])
        j = json.loads(data[20:20 + clen].decode("utf-8"))
        off = 20 + clen
        while off + 8 <= len(data):
            bl, bt = struct.unpack("<II", data[off:off + 8])
            if bt == 0x004E4942:
                binbuf = data[off + 8: off + 8 + bl]
                break
            off += 8 + bl
    else:
        j = json.loads(data.decode("utf-8"))
        uri = j["buffers"][0].get("uri", "")
        if uri.startswith("data:"):
            import base64
            binbuf = base64.b64decode(uri.split(",", 1)[1])
        else:
            with open(os.path.join(os.path.dirname(path), uri), "rb") as f:
                binbuf = f.read()

    def acc(i):
        a = j["accessors"][i]
        bv = j["bufferViews"][a["bufferView"]]
        nc = _GLB_NC[a["type"]]
        dt = np.dtype(_GLB_DT[a["componentType"]])
        off = bv.get("byteOffset", 0) + a.get("byteOffset", 0)
        stride = bv.get("byteStride")
        if stride and stride != dt.itemsize * nc:
            raw = np.frombuffer(binbuf, dtype=np.uint8, count=stride * a["count"], offset=off)
            raw = raw.reshape(a["count"], stride)[:, :dt.itemsize * nc].copy()
            return raw.view(dt).reshape(a["count"], nc)
        return np.frombuffer(binbuf, dtype=dt, count=a["count"] * nc, offset=off).reshape(a["count"], nc)

    mats = []
    for m in j.get("materials", []):
        pbr = m.get("pbrMetallicRoughness", {})
        col = pbr.get("baseColorFactor", [0.8, 0.8, 0.8, 1])
        em = m.get("emissiveFactor", [0, 0, 0])
        es = 1.0 if max(em) > 0.01 else 0.0
        mats.append(Material(m.get("name") or "mat", col[:3], emit=em, emit_strength=es,
                             rough=pbr.get("roughnessFactor", 0.7), metal=pbr.get("metallicFactor", 0.0)))
    # узлы: если у меша есть узел с трансформом — применим
    node_tf = {}
    for n in j.get("nodes", []):
        if "mesh" in n:
            M = np.eye(4)
            if "matrix" in n:
                M = np.array(n["matrix"], dtype=np.float64).reshape(4, 4).T
            else:
                if "scale" in n:
                    M = M @ np.diag(list(n["scale"]) + [1])
                if "rotation" in n:
                    x, y, z, w = n["rotation"]
                    R = np.array([[1 - 2 * (y * y + z * z), 2 * (x * y - z * w), 2 * (x * z + y * w)],
                                  [2 * (x * y + z * w), 1 - 2 * (x * x + z * z), 2 * (y * z - x * w)],
                                  [2 * (x * z - y * w), 2 * (y * z + x * w), 1 - 2 * (x * x + y * y)]])
                    M4 = np.eye(4); M4[:3, :3] = R; M = M4 @ M
                if "translation" in n:
                    M4 = np.eye(4); M4[:3, 3] = n["translation"]; M = M4 @ M
            node_tf.setdefault(n["mesh"], M)
    meshes = []
    for mi, m in enumerate(j.get("meshes", [])):
        for pi, pr in enumerate(m.get("primitives", [])):
            if pr.get("mode", 4) != 4 or "POSITION" not in pr["attributes"]:
                continue
            P = acc(pr["attributes"]["POSITION"]).astype(np.float64)
            if "indices" in pr:
                I = acc(pr["indices"]).ravel().astype(np.int64)
            else:
                I = np.arange(len(P))
            F = I[: len(I) // 3 * 3].reshape(-1, 3)
            M = node_tf.get(mi)
            if M is not None and not np.allclose(M, np.eye(4)):
                P = P @ M[:3, :3].T + M[:3, 3]
            mat = mats[pr["material"]] if pr.get("material") is not None and pr["material"] < len(mats) else Material("default")
            N = acc(pr["attributes"]["NORMAL"]).astype(np.float32) if "NORMAL" in pr["attributes"] else None
            nm = m.get("name") or f"mesh{mi}"
            if pi:
                nm += f"_p{pi}"
            meshes.append(Mesh(nm, P, F, Material(nm, mat.color, mat.emit, mat.emit_strength, mat.rough, mat.metal), N))
    return meshes


_NAME_COLORS = [
    (r"hair|brow|lash", (0.07, 0.065, 0.065)),
    (r"eye.?white|sclera", (0.97, 0.96, 0.94)),
    (r"iris", (0.36, 0.57, 0.80)),
    (r"pupil", (0.02, 0.02, 0.025)),
    (r"glint", (1, 1, 1)),
    (r"lip", (0.55, 0.28, 0.27)),
    (r"face|jaw|neck|ear|hand|finger|nose|skin", (0.80, 0.57, 0.45)),
    (r"shirt|collar", (0.92, 0.925, 0.93)),
    (r"tie|knot", (0.36, 0.57, 0.80)),
    (r"shoe|boot", (0.09, 0.09, 0.10)),
    (r"jacket|sleeve|shoulder|elbow|trouser|pant|leg|thigh", (0.17, 0.18, 0.20)),
    (r"waist|vest|lapel", (0.14, 0.145, 0.17)),
    (r"button|crease", (0.33, 0.34, 0.36)),
]


def auto_color(name):
    n = name.lower()
    for pat, col in _NAME_COLORS:
        if re.search(pat, n):
            return col
    return (0.6, 0.6, 0.65)


def load_obj(path):
    """OBJ с группами o/g → list[Mesh]. MTL (если есть рядом) читается, иначе цвета по имени части."""
    mtl_cols = {}
    folder = os.path.dirname(path)
    cur_mtl = None
    verts, objs, order = [], {}, []
    cur = "mesh0"
    objs[cur] = {"F": [], "mtl": None}
    order.append(cur)
    with open(path, "r", errors="ignore") as f:
        for line in f:
            if not line or line[0] == "#":
                continue
            p = line.split()
            if not p:
                continue
            k = p[0]
            if k == "mtllib" and len(p) > 1:
                mp = os.path.join(folder, p[1])
                if os.path.exists(mp):
                    cm = None
                    for ml in open(mp, "r", errors="ignore"):
                        q = ml.split()
                        if not q:
                            continue
                        if q[0] == "newmtl":
                            cm = q[1]
                        elif q[0] == "Kd" and cm:
                            mtl_cols[cm] = tuple(float(x) for x in q[1:4])
            elif k == "v":
                verts.append((float(p[1]), float(p[2]), float(p[3])))
            elif k in ("o", "g"):
                cur = " ".join(p[1:]) or "mesh"
                if cur not in objs:
                    objs[cur] = {"F": [], "mtl": None}
                    order.append(cur)
            elif k == "usemtl":
                objs[cur]["mtl"] = p[1] if len(p) > 1 else None
            elif k == "f":
                idx = []
                for t in p[1:]:
                    i = int(t.split("/")[0])
                    idx.append(i - 1 if i > 0 else len(verts) + i)
                for q in range(1, len(idx) - 1):
                    objs[cur]["F"].append((idx[0], idx[q], idx[q + 1]))
    V = np.array(verts, dtype=np.float64)
    out = []
    for nm in order:
        F = np.array(objs[nm]["F"], dtype=np.int64)
        if len(F) == 0:
            continue
        used, inv = np.unique(F.ravel(), return_inverse=True)
        col = mtl_cols.get(objs[nm]["mtl"]) if objs[nm]["mtl"] else None
        if col is None or len(mtl_cols) <= 1:
            col = auto_color(nm)
        out.append(Mesh(nm, V[used], inv.reshape(-1, 3), Material(nm, col)))
    return out


def load_model_file(path):
    ext = os.path.splitext(path)[1].lower()
    if ext in (".glb", ".gltf"):
        return load_glb(path)
    if ext == ".obj":
        return load_obj(path)
    raise ValueError("Формат модели не поддерживается: " + ext)

# ════════════════════════════════════════════════════════════════════════
#  SCENE EDITOR — сцены: улицы, дома, комнаты; чтение Blender-скриптов БЕЗ Blender
# ════════════════════════════════════════════════════════════════════════
_DECOR_WORDS = ("window", "sill", "frame", "glass", "sign", "stripe", "line", "cornice", "arm", "crown",
                "hub", "tire", "light", "bumper", "windshield", "side window", "rear glass", "shopfront")


class Scene:
    """Статичная часть мира: меши, коллайдеры, свет, камера по умолчанию."""

    def __init__(self, name="scene", kind="custom"):
        self.name = name
        self.kind = kind
        self.meshes = []
        self.colliders = []   # [(name, min, max)]
        self.walkables = []   # [(min, max)] поверхности, по которым ходят
        self.lamps = []       # [{"pos":..,"color":..,"power":..}]
        self.camera = None    # {"ortho":bool,"scale":float,"pos":..,"target":..,"fov":..}
        self.sun_dir = None   # направление ОТ солнца (куда светит)
        self.indoor = False
        self.walk_rect = None
        self.spawn = [(-1.5, -2.0), (1.5, 2.0)]
        self.world_color = None

    # ---- индексирование ----
    def finalize(self):
        if not self.meshes:
            raise ValueError("Сцена пуста")
        groups = {}
        for m in self.meshes:
            lo, hi = m.bounds()
            key = m.name.split(" | ")[0] if " | " in m.name else None
            if key:
                g = groups.setdefault(key, [lo.copy(), hi.copy()])
                g[0] = np.minimum(g[0], lo); g[1] = np.maximum(g[1], hi)
                continue
            dz = hi[2] - lo[2]
            nm = m.name.lower()
            if m.tag == "ground" or (dz <= 0.8 and hi[2] <= 0.6 and (hi[0] - lo[0]) * (hi[1] - lo[1]) >= 0.3 and dz >= 0.06):
                if m.tag != "decal":
                    self.walkables.append((lo, hi))
                continue
            if dz < 0.6 or lo[2] > 1.4 or any(w in nm for w in _DECOR_WORDS):
                continue
            if m.tag == "nocollide":
                continue
            self.colliders.append((m.name, lo, hi))
        for key, (lo, hi) in groups.items():
            if hi[2] - lo[2] >= 0.6 and lo[2] < 1.4:
                self.colliders.append((key, lo, hi))
        allv = np.concatenate([m.V for m in self.meshes])
        lo, hi = allv.min(0), allv.max(0)
        self.bounds = (lo.astype(np.float64), hi.astype(np.float64))
        if self.walk_rect is None:
            self.walk_rect = (max(lo[0] * 0.55, -7), min(hi[0] * 0.55, 7), max(lo[1] * 0.8, -20), min(hi[1] * 0.8, 20))
        return self

    def ground_height(self, x, y):
        h = 0.0
        found = False
        for lo, hi in self.walkables:
            if lo[0] <= x <= hi[0] and lo[1] <= y <= hi[1]:
                if not found or hi[2] > h:
                    h = float(hi[2]); found = True
        if not found and self.walkables:
            h = float(min(w[1][2] for w in self.walkables))
        return h

    def blocked(self, x, y, r=0.35, z=0.5):
        """Есть ли коллайдер в точке (кроме того, на чём стоят)?"""
        for _, lo, hi in self.colliders:
            if lo[0] - r < x < hi[0] + r and lo[1] - r < y < hi[1] + r and lo[2] < z + 1.5 and hi[2] > z:
                return True
        return False

    def ray_blocked(self, p0, p1, ignore_pt=None, shrink=0.0):
        """Пересекает ли отрезок p0→p1 крупный коллайдер высотой > 2 м (стены, дома)."""
        p0, p1 = v3(p0), v3(p1)
        d = p1 - p0
        for _, lo, hi in self.colliders:
            if hi[2] - lo[2] < 1.2:
                continue
            lo2, hi2 = lo + shrink, hi - shrink
            if ignore_pt is not None:
                ip = v3(ignore_pt)
                if np.all(ip > lo2 - 0.3) and np.all(ip < hi2 + 0.3):
                    continue
            tmin, tmax = 0.0, 1.0
            ok = True
            for a in range(3):
                if abs(d[a]) < 1e-9:
                    if p0[a] < lo2[a] or p0[a] > hi2[a]:
                        ok = False; break
                else:
                    t1, t2 = (lo2[a] - p0[a]) / d[a], (hi2[a] - p0[a]) / d[a]
                    if t1 > t2:
                        t1, t2 = t2, t1
                    tmin, tmax = max(tmin, t1), min(tmax, t2)
                    if tmin > tmax:
                        ok = False; break
            if ok:
                return True
        return False


class SceneBuilder:
    def __init__(self, name, kind="custom"):
        self.scene = Scene(name, kind)
        self._mats = {}

    def mat(self, name, color, emit=None, estr=0.0, rough=0.75, metal=0.0, glass=False):
        key = (name, tuple(color), tuple(emit) if emit else None, estr)
        if key not in self._mats:
            self._mats[key] = Material(name, color, emit, estr, rough, metal, glass)
        return self._mats[key]

    def _add(self, m):
        self.scene.meshes.append(m)
        return m

    def box(self, name, center, dims, mat, tag="", cast=True):
        V, F, N = make_box(dims, center)
        return self._add(Mesh(name, V, F, mat, N, cull=True, cast=cast, tag=tag))

    def cyl(self, name, center, radius, depth, mat, rot=(0, 0, 0), n=16, tag="", cast=True):
        V, F, N = make_cylinder(radius, depth, n)
        R = euler_mat(*rot)
        V = V @ R.T + np.asarray(center); N = N @ R.T
        return self._add(Mesh(name, V, F, mat, N, cull=True, cast=cast, tag=tag))

    def sphere(self, name, center, scale, mat, seg=14, rings=9, tag="", cast=True):
        V, F, N = make_sphere(seg, rings)
        sc = np.asarray(scale, dtype=np.float64)
        N = N / sc; N = N / np.linalg.norm(N, axis=1, keepdims=True)
        V = V * sc + np.asarray(center)
        return self._add(Mesh(name, V, F, mat, N, cull=True, cast=cast, tag=tag))

    def lamp(self, pos, color=(1.0, 0.72, 0.4), power=1.0):
        self.scene.lamps.append({"pos": v3(pos), "color": np.array(color, dtype=np.float64), "power": float(power)})

    def done(self):
        return self.scene.finalize()


# ──────────────────────────── Blender-скрипт без Blender ────────────────────────────
class _Capture:
    """Записывает всё, что скрипт присваивает (scene.render.resolution_x = ...)."""

    def __init__(self, path, store):
        object.__setattr__(self, "_path", path)
        object.__setattr__(self, "_store", store)

    def __getattr__(self, k):
        if k.startswith("_"):
            raise AttributeError(k)
        return _Capture(self._path + "." + k, self._store)

    def __setattr__(self, k, v):
        self._store[self._path + "." + k] = v

    def __call__(self, *a, **k):
        return _Capture(self._path + "()", self._store)

    def __iter__(self):
        return iter(())

    def __getitem__(self, k):
        return _Capture(self._path + "[]", self._store)

    def __setitem__(self, k, v):
        pass

    def __bool__(self):
        return True


class _Vec:
    def __init__(self, *a):
        if len(a) == 1:
            a = tuple(a[0])
        self.v = [float(x) for x in a]

    def __iter__(self): return iter(self.v)
    def __len__(self): return len(self.v)
    def __getitem__(self, i): return self.v[i]
    def __setitem__(self, i, x): self.v[i] = float(x)
    def __add__(self, o): return _Vec([a + b for a, b in zip(self.v, _Vec(o).v)])
    __radd__ = __add__
    def __sub__(self, o): return _Vec([a - b for a, b in zip(self.v, _Vec(o).v)])
    def __rsub__(self, o): return _Vec([b - a for a, b in zip(self.v, _Vec(o).v)])
    def __mul__(self, k): return _Vec([a * k for a in self.v])
    __rmul__ = __mul__
    def __truediv__(self, k): return _Vec([a / k for a in self.v])
    def __neg__(self): return _Vec([-a for a in self.v])
    x = property(lambda s: s.v[0]); y = property(lambda s: s.v[1]); z = property(lambda s: s.v[2])
    length = property(lambda s: math.sqrt(sum(a * a for a in s.v)))

    def normalized(self):
        l = self.length or 1.0
        return _Vec([a / l for a in self.v])

    def to_track_quat(self, *a):
        return _LookRot(list(self.v))

    def copy(self): return _Vec(self.v)


class _LookRot:
    def __init__(self, d): self.dir = d
    def to_euler(self, *a): return self


class _Mod:
    def __init__(self, kind): self.kind = kind; self.width = 0.0; self.segments = 1


class _Mods:
    def __init__(self): self.items = []

    def new(self, name="", type=None):
        m = _Mod(type); self.items.append(m); return m


class _Data:
    def __init__(self):
        self.materials = []
        self.type = "PERSP"
        self.ortho_scale = 6.0
        self.lens = 50.0
        self.energy = 1.0
        self.size = 1.0
        self.shape = ""
        self.color = (1, 1, 1)
        self.type_light = "POINT"


class _Obj:
    def __init__(self, kind, **kw):
        object.__setattr__(self, "_d", {"kind": kind, "name": kind, "location": _Vec(kw.pop("location", (0, 0, 0))),
                                        "rotation_euler": (0, 0, 0), "scale": (1, 1, 1), "dimensions": None,
                                        "data": _Data(), "modifiers": _Mods(), "params": kw})

    def __getattr__(self, k):
        d = object.__getattribute__(self, "_d")
        if k in d:
            return d[k]
        if k.startswith("_"):
            raise AttributeError(k)
        return _Capture("obj." + k, {})

    def __setattr__(self, k, v):
        d = object.__getattribute__(self, "_d")
        d[k] = _Vec(v) if k == "location" and not isinstance(v, _Vec) else v


class _Ops:
    def __init__(self, st): self._st = st

    def __getattr__(self, k):
        if k.startswith("_"):
            raise AttributeError(k)
        st = self._st
        if k in ("select_all", "delete", "transform_apply", "shade_smooth", "shade_flat", "mode_set"):
            return lambda *a, **kw: st.tick()
        if k.startswith("primitive_") and k.endswith("_add"):
            kind = k[len("primitive_"):-len("_add")]
            def make(**kw):
                st.tick()
                o = _Obj(kind, **kw)
                if "location" in kw:
                    o.location = kw["location"]
                if "rotation" in kw:
                    o.rotation_euler = tuple(kw["rotation"])
                st.objs.append(o); st.active = o
                return {"FINISHED"}
            return make
        if k == "camera_add" or k == "light_add":
            def make2(**kw):
                st.tick()
                o = _Obj("camera" if k == "camera_add" else "light", **kw)
                o.location = kw.get("location", (0, 0, 0))
                if "type" in kw:
                    o.data.type_light = kw["type"]
                if "rotation" in kw:
                    o.rotation_euler = tuple(kw["rotation"])
                st.objs.append(o); st.active = o
                return {"FINISHED"}
            return make2
        return _Capture("ops." + k, {})


class _OpsNS:
    def __init__(self, st):
        self.object = _Ops(st); self.mesh = _Ops(st); self.wm = _Capture("wm", {})
        self.view3d = _Capture("view3d", {}); self.scene = _Capture("scene", {})


class _MatNode:
    def __init__(self, m): self._m = m
    def __getattr__(self, k):
        if k == "inputs":
            return _MatInputs(self._m)
        raise AttributeError(k)


class _MatInput:
    def __init__(self, m, k): object.__setattr__(self, "_m", m); object.__setattr__(self, "_k", k)

    def __setattr__(self, name, v):
        if name != "default_value":
            return
        m, k = self._m, self._k
        try:
            if k == "Base Color":
                m.color = tuple(float(c) for c in v[:3])
            elif k in ("Emission Color", "Emission"):
                m.emit = tuple(float(c) for c in v[:3])
            elif k == "Emission Strength":
                m.emit_strength = float(v)
            elif k == "Roughness":
                m.rough = float(v)
            elif k == "Metallic":
                m.metal = float(v)
            elif k in ("Alpha", "Transmission", "Transmission Weight"):
                pass
        except Exception:
            pass


class _MatInputs:
    def __init__(self, m): self._m = m
    def __getitem__(self, k): return _MatInput(self._m, k)


class _NodeColl:
    def __init__(self, m): self._m = m
    def get(self, name): return _MatNode(self._m)
    def __getitem__(self, name): return _MatNode(self._m)


class _NodeTree:
    def __init__(self, m): self.nodes = _NodeColl(m)


class _ShimMaterial:
    def __init__(self, name):
        object.__setattr__(self, "name", name)
        object.__setattr__(self, "color", (0.8, 0.8, 0.8))
        object.__setattr__(self, "emit", (0, 0, 0))
        object.__setattr__(self, "emit_strength", 0.0)
        object.__setattr__(self, "rough", 0.7)
        object.__setattr__(self, "metal", 0.0)
        object.__setattr__(self, "use_nodes", False)
        object.__setattr__(self, "node_tree", _NodeTree(self))

    def __setattr__(self, k, v):
        object.__setattr__(self, k, v)
        if k == "diffuse_color" and v is not None:
            object.__setattr__(self, "color", tuple(float(c) for c in v[:3]))


class _MatColl:
    def __init__(self, st): self.st = st
    def new(self, name="mat"):
        m = _ShimMaterial(name); self.st.mats.append(m); return m
    def __iter__(self): return iter(self.st.mats)


class _ShimState:
    BUDGET = 400000

    def __init__(self):
        self.objs, self.mats, self.active, self.camera = [], [], None, None
        self.store = {}
        self.ops_count = 0
        self.iters = 0

    def tick(self):
        self.ops_count += 1
        if self.ops_count > 60000:
            raise RuntimeError("Скрипт делает слишком много операций")


class _SafeBuiltins:
    pass


def _validate_script(tree):
    allowed_imports = {"bpy", "math", "os", "mathutils", "random", "bmesh"}
    banned_names = {"eval", "exec", "compile", "open", "__import__", "getattr", "setattr", "delattr", "globals",
                    "locals", "vars", "dir", "input", "breakpoint", "exit", "quit", "help", "memoryview", "type",
                    "object", "super", "classmethod", "staticmethod", "property"}
    for node in ast.walk(tree):
        if isinstance(node, (ast.ClassDef, ast.Global, ast.Nonlocal, ast.With, ast.AsyncFunctionDef, ast.AsyncFor,
                             ast.AsyncWith, ast.Await, ast.Yield, ast.YieldFrom, ast.Delete, ast.While, ast.Try,
                             ast.Raise)):
            raise ValueError("Недопустимая конструкция в скрипте: " + type(node).__name__)
        if isinstance(node, ast.Import):
            for a in node.names:
                if a.name.split(".")[0] not in allowed_imports:
                    raise ValueError("Запрещённый import: " + a.name)
        if isinstance(node, ast.ImportFrom):
            if (node.module or "").split(".")[0] not in allowed_imports:
                raise ValueError("Запрещённый import: " + str(node.module))
        if isinstance(node, ast.Attribute) and node.attr.startswith("_"):
            raise ValueError("Запрещённый атрибут: " + node.attr)
        if isinstance(node, ast.Name) and (node.id in banned_names or (node.id.startswith("__") and node.id != "__file__")):
            raise ValueError("Запрещённое имя: " + node.id)
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Pow):
            if not (isinstance(node.right, ast.Constant) and isinstance(node.right.value, (int, float)) and abs(node.right.value) <= 6):
                raise ValueError("Запрещённая степень")


def read_blender_script(path, name=None):
    """Читает Blender-скрипт-генератор сцены БЕЗ Blender: безопасный AST-фильтр + подставной bpy."""
    src = open(path, "r", encoding="utf-8", errors="ignore").read()
    tree = ast.parse(src)
    _validate_script(tree)
    st = _ShimState()
    bpy = type("bpy", (), {})()
    bpy.ops = _OpsNS(st)
    bpy.data = type("D", (), {})()
    bpy.data.materials = _MatColl(st)
    for k in ("curves", "meshes", "cameras", "lights", "objects", "collections", "images", "worlds"):
        setattr(bpy.data, k, _Capture("data." + k, st.store))
    scene = type("S", (), {})()
    scene.render = _Capture("render", st.store)
    scene.eevee = _Capture("eevee", st.store)
    scene.cycles = _Capture("cycles", st.store)
    scene.world = _Capture("world", st.store)
    scene.view_settings = _Capture("view", st.store)
    scene.frame_start = 1; scene.frame_end = 250

    def _set_cam(self_, v):
        st.camera = v
    ctx = type("C", (), {})()
    ctx.scene = scene
    ctx.screen = type("Sc", (), {"areas": []})()
    ctx.view_layer = _Capture("vl", st.store)
    ctx.collection = _Capture("col", st.store)
    ctx.window = _Capture("win", st.store)

    class SceneProxy:
        def __getattr__(s_, k):
            if k.startswith("_"):
                raise AttributeError(k)
            return getattr(scene, k)

        def __setattr__(s_, k, v):
            if k == "camera":
                st.camera = v
            else:
                setattr(scene, k, v)
    ctx_proxy = type("Ctx", (), {})()
    ctx_proxy.scene = SceneProxy()
    ctx_proxy.screen = ctx.screen
    ctx_proxy.view_layer = ctx.view_layer
    ctx_proxy.collection = ctx.collection
    ctx_proxy.window = ctx.window
    # context.object — динамически
    class Context:
        scene = ctx_proxy.scene
        screen = ctx.screen
        view_layer = ctx.view_layer
        collection = ctx.collection
        window = ctx.window

        @property
        def object(self_):
            return st.active
        active_object = object
        selected_objects = []
    bpy.context = Context()

    def safe_range(*a):
        r = range(*[int(x) for x in a])
        if len(r) > 100000:
            raise RuntimeError("Слишком длинный цикл")
        for x in r:
            st.iters += 1
            if st.iters > 1500000:
                raise RuntimeError("Слишком много итераций")
            yield x

    def safe_import(nm, globals=None, locals=None, fromlist=(), level=0):
        base = nm.split(".")[0]
        if base == "bpy":
            return bpy
        if base == "math":
            return math
        if base == "os":
            return _OsStub()
        if base == "mathutils":
            return type("mu", (), {"Vector": _Vec, "Matrix": _Capture("Matrix", {}), "Euler": _Capture("Euler", {}),
                                   "Quaternion": _Capture("Quat", {})})()
        if base == "random":
            return random
        return _Capture(base, {})

    builtins_ = {"range": safe_range, "len": len, "int": int, "float": float, "str": str, "abs": abs, "min": min,
                 "max": max, "sum": sum, "enumerate": enumerate, "zip": zip, "list": list, "tuple": tuple,
                 "dict": dict, "set": set, "round": round, "print": lambda *a, **k: None, "sorted": sorted,
                 "reversed": reversed, "bool": bool, "any": any, "all": all, "isinstance": isinstance,
                 "True": True, "False": False, "None": None, "__import__": safe_import, "map": map, "filter": filter,
                 "divmod": divmod, "pow": pow}
    g = {"__builtins__": builtins_, "__file__": os.path.abspath(path), "__name__": "__main__"}
    exec(compile(tree, "<blender_script>", "exec", dont_inherit=True), g, g)

    # ---------- перевод в Scene ----------
    sb = SceneBuilder(name or os.path.splitext(os.path.basename(path))[0], "custom")
    mat_cache = {}

    def tomat(sm):
        key = id(sm)
        if key not in mat_cache:
            glass = bool(re.search(r"glass|window|windshield", sm.name, re.I)) and sm.emit_strength < 0.5
            mat_cache[key] = sb.mat(sm.name, sm.color, sm.emit, sm.emit_strength, sm.rough, sm.metal, glass)
        return mat_cache[key]

    cam_obj, sun_dir = None, None
    lights = []
    for o in st.objs:
        d = o._d
        kind = d["kind"]
        loc = np.array(list(d["location"]), dtype=np.float64)
        sm = d["data"].materials[0] if d["data"].materials else None
        mat = tomat(sm) if sm is not None else sb.mat("default", (0.7, 0.7, 0.7))
        p = d["params"]
        rot = tuple(float(x) for x in (d["rotation_euler"] if isinstance(d["rotation_euler"], (tuple, list)) else (0, 0, 0)))
        nm = str(d["name"])
        sc = d["scale"]
        sc = tuple(float(x) for x in sc) if isinstance(sc, (tuple, list, _Vec)) else (1.0, 1.0, 1.0)
        tag = "ground" if re.search(r"ground|floor|road|asphalt|sidewalk|grass", nm, re.I) else ""
        if re.search(r"stripe|dashed|line|marking|crossing", nm, re.I):
            tag = "decal"
        if kind == "cube":
            if d["dimensions"] is not None:
                dims = [float(x) for x in d["dimensions"]]
            else:
                size = float(p.get("size", 2.0))
                dims = [size * s for s in sc]
            sb.box(nm, loc, dims, mat, tag)
        elif kind == "plane":
            size = float(p.get("size", 2.0))
            dims = [size * sc[0], size * sc[1], 0.02]
            sb.box(nm, loc, dims, mat, tag or "ground")
        elif kind in ("cylinder", "cone", "circle"):
            r = float(p.get("radius", p.get("radius1", 1.0))) * max(sc[0], sc[1])
            dp = float(p.get("depth", 2.0)) * sc[2]
            n = max(6, min(48, int(p.get("vertices", 16))))
            if kind == "cone":
                V, F, N = make_cylinder(r, dp, n)
                top = V[:, 2] > 0
                V[top, 0] *= float(p.get("radius2", 0.0)) / max(float(p.get("radius1", 1.0)), 1e-6) if p.get("radius1", 1.0) else 0.0
                V[top, 1] *= float(p.get("radius2", 0.0)) / max(float(p.get("radius1", 1.0)), 1e-6) if p.get("radius1", 1.0) else 0.0
                Rm = euler_mat(*rot)
                sb._add(Mesh(nm, V @ Rm.T + loc, F, mat, None, cull=False))
            else:
                sb.cyl(nm, loc, r, dp, mat, rot, n, tag)
        elif kind in ("uv_sphere", "ico_sphere"):
            r = float(p.get("radius", 1.0))
            seg = max(6, min(32, int(p.get("segments", 16))))
            rings = max(4, min(20, int(p.get("ring_count", 10))))
            sb.sphere(nm, loc, (r * sc[0], r * sc[1], r * sc[2]), mat, seg, rings, tag)
        elif kind == "camera":
            cam_obj = o
        elif kind == "light":
            lights.append(o)
    sb.scene.world_color = None
    # камера
    if st.camera is not None or cam_obj is not None:
        co = st.camera or cam_obj
        cd = co._d
        pos = np.array(list(cd["location"]), dtype=np.float64)
        dirv = None
        re_ = cd["rotation_euler"]
        if isinstance(re_, _LookRot):
            dirv = normalize(re_.dir)
        elif isinstance(re_, (tuple, list)) and len(re_):
            dirv = normalize(euler_mat(*[float(x) for x in re_]) @ np.array([0, 0, -1.0]))
        if dirv is None or np.linalg.norm(dirv) < 0.5:
            dirv = normalize(-pos)
        ortho = str(cd["data"].type).upper() == "ORTHO"
        lens = float(cd["data"].lens)
        sb.scene.camera = {"ortho": ortho, "scale": float(cd["data"].ortho_scale), "pos": pos,
                           "target": pos + dirv * float(np.linalg.norm(pos) * 0.9 + 5),
                           "fov": 2 * math.degrees(math.atan(18.0 / max(lens, 1.0)))}
    for lo in lights:
        ld = lo._d
        if str(ld["data"].type_light).upper() == "SUN":
            re_ = ld["rotation_euler"]
            if isinstance(re_, (tuple, list)):
                sun_dir = normalize(euler_mat(*[float(x) for x in re_]) @ np.array([0, 0, -1.0]))
    if sun_dir is None and lights:
        lo = lights[0]; ld = lo._d
        re_ = ld["rotation_euler"]
        if isinstance(re_, _LookRot):
            sun_dir = normalize(re_.dir)
    sb.scene.sun_dir = sun_dir
    # лампы = светящиеся объекты
    for m in sb.scene.meshes:
        if m.mat.emit_strength >= 1.0 and max(m.mat.emit) > 0.1 and "headlight" not in m.name.lower() and "lamp" in m.name.lower():
            c = m.V.mean(0)
            sb.lamp(c, m.mat.emit, 1.0)
    sc_ = sb.done()
    sc_.kind = "street" if (sc_.bounds[1][1] - sc_.bounds[0][1]) > (sc_.bounds[1][0] - sc_.bounds[0][0]) * 1.2 else "custom"
    return sc_


class _OsStub:
    class _P:
        @staticmethod
        def join(*a): return "/".join(str(x) for x in a)
        @staticmethod
        def dirname(p): return "."
        @staticmethod
        def abspath(p): return str(p)
        @staticmethod
        def basename(p): return "x"
        @staticmethod
        def exists(p): return False
    path = _P()


# ──────────────────────────── собственные генераторы сцен ────────────────────────────
def build_street(name="Улица"):
    sb = SceneBuilder(name, "street")
    M = sb.mat
    road = M("asphalt", (0.105, 0.13, 0.16)); side = M("sidewalk", (0.48, 0.47, 0.43)); curb = M("curb", (0.72, 0.68, 0.58))
    faces = [M("cream", (0.77, 0.68, 0.55)), M("terracotta", (0.62, 0.36, 0.27)), M("blue", (0.35, 0.49, 0.56)), M("sage", (0.47, 0.56, 0.46))]
    glass = M("glass", (0.075, 0.16, 0.22), rough=0.25, metal=0.18, glass=True)
    glow = M("window glow", (0.96, 0.66, 0.34), emit=(1.0, 0.42, 0.12), estr=0.25)
    white = M("paint", (0.91, 0.86, 0.72)); metal = M("metal", (0.12, 0.14, 0.15), metal=0.6); rubber = M("rubber", (0.025, 0.03, 0.035))
    leaf = M("leaf", (0.19, 0.34, 0.23)); bark = M("bark", (0.25, 0.16, 0.1)); lampm = M("lamp", (1, 0.72, 0.39), emit=(1, 0.52, 0.2), estr=2.0)
    cars = [M("car red", (0.48, 0.105, 0.09), rough=0.28, metal=0.28), M("car teal", (0.055, 0.36, 0.38), rough=0.26, metal=0.25),
            M("car gold", (0.88, 0.48, 0.12), rough=0.28, metal=0.22)]
    sb.box("Large city ground", (0, 0, -0.42), (38, 52, 0.8), side, "ground")
    sb.box("Main asphalt road", (0, 0, 0.02), (13, 48, 0.16), road, "ground")
    for x in (-6.7, 6.7):
        sb.box("Raised curb", (x, 0, 0.16), (0.38, 48, 0.34), curb, "ground")
    for x in (-8.7, 8.7):
        sb.box("Wide sidewalk", (x, 0, 0.02), (3.6, 48, 0.2), side, "ground")
    for y in range(-21, 23, 5):
        sb.box("Dashed center line", (0, y, 0.12), (0.13, 2.5, 0.025), white, "decal")
    for i in range(8):
        sb.box("Pedestrian crossing stripe", (-3.8 + i * 1.08, -12, 0.13), (0.62, 3.0, 0.035), white, "decal")
    for side_ in (-1, 1):
        for idx, y in enumerate((-16, -5, 6, 17)):
            x = side_ * 10.4; h = (9.0, 11.0, 8.0, 10.0)[idx]; w = 7.0 if idx % 2 == 0 else 6.4
            facade = faces[(idx + (0 if side_ < 0 else 1)) % 4]
            sb.box("Building volume", (x, y, h / 2 + 0.15), (w, 10.0, h), facade)
            sb.box("Roof cornice", (x, y, h + 0.22), (w + 0.28, 10.25, 0.38), curb)
            fx = x - side_ * (w / 2 + 0.035)
            for fl in range(max(2, int(h // 2.6))):
                z = 1.55 + fl * 2.35
                for col in (-1.9, 0, 1.9):
                    sb.box("Window frame", (fx, y + col, z), (0.10, 1.15, 1.48), metal)
                    sb.box("Window glass", (fx - side_ * 0.065, y + col, z), (0.035, 0.94, 1.25), glow if (idx + fl + int(col * 10)) % 4 == 0 else glass)
            for col in (-1.65, 1.65):
                sb.box("Shopfront glass", (fx - side_ * 0.07, y + col, 0.95), (0.05, 1.5, 1.8), glass)
            sb.box("Store sign", (fx - side_ * 0.13, y, 2.15), (0.12, 3.0, 0.42), faces[1] if facade is not faces[1] else faces[2])
    for side_ in (-1, 1):
        for y in (-18, -8, 3, 14, 21):
            x = side_ * 8.0
            sb.box("Tree planter", (x, y, 0.35), (1.6, 1.6, 0.55), curb)
            sb.cyl("Tree trunk", (x, y, 1.65), 0.19, 2.4, bark, n=10)
            for dx, dy, dz, s in ((0, 0, 3.05, 1.05), (-0.45, 0.1, 2.8, 0.72), (0.42, -0.12, 2.85, 0.78)):
                sb.sphere("Tree crown", (x + dx, y + dy, dz), (s, s * 0.92, s), leaf)
        for y in (-14, 0, 13):
            x = side_ * 6.0
            sb.cyl("Lamp post", (x, y, 2.1), 0.075, 4.0, metal, n=8)
            sb.cyl("Lamp arm", (x - side_ * 0.42, y, 4.0), 0.055, 0.9, metal, (0, math.pi / 2, 0), n=8)
            sb.sphere("Street lamp", (x - side_ * 0.82, y, 3.95), (0.22, 0.22, 0.18), lampm)
            sb.lamp((x - side_ * 0.82, y, 3.8), (1.0, 0.62, 0.3), 1.0)
        for y in (-3, 9, 20):
            x = side_ * 7.7
            sb.cyl("Bollard", (x, y, 0.65), 0.13, 1.0, metal, n=8)
    for nm, x, y, mat_, L in (("Car A", -2.8, -9, cars[0], 4.1), ("Car B", 2.7, 1, cars[1], 4.5), ("Car C", -2.6, 12, cars[2], 3.8)):
        sb.box(nm + " | chassis", (x, y, 0.78), (1.95, L, 0.72), mat_)
        sb.box(nm + " | hood", (x, y - L * 0.31, 1.03), (1.82, L * 0.34, 0.25), mat_)
        sb.box(nm + " | cabin", (x, y + 0.12, 1.38), (1.55, L * 0.43, 0.78), mat_)
        sb.box(nm + " | windshield", (x, y - L * 0.10, 1.55), (1.43, 0.06, 0.53), glass)
        for sx in (-0.79, 0.79):
            sb.box(nm + " | side window", (x + sx, y + 0.12, 1.48), (0.045, L * 0.31, 0.48), glass)
            for wy in (y - L * 0.30, y + L * 0.30):
                sb.cyl(nm + " | tire", (x + sx * 1.13, wy, 0.58), 0.43, 0.22, rubber, (0, math.pi / 2, 0), n=14)
        for sx in (-0.65, 0.65):
            sb.box(nm + " | headlight", (x + sx, y - L * 0.50, 0.91), (0.38, 0.08, 0.20), lampm)
    sb.scene.camera = {"ortho": True, "scale": 33.0, "pos": v3(16, -25, 15.5), "target": v3(0, 1.5, 3.0), "fov": 35.0}
    sb.scene.walk_rect = (-5.5, 5.5, -18, 18)
    return sb.done()


def build_room(name="Комната"):
    sb = SceneBuilder(name, "room")
    M = sb.mat
    wood = M("floor", (0.42, 0.27, 0.16)); wall = M("wall", (0.78, 0.74, 0.66)); wall2 = M("wall2", (0.62, 0.66, 0.68))
    rug = M("rug", (0.55, 0.16, 0.16)); fabric = M("sofa", (0.25, 0.36, 0.45)); darkw = M("darkwood", (0.2, 0.12, 0.07))
    sky = M("window", (0.6, 0.8, 1.0), emit=(0.6, 0.8, 1.0), estr=0.9); lampm = M("lamp", (1, 0.85, 0.6), emit=(1, 0.8, 0.5), estr=2.0)
    book = [M("b1", (0.6, 0.15, 0.15)), M("b2", (0.15, 0.3, 0.5)), M("b3", (0.8, 0.7, 0.2))]
    W, D, H = 9.0, 7.0, 3.2
    sb.box("Floor", (0, 0, -0.05), (W, D, 0.1), wood, "ground")
    sb.box("Back wall", (0, D / 2 + 0.1, H / 2), (W + 0.4, 0.2, H), wall)
    sb.box("Left wall", (-W / 2 - 0.1, 0, H / 2), (0.2, D, H), wall2)
    sb.box("Right wall", (W / 2 + 0.1, 0, H / 2), (0.2, D, H), wall2)
    sb.box("Rug", (0, -0.3, 0.015), (4.2, 3.0, 0.03), rug, "decal")
    sb.box("Window", (-1.8, D / 2 - 0.02, 1.9), (2.0, 0.05, 1.5), sky)
    sb.box("Window frame", (-1.8, D / 2 - 0.0, 1.9), (2.2, 0.04, 1.7), darkw)
    sb.box("Sofa | seat", (2.6, 2.6, 0.35), (3.0, 1.1, 0.7), fabric)
    sb.box("Sofa | back", (2.6, 3.0, 0.85), (3.0, 0.3, 0.9), fabric)
    sb.box("Table | top", (-0.2, 0.2, 0.75), (1.8, 1.0, 0.1), darkw)
    for sx in (-0.75, 0.75):
        for sy in (-0.35, 0.35):
            sb.cyl("Table | leg", (-0.2 + sx, 0.2 + sy, 0.37), 0.05, 0.74, darkw, n=8)
    for sx, sy in ((-1.5, 0.2), (1.1, 0.2)):
        sb.box("Chair | seat", (sx, sy, 0.45), (0.6, 0.6, 0.08), darkw)
        sb.box("Chair | back", (sx + (-0.27 if sx < 0 else 0.27), sy, 0.9), (0.06, 0.6, 0.9), darkw)
        for ax in (-0.25, 0.25):
            for ay in (-0.25, 0.25):
                sb.cyl("Chair | leg", (sx + ax, sy + ay, 0.22), 0.03, 0.44, darkw, n=6)
    sb.box("Shelf | body", (-3.6, 3.2, 1.4), (1.6, 0.5, 2.8), darkw)
    for i in range(10):
        sb.box("Shelf | book", (-3.6 + (i % 5) * 0.28 - 0.5, 3.0, 0.8 + (i // 5) * 0.9), (0.2, 0.3, 0.5), book[i % 3], "decal")
    sb.cyl("Lamp | stand", (3.9, -0.5, 0.8), 0.04, 1.6, darkw, n=8)
    sb.sphere("Lamp | shade", (3.9, -0.5, 1.7), (0.3, 0.3, 0.26), lampm)
    sb.lamp((3.9, -0.5, 1.7), (1, 0.8, 0.5), 1.2)
    sb.lamp((0, 0, 3.0), (1, 0.9, 0.75), 1.4)
    sb.scene.indoor = True
    sb.scene.camera = {"ortho": False, "scale": 12.0, "pos": v3(0, -11, 6.0), "target": v3(0, 0.5, 1.2), "fov": 40.0}
    sb.scene.walk_rect = (-3.2, 3.2, -2.6, 2.4)
    return sb.done()


def build_house(name="Двор"):
    sb = SceneBuilder(name, "house")
    M = sb.mat
    grass = M("grass", (0.24, 0.42, 0.2)); path = M("path", (0.55, 0.5, 0.42)); wall = M("wall", (0.83, 0.74, 0.58))
    roof = M("roof", (0.5, 0.2, 0.15)); glass = M("glass", (0.12, 0.2, 0.28), glass=True); door = M("door", (0.3, 0.17, 0.1))
    glow = M("glow", (0.96, 0.7, 0.4), emit=(1, 0.5, 0.15), estr=0.3); fence = M("fence", (0.85, 0.82, 0.75))
    leaf = M("leaf", (0.18, 0.4, 0.2)); bark = M("bark", (0.28, 0.18, 0.1)); lampm = M("lamp", (1, 0.8, 0.5), emit=(1, 0.6, 0.25), estr=2.0)
    sb.box("Ground", (0, 0, -0.3), (40, 40, 0.6), grass, "ground")
    sb.box("Path", (0, -2.5, 0.02), (1.6, 8, 0.04), path, "ground")
    sb.box("House volume", (0, 5, 2.2), (9, 6, 4.4), wall)
    for i in range(7):
        k = i / 6
        sb.box("Roof piece", (-4.6 + 9.2 * k, 5, 4.6), (1.6, 6.6, 0.3), roof, "nocollide")
    sb.box("Roof ridge", (0, 5, 5.0), (9.6, 2.2, 0.9), roof, "nocollide")
    sb.box("Door", (0, 1.98, 1.1), (1.1, 0.1, 2.2), door)
    for x in (-3, 3):
        sb.box("Window glass", (x, 1.97, 2.3), (1.4, 0.08, 1.3), glow if x > 0 else glass)
    for x in range(-8, 9, 1):
        if abs(x) < 1:
            continue
        sb.box("Fence post", (x, -6, 0.5), (0.12, 0.12, 1.0), fence)
    sb.box("Fence rail", (-4.5, -6, 0.65), (7, 0.06, 0.12), fence, "nocollide")
    sb.box("Fence rail", (4.5, -6, 0.65), (7, 0.06, 0.12), fence, "nocollide")
    for x, y in ((-7, 3), (7.5, 2), (-6, -3)):
        sb.cyl("Tree trunk", (x, y, 1.4), 0.25, 2.8, bark, n=10)
        sb.sphere("Tree crown", (x, y, 3.8), (1.6, 1.6, 1.4), leaf)
    sb.cyl("Lamp post", (1.8, -3, 1.0), 0.05, 2.0, M("metal", (0.1, 0.1, 0.12)), n=8)
    sb.sphere("Garden lamp", (1.8, -3, 2.1), (0.2, 0.2, 0.2), lampm)
    sb.lamp((1.8, -3, 2.0), (1, 0.7, 0.35), 1.0)
    sb.lamp((3, 1.8, 2.3), (1, 0.6, 0.25), 0.8)
    sb.scene.camera = {"ortho": False, "scale": 20.0, "pos": v3(9, -16, 7), "target": v3(0, 0.5, 1.5), "fov": 36.0}
    sb.scene.walk_rect = (-5, 5, -5.2, 1.4)
    return sb.done()


SCENE_BUILDERS = {"street": build_street, "room": build_room, "house": build_house}

# ════════════════════════════════════════════════════════════════════════
#  CHARACTER ENGINE + RIGGING ENGINE + FACE ENGINE
#  Персонаж из набора раздельных частей (.glb/.obj) → авто-скелет → поза → меши в мире
# ════════════════════════════════════════════════════════════════════════
import colorsys

BONE_RULES = [
    (r"finger|thumb", "finger"),
    (r"hand|palm|wrist", "hand"),
    (r"lower.?sleeve|forearm|lower.?arm", "forearm"),
    (r"upper.?sleeve|upper.?arm|elbow|bicep", "arm"),
    (r"shoulder", "spine"),
    (r"trouser.?lower|shin|calf|lower.?leg|knee", "shin"),
    (r"shoe|foot|boot|sneaker|sock", "foot"),
    (r"thigh|upper.?leg|crease|trouser|pant|leg", "thigh"),
    (r"jaw|chin|lower.?lip|teeth.?low", "jaw"),
    (r"neck", "neck"),
    (r"face|head|ear|hair|brow|eye|iris|pupil|glint|nose|lip|mouth|teeth|skull|beard|mustache|cap|hat", "head"),
    (r"torso|shirt|collar|tie|knot|lapel|button|waist|vest|jacket|chest|body|belt|coat|spine|hip|pelvis|scarf", "spine"),
]
ROLE_RULES = [
    (r"brow", "brow"), (r"eye.?white|sclera", "eyewhite"), (r"iris", "iris"), (r"pupil", "pupil"),
    (r"glint|highlight|sparkle", "glint"), (r"upper.?lip", "lip_up"), (r"lower.?lip", "lip_low"),
]
SIDED = ("arm", "forearm", "hand", "finger", "thigh", "shin", "foot")

# ───── эмоции: параметры лица ─────
EMOTIONS = {
    #            brow_raise brow_tilt  squint  smile  mouth_open head_pitch  gaze_up
    "neutral":   dict(br=0.0, bt=0.0, sq=0.0, sm=0.0, mo=0.0, hp=0.0),
    "happy":     dict(br=0.25, bt=0.1, sq=0.22, sm=1.0, mo=0.12, hp=-0.05),
    "excited":   dict(br=0.6, bt=0.1, sq=0.1, sm=1.0, mo=0.25, hp=-0.1),
    "sad":       dict(br=0.1, bt=-0.9, sq=0.18, sm=-0.8, mo=0.0, hp=0.18),
    "angry":     dict(br=-0.5, bt=0.95, sq=0.35, sm=-0.4, mo=0.05, hp=0.05),
    "surprised": dict(br=1.0, bt=0.0, sq=-0.25, sm=0.0, mo=0.45, hp=-0.1),
    "scared":    dict(br=0.8, bt=-0.6, sq=-0.2, sm=-0.3, mo=0.3, hp=0.0),
    "thinking":  dict(br=0.3, bt=0.5, sq=0.1, sm=0.1, mo=0.0, hp=0.08),
    "curious":   dict(br=0.55, bt=0.25, sq=0.0, sm=0.15, mo=0.0, hp=-0.05),
    "laugh":     dict(br=0.35, bt=0.0, sq=0.5, sm=1.0, mo=0.6, hp=-0.15),
    "cry":       dict(br=0.2, bt=-1.0, sq=0.5, sm=-1.0, mo=0.35, hp=0.22),
    "tired":     dict(br=-0.1, bt=-0.3, sq=0.45, sm=-0.2, mo=0.0, hp=0.15),
    "smirk":     dict(br=0.15, bt=0.4, sq=0.18, sm=0.6, mo=0.0, hp=0.0),
}
EMO_ALIASES = {
    "радостно": "happy", "радость": "happy", "весело": "happy", "счастлив": "happy", "улыбка": "happy", "happy": "happy",
    "возбуждённо": "excited", "восторг": "excited", "excited": "excited", "радуется": "excited",
    "грустно": "sad", "печально": "sad", "sad": "sad", "грусть": "sad",
    "зло": "angry", "злится": "angry", "сердито": "angry", "angry": "angry", "злой": "angry",
    "удивлённо": "surprised", "удивление": "surprised", "удивлен": "surprised", "surprised": "surprised",
    "испуганно": "scared", "страх": "scared", "scared": "scared", "испуг": "scared",
    "задумчиво": "thinking", "думает": "thinking", "thinking": "thinking",
    "любопытно": "curious", "интересно": "curious", "curious": "curious",
    "смеётся": "laugh", "смех": "laugh", "laugh": "laugh", "хохочет": "laugh",
    "плачет": "cry", "cry": "cry", "слёзы": "cry",
    "устало": "tired", "tired": "tired", "хитро": "smirk", "smirk": "smirk", "спокойно": "neutral", "neutral": "neutral",
}

# ───── визимы: (раскрытие челюсти, ширина рта, округление губ) ─────
VISEMES = {
    "A": (1.00, 1.00, 0.0), "E": (0.50, 1.35, 0.0), "I": (0.30, 1.40, 0.0), "O": (0.65, 0.70, 0.9),
    "U": (0.28, 0.55, 1.0), "M": (0.00, 0.95, 0.0), "F": (0.10, 1.00, 0.0), "S": (0.18, 1.25, 0.0),
    "T": (0.25, 1.10, 0.0), "K": (0.32, 1.00, 0.0), "R": (0.30, 0.90, 0.3), "_": (0.0, 1.0, 0.0),
}


class FaceState:
    """Всё, что движет лицом в данный момент."""
    __slots__ = ("blink", "gaze", "br", "bt", "sq", "sm", "mouth_open", "mouth_w", "mouth_round", "head_look")

    def __init__(self):
        self.blink = 0.0           # 0 открыт … 1 закрыт
        self.gaze = (0.0, 0.0)     # смещение зрачков (-1..1)
        self.br = 0.0              # подъём бровей
        self.bt = 0.0              # наклон бровей (+злой, -грустный)
        self.sq = 0.0              # прищур
        self.sm = 0.0              # улыбка (+) / грусть (-)
        self.mouth_open = 0.0
        self.mouth_w = 1.0
        self.mouth_round = 0.0
        self.head_look = (0.0, 0.0)


class Pose:
    def __init__(self):
        self.rot = {}
        self.t = {}
        self.face = FaceState()

    def set(self, bone, rx=0.0, ry=0.0, rz=0.0):
        self.rot[bone] = np.array([rx, ry, rz], dtype=np.float64)

    def add(self, bone, rx=0.0, ry=0.0, rz=0.0):
        self.rot[bone] = self.rot.get(bone, np.zeros(3)) + np.array([rx, ry, rz], dtype=np.float64)

    def copy(self):
        p = Pose()
        p.rot = {k: v.copy() for k, v in self.rot.items()}
        p.t = {k: v.copy() for k, v in self.t.items()}
        return p


class Part:
    def __init__(self, name, V, N, F, mat, bone, role, side, center):
        self.name, self.V, self.N, self.F, self.mat = name, V, N, F, mat
        self.bone, self.role, self.side, self.center = bone, role, side, center
        self.finger = -1


class Character:
    """Скелет + части. Все размеры в метрах, поза 'каноническая': Z вверх, лицо смотрит в +Y."""

    def __init__(self, name, meshes, height=1.75, variant=0):
        self.name = name
        self.height = float(height)
        self.parts = []
        self.bones = {}
        self._canonicalize(meshes)
        self._classify()
        self._build_skeleton()
        self._face_anchors()
        if variant:
            self.recolor(variant)

    # ---------- каноникализация ----------
    def _canonicalize(self, meshes):
        allV = np.concatenate([m.V for m in meshes]).astype(np.float64)
        ext = allV.max(0) - allV.min(0)
        up = int(np.argmax(ext))
        Rup = np.eye(3)
        if up == 1:
            Rup = rot_x(math.pi / 2)
        elif up == 0:
            Rup = rot_y(-math.pi / 2)
        mv = [m.V.astype(np.float64) @ Rup.T for m in meshes]
        mn = [m.N.astype(np.float64) @ Rup.T for m in meshes]
        # вверх ногами?
        head_z = [v.mean(0)[2] for v, m in zip(mv, meshes) if re.search(r"hair|face|head", m.name, re.I)]
        if head_z and np.mean(head_z) < np.concatenate(mv).mean(0)[2]:
            Rf = rot_x(math.pi)
            mv = [v @ Rf.T for v in mv]; mn = [n @ Rf.T for n in mn]
        # куда смотрит лицо
        nose = [v.mean(0) for v, m in zip(mv, meshes) if re.search(r"nose.?tip|nose", m.name, re.I)]
        face = [v.mean(0) for v, m in zip(mv, meshes) if re.search(r"^face|head", m.name, re.I)]
        fwd = None
        if nose and face:
            d = np.mean(nose, 0) - np.mean(face, 0)
            if np.hypot(d[0], d[1]) > 1e-4:
                fwd = d
        Ryaw = np.eye(3)
        if fwd is not None:
            Ryaw = rot_z(math.pi / 2 - math.atan2(fwd[1], fwd[0]))
        mv = [v @ Ryaw.T for v in mv]; mn = [n @ Ryaw.T for n in mn]
        allV = np.concatenate(mv)
        lo, hi = allV.min(0), allV.max(0)
        shoes = [v for v, m in zip(mv, meshes) if re.search(r"shoe|foot|boot", m.name, re.I)]
        ref = np.concatenate(shoes) if shoes else allV
        cx = (ref.min(0)[0] + ref.max(0)[0]) / 2
        cy = (ref.min(0)[1] + ref.max(0)[1]) / 2
        s = self.height / max(hi[2] - lo[2], 1e-6)
        self.model_scale = s
        self._rest = []
        for v, n, m in zip(mv, mn, meshes):
            V = (v - np.array([cx, cy, lo[2]])) * s
            self._rest.append((m.name, V, n, m.F.copy(), m.mat))

    # ---------- классификация частей ----------
    def _classify(self):
        H = self.height
        allc = np.concatenate([r[1] for r in self._rest])
        for name, V, N, F, mat in self._rest:
            c = (V.min(0) + V.max(0)) / 2
            bone = None
            for pat, b in BONE_RULES:
                if re.search(pat, name, re.I):
                    bone = b
                    break
            if bone is None:  # геометрическая авторазметка
                zf = c[2] / H
                if zf > 0.82: bone = "head"
                elif zf > 0.60: bone = "arm" if abs(c[0]) > 0.14 * H else "spine"
                elif zf > 0.40: bone = "forearm" if abs(c[0]) > 0.2 * H else "spine"
                elif zf > 0.22: bone = "shin" if abs(c[0]) < 0.2 * H else "hand"
                else: bone = "foot"
            role = None
            for pat, r in ROLE_RULES:
                if re.search(pat, name, re.I):
                    role = r
                    break
            side = None
            if bone in SIDED or role in ("brow", "eyewhite", "iris", "pupil", "glint"):
                side = "r" if c[0] > 0 else "l"
            p = Part(name, V, N, F, mat, bone, role, side, c)
            if bone == "finger":
                m = re.search(r"(\d+)\s*$", name)
                p.finger = int(m.group(1)) if m else 0
            self.parts.append(p)

    def _group(self, bone, side=None):
        return [p for p in self.parts if p.bone == bone and (side is None or p.side == side)]

    @staticmethod
    def _bb(parts):
        lo = np.min([p.V.min(0) for p in parts], 0); hi = np.max([p.V.max(0) for p in parts], 0)
        return lo, hi

    # ---------- скелет ----------
    def _build_skeleton(self):
        H = self.height
        B = self.bones

        def add(name, parent, pivot):
            B[name] = {"parent": parent, "pivot": np.array(pivot, dtype=np.float64)}

        thighs = self._group("thigh")
        hip_z = np.mean([p.V.max(0)[2] - 0.04 * (p.V.max(0)[2] - p.V.min(0)[2]) for p in thighs]) if thighs else 0.39 * H
        arms = self._group("arm")
        sh = [p for p in self.parts if re.search(r"shoulder", p.name, re.I)]
        sh_z = np.mean([p.center[2] for p in sh]) if sh else (np.mean([p.V.max(0)[2] for p in arms]) - 0.05 * H if arms else 0.67 * H)
        self.hip_z, self.shoulder_z = float(hip_z), float(sh_z)
        add("hips", None, (0, 0, hip_z))
        add("spine", "hips", (0, 0, hip_z + 0.12 * (sh_z - hip_z)))
        necks = self._group("neck")
        if necks:
            lo, hi = self._bb(necks)
            neck_p = (0, (lo[1] + hi[1]) / 2, lo[2] + 0.2 * (hi[2] - lo[2]))
            head_p = (0, (lo[1] + hi[1]) / 2, hi[2] - 0.3 * (hi[2] - lo[2]))
        else:
            neck_p = (0, 0, 0.70 * H); head_p = (0, 0, 0.745 * H)
        add("neck", "spine", neck_p)
        add("head", "neck", head_p)
        face = [p for p in self.parts if re.search(r"^face", p.name, re.I)] or self._group("head")
        flo, fhi = self._bb(face)
        self.face_height = float(fhi[2] - flo[2])
        ear = [p for p in self.parts if re.search(r"ear", p.name, re.I)]
        jz = np.mean([p.center[2] for p in ear]) - 0.05 * self.face_height if ear else (flo[2] + 0.45 * self.face_height)
        add("jaw", "head", (0, (flo[1] + fhi[1]) / 2, jz))
        for s in ("r", "l"):
            sg = 1 if s == "r" else -1
            a = self._group("arm", s)
            shp = [p for p in sh if p.side is None and (p.center[0] > 0) == (s == "r")]
            if shp:
                spv = shp[0].center
            elif a:
                lo, hi = self._bb(a); spv = np.array([(lo[0] + hi[0]) / 2, (lo[1] + hi[1]) / 2, hi[2] - 0.08 * (hi[2] - lo[2])])
            else:
                spv = np.array([sg * 0.17 * H, 0, 0.67 * H])
            add("arm_" + s, "spine", spv)
            fa = self._group("forearm", s)
            if fa:
                lo, hi = self._bb(fa); ev = np.array([(lo[0] + hi[0]) / 2, (lo[1] + hi[1]) / 2, hi[2] - 0.03 * (hi[2] - lo[2])])
            else:
                ev = spv + np.array([0, 0, -0.17 * H])
            add("forearm_" + s, "arm_" + s, ev)
            ha = self._group("hand", s)
            if ha:
                lo, hi = self._bb(ha); wv = np.array([(lo[0] + hi[0]) / 2, (lo[1] + hi[1]) / 2, hi[2] - 0.12 * (hi[2] - lo[2])])
            else:
                wv = ev + np.array([0, 0, -0.1 * H])
            add("hand_" + s, "forearm_" + s, wv)
            for p in self._group("finger", s):
                nm = f"finger_{s}{p.finger}"
                add(nm, "hand_" + s, (p.center[0], p.center[1], p.V.max(0)[2]))
                p.bone = nm
            th = self._group("thigh", s)
            if th:
                lo, hi = self._bb(th); hv = np.array([(lo[0] + hi[0]) / 2, (lo[1] + hi[1]) / 2, hi[2] - 0.04 * (hi[2] - lo[2])])
            else:
                hv = np.array([sg * 0.07 * H, 0, 0.39 * H])
            add("thigh_" + s, "hips", hv)
            sn = self._group("shin", s)
            if sn:
                lo, hi = self._bb(sn); kv = np.array([(lo[0] + hi[0]) / 2, (lo[1] + hi[1]) / 2, hi[2] - 0.12 * (hi[2] - lo[2])])
            else:
                kv = hv + np.array([0, 0, -0.17 * H])
            add("shin_" + s, "thigh_" + s, kv)
            ft = self._group("foot", s)
            if ft:
                lo, hi = self._bb(ft); av = np.array([(lo[0] + hi[0]) / 2, (lo[1] + hi[1]) / 2 + 0.0, lo[2] + 0.75 * (hi[2] - lo[2])])
            else:
                av = kv + np.array([0, 0, -0.17 * H])
            add("foot_" + s, "shin_" + s, av)
        for p in self.parts:  # финальные имена костей
            if p.bone in SIDED and not p.bone.startswith("finger") and p.side:
                p.bone = f"{p.bone}_{p.side}"
            elif p.bone == "finger" and p.side:
                p.bone = f"finger_{p.side}{p.finger}"
        # детям без родителя-кости (на случай нестандартных моделей)
        for p in self.parts:
            if p.bone not in B:
                p.bone = "spine"
        order, seen = [], set()

        def visit(b):
            if b in seen:
                return
            par = B[b]["parent"]
            if par:
                visit(par)
            seen.add(b); order.append(b)
        for b in B:
            visit(b)
        self.order = order
        self.leg_len = float(hip_z)
        self.arm_len = float(sh_z - np.mean([p.V.min(0)[2] for p in self._group("hand")])) if self._group("hand") else 0.3 * H

    # ---------- якоря лица ----------
    def _face_anchors(self):
        self.has_face = False
        up = [p for p in self.parts if p.role == "lip_up"]
        lo_ = [p for p in self.parts if p.role == "lip_low"]
        ew = [p for p in self.parts if p.role == "eyewhite"]
        self.lids = []
        if not (up and lo_):
            self.mouth = None
        else:
            fh = self.face_height
            zc = (up[0].center[2] + lo_[0].center[2]) / 2
            up_bot = up[0].V.min(0)[2]
            lo_top = lo_[0].V.max(0)[2]
            facep = [p for p in self.parts if re.search(r"^face", p.name, re.I)]
            fy = up[0].center[1]
            if facep:
                V = facep[0].V
                sel = V[(np.abs(V[:, 0]) < 0.06 * fh) & (np.abs(V[:, 2] - zc) < 0.06 * fh)]
                if len(sel):
                    fy = float(sel[:, 1].max())  # лицо смотрит в +Y → самая выступающая точка
            width = (up[0].V.max(0)[0] - up[0].V.min(0)[0]) / 2
            self.mouth = dict(zc=zc, up_bot=up_bot, lo_top=lo_top, y=fy + 0.012 * fh, w=width,
                              lip_y=up[0].center[1], cx=up[0].center[0])
            self.has_face = True
        for p in ew:
            skin = [q for q in self.parts if re.search(r"^face", q.name, re.I)]
            col = skin[0].mat.color if skin else (0.8, 0.57, 0.45)
            lo, hi = p.V.min(0), p.V.max(0)
            ir = [q for q in self.parts if q.role == "iris" and q.side == p.side]
            yfront = (ir[0].V.max(0)[1] if ir else hi[1]) + 0.012 * self.face_height
            self.lids.append(dict(side=p.side, c=p.center.copy(), hw=(hi[0] - lo[0]) / 2 * 1.35, hh=(hi[2] - lo[2]) / 2 * 1.5,
                                  y=yfront, col=col))

    # ---------- цвета ----------
    def recolor(self, variant):
        """Вариации одежды/волос, чтобы один и тот же персонаж выглядел по-разному."""
        rnd = random.Random(1000 + variant * 7919)
        cloth_h = rnd.random()
        hair_v = rnd.choice([0.05, 0.12, 0.32, 0.6])
        for p in self.parts:
            n = p.name.lower()
            r, g, b = p.mat.color
            h, s, v = colorsys.rgb_to_hsv(r, g, b)
            if re.search(r"jacket|sleeve|shoulder|elbow|trouser|thigh|vest|waist|lapel", n):
                nr = colorsys.hsv_to_rgb(cloth_h, 0.55, max(v, 0.22) * 1.2)
            elif re.search(r"tie|knot", n):
                nr = colorsys.hsv_to_rgb((cloth_h + 0.5) % 1.0, 0.7, 0.8)
            elif re.search(r"hair", n):
                nr = colorsys.hsv_to_rgb(0.07, 0.5 if hair_v > 0.1 else 0.2, hair_v)
            elif re.search(r"shirt|collar", n):
                nr = colorsys.hsv_to_rgb(rnd.random(), 0.1, 0.95)
            else:
                continue
            p.mat = Material(p.mat.name, nr, p.mat.emit, p.mat.emit_strength, p.mat.rough, p.mat.metal)

    # ---------- решение позы ----------
    def solve(self, pose):
        M = {}
        for b in self.order:
            info = self.bones[b]
            p = info["pivot"]
            R = np.eye(3)
            rv = pose.rot.get(b)
            if rv is not None:
                R = euler_mat(rv[0], rv[1], rv[2])
            t = pose.t.get(b, np.zeros(3))
            L = np.eye(4)
            L[:3, :3] = R
            L[:3, 3] = p + t - R @ p
            M[b] = (M[info["parent"]] @ L) if info["parent"] else L
        return M

    # ---------- меши в мире ----------
    def build(self, pose, pos, heading, extra_scale=1.0):
        """pos=(x,y,z) мировая точка под ногами; heading — угол взгляда в плоскости XY (0 → смотрит в +X)."""
        M = self.solve(pose)
        face = pose.face
        yaw = heading - math.pi / 2  # каноническое «вперёд» = +Y
        Rw = rot_z(yaw)
        base = np.eye(4); base[:3, :3] = Rw * extra_scale; base[:3, 3] = pos
        out = []
        fh = self.face_height
        # --- лицевые модификаторы частей ---
        side_sign = {"r": 1, "l": -1}
        for p in self.parts:
            V = p.V
            N = p.N
            r = p.role
            if r is not None and self.has_face:
                c = p.center
                sc = np.ones(3); tr = np.zeros(3); Rm = None
                sg = side_sign.get(p.side, 1)
                if r == "brow":
                    tr[2] += (0.045 * face.br + 0.02 * face.sq * -1 + 0.012 * face.bt * -1) * fh
                    tr[0] += -sg * 0.01 * face.bt * fh
                    Rm = rot_y(sg * face.bt * 0.42 * -1)
                elif r in ("eyewhite", "iris", "pupil", "glint"):
                    k = clamp(face.blink + 0.0)
                    squint = clamp(face.sq, -0.5, 0.8)
                    open_ = clamp(1.0 - 0.55 * max(squint, 0) + 0.35 * max(-squint, 0))
                    sc[2] = max(0.12, open_ * (1.0 - 0.0 * k))
                    ec = [l for l in self.lids if l["side"] == p.side]
                    pivot = c.copy()
                    if r != "eyewhite":
                        gx, gz = face.gaze
                        tr[0] += gx * 0.10 * fh * 0.38
                        tr[2] += gz * 0.06 * fh * 0.38
                    sc[2] *= 1.0
                    V2 = ((V - pivot) * sc + pivot + tr)
                    Vd = V2
                    out.append(self._emit(p, Vd, N, M, base))
                    continue
                elif r in ("lip_up", "lip_low"):
                    w = face.mouth_w
                    rd = face.mouth_round
                    sc[0] = w * (1 - 0.35 * rd)
                    sc[2] = 1 + 0.9 * rd
                    sc[1] = 1 + 0.5 * rd
                    mc = np.array([self.mouth["cx"], c[1], c[2]])
                    sm = clamp(face.sm, -1, 1)
                    tr[2] += (0.012 * sm) * fh if r == "lip_up" else (0.008 * sm) * fh
                    V2 = (V - mc) * sc + mc + tr
                    out.append(self._emit(p, V2, N, M, base))
                    continue
                V2 = ((V - c) * sc) @ (Rm.T if Rm is not None else np.eye(3)) + c + tr
                out.append(self._emit(p, V2, N, M, base))
                continue
            out.append(self._emit(p, V, N, M, base))
        # --- веки, полость рта ---
        if self.has_face:
            Mh = M["head"]
            blink = clamp(face.blink)
            sq = clamp(face.sq, 0.0, 0.8)
            close = clamp(max(blink, sq * 0.62))
            for l in self.lids:
                if close < 0.04:
                    continue
                hh = l["hh"] * close
                zc = l["c"][2] + l["hh"] - hh
                V, F, Nn = make_sphere(10, 6)
                V = V * np.array([l["hw"], 0.03 * fh, max(hh, 0.002)]) + np.array([l["c"][0], l["y"], zc])
                m = Mesh("lid", V, F, Material("lid", l["col"]), Nn, cull=False, tag="char")
                m.V = (V @ Mh[:3, :3].T + Mh[:3, 3]).astype(np.float32)
                m.V = (m.V.astype(np.float64) @ base[:3, :3].T + base[:3, 3]).astype(np.float32)
                m.N = (Nn @ Mh[:3, :3].T @ base[:3, :3].T).astype(np.float32)
                out.append(m)
            mo = self.mouth
            Mj = M["jaw"]
            lo_top_j = Mj @ np.array([mo["cx"], mo["lip_y"], mo["lo_top"], 1.0])
            lo_top_h = np.linalg.inv(Mh) @ lo_top_j
            z_low = lo_top_h[2]
            z_up = mo["up_bot"]
            gap = z_up - z_low
            if gap > 0.006 * fh:
                w = mo["w"] * face.mouth_w * (1 - 0.3 * face.mouth_round) * 0.8
                sm = clamp(face.sm, -1, 1) * 0.02 * fh
                n = 16
                xs = np.linspace(-1, 1, n)
                prof = np.maximum(np.sqrt(np.clip(1 - xs ** 2, 0, 1)), 0.12)
                top0 = z_up + sm * xs ** 2
                bot0 = np.minimum(z_low + sm * xs ** 2, top0 - 0.002)
                mid, half = (top0 + bot0) / 2, (top0 - bot0) / 2 * prof
                top, bot = mid + half + 0.003 * fh, mid - half
                V = np.array([(mo["cx"] + xs[i] * w, mo["y"], top[i]) for i in range(n)] +
                             [(mo["cx"] + xs[i] * w, mo["y"], bot[i]) for i in range(n)])
                F = []
                for i in range(n - 1):
                    F += [(i, n + i, n + i + 1), (i, n + i + 1, i + 1)]
                F = np.array(F, dtype=np.int32)
                Nn = np.tile(np.array([[0, 1.0, 0]]), (len(V), 1))
                cav = Mesh("mouth", V, F, Material("mouth", (0.05, 0.008, 0.012)), Nn, cull=False, tag="char")
                cav.V = ((V @ Mh[:3, :3].T + Mh[:3, 3]) @ base[:3, :3].T + base[:3, 3]).astype(np.float32)
                cav.N = (Nn @ Mh[:3, :3].T @ base[:3, :3].T).astype(np.float32)
                out.append(cav)
                if gap > 0.03 * fh:  # язык
                    tw = w * 0.55
                    tz0 = z_low + gap * 0.04
                    tz1 = z_low + gap * 0.40
                    V = np.array([(mo["cx"] - tw, mo["y"] + 0.001 * fh, tz0), (mo["cx"] + tw, mo["y"] + 0.001 * fh, tz0),
                                  (mo["cx"] + tw * 0.6, mo["y"] + 0.001 * fh, tz1), (mo["cx"] - tw * 0.6, mo["y"] + 0.001 * fh, tz1)])
                    F = np.array([(0, 1, 2), (0, 2, 3)], dtype=np.int32)
                    Nn = np.tile(np.array([[0, 1.0, 0]]), (4, 1))
                    tg = Mesh("tongue", V, F, Material("tongue", (0.62, 0.2, 0.22)), Nn, cull=False, tag="char")
                    tg.V = ((V @ Mh[:3, :3].T + Mh[:3, 3]) @ base[:3, :3].T + base[:3, 3]).astype(np.float32)
                    tg.N = (Nn @ Mh[:3, :3].T @ base[:3, :3].T).astype(np.float32)
                    out.append(tg)
        return out

    def _emit(self, p, V, N, M, base):
        T = base @ M[p.bone]
        Vw = V @ T[:3, :3].T + T[:3, 3]
        Nw = N @ T[:3, :3].T
        return Mesh(p.name, Vw, p.F, p.mat, Nw, cull=False, cast=True, tag="char")

    def head_world(self, pose, pos, heading):
        M = self.solve(pose)
        yaw = heading - math.pi / 2
        c = np.array([0, 0, self.hip_z + 0.0, 1.0])
        h = M["head"] @ np.array([0, self.bones["head"]["pivot"][1], self.height * 0.9, 1.0])
        return rot_z(yaw) @ h[:3] + np.asarray(pos)

    def bounds_world(self, pos):
        return np.asarray(pos) + np.array([-0.5, -0.5, 0.0]), np.asarray(pos) + np.array([0.5, 0.5, self.height])


def load_character(folder_or_files, name=None, height=1.75, variant=0):
    """Ищет в папке .glb/.gltf/.obj и строит персонажа."""
    files = []
    if isinstance(folder_or_files, str) and os.path.isdir(folder_or_files):
        for root, _, fs in os.walk(folder_or_files):
            for f in fs:
                files.append(os.path.join(root, f))
    else:
        files = list(folder_or_files)
    cand = [f for f in files if f.lower().endswith((".glb", ".gltf"))] or [f for f in files if f.lower().endswith(".obj")]
    if not cand:
        raise ValueError("В архиве персонажа нет .glb / .gltf / .obj")
    cand.sort(key=lambda f: -os.path.getsize(f))
    meshes = load_model_file(cand[0])
    if not meshes:
        raise ValueError("Модель пуста")
    return Character(name or os.path.splitext(os.path.basename(cand[0]))[0], meshes, height, variant)


def looks_humanoid(meshes):
    names = " ".join(m.name.lower() for m in meshes)
    hits = sum(1 for k in ("face", "head", "hand", "arm", "sleeve", "leg", "thigh", "shoe", "jaw", "eye", "neck", "torso", "shoulder")
               if k in names)
    return hits >= 4

# ════════════════════════════════════════════════════════════════════════
#  2.5D ENGINE — программный растеризатор (numpy, z-буфер, scanline-векторизация)
# ════════════════════════════════════════════════════════════════════════
NEG_INF = np.float32(-1e30)


def rasterize(sx, sy, ss, ids, W, H, zbuf, idbuf, want_id=True, max_pixels=2500000):
    """sx,sy,ss: (N,3) float64 — экранные x,y и 's' (чем больше, тем ближе). ids: (N,) int32.
    zbuf: float32 (H*W), idbuf: int32 (H*W) — обновляются на месте."""
    N = len(sx)
    if N == 0:
        return
    x0, x1, x2 = sx[:, 0], sx[:, 1], sx[:, 2]
    y0, y1, y2 = sy[:, 0], sy[:, 1], sy[:, 2]
    s0, s1, s2 = ss[:, 0], ss[:, 1], ss[:, 2]
    det = (x1 - x0) * (y2 - y0) - (y1 - y0) * (x2 - x0)
    ymin = np.ceil(np.minimum(np.minimum(y0, y1), y2) - 0.5)
    ymax = np.ceil(np.maximum(np.maximum(y0, y1), y2) - 0.5) - 1
    xmin = np.minimum(np.minimum(x0, x1), x2)
    xmax = np.maximum(np.maximum(x0, x1), x2)
    ok = (np.abs(det) > 1e-9) & (ymax >= 0) & (ymin <= H - 1) & (xmax >= 0) & (xmin <= W) & (ymax >= ymin)
    if not ok.any():
        return
    sel = np.nonzero(ok)[0]
    x0, x1, x2, y0, y1, y2, s0, s1, s2, det = [a[sel] for a in (x0, x1, x2, y0, y1, y2, s0, s1, s2, det)]
    ids = ids[sel]
    ymin = np.maximum(ymin[sel], 0).astype(np.int64)
    ymax = np.minimum(ymax[sel], H - 1).astype(np.int64)
    pa = ((s1 - s0) * (y2 - y0) - (y1 - y0) * (s2 - s0)) / det
    pb = ((x1 - x0) * (s2 - s0) - (s1 - s0) * (x2 - x0)) / det
    nrows = ymax - ymin + 1
    cumr = np.cumsum(nrows)
    total_rows = int(cumr[-1])
    max_rows = 300000
    start_tri = 0
    ntri = len(ids)
    while start_tri < ntri:
        base = cumr[start_tri - 1] if start_tri else 0
        end_tri = int(np.searchsorted(cumr, base + max_rows, side="right"))
        end_tri = max(end_tri, start_tri + 1)
        end_tri = min(end_tri, ntri)
        sl = slice(start_tri, end_tri)
        nr = nrows[sl]
        R = int(nr.sum())
        ti = np.repeat(np.arange(start_tri, end_tri), nr)
        first = np.cumsum(nr) - nr
        loc = np.arange(R) - np.repeat(first, nr)
        yrow = ymin[ti] + loc
        yc = yrow + 0.5
        xl = np.full(R, np.inf)
        xr = np.full(R, -np.inf)
        for (ax, ay, bx, by) in ((x0, y0, x1, y1), (x1, y1, x2, y2), (x2, y2, x0, y0)):
            ya, yb, xa, xb = ay[ti], by[ti], ax[ti], bx[ti]
            cross = ((ya <= yc) & (yc < yb)) | ((yb <= yc) & (yc < ya))
            dy = yb - ya
            dy = np.where(dy == 0, 1.0, dy)
            xx = xa + (yc - ya) * (xb - xa) / dy
            xl = np.where(cross, np.minimum(xl, xx), xl)
            xr = np.where(cross, np.maximum(xr, xx), xr)
        xs = np.ceil(xl - 0.5)
        xe = np.ceil(xr - 0.5)
        xs = np.where(np.isfinite(xs), xs, 0)
        xe = np.where(np.isfinite(xe), xe, 0)
        xs = np.clip(xs, 0, W).astype(np.int64)
        xe = np.clip(xe, 0, W).astype(np.int64)
        cnt = np.maximum(xe - xs, 0)
        # группы строк по числу пикселей
        cumc = np.cumsum(cnt)
        total = int(cumc[-1]) if R else 0
        if total == 0:
            start_tri = end_tri
            continue
        r0 = 0
        while r0 < R:
            baseP = cumc[r0 - 1] if r0 else 0
            r1 = int(np.searchsorted(cumc, baseP + max_pixels, side="right"))
            r1 = min(max(r1, r0 + 1), R)
            c = cnt[r0:r1]
            P = int(c.sum())
            if P:
                rr = np.repeat(np.arange(r0, r1), c)
                offs = np.arange(P) - np.repeat(np.cumsum(c) - c, c)
                x = xs[rr] + offs
                tri = ti[rr]
                y = yrow[rr]
                s = (s0[tri] + pa[tri] * (x + 0.5 - x0[tri]) + pb[tri] * (y + 0.5 - y0[tri])).astype(np.float32)
                pix = y * W + x
                np.maximum.at(zbuf, pix, s)
                if want_id:
                    win = s >= zbuf[pix]
                    idbuf[pix[win]] = ids[tri[win]]
            r0 = r1
        start_tri = end_tri

# ════════════════════════════════════════════════════════════════════════
#  LIGHTING ENGINE (пресеты) + CAMERA + RENDER ENGINE (deferred shading, тени, bloom, контуры)
# ════════════════════════════════════════════════════════════════════════
def _dir_from(az_deg, el_deg):
    a, e = math.radians(az_deg), math.radians(el_deg)
    return np.array([math.cos(e) * math.cos(a), math.cos(e) * math.sin(a), math.sin(e)])


LIGHT_PRESETS = {
    "day": dict(az=-60, el=52, sun=(1.0, 0.95, 0.84), sun_i=2.5, sky=(0.50, 0.68, 1.0), ground=(0.30, 0.28, 0.26), amb=1.05,
                fog=(0.74, 0.84, 0.96), fog_d=0.004, emis=0.35, lamps=0.0, bloom=0.10, exposure=1.05, sky_top=(0.22, 0.46, 0.92),
                sky_hor=(0.78, 0.88, 1.0), grade=(1.0, 1.0, 1.0), sat=1.08, stars=0.0),
    "morning": dict(az=-30, el=22, sun=(1.0, 0.82, 0.62), sun_i=2.3, sky=(0.62, 0.70, 0.95), ground=(0.32, 0.27, 0.24), amb=0.95,
                    fog=(0.95, 0.80, 0.70), fog_d=0.007, emis=0.4, lamps=0.0, bloom=0.14, exposure=1.05, sky_top=(0.35, 0.55, 0.9),
                    sky_hor=(1.0, 0.82, 0.65), grade=(1.04, 1.0, 0.95), sat=1.1, stars=0.0),
    "sunset": dict(az=-120, el=9, sun=(1.0, 0.55, 0.25), sun_i=2.6, sky=(0.62, 0.45, 0.62), ground=(0.30, 0.2, 0.18), amb=0.85,
                   fog=(1.0, 0.55, 0.38), fog_d=0.008, emis=0.8, lamps=0.35, bloom=0.22, exposure=1.0, sky_top=(0.25, 0.25, 0.55),
                   sky_hor=(1.0, 0.55, 0.3), grade=(1.08, 0.98, 0.9), sat=1.15, stars=0.0),
    "evening": dict(az=-110, el=4, sun=(0.9, 0.42, 0.22), sun_i=1.3, sky=(0.32, 0.34, 0.6), ground=(0.2, 0.15, 0.17), amb=0.85,
                    fog=(0.45, 0.32, 0.45), fog_d=0.009, emis=1.5, lamps=0.9, bloom=0.3, exposure=1.0, sky_top=(0.08, 0.1, 0.3),
                    sky_hor=(0.75, 0.38, 0.28), grade=(1.0, 0.96, 1.04), sat=1.12, stars=0.2),
    "night": dict(az=-40, el=38, sun=(0.45, 0.6, 1.0), sun_i=0.62, sky=(0.12, 0.17, 0.38), ground=(0.06, 0.06, 0.09), amb=0.82,
                  fog=(0.05, 0.07, 0.15), fog_d=0.01, emis=2.4, lamps=1.6, bloom=0.5, exposure=1.1, sky_top=(0.01, 0.02, 0.08),
                  sky_hor=(0.06, 0.09, 0.22), grade=(0.92, 0.98, 1.1), sat=1.05, stars=1.0),
    "overcast": dict(az=-60, el=60, sun=(0.85, 0.88, 0.95), sun_i=1.1, sky=(0.62, 0.66, 0.74), ground=(0.28, 0.28, 0.3), amb=1.5,
                     fog=(0.68, 0.7, 0.75), fog_d=0.012, emis=0.5, lamps=0.1, bloom=0.1, exposure=1.0, sky_top=(0.5, 0.53, 0.6),
                     sky_hor=(0.75, 0.77, 0.8), grade=(0.97, 1.0, 1.03), sat=0.9, stars=0.0),
    "indoor": dict(az=-70, el=55, sun=(1.0, 0.92, 0.8), sun_i=0.7, sky=(0.62, 0.58, 0.54), ground=(0.35, 0.28, 0.22), amb=1.35,
                   fog=(0.5, 0.45, 0.4), fog_d=0.0, emis=1.0, lamps=1.0, bloom=0.25, exposure=1.05, sky_top=(0.15, 0.14, 0.14),
                   sky_hor=(0.2, 0.18, 0.17), grade=(1.04, 1.0, 0.94), sat=1.08, stars=0.0),
}
LIGHT_PRESETS["rain"] = dict(LIGHT_PRESETS["overcast"], sun_i=0.7, sky=(0.5, 0.55, 0.66), fog_d=0.02, sat=0.85, amb=1.35)
LIGHT_PRESETS["rain_night"] = dict(LIGHT_PRESETS["night"], fog_d=0.016, sat=0.95, sun_i=0.45, lamps=1.9)


def get_light(name, scene=None, overrides=None):
    L = dict(LIGHT_PRESETS.get(name, LIGHT_PRESETS["day"]))
    if scene is not None and scene.indoor and name in ("day", "morning", "overcast"):
        L = dict(LIGHT_PRESETS["indoor"])
    if overrides:
        L.update(overrides)
    L["dir_to"] = _dir_from(L["az"], L["el"])
    if scene is not None and scene.sun_dir is not None and name in ("day",) and "az" not in (overrides or {}):
        L["dir_to"] = normalize(-np.asarray(scene.sun_dir))
    L["name"] = name
    return L


class Camera:
    def __init__(self, eye, target, ortho=True, size=10.0, fov=35.0, roll=0.0, W=1280, H=720):
        R, eye = look_at_matrix(eye, target)
        if abs(roll) > 1e-6:
            Rr = rot_z(roll)
            R = Rr @ R
        self.R, self.eye = R, eye
        self.ortho, self.size, self.fov = bool(ortho), float(size), float(fov)
        self.W, self.H = W, H
        self.aspect = W / H
        self.f = 1.0 / math.tan(math.radians(fov) / 2)
        self.fwd = -R[2]
        self.near = 0.08

    def key(self):
        return (tuple(np.round(self.eye, 4)), tuple(np.round(self.R.ravel(), 5)), self.ortho, round(self.size, 4),
                round(self.fov, 3), self.W, self.H)

    def project(self, P):
        c = (P - self.eye) @ self.R.T
        xc, yc, zc = c[:, 0], c[:, 1], c[:, 2]
        W, H = self.W, self.H
        if self.ortho:
            sx = (xc / (self.size * self.aspect) + 0.5) * W
            sy = (0.5 - yc / self.size) * H
            return sx, sy, zc, np.ones_like(zc), -zc
        d = np.maximum(-zc, 1e-6)
        sx = (xc * self.f / (d * self.aspect) * 0.5 + 0.5) * W
        sy = (0.5 - yc * self.f / d * 0.5) * H
        return sx, sy, 1.0 / d, 1.0 / d, d


class MatTable:
    def __init__(self):
        self.idx = {}
        self.col, self.emit, self.metal, self.rough, self.glass = [], [], [], [], []

    def get(self, m):
        key = (m.color, m.emit, round(m.emit_strength, 3), round(m.metal, 2), round(m.rough, 2), m.glass)
        i = self.idx.get(key)
        if i is None:
            i = len(self.col)
            self.idx[key] = i
            self.col.append(m.color)
            self.emit.append(tuple(c * m.emit_strength for c in m.emit))
            self.metal.append(m.metal); self.rough.append(m.rough); self.glass.append(1.0 if m.glass else 0.0)
        return i

    def arrays(self):
        return (np.array(self.col, dtype=np.float32), np.array(self.emit, dtype=np.float32),
                np.array(self.metal, dtype=np.float32), np.array(self.rough, dtype=np.float32),
                np.array(self.glass, dtype=np.float32))


class TriSet:
    """Плоский набор треугольников: P,N (n,3,3), mat/obj (n,), cull/cast (n,) — для рендера."""

    def __init__(self, P, N, mat, obj, cull, cast):
        self.P, self.N, self.mat, self.obj, self.cull, self.cast = P, N, mat, obj, cull, cast

    @staticmethod
    def empty():
        return TriSet(np.zeros((0, 3, 3), np.float32), np.zeros((0, 3, 3), np.float32), np.zeros(0, np.int32),
                      np.zeros(0, np.int32), np.zeros(0, bool), np.zeros(0, bool))

    @staticmethod
    def from_meshes(meshes, table, obj0=0):
        Ps, Ns, Ms, Os, Cs, Ks = [], [], [], [], [], []
        for k, m in enumerate(meshes):
            if len(m.F) == 0:
                continue
            Ps.append(m.V[m.F]); Ns.append(m.N[m.F])
            n = len(m.F)
            Ms.append(np.full(n, table.get(m.mat), np.int32))
            Os.append(np.full(n, obj0 + k, np.int32))
            Cs.append(np.full(n, m.cull, bool)); Ks.append(np.full(n, m.cast, bool))
        if not Ps:
            return TriSet.empty()
        return TriSet(np.concatenate(Ps).astype(np.float32), np.concatenate(Ns).astype(np.float32), np.concatenate(Ms),
                      np.concatenate(Os), np.concatenate(Cs), np.concatenate(Ks))

    def __len__(self):
        return len(self.P)

    def take(self, idx):
        return TriSet(self.P[idx], self.N[idx], self.mat[idx], self.obj[idx], self.cull[idx], self.cast[idx])

    @staticmethod
    def cat(a, b):
        if len(a) == 0:
            return b
        if len(b) == 0:
            return a
        return TriSet(np.concatenate([a.P, b.P]), np.concatenate([a.N, b.N]), np.concatenate([a.mat, b.mat]),
                      np.concatenate([a.obj, b.obj]), np.concatenate([a.cull, b.cull]), np.concatenate([a.cast, b.cast]))


def clip_near(ts, cam):
    """Отсечение треугольников по ближней плоскости (перспектива)."""
    if len(ts) == 0:
        return ts
    if cam.ortho:
        zc = (((ts.P.astype(np.float64).reshape(-1, 3) - cam.eye) @ cam.R.T)[:, 2]).reshape(-1, 3)
        return ts.take(np.nonzero((zc < -0.01).all(1))[0])
    Pw = ts.P.astype(np.float64)
    d = -(((Pw.reshape(-1, 3) - cam.eye) @ cam.R.T)[:, 2]).reshape(-1, 3)
    near = cam.near
    inside = d > near
    cnt = inside.sum(1)
    full = cnt == 3
    cross = (cnt > 0) & (cnt < 3)
    if not cross.any():
        return ts.take(np.nonzero(full)[0]) if not full.all() else ts
    keep = ts.take(np.nonzero(full)[0])
    ci = np.nonzero(cross)[0]
    newP, newN, srcs = [], [], []
    for i in ci:
        ins = inside[i]
        P = Pw[i]; Nn = ts.N[i].astype(np.float64); dd = d[i]
        poly = []
        for a in range(3):
            b = (a + 1) % 3
            if ins[a]:
                poly.append((P[a], Nn[a]))
            if ins[a] != ins[b]:
                t = (near - dd[a]) / (dd[b] - dd[a])
                poly.append((P[a] + (P[b] - P[a]) * t, Nn[a] + (Nn[b] - Nn[a]) * t))
        for k in range(1, len(poly) - 1):
            newP.append([poly[0][0], poly[k][0], poly[k + 1][0]])
            newN.append([poly[0][1], poly[k][1], poly[k + 1][1]])
            srcs.append(i)
    if not srcs:
        return keep
    srcs = np.array(srcs)
    add = TriSet(np.array(newP, dtype=np.float32), np.array(newN, dtype=np.float32), ts.mat[srcs], ts.obj[srcs],
                 ts.cull[srcs], ts.cast[srcs])
    return TriSet.cat(keep, add)


def facing_mask(ts, cam):
    """True для видимых (не обратных) граней у треугольников с cull=True."""
    P = ts.P
    n = np.cross(P[:, 1] - P[:, 0], P[:, 2] - P[:, 0])
    if cam.ortho:
        to_cam = -cam.fwd
        dots = n @ to_cam
    else:
        dots = np.einsum("ij,ij->i", n, (cam.eye - P[:, 0]))
    return (~ts.cull) | (dots > 0)


class ShadowMap:
    def __init__(self, center, radius, L, res):
        self.c = np.asarray(center, dtype=np.float64)
        self.r = float(radius)
        self.res = int(res)
        L = normalize(L)
        up = np.array([0, 0, 1.0]) if abs(L[2]) < 0.99 else np.array([0, 1.0, 0])
        right = normalize(np.cross(up, L))
        upv = np.cross(L, right)
        self.Rm = np.stack([right, upv, L])  # третья ось — к свету (больше = ближе к свету)
        self.L = L
        self.z = np.full(self.res * self.res, NEG_INF, dtype=np.float32)

    def to_light(self, P):
        c = (P - self.c) @ self.Rm.T
        sx = (c[:, 0] / (2 * self.r) + 0.5) * self.res
        sy = (0.5 - c[:, 1] / (2 * self.r)) * self.res
        return sx, sy, c[:, 2]

    def add(self, ts, z=None):
        if len(ts) == 0:
            return
        mask = ts.cast
        P = ts.P[mask].astype(np.float64)
        if len(P) == 0:
            return
        sx, sy, s = self.to_light(P.reshape(-1, 3))
        rasterize(sx.reshape(-1, 3), sy.reshape(-1, 3), s.reshape(-1, 3), np.zeros(len(P), np.int32), self.res, self.res,
                  self.z if z is None else z, None, want_id=False)

    def lookup(self, Pw, Nw, z=None, bias=0.05):
        z = self.z if z is None else z
        res = self.res
        Pb = Pw + Nw * bias
        sx, sy, s = self.to_light(Pb.astype(np.float64))
        ix = np.clip(sx.astype(np.int32), 1, res - 2)
        iy = np.clip(sy.astype(np.int32), 1, res - 2)
        s = s.astype(np.float32)
        out = np.zeros(len(s), np.float32)
        for dx, dy in ((0, 0), (1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (-1, -1), (1, -1), (-1, 1)):
            zz = z[(iy + dy) * res + (ix + dx)]
            out += (zz > s + 0.03).astype(np.float32)
        return 1.0 - out / 9.0


def sky_colors(L, ys, W):
    """Градиент неба по высоте экрана ys∈[0,1] (0 = верх)."""
    t = np.clip(ys, 0, 1)[:, None] ** 0.8
    top = np.array(L["sky_top"], np.float32)
    hor = np.array(L["sky_hor"], np.float32)
    return top[None] * (1 - t) + hor[None] * t


class Renderer:
    def __init__(self, scene, W=1280, H=720, shadow_res=None, quality="normal"):
        self.scene, self.W, self.H = scene, W, H
        self.table = MatTable()
        self.static = TriSet.from_meshes(scene.meshes, self.table, 0)
        self.n_static_obj = len(scene.meshes)
        lo, hi = scene.bounds
        self.center = (lo + hi) / 2
        ext = hi - lo
        self.radius = float(0.5 * math.sqrt(ext[0] ** 2 + ext[1] ** 2 + ext[2] ** 2)) * 0.82 + 1.0
        self.shadow_res = shadow_res or (2048 if self.radius > 14 else 1024)
        self._cam_cache = None
        self._sm_cache = None
        self.quality = quality
        rng = np.random.RandomState(7)
        self.stars = rng.rand(160, 3)
        self.grain_seed = 0
        self.obj_is_char = None

    # ---------- кэш статики по камере ----------
    def _static_for(self, cam):
        key = cam.key()
        if self._cam_cache and self._cam_cache[0] == key:
            return self._cam_cache[1]
        ts = self.static
        ts = ts.take(np.nonzero(facing_mask(ts, cam))[0])
        ts = clip_near(ts, cam)
        sx, sy, s, iw, d = cam.project(ts.P.reshape(-1, 3).astype(np.float64))
        n = len(ts)
        SX, SY, SS, IW, D = (a.reshape(n, 3) for a in (sx, sy, s, iw, d))
        W, H = self.W, self.H
        vis = (SX.max(1) >= 0) & (SX.min(1) <= W) & (SY.max(1) >= 0) & (SY.min(1) <= H)
        idx = np.nonzero(vis)[0]
        ts = ts.take(idx); SX, SY, SS, IW = SX[idx], SY[idx], SS[idx], IW[idx]
        z = np.full(W * H, NEG_INF, dtype=np.float32)
        idb = np.full(W * H, -1, dtype=np.int32)
        rasterize(SX, SY, SS, np.arange(len(ts), dtype=np.int32), W, H, z, idb)
        val = dict(ts=ts, SX=SX, SY=SY, IW=IW, z=z, id=idb)
        self._cam_cache = (key, val)
        return val

    def _shadow_static(self, L):
        key = tuple(np.round(L["dir_to"], 3))
        if self._sm_cache and self._sm_cache[0] == key:
            return self._sm_cache[1]
        sm = ShadowMap(self.center, self.radius, L["dir_to"], self.shadow_res)
        sm.add(self.static)
        self._sm_cache = (key, sm)
        return sm

    # ---------- главный вызов ----------
    def render(self, cam, dyn_meshes, L, t=0.0, particles=None, fade=0.0, lamps_on=None, post=None):
        W, H = self.W, self.H
        post = post or {}
        st = self._static_for(cam)
        # --- динамика ---
        dts = TriSet.from_meshes(dyn_meshes, self.table, self.n_static_obj)
        dts = dts.take(np.nonzero(facing_mask(dts, cam))[0]) if len(dts) else dts
        dts = clip_near(dts, cam)
        z = st["z"].copy()
        idb = st["id"].copy()
        nst = len(st["ts"])
        if len(dts):
            sx, sy, s, iw, d = cam.project(dts.P.reshape(-1, 3).astype(np.float64))
            n = len(dts)
            DX, DY, DS, DI = (a.reshape(n, 3) for a in (sx, sy, s, iw))
            rasterize(DX, DY, DS, np.arange(nst, nst + n, dtype=np.int32), W, H, z, idb)
            ALL = TriSet.cat(st["ts"], dts)
            SX = np.concatenate([st["SX"], DX]); SY = np.concatenate([st["SY"], DY]); IW = np.concatenate([st["IW"], DI])
        else:
            ALL, SX, SY, IW = st["ts"], st["SX"], st["SY"], st["IW"]
        # --- тени ---
        sm = self._shadow_static(L)
        zdyn = sm.z
        if len(dts):
            zdyn = sm.z.copy()
            sm.add(dts, z=zdyn)
        img, aux = self._shade(cam, ALL, SX, SY, IW, z, idb, sm, zdyn, L, t, lamps_on)
        out = self._post(img, aux, cam, L, particles, fade, post, z, t)
        return out

    # ---------- шейдинг ----------
    def _shade(self, cam, T, SX, SY, IW, z, idb, sm, zsh, L, t, lamps_on):
        W, H = self.W, self.H
        K = W * H
        cols, emis, metal, rough, glass = self.table.arrays()
        img = np.zeros((K, 3), np.float32)
        pi = np.nonzero(idb >= 0)[0]
        miss = np.nonzero(idb < 0)[0]
        # небо
        if len(miss):
            ys = (miss // W) / H
            img[miss] = sky_colors(L, ys, W)
            if L.get("stars", 0) > 0.01:
                for sxn, syn, br in self.stars:
                    px, py = int(sxn * W), int(syn * H * 0.6)
                    if 0 <= py < H and idb[py * W + px] < 0:
                        img[py * W + px] += 0.8 * L["stars"] * (0.4 + br * 0.6) * (0.7 + 0.3 * math.sin(t * 2 + br * 20))
        tri = idb[pi]
        px = (pi % W).astype(np.float32) + 0.5
        py = (pi // W).astype(np.float32) + 0.5
        x0, x1, x2 = SX[tri, 0], SX[tri, 1], SX[tri, 2]
        y0, y1, y2 = SY[tri, 0], SY[tri, 1], SY[tri, 2]
        det = (y1 - y2) * (x0 - x2) + (x2 - x1) * (y0 - y2)
        det = np.where(np.abs(det) < 1e-12, 1e-12, det)
        l0 = ((y1 - y2) * (px - x2) + (x2 - x1) * (py - y2)) / det
        l1 = ((y2 - y0) * (px - x2) + (x0 - x2) * (py - y2)) / det
        l2 = 1.0 - l0 - l1
        if not cam.ortho:
            q0, q1, q2 = l0 * IW[tri, 0], l1 * IW[tri, 1], l2 * IW[tri, 2]
            qs = q0 + q1 + q2
            qs = np.where(np.abs(qs) < 1e-20, 1e-20, qs)
            l0, l1, l2 = q0 / qs, q1 / qs, q2 / qs
        l0 = l0.astype(np.float32)[:, None]; l1 = l1.astype(np.float32)[:, None]; l2 = l2.astype(np.float32)[:, None]
        P = T.P[tri, 0] * l0 + T.P[tri, 1] * l1 + T.P[tri, 2] * l2
        N = T.N[tri, 0] * l0 + T.N[tri, 1] * l1 + T.N[tri, 2] * l2
        N /= np.maximum(np.linalg.norm(N, axis=1, keepdims=True), 1e-6)
        mid = T.mat[tri]
        base = cols[mid]
        if cam.ortho:
            V = np.tile((-cam.fwd).astype(np.float32), (len(pi), 1))
        else:
            V = cam.eye.astype(np.float32) - P
            V /= np.maximum(np.linalg.norm(V, axis=1, keepdims=True), 1e-6)
        ndv = np.einsum("ij,ij->i", N, V)
        N = np.where((ndv < 0)[:, None], -N, N)
        ndv = np.abs(ndv)
        Ld = L["dir_to"].astype(np.float32)
        ndl = N @ Ld
        sh = sm.lookup(P, N, z=zsh)
        # ступенчатый («мультяшный») диффуз
        smooth = np.clip(ndl, 0, 1)
        toon = np.clip(ndl, 0, 1)
        band = 0.30 * smoothstep_np(0.0, 0.10, toon) + 0.42 * smoothstep_np(0.18, 0.30, toon) + 0.28 * smoothstep_np(0.55, 0.70, toon)
        is_char = (T.obj[tri] >= self.n_static_obj)
        k_toon = np.where(is_char, 0.75, 0.38).astype(np.float32)
        diff = smooth * (1 - k_toon) + band * k_toon
        sun = np.array(L["sun"], np.float32) * L["sun_i"]
        hemi_t = (0.5 + 0.5 * N[:, 2])[:, None]
        amb = (np.array(L["ground"], np.float32)[None] * (1 - hemi_t) + np.array(L["sky"], np.float32)[None] * hemi_t) * L["amb"]
        lit = (diff * sh)[:, None] * sun[None] + amb
        # заполняющий/контровой
        fillL = normalize(np.array([-Ld[0], -Ld[1], 0.3])).astype(np.float32)
        lit += np.clip(N @ fillL, 0, 1)[:, None] * np.array(L["sky"], np.float32)[None] * 0.22 * L["amb"]
        col = base * lit
        # блики
        mt = metal[mid]; gl = glass[mid]
        Hh = Ld[None] + V
        Hh /= np.maximum(np.linalg.norm(Hh, axis=1, keepdims=True), 1e-6)
        ndh = np.clip(np.einsum("ij,ij->i", N, Hh), 0, 1)
        shin = 12 + (1 - rough[mid]) * 60
        spec = (ndh ** shin) * (0.06 + 0.5 * mt + 0.6 * gl) * sh
        col += spec[:, None] * sun[None] * 0.5
        if gl.any():
            fres = (1 - ndv) ** 2 * 0.5 + 0.12
            skyc = np.array(L["sky_hor"], np.float32)[None]
            col = np.where((gl > 0)[:, None], col * (1 - fres[:, None] * gl[:, None]) + skyc * fres[:, None] * gl[:, None] * 0.9, col)
        # контровой свет для персонажей
        if is_char.any():
            rim = (1 - ndv) ** 3 * np.clip(0.4 - ndl * 0.5, 0, 1) * is_char
            col += rim[:, None] * np.array(L["sky"], np.float32)[None] * 0.45
        # эмиссия
        em = emis[mid] * L["emis"]
        emis_buf = em.copy()
        col += em
        # лампы (точечные источники)
        lamps = self.scene.lamps if lamps_on is None else lamps_on
        if L["lamps"] > 0.02 and lamps:
            for lp in lamps:
                pos = np.asarray(lp["pos"], np.float32)
                dvec = P - pos
                d2 = np.einsum("ij,ij->i", dvec, dvec)
                R2 = (11.0 * lp.get("power", 1.0)) ** 2
                m = d2 < R2
                if not m.any():
                    continue
                dd = np.sqrt(d2[m])[:, None]
                dirn = -dvec[m] / np.maximum(dd, 1e-4)
                ndl_p = np.clip(np.einsum("ij,ij->i", N[m], dirn), 0, 1)[:, None] * 0.75 + 0.25
                att = 1.0 / (1.0 + (dd / 3.2) ** 2) * (1 - (dd / np.sqrt(R2)) ** 2).clip(0, 1)
                c = np.asarray(lp["color"], np.float32)[None] * L["lamps"] * lp.get("power", 1.0) * 2.4
                col[m] += base[m] * c * att * ndl_p
        # туман
        if L["fog_d"] > 0:
            if cam.ortho:
                dist = -z[pi]
                dist = dist - dist.min()
            else:
                dist = 1.0 / np.maximum(z[pi], 1e-9)
            f = 1 - np.exp(-L["fog_d"] * np.clip(dist, 0, None))
            f = np.clip(f, 0, 0.85).astype(np.float32)[:, None]
            col = col * (1 - f) + np.array(L["fog"], np.float32)[None] * f
        img[pi] = col
        aux = dict(pi=pi, obj=T.obj[tri], emis=emis_buf, is_char=is_char, tri=tri)
        return img.reshape(H, W, 3), aux

    # ---------- пост-обработка ----------
    def _post(self, img, aux, cam, L, particles, fade, post, z, t):
        W, H = self.W, self.H
        pi = aux["pi"]
        # --- bloom: эмиссия + блики ламп ---
        bl = L.get("bloom", 0.1) * post.get("bloom_mul", 1.0)
        if bl > 0.01:
            E = np.zeros((H * W, 3), np.float32)
            E[pi] = np.clip(aux["emis"] - 0.6, 0, None) + np.clip(img.reshape(-1, 3)[pi] - 1.0, 0, None) * 0.5
            E = E.reshape(H, W, 3)
            lamps = self.scene.lamps
            if lamps and L.get("lamps", 0) > 0.3:
                pts = np.array([lp["pos"] for lp in lamps], np.float64)
                sx, sy, s, iw, d = cam.project(pts)
                for i, lp in enumerate(lamps):
                    if 0 <= sx[i] < W and 0 <= sy[i] < H and d[i] > 0:
                        r = max(3, int((90.0 / (cam.size if cam.ortho else max(d[i], 1.0) * 0.55)) * 1.0))
                        r = int(min(r, 40))
                        zi = z[int(sy[i]) * W + int(sx[i])]
                        zl = s[i]
                        if zl >= zi - 0.5:
                            cv2.circle(E, (int(sx[i]), int(sy[i])), r, tuple(float(c) * 0.9 for c in lp["color"]), -1, cv2.LINE_AA)
            small = cv2.resize(E, (W // 3, H // 3), interpolation=cv2.INTER_AREA)
            b1 = cv2.GaussianBlur(small, (0, 0), 3.0)
            b2 = cv2.GaussianBlur(small, (0, 0), 9.0)
            glow = cv2.resize(b1 * 0.7 + b2 * 1.1, (W, H), interpolation=cv2.INTER_LINEAR)
            img = img + glow * bl * 1.8
        # --- частицы (до тонмапа) ---
        if particles:
            img = particles(img, cam, z, t)
        # --- тонмап ---
        g = np.array(L["grade"], np.float32)[None, None, :]
        x = img * (L["exposure"] * post.get("exposure", 1.0)) * g
        a, b, c, d, e = 2.51, 0.03, 2.43, 0.59, 0.14
        x = np.clip((x * (a * x + b)) / (x * (c * x + d) + e), 0, 1)
        lum = (x * np.array([0.2126, 0.7152, 0.0722], np.float32)).sum(2, keepdims=True)
        sat = L.get("sat", 1.0)
        x = np.clip(lum + (x - lum) * sat, 0, 1)
        x = np.power(x, 1 / 2.2)
        # --- контуры и сглаживание по буферу объектов ---
        objbuf = np.full(H * W, -1, np.int32)
        objbuf[pi] = aux["obj"]
        ischar = np.zeros(H * W, bool)
        ischar[pi] = aux["is_char"]
        zf = z.reshape(H, W)
        ob = objbuf.reshape(H, W)
        ic = ischar.reshape(H, W)
        edge = np.zeros((H, W), bool)
        outline = np.zeros((H, W), bool)
        for dy, dx in ((0, 1), (0, -1), (1, 0), (-1, 0)):
            ob2 = np.roll(ob, (dy, dx), (0, 1)); z2 = np.roll(zf, (dy, dx), (0, 1)); ic2 = np.roll(ic, (dy, dx), (0, 1))
            diff = ob != ob2
            edge |= diff
            # контур рисуем на «дальней» стороне, если ближний сосед — персонаж
            outline |= diff & (z2 > zf + 1e-4) & ic2
        edge[0, :] = edge[-1, :] = False; edge[:, 0] = edge[:, -1] = False
        ow = post.get("outline", 1.0)
        if ow > 0:
            om = outline
            if post.get("outline_thick", True) and H >= 540:
                om = om | (cv2.dilate(outline.astype(np.uint8), np.ones((2, 2), np.uint8)) > 0) & ~ic
            x = np.where(om[:, :, None], x * 0.22 + np.array([0.01, 0.01, 0.03], np.float32) * 0.5, x)
        if edge.any():
            blur = cv2.GaussianBlur(x, (3, 3), 0.8)
            x = np.where(edge[:, :, None], blur, x)
        # --- виньетка ---
        vg = post.get("vignette", 0.22)
        if vg > 0:
            if not hasattr(self, "_vig") or self._vig.shape[:2] != (H, W):
                yy, xx = np.mgrid[0:H, 0:W].astype(np.float32)
                r = np.sqrt(((xx / W - 0.5) * 1.1) ** 2 + ((yy / H - 0.5) * 1.3) ** 2)
                self._vig = (1 - np.clip(r - 0.25, 0, 1) ** 1.6).astype(np.float32)[:, :, None]
            x = x * (1 - vg + vg * self._vig)
        if fade > 0:
            x = x * (1 - fade)
        out = np.clip(x * 255.0 + 0.5, 0, 255).astype(np.uint8)
        return out[:, :, ::-1].copy()  # BGR для OpenCV


def smoothstep_np(e0, e1, x):
    t = np.clip((x - e0) / (e1 - e0 + 1e-9), 0, 1)
    return t * t * (3 - 2 * t)

# ════════════════════════════════════════════════════════════════════════
#  ANIMATION ENGINE + CAMERA ENGINE + PARTICLE ENGINE
# ════════════════════════════════════════════════════════════════════════
def mat_to_euler(R):
    ry = -math.asin(clamp(R[2, 0], -1, 1))
    rx = math.atan2(R[2, 1], R[2, 2])
    rz = math.atan2(R[1, 0], R[0, 0])
    return rx, ry, rz


def wrap_pi(a):
    return (a + math.pi) % (2 * math.pi) - math.pi


def blink_amount(t, seed):
    """Детерминированное моргание: раз в 2.5–5 с, длится 0.17 c."""
    rnd = random.Random(seed)
    tt = rnd.uniform(0.5, 3.0)
    while tt < t + 0.3:
        d = 0.17
        if tt <= t < tt + d:
            x = (t - tt) / d
            return math.sin(x * math.pi) ** 0.8
        tt += rnd.uniform(2.5, 5.0)
    return 0.0


class CharState:
    """Динамика одного персонажа во времени (позиция, режим, эмоции, голос)."""

    def __init__(self, cid, char, pos, heading, seed=0):
        self.id, self.char = cid, char
        self.pos = np.array(pos, dtype=np.float64)
        self.heading = float(heading)
        self.vz = 0.0
        self.phase = 0.0
        self.mode = "idle"          # idle|walk|run|sit|dance
        self.speed = 0.0
        self.target = None          # куда идёт (x,y)
        self.run = False
        self.emotion = "neutral"
        self.emo_cur = dict(EMOTIONS["neutral"])
        self.overlay = None         # (name, t0, dur)
        self.mouth = (0.0, 1.0, 0.0)
        self.speaking = False
        self.speech_energy = 0.0
        self.look_at = None
        self.seat_h = 0.45
        self.seed = seed
        self.turn_to = None
        self.airborne = False

    def snapshot(self):
        c = CharState(self.id, self.char, self.pos.copy(), self.heading, self.seed)
        for k in ("vz", "phase", "mode", "speed", "run", "emotion", "mouth", "speaking", "speech_energy", "seat_h", "airborne"):
            setattr(c, k, getattr(self, k))
        c.emo_cur = dict(self.emo_cur)
        c.overlay = self.overlay
        c.look_at = None if self.look_at is None else np.array(self.look_at)
        return c


def _arm(p, side, direction, bend=0.0, twist=0.0):
    """Поставить руку: upper arm смотрит вдоль direction (в системе персонажа), локоть сгибается на bend."""
    sg = 1 if side == "r" else -1
    d = np.array([direction[0] * sg, direction[1], direction[2]], dtype=np.float64)
    R = rot_between(np.array([0, 0, -1.0]), d)
    rx, ry, rz = mat_to_euler(R)
    p.set("arm_" + side, rx, ry, rz + twist)
    p.set("forearm_" + side, bend, 0, 0)


def make_pose(cs, t, ev=None):
    """Собирает позу персонажа в момент t."""
    ch = cs.char
    p = Pose()
    s = cs.seed
    br = math.sin(t * 1.7 + s) * 0.014
    leg = ch.leg_len
    mode = cs.mode
    hip_dz = 0.0
    # ---- база ----
    if mode in ("walk", "run"):
        run = mode == "run"
        ph = cs.phase
        A = 0.62 if run else 0.42
        K = 1.25 if run else 0.8
        for side, off in (("r", 0.0), ("l", math.pi)):
            q = ph + off
            th = A * math.sin(q)
            kf = K * max(0.0, math.cos(q)) ** 1.2 + 0.06
            p.set("thigh_" + side, th, 0, 0)
            p.set("shin_" + side, -kf, 0, 0)
            p.set("foot_" + side, -(th - kf) * 0.55, 0, 0)
            sw = -A * (0.95 if run else 0.8) * math.sin(q)
            _arm(p, side, (0.1, 0.0, -1.0), bend=0.35 if not run else 1.15)
            p.add("arm_" + side, sw, 0, 0)
        bob = (0.045 if run else 0.025) * leg
        hip_dz = -bob * (0.5 - 0.5 * math.cos(2 * ph)) * 1.0 + bob * 0.5
        p.set("hips", 0, 0, 0.07 * math.sin(ph) * (1.4 if run else 1.0))
        p.set("spine", (0.22 if run else 0.06) + br, 0, -0.1 * math.sin(ph))
        p.set("head", 0, 0, 0.0)
    elif mode == "sit":
        p.set("thigh_r", 1.5, 0, 0.05); p.set("thigh_l", 1.5, 0, -0.05)
        p.set("shin_r", -1.5, 0, 0); p.set("shin_l", -1.5, 0, 0)
        p.set("foot_r", 0.0, 0, 0); p.set("foot_l", 0.0, 0, 0)
        hip_dz = -(ch.hip_z - cs.seat_h - 0.05)
        _arm(p, "r", (0.12, 0.35, -1.0), bend=1.1); _arm(p, "l", (0.12, 0.35, -1.0), bend=1.1)
        p.set("spine", 0.05 + br, 0, 0)
    elif mode == "dance":
        w = t * 6.0 + s
        p.set("hips", 0, 0.12 * math.sin(w), 0.25 * math.sin(w * 0.5))
        hip_dz = 0.035 * abs(math.sin(w))
        p.set("thigh_r", 0.25 * math.sin(w), 0, 0); p.set("thigh_l", -0.25 * math.sin(w), 0, 0)
        p.set("shin_r", -0.3 * max(0, math.sin(w)), 0, 0); p.set("shin_l", -0.3 * max(0, -math.sin(w)), 0, 0)
        _arm(p, "r", (0.5, 0.2, 0.7 * math.sin(w) + 0.2), bend=1.0 + 0.5 * math.sin(w * 2))
        _arm(p, "l", (0.5, 0.2, -0.7 * math.sin(w) + 0.2), bend=1.0 - 0.5 * math.sin(w * 2))
        p.set("spine", 0.05, 0.1 * math.sin(w), 0.2 * math.sin(w * 0.5))
        p.set("head", 0, 0.15 * math.sin(w), 0)
    else:  # idle
        sh = math.sin(t * 0.7 + s)
        _arm(p, "r", (0.16, 0.0, -1.0), bend=0.18 + 0.05 * sh)
        _arm(p, "l", (0.16, 0.0, -1.0), bend=0.18 - 0.05 * sh)
        p.add("arm_r", 0.03 * math.sin(t * 1.1 + s), 0, 0); p.add("arm_l", -0.03 * math.sin(t * 1.1 + s), 0, 0)
        p.set("spine", br, 0.02 * sh, 0.02 * math.sin(t * 0.5 + s))
        p.set("hips", 0, 0.02 * sh, 0)
        p.set("thigh_r", 0, 0, 0.03); p.set("thigh_l", 0, 0, -0.03)
        hip_dz = 0.006 * math.sin(t * 1.7 + s)
    # ---- прыжок / полёт ----
    if cs.airborne:
        up = cs.vz > 0
        for sd in ("r", "l"):
            p.set("thigh_" + sd, 0.5 if up else 0.15, 0, 0); p.set("shin_" + sd, -0.8 if up else -0.2, 0, 0)
            _arm(p, sd, (0.5, 0.2, 0.55 if up else 0.1), bend=0.5)
    # ---- оверлеи ----
    emo = cs.emo_cur
    if cs.overlay is not None:
        name, t0, dur = cs.overlay
        u = clamp((t - t0) / max(dur, 1e-3))
        env = math.sin(min(u, 1.0) * math.pi) ** 0.5 if dur < 3 else min(1.0, u * 6, (1 - u) * 6 + 0.0)
        env = clamp(env)
        ph = t - t0
        if name == "wave":
            _arm(p, "r", (0.45, 0.1, 0.75 * env + (1 - env) * -1), bend=(1.15 + 0.35 * math.sin(ph * 11)) * env)
            p.add("head", 0, 0.08 * env, 0)
        elif name == "point":
            _arm(p, "r", (0.25, 0.95, 0.25 * env - (1 - env)), bend=0.1)
            for f in range(4):
                p.set(f"finger_r{f}", 0.0, 0, 0)
        elif name == "nod":
            p.add("head", 0.3 * math.sin(ph * 9) * env, 0, 0)
        elif name == "shake":
            p.add("head", 0, 0, 0.45 * math.sin(ph * 10) * env)
        elif name == "clap":
            for sd in ("r", "l"):
                _arm(p, sd, (0.12, 0.8, -0.2), bend=1.3 - 0.35 * math.sin(ph * 14) * env)
        elif name == "bow":
            p.add("spine", 0.9 * env, 0, 0); p.add("head", 0.2 * env, 0, 0)
        elif name == "shrug":
            for sd in ("r", "l"):
                _arm(p, sd, (0.5, 0.2, -0.75 + 0.5 * env), bend=1.0 * env)
        elif name == "laugh":
            p.add("spine", -0.12 * env + 0.05 * math.sin(ph * 16) * env, 0, 0)
            p.add("head", -0.15 * env, 0, 0)
            hip_dz += 0.01 * math.sin(ph * 16) * env
        elif name == "cry":
            for sd in ("r", "l"):
                _arm(p, sd, (0.2, 0.5, 0.2 * env - 0.8 * (1 - env)), bend=2.2 * env)
            p.add("head", 0.3 * env, 0, 0)
        elif name == "think":
            _arm(p, "r", (0.2, 0.8, 0.3 * env - (1 - env)), bend=1.9 * env)
        elif name == "stretch":
            for sd in ("r", "l"):
                _arm(p, sd, (0.3, 0.0, 0.5 * env + -1 * (1 - env)), bend=0.1)
            p.add("spine", -0.15 * env, 0, 0)
        elif name == "fist":
            for sd in ("r", "l"):
                for f in range(4):
                    p.set(f"finger_{sd}{f}", 1.1 * env, 0, 0)
        elif name == "run_scared":
            pass
    # ---- жесты при речи ----
    if cs.speaking:
        e = cs.speech_energy
        w = t * 5.0 + s
        if cs.overlay is None or cs.overlay[0] not in ("wave", "point", "clap", "cry", "think", "shrug"):
            g = 0.55 + 0.45 * math.sin(t * 0.9 + s * 2)
            _arm(p, "r", (0.35, 0.55, -0.55 + 0.5 * e * g), bend=0.95 + 0.4 * math.sin(w) * e)
            if mode == "idle" and math.sin(t * 0.6 + s) > 0:
                _arm(p, "l", (0.3, 0.45, -0.6 + 0.3 * e), bend=0.9 + 0.3 * math.sin(w + 1.5) * e)
        p.add("head", 0.05 * math.sin(w * 1.3) * e, 0.0, 0.05 * math.sin(w * 0.8))
        p.add("spine", 0.02 * e, 0, 0)
    # ---- смещение таза ----
    p.t["hips"] = np.array([0, 0, hip_dz])
    # ---- голова: взгляд ----
    f = p.face
    emo = cs.emo_cur
    f.br, f.bt, f.sq, f.sm = emo["br"], emo["bt"], emo["sq"], emo["sm"]
    mo, mw, mr = cs.mouth
    f.mouth_open = clamp(mo + emo["mo"] * 0.5, 0, 1.2)
    f.mouth_w = mw * (1 + 0.15 * emo["sm"])
    f.mouth_round = mr
    f.blink = blink_amount(t, 1000 + s)
    p.add("head", -emo["hp"] * 0.8, 0, 0)
    p.add("neck", -emo["hp"] * 0.3, 0, 0)
    yaw, pitch = 0.0, 0.0
    if cs.look_at is not None:
        d = np.asarray(cs.look_at) - (cs.pos + np.array([0, 0, ch.height * 0.92]))
        rel = wrap_pi(math.atan2(d[1], d[0]) - cs.heading)
        hd = math.hypot(d[0], d[1])
        pitch = math.atan2(d[2], max(hd, 0.2))
        yaw = clamp(rel, -1.0, 1.0)
        f.gaze = (clamp(-(rel - yaw * 0.7) / 0.5, -1, 1), clamp(pitch * 2, -1, 1))
        p.add("head", clamp(pitch, -0.35, 0.35) * 0.7, 0, yaw * 0.7)
        p.add("neck", clamp(pitch, -0.35, 0.35) * 0.3, 0, yaw * 0.3)
    jaw = f.mouth_open * 0.32
    p.set("jaw", jaw, 0, 0)
    return p


# ───────────────────── CAMERA ENGINE ─────────────────────
SHOT_DEFAULTS = {
    "wide":   dict(size=9.0, el=26, fov=40, az=35),
    "medium": dict(size=3.0, el=7, fov=30, az=18, fz=0.60),
    "close":  dict(size=1.15, el=4, fov=26, az=12, fz=0.89),
    "two":    dict(size=4.0, el=9, fov=32, az=70),
    "ots":    dict(size=2.4, el=7, fov=30, az=165, fz=0.78),
    "follow": dict(size=4.2, el=12, fov=32, az=170, fz=0.6),
    "top":    dict(size=10.0, el=65, fov=36, az=30),
    "low":    dict(size=3.4, el=-4, fov=30, az=22, fz=0.55),
    "orbit":  dict(size=3.6, el=10, fov=30, az=0, fz=0.6),
    "ortho":  dict(size=14.0, el=34, fov=30, az=40),
}


class CameraDirector:
    """Считает камеру на кадр: тип плана, наезд/облёт, избегание стен, тряска."""

    def __init__(self, scene, W, H):
        self.scene, self.W, self.H = scene, W, H
        self.smooth_focus = None
        self.last_shot = None

    def subject_point(self, states, who, fz):
        st = states.get(who)
        if st is None:
            return None
        return st.pos + np.array([0, 0, st.char.height * fz])

    def get(self, shot, states, t):
        t0, t1 = shot["t0"], shot["t1"]
        u = clamp((t - t0) / max(t1 - t0, 1e-3))
        typ = shot.get("type", "medium")
        d = SHOT_DEFAULTS.get(typ, SHOT_DEFAULTS["medium"])
        size = float(shot.get("size", d["size"]))
        el = float(shot.get("el", d["el"]))
        fov = float(shot.get("fov", d["fov"]))
        az_off = float(shot.get("az", d["az"]))
        fz = float(shot.get("fz", d.get("fz", 0.6)))
        who = shot.get("focus", "all")
        ids = list(states.keys())
        if who in states:
            F = self.subject_point(states, who, fz)
            heading = states[who].heading
            if typ == "ots":
                others = [k for k in ids if k != who]
                if others:
                    o = states[others[0]]
                    heading = math.atan2(states[who].pos[1] - o.pos[1], states[who].pos[0] - o.pos[0]) + math.pi
                    # камера за плечом «другого», смотрит на who
                    heading = math.atan2(o.pos[1] - states[who].pos[1], o.pos[0] - states[who].pos[0])
        else:
            pts = np.array([st.pos for st in states.values()]) if states else np.zeros((1, 3))
            F = pts.mean(0) + np.array([0, 0, 0.9])
            spread = float(np.max(np.linalg.norm(pts - pts.mean(0), axis=1))) * 2 if len(pts) > 1 else 0.0
            if typ in ("wide", "two", "top", "ortho"):
                size = max(size, spread * 0.75 + (3.0 if typ == "two" else 5.5))
            heading = states[ids[0]].heading if ids else 0.0
            if len(pts) > 1:
                dv = pts[1] - pts[0]
                heading = math.atan2(dv[1], dv[0]) + math.pi / 2
        if "pos" in shot:
            F = np.array(shot["pos"], dtype=np.float64)
        move = shot.get("move", "static")
        if move == "push":
            size *= lerp(1.0, 0.78, ease(u))
        elif move == "pull":
            size *= lerp(0.78, 1.0, ease(u))
        elif move == "orbit":
            az_off += 40 * ease(u) - 20
        elif move == "crane":
            el += 18 * ease(u)
        elif move == "pan":
            F = F + np.array([math.cos(heading + 1.57), math.sin(heading + 1.57), 0]) * (u - 0.5) * 2.2
        # плавное слежение
        if self.smooth_focus is None or self.last_shot is not shot:
            self.smooth_focus = F.copy()
        else:
            k = 0.18 if typ == "follow" else 0.35
            self.smooth_focus = self.smooth_focus + (F - self.smooth_focus) * k
        self.last_shot = shot
        F = self.smooth_focus
        fovr = math.radians(fov)
        dist = max(size / (2 * math.tan(fovr / 2)), 1.2)
        best = None
        offs = [0, 25, -25, 50, -50, 80, -80, 120, -120, 180]
        for o in offs:
            az = heading + math.radians(az_off + (o if o else 0))
            if "az_abs" in shot:
                az = math.radians(shot["az_abs"] + o)
            cp = F + np.array([math.cos(az) * math.cos(math.radians(el)), math.sin(az) * math.cos(math.radians(el)),
                               math.sin(math.radians(el))]) * dist
            cp[2] = max(cp[2], 0.35)
            if self._clear(cp, F, size) and not self._inside(cp):
                best = cp
                break
        if best is None:  # последний шанс: поднять камеру
            az = heading + math.radians(az_off)
            best = F + np.array([math.cos(az), math.sin(az), 0.0]) * dist * 0.6 + np.array([0, 0, dist * 0.8])
        eye = best.copy()
        tgt = F.copy()
        sh = float(shot.get("shake", 0.0))
        roll = 0.0
        if sh > 0:
            eye += np.array([math.sin(t * 31.7), math.sin(t * 27.3 + 1), math.sin(t * 23.1 + 2)]) * 0.025 * sh
            tgt += np.array([math.sin(t * 19.3), math.sin(t * 17.9 + 2), math.sin(t * 13.1)]) * 0.02 * sh
            roll = 0.012 * sh * math.sin(t * 9.1)
        if typ == "ortho":
            sc = self.scene.camera
            if sc and sc["ortho"]:
                d0 = normalize(sc["target"] - sc["pos"])
                eye = F - d0 * 40
                return Camera(eye, F, True, size, fov, roll, self.W, self.H)
            return Camera(eye, tgt, True, size, fov, roll, self.W, self.H)
        return Camera(eye, tgt, False, size, fov, roll, self.W, self.H)

    def _clear(self, cp, F, size):
        """Центральный луч и четыре боковых: камера не должна смотреть сквозь машины/стены."""
        if self.scene.ray_blocked(cp, F, ignore_pt=F, shrink=0.0):
            return False
        d = normalize(F - cp)
        right = normalize(np.cross(d, [0, 0, 1.0]))
        k = max(size * 0.28, 0.4)
        bad = 0
        for off in (right * k, -right * k, np.array([0, 0, k]), np.array([0, 0, -k * 0.5])):
            if self.scene.ray_blocked(cp, F + off, ignore_pt=F, shrink=0.0):
                bad += 1
        return bad < 2

    def _inside(self, p):
        for _, lo, hi in self.scene.colliders:
            if np.all(p > lo - 0.45) and np.all(p < hi + 0.45):
                return True
        return False


# ───────────────────── PARTICLE ENGINE ─────────────────────
class Particles:
    """Все частицы — замкнутые функции от времени (кадры можно рендерить в любом порядке)."""

    def __init__(self, kind, focus=None, intensity=1.0, seed=3, wind=(0.0, 0.0), color=None):
        self.kind, self.intensity, self.wind = kind, float(intensity), wind
        self.focus = None if focus is None else np.asarray(focus, dtype=np.float64)
        rng = np.random.RandomState(seed)
        n = {"rain": 1400, "snow": 900, "leaves": 60, "fireflies": 45, "dust": 160, "smoke": 36, "sparks": 90, "stars": 0}.get(kind, 100)
        self.n = max(1, int(n * self.intensity))
        self.r = rng.rand(self.n, 6)
        self.color = color

    def __call__(self, img, cam, zbuf, t, focus=None):
        H, W = img.shape[:2]
        fc = self.focus if self.focus is not None else (focus if focus is not None else np.array([0, 0, 1.0]))
        k = self.kind
        r = self.r
        n = self.n
        layer = np.zeros((H, W, 3), np.float32)
        box = 13.0
        if k in ("rain", "snow", "leaves", "dust"):
            top = 14.0 if k != "dust" else 5.0
            vz = {"rain": 16.0, "snow": 1.1, "leaves": 0.9, "dust": 0.05}[k]
            x = fc[0] + ((r[:, 0] + self.wind[0] * t * 0.02 / box) % 1.0 - 0.5) * 2 * box
            y = fc[1] + ((r[:, 1] + self.wind[1] * t * 0.02 / box) % 1.0 - 0.5) * 2 * box
            if k in ("snow", "leaves"):
                x = x + np.sin(t * (0.8 + r[:, 3]) + r[:, 4] * 6) * 0.5
            z = (r[:, 2] * top - vz * t) % top
            P = np.stack([x, y, z], 1)
            sx, sy, s, iw, d = (np.nan_to_num(a, nan=-1e6, posinf=1e6, neginf=-1e6) for a in cam.project(P))
            ok = (sx >= 0) & (sx < W) & (sy >= 0) & (sy < H) & (d > 0.3)
            pxl = np.clip(np.nan_to_num(sx, nan=0).astype(np.int64), 0, W - 1); pyl = np.clip(np.nan_to_num(sy, nan=0).astype(np.int64), 0, H - 1)
            vis = ok & (zbuf[pyl * W + pxl] <= s + 1e-3)
            idx = np.nonzero(vis)[0]
            if k == "rain":
                P2 = P + np.array([self.wind[0] * 0.02, self.wind[1] * 0.02, 0.0]) + np.array([0, 0, 0.55])
                sx2, sy2, _, _, _ = cam.project(P2)
                for i in idx:
                    a = 0.2 + 0.3 * r[i, 5]
                    cv2.line(layer, (int(sx[i]), int(sy[i])), (int(sx2[i]), int(sy2[i])), (a * 0.8, a * 0.85, a), 1, cv2.LINE_AA)
            elif k == "snow":
                for i in idx:
                    rad = max(1, int((cam.f * H / (2 * d[i]) if not cam.ortho else H / cam.size) * 0.035 * (0.6 + r[i, 5])))
                    cv2.circle(layer, (int(sx[i]), int(sy[i])), rad, (0.9, 0.92, 0.95), -1, cv2.LINE_AA)
            elif k == "leaves":
                for i in idx:
                    rad = max(2, int((cam.f * H / (2 * d[i]) if not cam.ortho else H / cam.size) * 0.07))
                    c = (0.1 + 0.2 * r[i, 3], 0.3 + 0.2 * r[i, 4], 0.9) if r[i, 3] > 0.5 else (0.06, 0.35 + 0.2 * r[i, 4], 0.7)
                    cv2.ellipse(layer, (int(sx[i]), int(sy[i])), (rad, max(1, rad // 2)), r[i, 5] * 360 + t * 90, 0, 360, (c[2] * 0.6, c[1] * 0.7, c[0]), -1, cv2.LINE_AA)
            else:
                for i in idx:
                    cv2.circle(layer, (int(sx[i]), int(sy[i])), 1, (0.35, 0.33, 0.28), -1, cv2.LINE_AA)
            if k == "rain":
                img = img + layer * 0.9
            elif k == "dust":
                img = img + layer * 0.6
            else:
                m = layer.max(2, keepdims=True) > 0
                img = np.where(m, np.clip(layer, 0, 3), img)
            return img
        if k == "fireflies":
            x = fc[0] + (np.sin(t * (0.3 + r[:, 3] * 0.4) + r[:, 0] * 20) * 0.5 + (r[:, 0] - 0.5)) * 9
            y = fc[1] + (np.cos(t * (0.25 + r[:, 4] * 0.4) + r[:, 1] * 20) * 0.5 + (r[:, 1] - 0.5)) * 9
            z = 0.4 + r[:, 2] * 2.6 + np.sin(t + r[:, 5] * 9) * 0.3
            sx, sy, s, iw, d = cam.project(np.stack([x, y, z], 1))
            for i in range(n):
                if 0 <= sx[i] < W and 0 <= sy[i] < H and d[i] > 0.3:
                    pulse = 0.5 + 0.5 * math.sin(t * 3 + r[i, 5] * 30)
                    cv2.circle(layer, (int(sx[i]), int(sy[i])), 3, (0.25 * pulse, 0.9 * pulse, 0.5 * pulse), -1, cv2.LINE_AA)
            layer = cv2.GaussianBlur(layer, (0, 0), 3) * 2.5 + layer
            return img + layer
        if k in ("smoke", "sparks"):
            o = fc
            life = 3.5 if k == "smoke" else 0.9
            for i in range(n):
                age = (t * 0.9 + r[i, 0] * life) % life
                u = age / life
                if k == "smoke":
                    p = o + np.array([(r[i, 1] - 0.5) * 0.4 + self.wind[0] * u * 0.3, (r[i, 2] - 0.5) * 0.4, 0.2 + u * 3.2])
                else:
                    ang = r[i, 1] * 6.28
                    sp = 1 + r[i, 2] * 3
                    p = o + np.array([math.cos(ang) * sp * age, math.sin(ang) * sp * age, 0.5 + 3 * r[i, 3] * age - 4.9 * age * age * 0.5])
                sx, sy, s, iw, d = (a[0] for a in cam.project(p[None]))
                if not (0 <= sx < W and 0 <= sy < H) or d < 0.3:
                    continue
                scale = (cam.f * H / (2 * d) if not cam.ortho else H / cam.size)
                if k == "smoke":
                    rad = int(scale * (0.25 + u * 0.9))
                    a = 0.5 * (1 - u) * min(1, u * 8)
                    cv2.circle(layer, (int(sx), int(sy)), max(rad, 2), (a * 0.55, a * 0.55, a * 0.58), -1, cv2.LINE_AA)
                else:
                    a = 1 - u
                    cv2.circle(layer, (int(sx), int(sy)), 2, (3.0 * a, 1.6 * a, 0.4 * a), -1, cv2.LINE_AA)
            if k == "smoke":
                layer = cv2.GaussianBlur(layer, (0, 0), 6)
                return img * (1 - np.clip(layer.max(2, keepdims=True) * 1.2, 0, 0.7)) + layer * 1.2
            return img + layer + cv2.GaussianBlur(layer, (0, 0), 4)
        return img


class ParticleStack:
    def __init__(self, systems):
        self.systems = systems
        self.focus = None

    def __call__(self, img, cam, zbuf, t):
        for s in self.systems:
            img = s(img, cam, zbuf, t, focus=self.focus)
        return img

# ════════════════════════════════════════════════════════════════════════
#  ОЗВУЧКА (ElevenLabs / edge-tts / gTTS / espeak / встроенный синтезатор) + LIP-SYNC + МИКСЕР
# ════════════════════════════════════════════════════════════════════════
SR = 22050


def ffmpeg_bin():
    found = shutil.which("ffmpeg")
    if found:
        return found
    try:  # на хостинге без системного ffmpeg берём бинарник из pip-пакета imageio-ffmpeg
        import imageio_ffmpeg
        return imageio_ffmpeg.get_ffmpeg_exe()
    except Exception:
        return "ffmpeg"


def to_wav(src, dst, sr=SR):
    subprocess.run([ffmpeg_bin(), "-y", "-loglevel", "error", "-i", src, "-ar", str(sr), "-ac", "1", dst], check=True)


def read_wav(path):
    with wave.open(path, "rb") as w:
        n, ch, sw, sr = w.getnframes(), w.getnchannels(), w.getsampwidth(), w.getframerate()
        raw = w.readframes(n)
    a = np.frombuffer(raw, dtype=np.int16 if sw == 2 else np.uint8).astype(np.float32)
    a = (a / 32768.0) if sw == 2 else (a - 128) / 128.0
    if ch > 1:
        a = a.reshape(-1, ch).mean(1)
    return a, sr


def write_wav(path, a, sr=SR):
    a = np.clip(a, -1, 1)
    with wave.open(path, "wb") as w:
        w.setnchannels(1); w.setsampwidth(2); w.setframerate(sr)
        w.writeframes((a * 32767).astype(np.int16).tobytes())


_VOW = {"а": "A", "я": "A", "a": "A", "э": "E", "е": "E", "e": "E", "и": "I", "i": "I", "ы": "I", "ӣ": "I", "y": "I",
        "о": "O", "ё": "O", "o": "O", "у": "U", "ю": "U", "u": "U", "ӯ": "U"}
_CON = {"м": "M", "б": "M", "п": "M", "m": "M", "b": "M", "p": "M", "ф": "F", "в": "F", "f": "F", "v": "F", "w": "F",
        "с": "S", "з": "S", "ц": "S", "ш": "S", "щ": "S", "ж": "S", "ч": "S", "ҷ": "S", "s": "S", "z": "S", "c": "S", "j": "S",
        "т": "T", "д": "T", "н": "T", "л": "T", "t": "T", "d": "T", "n": "T", "l": "T",
        "к": "K", "г": "K", "х": "K", "қ": "K", "ғ": "K", "ҳ": "K", "k": "K", "g": "K", "h": "K", "q": "K",
        "р": "R", "r": "R"}


def text_to_visemes(text):
    out = []
    for ch in text.lower():
        if ch in _VOW:
            out.append(_VOW[ch])
        elif ch in _CON:
            out.append(_CON[ch])
        elif ch in " ,.;:!?—-…":
            out.append("_")
    # схлопнуть повторы
    res = []
    for v in out:
        if not res or res[-1] != v or v == "_":
            res.append(v)
    return res


def voice_activity(a, sr, hop=0.01):
    n = int(hop * sr)
    m = len(a) // n
    if m == 0:
        return np.zeros(1), hop
    e = np.sqrt((a[:m * n].reshape(m, n) ** 2).mean(1))
    return e, hop


class MouthTrack:
    """Кривые рта по времени: (open, width, round) на 100 Гц, под реальный звук и текст."""

    def __init__(self, wav_path, text):
        a, sr = read_wav(wav_path)
        self.dur = len(a) / sr
        e, hop = voice_activity(a, sr)
        self.hop = hop
        mx = max(float(np.percentile(e, 97)), 1e-4)
        env = np.clip(e / mx, 0, 1)
        env = np.convolve(env, np.ones(3) / 3, mode="same")
        voiced = env > 0.12
        vis = [v for v in text_to_visemes(text) if v != "_"] or ["A"]
        n = len(env)
        op = np.zeros(n); wd = np.ones(n); rd = np.zeros(n)
        idx = np.nonzero(voiced)[0]
        if len(idx):
            # равномерно размазываем визимы по озвученному времени
            pos = np.linspace(0, len(vis) - 1e-6, len(idx))
            for k, i in enumerate(idx):
                vz = VISEMES[vis[int(pos[k])]]
                op[i] = vz[0] * (0.45 + 0.75 * env[i])
                wd[i] = vz[1]
                rd[i] = vz[2]
        # сглаживание (коартикуляция)
        ker = np.ones(5) / 5
        self.op = np.clip(np.convolve(op, ker, mode="same"), 0, 1.1)
        self.wd = np.convolve(wd, ker, mode="same")
        self.rd = np.convolve(rd, ker, mode="same")
        self.env = env

    def at(self, t):
        i = int(t / self.hop)
        if i < 0 or i >= len(self.op):
            return (0.0, 1.0, 0.0), 0.0
        return (float(self.op[i]), float(self.wd[i]), float(self.rd[i])), float(self.env[i])


# ───────────── встроенный голос (если нет интернета/ключей) ─────────────
_FORM = {"A": (800, 1200), "E": (500, 1900), "I": (300, 2300), "O": (500, 900), "U": (320, 800)}


def babble_tts(text, path, pitch=120.0, rate=1.0):
    """Простой формантный синтез «бормотание» — работает всегда, без интернета."""
    vis = []
    for ch in text.lower():
        if ch in _VOW:
            vis.append(("v", _VOW[ch]))
        elif ch in _CON:
            vis.append(("c", _CON[ch]))
        elif ch in " ,.;:!?—-…":
            vis.append(("p", 0.18 if ch == " " else 0.32))
    out = []
    rng = np.random.RandomState(abs(hash(text)) % 99999)
    f0 = pitch
    for kind, val in vis:
        if kind == "v":
            dur = 0.11 / rate
            t = np.arange(int(dur * SR)) / SR
            f1, f2 = _FORM[val]
            ph = 2 * math.pi * np.cumsum(f0 * (1 + 0.04 * np.sin(t * 25)) / SR)
            src = sum(np.sin(ph * k) / k for k in range(1, 12))
            sig = src * (0.5 + 0.5 * np.sin(2 * math.pi * f1 * t) * 0.0)
            # грубые форманты: фильтр резонансами через усиление гармоник около f1,f2
            h = np.arange(1, 12)
            w = sum(np.sin(ph * k) / k * (math.exp(-((k * f0 - f1) / 250) ** 2) + 0.6 * math.exp(-((k * f0 - f2) / 350) ** 2) + 0.05) for k in h)
            env = np.minimum(1, np.minimum(t / 0.015, (dur - t) / 0.03))
            out.append(w * env * 0.35)
        elif kind == "c":
            dur = 0.06 / rate
            n = int(dur * SR)
            noise = rng.randn(n) * 0.12
            if val in ("M", "T", "K", "R"):
                t = np.arange(n) / SR
                noise = noise * 0.3 + 0.12 * np.sin(2 * math.pi * f0 * t)
            out.append(noise * np.hanning(n))
        else:
            out.append(np.zeros(int(val * SR / rate)))
    a = np.concatenate(out) if out else np.zeros(SR // 2)
    a = a / max(np.abs(a).max(), 1e-6) * 0.6
    write_wav(path, a)
    return len(a) / SR


class TTS:
    """Выбирает доступный синтезатор: ElevenLabs → edge-tts → gTTS → espeak → встроенный."""

    def __init__(self, cfg=None):
        self.cfg = cfg or {}
        self.eleven_key = self.cfg.get("elevenlabs_key") or os.environ.get("ELEVENLABS_API_KEY", "")
        self.default_voice = self.cfg.get("elevenlabs_voice") or os.environ.get("ELEVENLABS_VOICE", "")
        self.lang = self.cfg.get("lang", "ru")

    def synth(self, text, out_wav, voice=None, lang=None, pitch=None):
        lang = lang or self.lang
        tmp = out_wav + ".src"
        tried = []
        if self.eleven_key:
            try:
                import requests
                vid = (voice or {}).get("elevenlabs") or self.default_voice or "21m00Tcm4TlvDq8ikWAM"
                r = requests.post(f"https://api.elevenlabs.io/v1/text-to-speech/{vid}",
                                  headers={"xi-api-key": self.eleven_key, "accept": "audio/mpeg"},
                                  json={"text": text, "model_id": "eleven_multilingual_v2",
                                        "voice_settings": {"stability": 0.5, "similarity_boost": 0.75}}, timeout=120)
                if r.status_code == 200 and len(r.content) > 500:
                    open(tmp + ".mp3", "wb").write(r.content)
                    to_wav(tmp + ".mp3", out_wav)
                    return "elevenlabs"
                tried.append(f"elevenlabs {r.status_code}")
            except Exception as e:
                tried.append("elevenlabs " + str(e)[:60])
        try:
            import edge_tts, asyncio
            vname = (voice or {}).get("edge") or {"ru": "ru-RU-DmitryNeural", "en": "en-US-GuyNeural"}.get(lang, "ru-RU-DmitryNeural")
            async def go():
                await edge_tts.Communicate(text, vname).save(tmp + ".mp3")
            asyncio.run(go())
            to_wav(tmp + ".mp3", out_wav)
            return "edge-tts"
        except Exception as e:
            tried.append("edge " + str(e)[:40])
        try:
            from gtts import gTTS
            gTTS(text, lang=lang if lang in ("ru", "en", "tg") else "ru").save(tmp + ".mp3")
            to_wav(tmp + ".mp3", out_wav)
            return "gtts"
        except Exception as e:
            tried.append("gtts " + str(e)[:40])
        for exe in ("espeak-ng", "espeak"):
            if shutil.which(exe):
                try:
                    subprocess.run([exe, "-v", "ru" if lang == "ru" else "en", "-w", out_wav, text], check=True, timeout=60)
                    return exe
                except Exception:
                    pass
        babble_tts(text, out_wav, pitch=(pitch or 120.0))
        return "builtin"


def eleven_sfx(text, out_wav, key, dur=4.0):
    """Звуковые эффекты ElevenLabs (звонок, ветер, шаги …)."""
    import requests
    r = requests.post("https://api.elevenlabs.io/v1/sound-generation", headers={"xi-api-key": key},
                      json={"text": text, "duration_seconds": dur}, timeout=120)
    if r.status_code != 200:
        raise RuntimeError("sfx " + str(r.status_code))
    open(out_wav + ".mp3", "wb").write(r.content)
    to_wav(out_wav + ".mp3", out_wav)


def synth_ambience(kind, dur, path):
    """Генерация фонов без интернета: дождь, ветер, город, шаги."""
    n = int(dur * SR)
    rng = np.random.RandomState(5)
    noise = rng.randn(n).astype(np.float32)
    if kind == "rain":
        a = np.convolve(noise, np.ones(3) / 3, mode="same") * 0.22
    elif kind == "wind":
        a = np.convolve(noise, np.ones(400) / 400, mode="same") * 5 * (0.6 + 0.4 * np.sin(np.arange(n) / SR * 0.5))
    elif kind == "city":
        a = np.convolve(noise, np.ones(200) / 200, mode="same") * 3.0 * (0.8 + 0.2 * np.sin(np.arange(n) / SR * 0.3))
    else:
        a = noise * 0.0
    write_wav(path, a * 0.5)


def mix_audio(tracks, total, out_wav):
    """tracks: [(wav_path, start_sec, gain)] → один wav."""
    mix = np.zeros(int(total * SR) + SR, np.float32)
    for path, st, g in tracks:
        try:
            a, sr = read_wav(path)
        except Exception:
            continue
        if sr != SR:
            idx = (np.arange(int(len(a) * SR / sr)) * sr / SR).astype(int)
            a = a[np.clip(idx, 0, len(a) - 1)]
        i = int(st * SR)
        if i >= len(mix):
            continue
        seg = a[: len(mix) - i]
        mix[i:i + len(seg)] += seg * g
    pk = np.abs(mix).max()
    if pk > 0.98:
        mix = mix / pk * 0.98
    write_wav(out_wav, mix[: int(total * SR)])

# ════════════════════════════════════════════════════════════════════════
#  AI DIRECTOR (сценарий → таймлайн)  +  PHYSICS ENGINE  +  TIMELINE STUDIO (симуляция по кадрам)
# ════════════════════════════════════════════════════════════════════════
QUALITY = {
    "preview": dict(w=480, h=270, fps=12, shadow=1024, label="Предпросмотр 270p"),
    "low":     dict(w=854, h=480, fps=15, shadow=1024, label="Быстро 480p"),
    "normal":  dict(w=1280, h=720, fps=30, shadow=2048, label="720p · плавно 30 к/с"),
    "hd":      dict(w=1920, h=1080, fps=30, shadow=2048, label="HD 1080p · 30 к/с"),
}
ASPECTS = {"16:9": 1.0, "9:16": -1.0, "1:1": 0.0}


def quality_size(q, aspect="16:9"):
    Q = QUALITY[q]
    w, h = Q["w"], Q["h"]
    if aspect == "9:16":
        w, h = h, w
    elif aspect == "1:1":
        w = h
    return (w // 2) * 2, (h // 2) * 2


# ───────────── разбор сценария ─────────────
GREET = re.compile(r"^(привет|здравств|добрый|салом|hello|hi\b|hey)", re.I)
BYE = re.compile(r"^(пока|до свидания|до встречи|хайр|bye)", re.I)
ACTION_VERBS = [
    ("run", r"бежит|бегут|мчит|убегает|побежал|runs?\b|running"),
    ("walk", r"идёт|идет|идут|шагает|подходит|подошёл|подошел|приближается|гуляет|направляется|иде[тм]\b|walks?\b|меравад|меравем"),
    ("wave", r"машет|помахал|приветствует|waves?\b"),
    ("point", r"показывает|указывает|тычет|points?\b"),
    ("nod", r"кивает|кивнул|nods?\b"),
    ("shake", r"качает головой|мотает головой|отрицательно|shakes? head"),
    ("jump", r"прыгает|подпрыгивает|прыгнул|jumps?\b"),
    ("sit", r"садится|сел\b|сидит|sits?\b"),
    ("stand", r"встаёт|встает|поднимается|встал|stands?\b"),
    ("clap", r"хлопает|аплодирует|claps?\b"),
    ("dance", r"танцует|пляшет|dances?\b"),
    ("bow", r"кланяется|поклон|bows?\b"),
    ("shrug", r"пожимает плечами|shrugs?\b"),
    ("laugh", r"смеётся|смеется|хохочет|laughs?\b|механдад"),
    ("cry", r"плачет|рыдает|cries\b|cry\b|гиря"),
    ("think", r"думает|задумался|задумывается|thinks?\b"),
    ("fist", r"сжимает кулак|кулаки|clenches"),
    ("stretch", r"потягивается|stretches"),
    ("stop", r"останавливается|замирает|stops?\b"),
    ("turn", r"поворачивается|оборачивается|смотрит на|turns?\b|looks? at"),
]
EMO_WORDS = [
    ("excited", r"ура|круто|класс|здорово|отлично|супер|wow|вау|ого\b|!!"),
    ("happy", r"рад\b|рада\b|спасибо|прекрасно|замечательно|хорошо|отличн|весело|люблю|thank|great|nice"),
    ("sad", r"грустно|печально|жаль|прости|извини|плохо|одинок|скучаю|sad|sorry|афсус"),
    ("angry", r"злой|злюсь|ненавижу|дурак|идиот|хватит|прекрати|как ты мог|angry|hate|stop it"),
    ("scared", r"страшно|боюсь|помогите|ужас|осторожно|help|scared|afraid"),
    ("surprised", r"что\?!|не может быть|серьёзно\?|да ну|неужели|really\?!|what\?!"),
    ("curious", r"почему|зачем|как так|а что|интересно|why|how come"),
    ("thinking", r"хм+|ммм|может быть|наверное|думаю|hmm|maybe"),
    ("laugh", r"ха-?ха|хи-?хи|ахах|lol|haha"),
]
ENV_RULES = {
    "night": r"\bноч[ьиюе]|ночью|ночн|night|шаб",
    "evening": r"вечер|evening|бегоҳ",
    "sunset": r"закат|sunset",
    "morning": r"утр[оа]|рассвет|morning|субҳ",
    "overcast": r"пасмурн|облачн|overcast",
}
WEATHER_RULES = {
    "rain": r"дожд|ливень|rain|борон",
    "snow": r"снег|снеж|snow|барф",
    "leaves": r"ветер|ветрен|листь|wind",
    "fireflies": r"светляч|firefl",
    "smoke": r"дым|пожар|smoke|fire",
    "dust": r"пыль|dust",
}
SCENE_RULES = [("room", r"комнат|квартир|кухн|гостин|спальн|внутри|офис|room|inside|indoor|хона"),
               ("house", r"двор|сад\b|у дома|перед домом|дача|yard|garden|house|ҳавлӣ"),
               ("street", r"улиц|город|дорог|тротуар|street|road|city|кӯча")]


def detect_emotion(text, tag=None):
    if tag:
        key = tag.strip().lower()
        if key in EMO_ALIASES:
            return EMO_ALIASES[key]
        for k, v in EMO_ALIASES.items():
            if k in key:
                return v
    tl = text.lower()
    for emo, pat in EMO_WORDS:
        if re.search(pat, tl):
            return emo
    if tl.rstrip().endswith("?!"):
        return "surprised"
    if tl.rstrip().endswith("!"):
        return "excited"
    if tl.rstrip().endswith("?"):
        return "curious"
    if tl.rstrip().endswith("..."):
        return "thinking"
    return "neutral"


def parse_script(text):
    """→ dict(title, items=[{kind:'say'|'act'|'setting', ...}], names=[...])"""
    title = None
    items, names = [], []

    def add_name(n):
        if n and n not in names:
            names.append(n)
    for raw in text.replace("\r", "").split("\n"):
        line = raw.strip()
        if not line or line.startswith("#") and not line.startswith("# "):
            continue
        m = re.match(r"^(название|title)\s*[:：]\s*(.+)$", line, re.I)
        if m:
            title = m.group(2).strip(); continue
        m = re.match(r"^(сцена|место|локация|scene|setting|время|погода)\s*[:：]\s*(.+)$", line, re.I)
        if m:
            items.append({"kind": "setting", "text": m.group(2)}); continue
        if re.match(r"^[\(\[\*].+[\)\]\*]$", line):
            items.append({"kind": "act", "text": line.strip("()[]* ")}); continue
        m = re.match(r"^([^\s:：()\[\]]{1,22}(?:\s[^\s:：()\[\]]{1,22})?)\s*(?:[\(\[]([^\)\]]{1,40})[\)\]])?\s*[:：]\s*(.+)$", line)
        if m:
            name, tag, speech = m.group(1).strip(), m.group(2), m.group(3).strip()
            inline = re.findall(r"[\(\[]([^\)\]]+)[\)\]]", speech)
            speech = re.sub(r"\s*[\(\[][^\)\]]+[\)\]]\s*", " ", speech).strip()
            add_name(name)
            if speech:
                items.append({"kind": "say", "who": name, "text": speech, "tag": tag, "inline": inline})
            continue
        items.append({"kind": "act", "text": line})
    return dict(title=title, items=items, names=names)


def detect_env(text):
    tl = text.lower()
    light = None
    for k, pat in ENV_RULES.items():
        if re.search(pat, tl):
            light = k if light is None or k == "night" else light
    weather = [k for k, pat in WEATHER_RULES.items() if re.search(pat, tl)]
    kind = None
    for k, pat in SCENE_RULES:
        if re.search(pat, tl):
            kind = k
            break
    if light is None:
        light = "day"
    if "rain" in weather:
        light = {"day": "rain", "night": "rain_night", "evening": "rain_night"}.get(light, light)
    return light, weather, kind


def find_names_in(text, names):
    found = []
    tl = text.lower()
    for n in names:
        stem = n.lower()[:max(3, len(n) - 2)] if len(n) > 4 else n.lower()
        pos = tl.find(stem)
        if pos >= 0:
            found.append((pos, n))
    found.sort()
    return [n for _, n in found]


def free_spot(scene, x, y, r=0.5):
    if not scene.blocked(x, y, r):
        return x, y
    for rad in np.arange(0.5, 6.0, 0.5):
        for a in np.linspace(0, 2 * math.pi, 12, endpoint=False):
            nx, ny = x + rad * math.cos(a), y + rad * math.sin(a)
            if not scene.blocked(nx, ny, r):
                return nx, ny
    return x, y


def build_timeline(script_text, scene, assets, tts, job_dir, settings=None, log=None):
    """Главная функция AI-режиссёра. assets — список id персонажей. Возвращает dict-таймлайн."""
    settings = settings or {}
    log = log or (lambda *a: None)
    sc = parse_script(script_text)
    all_text = script_text
    light, weather, _ = detect_env(all_text)
    if scene.indoor and light == "day":
        light = "indoor"
    if settings.get("light"):
        light = settings["light"]
    names = list(sc["names"])
    # персонажи, упомянутые только в действиях
    for it in sc["items"]:
        if it["kind"] == "act":
            for cand in re.findall(r"\b([А-ЯЁA-Z][а-яёa-z]{2,})\b", it["text"]):
                if any(re.search(p, it["text"].lower()) for _, p in ACTION_VERBS) and cand not in names and len(names) < 4 \
                        and cand.lower() not in ("сцена", "камера", "ночь", "день"):
                    pass
    if not names:
        names = ["Герой"]
    names = names[:6]
    cast = []
    used = {}
    ax0, ax1, ay0, ay1 = scene.walk_rect
    cx, cy = (ax0 + ax1) / 2, (ay0 + ay1) / 2
    n = len(names)
    for i, nm in enumerate(names):
        aid = assets[i % len(assets)]
        used[aid] = used.get(aid, 0) + 1
        var = used[aid] - 1
        off = (i - (n - 1) / 2) * 1.9
        if scene.kind == "street":
            px, py, hd = cx + off * 0.9, cy - 3.0, math.pi / 2 if i % 2 == 0 else -math.pi / 2
            px, py = (-1.1 + i * 2.2 - (n - 1) * 1.1 * 0 + 0.0, -4.0 + (0.6 if i % 2 else 0))
            hd = 0.0 if i % 2 == 0 else math.pi
            if n > 2:
                a = 2 * math.pi * i / n
                px, py = 1.7 * math.cos(a), -4.0 + 1.7 * math.sin(a)
                hd = a + math.pi
        else:
            px, py = cx + off, cy
            hd = -math.pi / 2 if scene.kind != "room" else -math.pi / 2
            if n == 2:
                px, py = cx + (-1.1 if i == 0 else 1.1), cy
                hd = 0.0 if i == 0 else math.pi
        px, py = free_spot(scene, px, py, 0.5)
        cast.append(dict(id=f"c{i}", name=nm, asset=aid, variant=var, pos=[round(px, 3), round(py, 3)],
                         heading=round(hd, 4), height=1.75 + 0.05 * ((i * 37) % 3 - 1), voice=settings.get("voices", {}).get(nm, {})))
    byname = {c["name"]: c for c in cast}
    events, shots, audio = [], [], []
    t = 0.7
    # вступительный общий план
    intro = 2.6
    shots.append(dict(t0=0.0, t1=intro, type="wide", focus="all", move="crane"))
    t = intro
    # заголовок
    last_speaker = cast[0]["id"]
    n_say = 0
    os.makedirs(job_dir, exist_ok=True)

    def listener_of(cid):
        others = [c["id"] for c in cast if c["id"] != cid]
        if not others:
            return None
        if last_speaker in others:
            return last_speaker
        return others[0]

    def add_shot(t0, t1, typ, focus, **kw):
        shots.append(dict(t0=round(t0, 3), t1=round(t1, 3), type=typ, focus=focus, **kw))

    def action_events(text, t0, actor):
        """Преобразует описание действия в события; возвращает (длительность, список событий, тип плана)."""
        tl = text.lower()
        who_list = find_names_in(text, [c["name"] for c in cast])
        subj = byname[who_list[0]]["id"] if who_list else actor
        target = byname[who_list[1]]["id"] if len(who_list) > 1 else None
        evs, dur, shot_t = [], 1.5, "medium"
        for kind, pat in ACTION_VERBS:
            if not re.search(pat, tl):
                continue
            if kind in ("walk", "run"):
                tgt = target
                if tgt is None and len(cast) > 1:
                    # «подходит» без цели → к собеседнику
                    if re.search(r"подход|приближ", tl):
                        tgt = [c["id"] for c in cast if c["id"] != subj][0]
                ev = dict(t=round(t0, 3), type=kind, who=subj)
                if tgt:
                    ev["to_char"] = tgt; ev["dist"] = 1.5
                    dur = 3.2 if kind == "walk" else 2.2
                else:
                    ev["fwd"] = 5.0 if kind == "walk" else 7.0
                    dur = 3.5
                ev["dur"] = dur
                evs.append(ev); shot_t = "follow"
            elif kind == "stop":
                evs.append(dict(t=round(t0, 3), type="stop", who=subj, dur=0.5)); dur = 0.6
            elif kind == "sit":
                evs.append(dict(t=round(t0, 3), type="mode", who=subj, mode="sit", dur=1.0)); dur = 1.4
            elif kind == "stand":
                evs.append(dict(t=round(t0, 3), type="mode", who=subj, mode="idle", dur=1.0)); dur = 1.0
            elif kind == "turn":
                ev = dict(t=round(t0, 3), type="turn", who=subj, dur=0.8)
                if target:
                    ev["to_char"] = target
                evs.append(ev); dur = 1.0
            elif kind == "dance":
                evs.append(dict(t=round(t0, 3), type="mode", who=subj, mode="dance", dur=3.5)); dur = 3.5
                evs.append(dict(t=round(t0 + 3.5, 3), type="mode", who=subj, mode="idle", dur=0.1)); shot_t = "wide"
            else:
                d = {"jump": 1.0, "wave": 2.0, "clap": 2.5, "laugh": 2.2, "cry": 2.6, "bow": 1.6, "nod": 1.0, "shake": 1.2,
                     "shrug": 1.4, "think": 2.4, "point": 1.8, "fist": 1.5, "stretch": 2.0}.get(kind, 1.6)
                evs.append(dict(t=round(t0, 3), type="act", who=subj, name=kind, dur=d)); dur = max(dur, d)
                if kind == "laugh":
                    evs.append(dict(t=round(t0, 3), type="emote", who=subj, emotion="laugh", dur=d))
                if kind == "cry":
                    evs.append(dict(t=round(t0, 3), type="emote", who=subj, emotion="cry", dur=d))
            break
        else:
            return 1.4, [], "medium", subj
        return dur, evs, shot_t, subj

    for it in sc["items"]:
        if it["kind"] == "setting":
            continue
        if it["kind"] == "act":
            d, evs, st, subj = action_events(it["text"], t, last_speaker)
            if evs:
                events += evs
                dd = max(e.get("dur", 1) for e in evs)
                if st == "follow":
                    add_shot(t, t + dd + 0.3, "follow", subj)
                elif st == "wide":
                    add_shot(t, t + dd + 0.3, "wide", "all", move="push")
                else:
                    add_shot(t, t + dd + 0.3, "medium", subj)
                t += dd + 0.35
            continue
        # реплика
        c = byname[it["who"]]
        cid = c["id"]
        lst = listener_of(cid)
        text = it["text"]
        wav = os.path.join(job_dir, f"line{n_say:03d}.wav")
        try:
            engine = tts.synth(text, wav, voice=c.get("voice"), lang=settings.get("lang", "ru"),
                               pitch=105 + (hash(c["name"]) % 60))
            a, sr = read_wav(wav)
            dur = len(a) / sr
            log(f"озвучка {n_say + 1}: {engine} {dur:.1f}с")
        except Exception as e:
            log("TTS ошибка: " + str(e))
            dur = max(1.2, 0.07 * len(text))
            wav = None
        emo = detect_emotion(text, it.get("tag"))
        events.append(dict(t=round(t, 3), dur=round(dur + 0.1, 3), who=cid, type="say", text=text, audio=os.path.basename(wav) if wav else None,
                           emotion=emo, to=lst))
        if wav:
            audio.append(dict(file=os.path.basename(wav), t=round(t, 3), gain=1.0))
        if lst:
            events.append(dict(t=round(max(t - 0.25, 0), 3), type="turn", who=cid, to_char=lst, dur=0.5))
            events.append(dict(t=round(t, 3), type="look", who=lst, at_char=cid, dur=round(dur + 0.3, 3)))
            events.append(dict(t=round(t, 3), type="emote", who=lst, emotion="curious" if emo in ("excited", "surprised", "neutral") else "neutral",
                               dur=round(dur, 3), weight=0.35))
        # жесты по смыслу
        if GREET.match(text) or BYE.match(text):
            events.append(dict(t=round(t + 0.1, 3), type="act", who=cid, name="wave", dur=min(2.0, dur)))
        elif re.match(r"^(да|ага|конечно|yes|ҳа)\b", text.lower()):
            events.append(dict(t=round(t + 0.1, 3), type="act", who=cid, name="nod", dur=0.9))
        elif re.match(r"^(нет|no\b|не\b|не-а)", text.lower()):
            events.append(dict(t=round(t + 0.1, 3), type="act", who=cid, name="shake", dur=1.1))
        for inl in it.get("inline", []):
            d2, evs, st, subj = action_events(inl if find_names_in(inl, [x["name"] for x in cast]) else c["name"] + " " + inl, t + 0.2, cid)
            for e in evs:
                if e["type"] in ("walk", "run"):
                    e["t"] = round(t + 0.2, 3)
            events += evs
        # план
        strong = emo in ("excited", "sad", "angry", "scared", "surprised", "laugh", "cry")
        if n_say == 0 and len(cast) > 1:
            typ = "two"
        elif strong:
            typ = "close"
        elif len(cast) > 1 and n_say % 3 == 2:
            typ = "ots"
        else:
            typ = "medium"
        kw = {}
        if dur > 3.5 and typ in ("medium", "close"):
            kw["move"] = "push"
        if typ in ("medium", "close", "ots"):
            kw["az"] = (SHOT_DEFAULTS[typ]["az"]) * (1 if n_say % 2 == 0 else -1)
        add_shot(t - 0.1, t + dur + 0.35, typ, cid if typ != "two" else "all", **kw)
        last_speaker = cid
        t += dur + 0.45
        n_say += 1
    # финал
    end_hold = 1.6
    add_shot(t, t + end_hold, "wide", "all", move="pull")
    total = t + end_hold
    # склеить шоты без дыр
    shots.sort(key=lambda s: s["t0"])
    for i in range(len(shots) - 1):
        shots[i]["t1"] = shots[i + 1]["t0"]
    shots[-1]["t1"] = total
    if settings.get("ambience", True):
        for w in weather:
            if w in ("rain", "leaves"):
                audio.append(dict(file=f"amb_{w}.wav", t=0.0, gain=0.35, ambience=("rain" if w == "rain" else "wind"), dur=total))
        if scene.kind == "street" and not weather:
            audio.append(dict(file="amb_city.wav", t=0.0, gain=0.25, ambience="city", dur=total))
    music = settings.get("music")
    if music:
        audio.append(dict(file=music, t=0.0, gain=0.3, music=True))
    tl = dict(title=sc["title"] or "Мультфильм", total=round(total, 2), light=light, weather=weather, cast=cast, events=events,
              shots=shots, audio=audio, keyframes=[], subtitles=bool(settings.get("subtitles", True)), scene=getattr(scene, "name", "scene"))
    return tl


# ───────────── PHYSICS + SIMULATION ─────────────
class Prop:
    def __init__(self, kind, pos, vel, radius=0.18, color=(0.9, 0.2, 0.2)):
        self.kind, self.pos, self.vel, self.r = kind, np.array(pos, dtype=np.float64), np.array(vel, dtype=np.float64), radius
        self.color = color
        self.spin = 0.0

    def mesh(self):
        if self.kind == "ball":
            V, F, N = make_sphere(12, 8)
            return Mesh("prop", V * self.r + self.pos, F, Material("ball", self.color), N, cull=True, tag="prop")
        V, F, N = make_box((self.r * 2,) * 3, (0, 0, 0))
        R = rot_z(self.spin)
        return Mesh("prop", V @ R.T + self.pos, F, Material("box", self.color), N @ R.T, cull=True, tag="prop")


class FrameState:
    __slots__ = ("t", "chars", "cam", "shot", "caption", "fade", "props", "focus")


class Sim:
    """Физика + события → состояние сцены на каждый кадр (детерминированно)."""
    G = 9.8

    def __init__(self, scene, tl, chars, job_dir, fps, W, H):
        self.scene, self.tl, self.fps, self.W, self.H = scene, tl, fps, W, H
        self.chars = chars  # id -> Character
        self.job_dir = job_dir
        self.states = {}
        for i, c in enumerate(tl["cast"]):
            ch = chars[c["id"]]
            z = scene.ground_height(c["pos"][0], c["pos"][1])
            cs = CharState(c["id"], ch, (c["pos"][0], c["pos"][1], z), c["heading"], seed=i * 17 + 3)
            self.states[c["id"]] = cs
        self.tracks = {}
        for e in tl["events"]:
            if e["type"] == "say" and e.get("audio"):
                p = os.path.join(job_dir, e["audio"])
                if os.path.exists(p):
                    try:
                        self.tracks[id(e)] = MouthTrack(p, e["text"])
                    except Exception:
                        pass
        self.props = []
        self.started = set()
        self.cam = CameraDirector(scene, W, H)
        self.targets = {}

    # ---- события ----
    def _start(self, i, e, t):
        cs = self.states.get(e.get("who"))
        k = e["type"]
        if cs is None:
            return
        if k in ("walk", "run"):
            cs.run = k == "run"
            cs.mode = k
            if "to" in e:
                self.targets[cs.id] = ("pt", np.array(e["to"][:2], dtype=np.float64))
            elif "to_char" in e:
                self.targets[cs.id] = ("char", e["to_char"], e.get("dist", 1.5))
            else:
                d = np.array([math.cos(cs.heading), math.sin(cs.heading)]) * e.get("fwd", 4.0)
                self.targets[cs.id] = ("pt", cs.pos[:2] + d)
        elif k == "stop":
            self.targets.pop(cs.id, None); cs.mode = "idle"
        elif k == "mode":
            cs.mode = e["mode"]
            if e["mode"] != "sit":
                pass
            if e["mode"] in ("sit", "idle", "dance"):
                self.targets.pop(cs.id, None)
        elif k == "act" and e["name"] == "jump":
            cs.vz = 3.3; cs.airborne = True
        elif k == "place":
            cs.pos[:2] = e["pos"][:2]
        elif k == "prop":
            self.props.append(Prop(e.get("kind", "ball"), e["pos"], e.get("vel", [0, 0, 0]), e.get("r", 0.18)))

    def _char_move(self, cs, dt):
        tgt = self.targets.get(cs.id)
        moving = False
        if tgt is not None and cs.mode in ("walk", "run"):
            if tgt[0] == "pt":
                goal = tgt[1]
            else:
                o = self.states[tgt[1]]
                dvec = cs.pos[:2] - o.pos[:2]
                dist = np.linalg.norm(dvec)
                goal = o.pos[:2] + (dvec / max(dist, 1e-6)) * tgt[2]
            d = goal - cs.pos[:2]
            dist = float(np.linalg.norm(d))
            if dist < 0.12:
                self.targets.pop(cs.id, None)
                cs.mode = "idle"
                if tgt[0] == "char":
                    cs.turn_to = tgt[1]
            else:
                want = math.atan2(d[1], d[0])
                cs.heading += clamp(wrap_pi(want - cs.heading), -7 * dt, 7 * dt)
                sp = (3.4 if cs.run else 1.45) * cs.char.height / 1.75
                sp = min(sp, dist / dt)
                step = np.array([math.cos(cs.heading), math.sin(cs.heading)]) * sp * dt
                for ax in ((step[0], step[1]), (step[0], 0.0), (0.0, step[1])):
                    nx, ny = cs.pos[0] + ax[0], cs.pos[1] + ax[1]
                    if not self.scene.blocked(nx, ny, 0.3, cs.pos[2]) and self._free_of_chars(cs, nx, ny):
                        cs.pos[0], cs.pos[1] = nx, ny
                        moving = True
                        break
                cs.speed = sp
                stride = 1.15 * cs.char.leg_len / 0.7 * (1.9 if cs.run else 1.0)
                cs.phase += 2 * math.pi * (sp / stride) * dt
        if not moving and cs.mode in ("walk", "run") and tgt is None:
            cs.mode = "idle"
        # вертикаль
        gh = self.scene.ground_height(cs.pos[0], cs.pos[1])
        if cs.airborne:
            cs.vz -= self.G * dt
            cs.pos[2] += cs.vz * dt
            if cs.pos[2] <= gh and cs.vz < 0:
                cs.pos[2] = gh; cs.vz = 0.0; cs.airborne = False
        else:
            cs.pos[2] += (gh - cs.pos[2]) * min(1.0, 18 * dt)

    def _free_of_chars(self, cs, nx, ny):
        for o in self.states.values():
            if o is cs:
                continue
            if math.hypot(o.pos[0] - nx, o.pos[1] - ny) < 0.55 and math.hypot(o.pos[0] - cs.pos[0], o.pos[1] - cs.pos[1]) >= 0.55 - 1e-3:
                return False
        return True

    def _props(self, dt):
        lo_g = self.scene.ground_height
        for p in self.props:
            p.vel[2] -= self.G * dt
            p.pos += p.vel * dt
            g = lo_g(p.pos[0], p.pos[1]) + p.r
            if p.pos[2] < g:
                p.pos[2] = g
                if p.vel[2] < 0:
                    p.vel[2] *= -0.55
                p.vel[:2] *= 0.985
            for _, lo, hi in self.scene.colliders:
                if lo[0] - p.r < p.pos[0] < hi[0] + p.r and lo[1] - p.r < p.pos[1] < hi[1] + p.r and lo[2] < p.pos[2] < hi[2] + p.r:
                    dx = min(p.pos[0] - (lo[0] - p.r), (hi[0] + p.r) - p.pos[0])
                    dy = min(p.pos[1] - (lo[1] - p.r), (hi[1] + p.r) - p.pos[1])
                    if dx < dy:
                        p.pos[0] += (-dx if p.pos[0] < (lo[0] + hi[0]) / 2 else dx); p.vel[0] *= -0.5
                    else:
                        p.pos[1] += (-dy if p.pos[1] < (lo[1] + hi[1]) / 2 else dy); p.vel[1] *= -0.5
            p.spin += p.vel[0] * dt

    # ---- главный цикл ----
    def run(self, progress=None):
        tl, fps = self.tl, self.fps
        n = int(math.ceil(tl["total"] * fps)) + 1
        dt = 1.0 / fps
        events = sorted(tl["events"], key=lambda e: e["t"])
        shots = tl["shots"]
        frames = []
        kf = tl.get("keyframes", [])
        for f in range(n):
            t = f * dt
            for i, e in enumerate(events):
                if i not in self.started and t >= e["t"] - 1e-9:
                    self.started.add(i)
                    self._start(i, e, t)
            # сброс «непрерывных» параметров
            emo_target = {cid: "neutral" for cid in self.states}
            emo_w = {cid: 1.0 for cid in self.states}
            for cs in self.states.values():
                cs.speaking = False; cs.overlay = None; cs.mouth = (0.0, 1.0, 0.0); cs.speech_energy = 0.0
                cs.look_at = None
            face_turn = {}
            for e in events:
                if e["t"] > t + 1e-9:
                    break
                cs = self.states.get(e.get("who"))
                if cs is None:
                    continue
                dur = e.get("dur", 1.0)
                active = e["t"] <= t < e["t"] + dur
                k = e["type"]
                if k == "say" and active:
                    cs.speaking = True
                    tr = self.tracks.get(id(e))
                    if tr:
                        (cs.mouth), cs.speech_energy = tr.at(t - e["t"])
                    else:
                        ph = (t - e["t"]) * 11
                        cs.mouth = (0.5 + 0.45 * math.sin(ph) * math.sin(ph * 0.37), 1.0 + 0.2 * math.sin(ph * 0.5), 0.0)
                        cs.speech_energy = 0.6
                    emo_target[cs.id] = e.get("emotion", "neutral"); emo_w[cs.id] = 1.0
                    if e.get("to"):
                        face_turn[cs.id] = e["to"]
                elif k == "emote" and active:
                    emo_target[cs.id] = e["emotion"]; emo_w[cs.id] = e.get("weight", 1.0)
                elif k == "act" and active and e["name"] != "jump":
                    cs.overlay = (e["name"], e["t"], dur)
                elif k == "look" and active:
                    o = self.states.get(e.get("at_char"))
                    if o:
                        cs.look_at = o.pos + np.array([0, 0, o.char.height * 0.92])
                    elif "at" in e:
                        cs.look_at = np.array(e["at"], dtype=np.float64)
                    face_turn.setdefault(cs.id, e.get("at_char"))
                elif k == "turn" and active:
                    face_turn[cs.id] = e.get("to_char")
                    if "angle" in e:
                        cs.heading += clamp(wrap_pi(math.radians(e["angle"]) - cs.heading), -4 * dt, 4 * dt)
            for cid, cs in self.states.items():
                if cs.mode in ("walk", "run") and cs.id in self.targets:
                    pass
                else:
                    ft = face_turn.get(cid) or (cs.turn_to if cs.mode == "idle" and cs.turn_to else None)
                    o = self.states.get(ft) if ft else None
                    if o is not None and cs.mode in ("idle", "sit", "dance"):
                        want = math.atan2(o.pos[1] - cs.pos[1], o.pos[0] - cs.pos[0])
                        cs.heading += clamp(wrap_pi(want - cs.heading), -5 * dt, 5 * dt)
                self._char_move(cs, dt)
                tgtE = EMOTIONS.get(emo_target[cid], EMOTIONS["neutral"])
                w = emo_w[cid]
                for k in cs.emo_cur:
                    goal = tgtE[k] * w
                    cs.emo_cur[k] += (goal - cs.emo_cur[k]) * min(1.0, 8 * dt)
                if cs.look_at is None and cs.mode == "idle" and cs.turn_to:
                    o = self.states.get(cs.turn_to)
                    if o:
                        cs.look_at = o.pos + np.array([0, 0, o.char.height * 0.92])
            self._props(dt)
            # корректировка столкновений персонажей между собой
            sl = list(self.states.values())
            for a in range(len(sl)):
                for b in range(a + 1, len(sl)):
                    d = sl[b].pos[:2] - sl[a].pos[:2]
                    dist = float(np.linalg.norm(d))
                    if 1e-4 < dist < 0.5:
                        push = d / dist * (0.5 - dist) / 2
                        sl[a].pos[:2] -= push; sl[b].pos[:2] += push
            # камера
            shot = shots[-1]
            for s in shots:
                if s["t0"] <= t < s["t1"]:
                    shot = s
                    break
            cam = self.cam.get(shot, self.states, t)
            fs = FrameState()
            fs.t = t
            fs.chars = [c.snapshot() for c in self.states.values()]
            fs.cam, fs.shot = cam, shot
            fs.caption = None
            for e in events:
                if e["type"] == "say" and e["t"] <= t < e["t"] + e.get("dur", 1) and tl.get("subtitles", True):
                    nm = [c["name"] for c in tl["cast"] if c["id"] == e["who"]][0]
                    fs.caption = f"{nm}: {e['text']}"
            fade = 0.0
            if t < 0.5:
                fade = 1 - t / 0.5
            if t > tl["total"] - 0.8:
                fade = max(fade, (t - (tl["total"] - 0.8)) / 0.8)
            fs.fade = clamp(fade)
            fs.props = [Prop(p.kind, p.pos.copy(), p.vel.copy(), p.r, p.color) for p in self.props]
            for p0, p1 in zip(fs.props, self.props):
                p0.spin = p1.spin
            fs.focus = np.mean([c.pos for c in fs.chars], 0) + np.array([0, 0, 1.0])
            frames.append(fs)
            if progress and f % 20 == 0:
                progress("sim", f, n)
        # покадровые правки (Timeline Studio)
        self._apply_keyframes(frames, kf)
        return frames

    def _apply_keyframes(self, frames, kf):
        if not kf:
            return
        for fs in frames:
            fs.chars = list(fs.chars)
        self.kf = kf


def apply_keyframes_to_pose(pose, cid, frame_idx, keyframes):
    """Ключи вида {frame, who, bone, rot:[rx,ry,rz]} — линейная интерполяция между соседними ключами одной кости."""
    by = {}
    for k in keyframes:
        if k.get("who") == cid:
            by.setdefault(k["bone"], []).append(k)
    for bone, ks in by.items():
        ks.sort(key=lambda k: k["frame"])
        if frame_idx < ks[0]["frame"] or frame_idx > ks[-1]["frame"]:
            continue
        for a, b in zip(ks, ks[1:]):
            if a["frame"] <= frame_idx <= b["frame"]:
                u = (frame_idx - a["frame"]) / max(b["frame"] - a["frame"], 1)
                r = np.array(a["rot"], float) * (1 - u) + np.array(b["rot"], float) * u
                pose.rot[bone] = r
                break
        else:
            pose.rot[bone] = np.array(ks[-1]["rot"], float)

# ════════════════════════════════════════════════════════════════════════
#  RENDER ENGINE: проект → кадры → mp4 (+ звук), субтитры, предпросмотр
# ════════════════════════════════════════════════════════════════════════
def scene_from_model(path, name="Сцена"):
    meshes = load_model_file(path)
    sb = SceneBuilder(name, "custom")
    allv = np.concatenate([m.V for m in meshes])
    lo, hi = allv.min(0), allv.max(0)
    for m in meshes:
        m.cull = False
        sb.scene.meshes.append(m)
    sb.box("Ground", ((lo[0] + hi[0]) / 2, (lo[1] + hi[1]) / 2, lo[2] - 0.1), (hi[0] - lo[0] + 20, hi[1] - lo[1] + 20, 0.2),
           sb.mat("ground", (0.4, 0.42, 0.4)), "ground")
    sb.scene.camera = None
    return sb.done()


def load_scene_spec(spec):
    """'builtin:street' | путь к папке сцены (скрипт Blender .py / модель .glb/.obj)."""
    if isinstance(spec, str) and spec.startswith("builtin:"):
        return SCENE_BUILDERS[spec.split(":", 1)[1]]()
    files = []
    for root, _, fs in os.walk(spec):
        for f in fs:
            files.append(os.path.join(root, f))
    py = [f for f in files if f.lower().endswith(".py")]
    if py:
        py.sort(key=lambda f: -os.path.getsize(f))
        return read_blender_script(py[0], name=os.path.basename(spec.rstrip("/")))
    mods = [f for f in files if f.lower().endswith((".glb", ".gltf", ".obj"))]
    if mods:
        mods.sort(key=lambda f: -os.path.getsize(f))
        return scene_from_model(mods[0], os.path.basename(spec.rstrip("/")))
    raise ValueError("В папке сцены нет .py-скрипта Blender или модели .glb/.obj")


_FONT = {}


def get_font(size):
    if size in _FONT:
        return _FONT[size]
    from PIL import ImageFont
    f = None
    for p in ("/usr/share/fonts/truetype/dejavu/DejaVuSans-Bold.ttf", "/usr/share/fonts/truetype/dejavu/DejaVuSans.ttf",
              "/usr/share/fonts/dejavu/DejaVuSans.ttf", "/usr/share/fonts/TTF/DejaVuSans.ttf",
              "/usr/share/fonts/truetype/liberation/LiberationSans-Bold.ttf", "/Library/Fonts/Arial.ttf",
              "C:/Windows/Fonts/arial.ttf", os.path.join(BASE_DIR, "font.ttf")):
        if os.path.exists(p):
            try:
                f = ImageFont.truetype(p, size)
                break
            except Exception:
                pass
    if f is None:
        f = ImageFont.load_default()
    _FONT[size] = f
    return f


def draw_caption(img, text, W, H):
    from PIL import Image, ImageDraw
    size = max(14, int(min(W, H) * (0.045 if W >= H else 0.04)))
    font = get_font(size)
    pil = Image.fromarray(img[:, :, ::-1])
    dr = ImageDraw.Draw(pil, "RGBA")
    maxw = int(W * 0.88)
    words, lines, cur = text.split(), [], ""
    for w in words:
        test = (cur + " " + w).strip()
        if dr.textlength(test, font=font) <= maxw:
            cur = test
        else:
            lines.append(cur); cur = w
    if cur:
        lines.append(cur)
    lines = lines[-3:]
    lh = int(size * 1.25)
    bh = lh * len(lines) + size // 2
    y0 = H - bh - int(H * 0.05)
    dr.rounded_rectangle((int(W * 0.04), y0, int(W * 0.96), y0 + bh), radius=size // 2, fill=(0, 0, 0, 150))
    for i, ln in enumerate(lines):
        tw = dr.textlength(ln, font=font)
        dr.text(((W - tw) / 2, y0 + size // 4 + i * lh), ln, font=font, fill=(255, 255, 255, 255))
    return np.asarray(pil)[:, :, ::-1].copy()


class RenderJob:
    def __init__(self, job_dir, quality="normal", aspect="16:9"):
        self.dir = job_dir
        self.proj = json.load(open(os.path.join(job_dir, "project.json"), encoding="utf-8"))
        self.tl = json.load(open(os.path.join(job_dir, "timeline.json"), encoding="utf-8"))
        Q = QUALITY[quality]
        self.W, self.H = quality_size(quality, aspect)
        self.fps = Q["fps"]
        self.quality = quality
        self.shadow = Q["shadow"]
        self.scene = load_scene_spec(self.proj["scene"])
        self.chars = {}
        for c in self.tl["cast"]:
            folder = self.proj["assets"][c["asset"]]
            self.chars[c["id"]] = load_character(folder, c["name"], c.get("height", 1.75), c.get("variant", 0))
        self.renderer = Renderer(self.scene, self.W, self.H, shadow_res=self.shadow, quality=quality)
        self.light = get_light(self.tl.get("light", "day"), self.scene)
        self.frames = None
        self.particles = self._make_particles()

    def _make_particles(self):
        systems = []
        for i, w in enumerate(self.tl.get("weather", [])):
            if w in ("rain", "snow", "leaves", "fireflies", "dust"):
                systems.append(Particles(w, intensity=1.0 if self.quality != "preview" else 0.5, seed=3 + i,
                                         wind=(3.0, 1.0) if w in ("rain", "leaves") else (0.6, 0.0)))
            elif w == "smoke":
                systems.append(Particles("smoke", focus=None, intensity=1.0, seed=9))
        return ParticleStack(systems) if systems else None

    def simulate(self, progress=None):
        sim = Sim(self.scene, self.tl, self.chars, self.dir, self.fps, self.W, self.H)
        self.frames = sim.run(progress)
        return self.frames

    def render_frame(self, i):
        fs = self.frames[i]
        meshes = []
        kf = self.tl.get("keyframes", [])
        for cs in fs.chars:
            pose = make_pose(cs, fs.t)
            if kf:
                apply_keyframes_to_pose(pose, cs.id, i, kf)
            meshes += cs.char.build(pose, cs.pos, cs.heading)
        for p in fs.props:
            meshes.append(p.mesh())
        if self.particles is not None:
            self.particles.focus = fs.focus
        img = self.renderer.render(fs.cam, meshes, self.light, t=fs.t, particles=self.particles, fade=fs.fade)
        if fs.caption:
            img = draw_caption(img, fs.caption, self.W, self.H)
        return img

    def build_audio(self, out_wav):
        tracks = []
        for a in self.tl.get("audio", []):
            p = os.path.join(self.dir, a["file"])
            if a.get("ambience") and not os.path.exists(p):
                synth_ambience(a["ambience"], a.get("dur", self.tl["total"]), p)
            if os.path.exists(p):
                if a.get("music"):
                    q = p + ".music.wav"
                    if not os.path.exists(q):
                        to_wav(p, q)
                    p = q
                tracks.append((p, a.get("t", 0.0), a.get("gain", 1.0)))
        if not tracks:
            return None
        mix_audio(tracks, self.tl["total"], out_wav)
        return out_wav


_RJ = None


def _worker_frame(i):
    return i, _RJ.render_frame(i)


def write_progress(job_dir, **kw):
    try:
        with open(os.path.join(job_dir, "progress.json"), "w") as f:
            json.dump(kw, f)
    except Exception:
        pass


def render_video(job_dir, out_path, quality="normal", aspect="16:9", workers=None, log=None):
    global _RJ
    t00 = time.time()
    write_progress(job_dir, stage="prepare", done=0, total=0, t0=t00)
    rj = RenderJob(job_dir, quality, aspect)
    rj.simulate()
    _RJ = rj
    n = len(rj.frames)
    write_progress(job_dir, stage="audio", done=0, total=n, fps=rj.fps, t0=t00)
    wav = rj.build_audio(os.path.join(job_dir, "mix.wav"))
    cmd = [ffmpeg_bin(), "-y", "-loglevel", "error", "-f", "rawvideo", "-pix_fmt", "bgr24", "-s", f"{rj.W}x{rj.H}",
           "-r", str(rj.fps), "-i", "-"]
    if wav:
        cmd += ["-i", wav]
    cmd += ["-c:v", "libx264", "-preset", "veryfast", "-crf", "20", "-r", str(rj.fps), "-pix_fmt", "yuv420p"]
    if wav:
        cmd += ["-c:a", "aac", "-b:a", "128k", "-shortest"]
    cmd += ["-movflags", "+faststart", out_path]
    ff = subprocess.Popen(cmd, stdin=subprocess.PIPE)
    workers = workers or max(1, min(os.cpu_count() or 1, 4))
    t0 = time.time()
    done = 0
    try:
        if workers > 1 and hasattr(os, "fork"):
            import multiprocessing as mp
            ctx = mp.get_context("fork")
            with ctx.Pool(workers) as pool:
                for i, img in pool.imap(_worker_frame, range(n), chunksize=6):
                    ff.stdin.write(img.tobytes())
                    done += 1
                    if done % 3 == 0 or done == n:
                        el = time.time() - t0
                        write_progress(job_dir, stage="render", done=done, total=n, fps=rj.fps, eta=el / done * (n - done), t0=t00)
        else:
            for i in range(n):
                ff.stdin.write(rj.render_frame(i).tobytes())
                done += 1
                el = time.time() - t0
                write_progress(job_dir, stage="render", done=done, total=n, fps=rj.fps, eta=el / done * (n - done), t0=t00)
    finally:
        write_progress(job_dir, stage="finalize", done=n, total=n, fps=rj.fps, t0=t00)
        try:
            ff.stdin.close()
        except Exception:
            pass
        ff.wait()
    write_progress(job_dir, stage="done", done=n, total=n, fps=rj.fps, eta=0, t0=t00)
    return out_path


def render_single_frame(job_dir, frame_idx, out_png, quality="normal", aspect="16:9"):
    rj = RenderJob(job_dir, quality, aspect)
    rj.simulate()
    i = max(0, min(frame_idx, len(rj.frames) - 1))
    cv2.imwrite(out_png, rj.render_frame(i))
    return i, len(rj.frames)


def render_storyboard(job_dir, out_png, cols=3):
    """Раскадровка: по одному кадру на каждый план (быстро, без видео)."""
    rj = RenderJob(job_dir, "preview", "16:9")
    rj.simulate()
    shots = rj.tl["shots"][:12]
    tiles = []
    for k, s in enumerate(shots):
        t = (s["t0"] + s["t1"]) / 2
        i = min(int(t * rj.fps), len(rj.frames) - 1)
        img = rj.render_frame(i)
        cv2.putText(img, f"{k + 1} {s['type']} {s['t0']:.1f}s", (8, 22), cv2.FONT_HERSHEY_SIMPLEX, 0.6, (255, 255, 255), 2, cv2.LINE_AA)
        tiles.append(img)
    while len(tiles) % cols:
        tiles.append(np.zeros_like(tiles[0]))
    rows = [np.hstack(tiles[r * cols:(r + 1) * cols]) for r in range(len(tiles) // cols)]
    cv2.imwrite(out_png, np.vstack(rows))
    return len(shots)


# ───────────── библиотека: распаковка архива админа ─────────────
def classify_archive(folder):
    """Что внутри архива: персонаж (.glb/.obj гуманоид), сцена (.py Blender / модель), музыка."""
    files = []
    for root, _, fs in os.walk(folder):
        for f in fs:
            files.append(os.path.join(root, f))
    info = dict(character=False, scene=False, music=[], notes=[])
    py = [f for f in files if f.lower().endswith(".py")]
    if py:
        try:
            sc = read_blender_script(py[0])
            info["scene"] = True
            info["scene_info"] = f"{len(sc.meshes)} объектов, {sum(len(m.F) for m in sc.meshes)} полигонов, ламп {len(sc.lamps)}"
        except Exception as e:
            info["notes"].append("Скрипт сцены не удалось прочитать: " + str(e)[:120])
    mods = [f for f in files if f.lower().endswith((".glb", ".gltf", ".obj"))]
    if mods:
        mods.sort(key=lambda f: (not f.lower().endswith((".glb", ".gltf")), -os.path.getsize(f)))
        try:
            ms = load_model_file(mods[0])
            if looks_humanoid(ms):
                ch = Character("x", ms)
                info["character"] = True
                info["char_info"] = f"{len(ms)} частей, костей {len(ch.bones)}, лицо {'есть' if ch.has_face else 'нет'}"
            elif not py:
                info["scene"] = True
                info["scene_info"] = f"модель-сцена: {len(ms)} частей"
        except Exception as e:
            info["notes"].append("Модель не удалось прочитать: " + str(e)[:120])
    for f in files:
        if f.lower().endswith((".mp3", ".wav", ".ogg", ".m4a")):
            info["music"].append(f)
    if any(f.lower().endswith(".blend") for f in files) and not (info["character"] or info["scene"]):
        info["notes"].append(".blend напрямую прочитать нельзя — пришлите .glb/.obj (персонаж) или .py-генератор (сцена)")
    return info


DEMO_SCRIPT = """Название: Встреча на улице
Сцена: улица, вечер, дождь
Али: Привет, Тоха! Ты слышал новость?
Тоха (удивлённо): Какую новость?
(Али подходит к Тохе)
Али (радостно): Мы закончили наш первый мультфильм!
Тоха: Ура! Это же здорово! (прыгает)
Али: Пойдём отпразднуем. (идёт вперёд)
"""

def _demo(char_zip, scene_zip, out_mp4, quality="low"):
    work = tempfile.mkdtemp(prefix="cartoon_demo_")
    cdir, sdir, job = (os.path.join(work, x) for x in ("char", "scene", "job"))
    safe_unzip(char_zip, cdir)
    if scene_zip:
        safe_unzip(scene_zip, sdir)
    os.makedirs(job)
    scene = load_scene_spec(sdir) if scene_zip else build_street()
    proj = dict(scene=sdir if scene_zip else "builtin:street", assets={"hero": cdir})
    json.dump(proj, open(os.path.join(job, "project.json"), "w"))
    tl = build_timeline(DEMO_SCRIPT, scene, ["hero"], TTS(), job, log=print)
    json.dump(tl, open(os.path.join(job, "timeline.json"), "w"), ensure_ascii=False, indent=1)
    print("таймлайн:", tl["total"], "сек, планов", len(tl["shots"]), "событий", len(tl["events"]), "свет", tl["light"], tl["weather"])
    t = time.time()
    render_video(job, out_mp4, quality)
    print("готово за", round(time.time() - t, 1), "с ->", out_mp4)
    return job

# ════════════════════════════════════════════════════════════════════════
#  TELEGRAM-БОТ (long polling, только requests)
# ════════════════════════════════════════════════════════════════════════
def _env_ci(name: str, default: str = "") -> str:
    """Переменная окружения без учёта регистра: CARTOON_BOT_TOKEN, cartoon_bot_TOKEN, Cartoon_Bot_Token …"""
    for k, v in os.environ.items():
        if k.lower() == name.lower() and v.strip():
            return v.strip().strip('"').strip("'")
    return default


CARTOON_BOT_TOKEN = _env_ci("CARTOON_BOT_TOKEN") or _env_ci("cartoon_bot_TOKEN")
CARTOON_ADMIN_IDS = {int(x) for x in re.findall(r"\d+", os.environ.get("CARTOON_ADMIN_IDS") or os.environ.get("ADMIN_IDS", ""))}
PUBLIC_USE = os.environ.get("PUBLIC_USE", "1") != "0"   # 0 → только админы могут делать мультфильмы
LIB_DIR = os.path.join(CARTOON_DATA_DIR, "library")
USERS_DIR = os.path.join(CARTOON_DATA_DIR, "users")
JOBS_DIR = os.path.join(CARTOON_DATA_DIR, "jobs")
BUILTIN_SCENES = {"street": "🏙 Улица (встроенная)", "room": "🛋 Комната (встроенная)", "house": "🏡 Двор с домом (встроенный)"}

HELP = (
    "🎬 <b>Бот 2.5D-мультфильмов</b>\n\n"
    "Я сам делаю мультфильм: без Blender и других программ.\n\n"
    "<b>Админ:</b> пришлите .zip с персонажем (.glb/.obj) или сценой (Blender-скрипт .py / модель) — я распакую, "
    "построю скелет, лицо (глаза, рот под озвучку) и сцену.\n\n"
    "<b>Любой пользователь:</b> пришлите сценарий текстом:\n"
    "<code>Сцена: улица, вечер, дождь\nАли: Привет, Тоха!\nТоха (удивлённо): Что случилось?\n(Али подходит к Тохе)</code>\n\n"
    "Команды: /menu /assets /timeline /frame N /storyboard /cancel /demo\n"
    "Свой музыкальный файл — пришлите mp3/wav, и я поставлю его фоном.")


class TG:
    def __init__(self, token):
        import requests
        self.token = token
        self.base = f"https://api.telegram.org/bot{token}"
        self.s = requests.Session()

    def call(self, method, **kw):
        kw = {k: v for k, v in kw.items() if v is not None}   # Telegram не принимает null (напр. reply_markup=None)
        try:
            r = self.s.post(f"{self.base}/{method}", json=kw, timeout=75)
            j = r.json()
            if not j.get("ok"):
                CLOG.warning("TG %s: %s", method, str(j)[:200])
                return None
            return j["result"]
        except Exception as e:
            CLOG.warning("TG %s error: %s", method, e)
            return None

    def send_file(self, method, field, path, **kw):
        try:
            data = {k: (json.dumps(v) if isinstance(v, (dict, list)) else str(v)) for k, v in kw.items()}
            with open(path, "rb") as f:
                r = self.s.post(f"{self.base}/{method}", data=data, files={field: f}, timeout=600)
            j = r.json()
            if not j.get("ok"):
                CLOG.warning("TG %s: %s", method, str(j)[:200])
                return None
            return j["result"]
        except Exception as e:
            CLOG.warning("TG file error: %s", e)
            return None

    def download(self, file_id, dest):
        info = self.call("getFile", file_id=file_id)
        if not info:
            raise RuntimeError("Не удалось получить файл (лимит Telegram для ботов — 20 МБ)")
        url = f"https://api.telegram.org/file/bot{self.token}/{info['file_path']}"
        r = self.s.get(url, timeout=300, stream=True)
        with open(dest, "wb") as f:
            for chunk in r.iter_content(1 << 16):
                f.write(chunk)
        return dest


def jload(path, default):
    try:
        with open(path, encoding="utf-8") as f:
            return json.load(f)
    except Exception:
        return default


def jsave(path, obj):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    tmp = path + ".tmp"
    with open(tmp, "w", encoding="utf-8") as f:
        json.dump(obj, f, ensure_ascii=False, indent=1)
    os.replace(tmp, path)


class Library:
    def __init__(self):
        self.path = os.path.join(LIB_DIR, "index.json")
        self.d = jload(self.path, {"characters": {}, "scenes": {}})

    def save(self):
        jsave(self.path, self.d)

    def add(self, kind, name, folder, info):
        key = "characters" if kind == "char" else "scenes"
        base = re.sub(r"[^\w\-]+", "_", name)[:24] or kind
        i, nid = 1, base
        while nid in self.d[key]:
            i += 1; nid = f"{base}{i}"
        self.d[key][nid] = dict(name=name, path=folder, info=info)
        self.save()
        return nid


class User:
    def __init__(self, uid):
        self.uid = uid
        self.path = os.path.join(USERS_DIR, f"{uid}.json")
        self.d = jload(self.path, {})
        for k, v in dict(quality="normal", aspect="16:9", subtitles=True, ambience=True, scene="builtin:street", chars=[],
                         music=None, lang="ru", last_job=None, voices={}).items():
            self.d.setdefault(k, v)
        if self.d.get("quality") in ("low", "preview"):   # по умолчанию всегда 720p
            self.d["quality"] = "normal"

    def save(self):
        jsave(self.path, self.d)


def fmt_eta(sec):
    sec = int(max(0, sec))
    return f"{sec // 60}:{sec % 60:02d}"


class Bot:
    def __init__(self):
        self.tg = TG(CARTOON_BOT_TOKEN)
        self.lib = Library()
        self.q = queue.Queue()
        self.users = {}
        self.cur_proc = {}
        self.cancel_flags = set()
        self.waiting = {}
        threading.Thread(target=self._worker, daemon=True).start()

    # ---------- утилиты ----------
    def user(self, uid):
        if uid not in self.users:
            self.users[uid] = User(uid)
        return self.users[uid]

    def is_admin(self, uid):
        return uid in CARTOON_ADMIN_IDS

    def say(self, chat, text, kb=None, **kw):
        return self.tg.call("sendMessage", chat_id=chat, text=text, parse_mode="HTML", reply_markup=kb, **kw)

    def edit(self, chat, mid, text, kb=None):
        return self.tg.call("editMessageText", chat_id=chat, message_id=mid, text=text, parse_mode="HTML", reply_markup=kb)

    def main_kb(self):
        return {"inline_keyboard": [
            [{"text": "🎬 Создать мультфильм", "callback_data": "new"}],
            [{"text": "🧑 Персонажи", "callback_data": "chars"}, {"text": "🏙 Сцены", "callback_data": "scenes"}],
            [{"text": "⚙️ Настройки", "callback_data": "settings"}, {"text": "🎞 Демо", "callback_data": "demo"}],
            [{"text": "ℹ️ Помощь", "callback_data": "help"}]]}

    def settings_kb(self, u):
        d = u.d
        return {"inline_keyboard": [
            [{"text": f"Качество: {QUALITY[d['quality']]['label']}", "callback_data": "s:q"}],
            [{"text": f"Формат: {d['aspect']}", "callback_data": "s:a"}],
            [{"text": f"Субтитры: {'вкл' if d['subtitles'] else 'выкл'}", "callback_data": "s:sub"},
             {"text": f"Фон. звуки: {'вкл' if d['ambience'] else 'выкл'}", "callback_data": "s:amb"}],
            [{"text": f"Язык озвучки: {d['lang']}", "callback_data": "s:lang"}],
            [{"text": "🎵 Убрать музыку" if d["music"] else "🎵 Музыка: пришлите mp3/wav", "callback_data": "s:music"}],
            [{"text": "⬅️ Меню", "callback_data": "menu"}]]}

    # ---------- главный цикл ----------
    def run(self):
        CLOG.info("Бот запущен. Админы: %s", sorted(CARTOON_ADMIN_IDS))
        offset = 0
        while True:
            ups = self.tg.call("getUpdates", offset=offset, timeout=50, allowed_updates=["message", "callback_query"])
            if ups is None:
                time.sleep(3)
                continue
            for up in ups:
                offset = up["update_id"] + 1
                try:
                    if "message" in up:
                        self.on_message(up["message"])
                    elif "callback_query" in up:
                        self.on_callback(up["callback_query"])
                except Exception:
                    CLOG.error("handler error:\n%s", traceback.format_exc())

    # ---------- сообщения ----------
    def on_message(self, m):
        chat, uid = m["chat"]["id"], m["from"]["id"]
        u = self.user(uid)
        text = (m.get("text") or "").strip()
        doc = m.get("document") or m.get("audio")
        if m.get("voice"):
            doc = None
        if text.startswith("/"):
            return self.on_command(chat, uid, u, text)
        if doc:
            return self.on_document(chat, uid, u, doc, m.get("caption") or "")
        if text:
            if not (PUBLIC_USE or self.is_admin(uid)):
                return self.say(chat, "Создание мультфильмов доступно только админу.")
            if len(text) < 12 and ":" not in text:
                return self.say(chat, "Пришлите сценарий целиком, например:\n<code>Али: Привет!\nТоха: Привет, Али!</code>", self.main_kb())
            self.q.put(("build", chat, uid, text))
            self.say(chat, "📝 Принял сценарий. Озвучиваю и расставляю сцены…")

    def on_command(self, chat, uid, u, text):
        cmd, _, arg = text.partition(" ")
        cmd = cmd.split("@")[0].lower()
        if cmd in ("/start", "/menu"):
            self.say(chat, HELP, self.main_kb())
        elif cmd == "/help":
            self.say(chat, HELP, self.main_kb())
        elif cmd == "/assets":
            self.show_assets(chat)
        elif cmd == "/cancel":
            self.cancel_flags.add(uid)
            p = self.cur_proc.get(uid)
            if p:
                try:
                    p.kill()
                except Exception:
                    pass
            self.say(chat, "⛔ Отменено.")
        elif cmd == "/demo":
            self.q.put(("build", chat, uid, DEMO_SCRIPT))
            self.say(chat, "🎞 Делаю демо-мультфильм…")
        elif cmd == "/timeline":
            job = u.d.get("last_job")
            if not job:
                return self.say(chat, "Сначала создайте мультфильм (пришлите сценарий).")
            self.tg.send_file("sendDocument", "document", os.path.join(job, "timeline.json"), chat_id=chat,
                              caption="Таймлайн (Timeline Studio). Отредактируйте события/планы/keyframes и пришлите файл обратно — "
                                      "я пересоберу мультфильм.")
        elif cmd == "/frame":
            job = u.d.get("last_job")
            if not job:
                return self.say(chat, "Сначала создайте мультфильм.")
            try:
                n = int(arg.strip())
            except Exception:
                return self.say(chat, "Использование: /frame 120")
            self.q.put(("frame", chat, uid, job, n))
        elif cmd == "/storyboard":
            job = u.d.get("last_job")
            if not job:
                return self.say(chat, "Сначала создайте мультфильм.")
            self.q.put(("storyboard", chat, uid, job))
        elif cmd == "/voice":
            parts = arg.split()
            if len(parts) < 2:
                return self.say(chat, "Голос ElevenLabs для персонажа: <code>/voice Али VOICE_ID</code>")
            u.d["voices"][parts[0]] = {"elevenlabs": parts[1]}
            u.save()
            self.say(chat, f"Голос для «{parts[0]}» сохранён.")
        elif cmd == "/delete" and self.is_admin(uid):
            key = arg.strip()
            for kind in ("characters", "scenes"):
                if key in self.lib.d[kind]:
                    shutil.rmtree(self.lib.d[kind][key]["path"], ignore_errors=True)
                    del self.lib.d[kind][key]
                    self.lib.save()
                    return self.say(chat, f"Удалено: {key}")
            self.say(chat, "Не нашёл такой id. /assets")
        else:
            self.say(chat, "Не знаю такую команду. /menu")

    # ---------- файлы ----------
    def on_document(self, chat, uid, u, doc, caption):
        name = doc.get("file_name", "file")
        low = name.lower()
        if low.endswith(".zip"):
            if not self.is_admin(uid):
                return self.say(chat, "⛔ Архивы персонажей и сцен принимаю только от админа.")
            self.say(chat, f"📦 Получил {name}. Распаковываю и строю…")
            self.q.put(("archive", chat, uid, doc["file_id"], name))
        elif low.endswith((".mp3", ".wav", ".ogg", ".m4a")):
            dst = os.path.join(CARTOON_DATA_DIR, "music", f"{uid}_{int(time.time())}{os.path.splitext(low)[1]}")
            os.makedirs(os.path.dirname(dst), exist_ok=True)
            try:
                self.tg.download(doc["file_id"], dst)
                u.d["music"] = dst
                u.save()
                self.say(chat, "🎵 Музыка сохранена — поставлю фоном в следующем мультфильме.")
            except Exception as e:
                self.say(chat, "Не получилось скачать: " + str(e))
        elif low.endswith(".txt"):
            dst = os.path.join(CARTOON_DATA_DIR, "tmp", f"{uid}_{int(time.time())}.txt")
            os.makedirs(os.path.dirname(dst), exist_ok=True)
            self.tg.download(doc["file_id"], dst)
            text = open(dst, encoding="utf-8", errors="ignore").read()
            self.q.put(("build", chat, uid, text))
            self.say(chat, "📝 Сценарий из файла принят. Озвучиваю…")
        elif low.endswith(".json"):
            job = u.d.get("last_job")
            if not job:
                return self.say(chat, "Нет активного проекта для таймлайна.")
            dst = os.path.join(job, "timeline.json")
            tmp = dst + ".new"
            self.tg.download(doc["file_id"], tmp)
            try:
                tl = json.load(open(tmp, encoding="utf-8"))
                assert "events" in tl and "shots" in tl and "cast" in tl
                os.replace(tmp, dst)
                self.say(chat, "✅ Таймлайн обновлён.", self.after_kb())
            except Exception as e:
                self.say(chat, "❌ Некорректный таймлайн: " + str(e)[:150])
        else:
            self.say(chat, "Принимаю: .zip (админ), сценарий текстом/.txt, музыку mp3/wav, таймлайн .json")

    def after_kb(self):
        return {"inline_keyboard": [
            [{"text": "🎬 Рендер", "callback_data": "render"}, {"text": "👁 Быстрый просмотр", "callback_data": "preview"}],
            [{"text": "🖼 Раскадровка", "callback_data": "storyboard"}, {"text": "🧾 Таймлайн JSON", "callback_data": "timeline"}]]}

    # ---------- кнопки ----------
    def on_callback(self, cq):
        data, chat, uid = cq["data"], cq["message"]["chat"]["id"], cq["from"]["id"]
        mid = cq["message"]["message_id"]
        u = self.user(uid)
        self.tg.call("answerCallbackQuery", callback_query_id=cq["id"])
        if data == "menu":
            self.edit(chat, mid, HELP, self.main_kb())
        elif data == "help":
            self.say(chat, HELP, self.main_kb())
        elif data == "new":
            self.say(chat, "✍️ Пришлите сценарий текстом (или .txt).\n\n<code>Сцена: улица, ночь\nАли: Привет!\nТоха (радостно): Привет!\n(Али машет рукой)</code>")
        elif data == "demo":
            self.q.put(("build", chat, uid, DEMO_SCRIPT))
            self.say(chat, "🎞 Делаю демо-мультфильм…")
        elif data == "settings":
            self.edit(chat, mid, "⚙️ <b>Настройки</b>", self.settings_kb(u))
        elif data.startswith("s:"):
            k = data[2:]
            d = u.d
            if k == "q":
                order = ["preview", "low", "normal", "hd"]
                d["quality"] = order[(order.index(d["quality"]) + 1) % 4]
            elif k == "a":
                order = ["16:9", "9:16", "1:1"]
                d["aspect"] = order[(order.index(d["aspect"]) + 1) % 3]
            elif k == "sub":
                d["subtitles"] = not d["subtitles"]
            elif k == "amb":
                d["ambience"] = not d["ambience"]
            elif k == "lang":
                order = ["ru", "en", "tg"]
                d["lang"] = order[(order.index(d["lang"]) + 1) % 3]
            elif k == "music":
                d["music"] = None
            u.save()
            self.edit(chat, mid, "⚙️ <b>Настройки</b>", self.settings_kb(u))
        elif data == "chars":
            self.show_chars(chat, mid, u)
        elif data.startswith("cc:"):
            cid = data[3:]
            if cid in u.d["chars"]:
                u.d["chars"].remove(cid)
            else:
                u.d["chars"].append(cid)
            u.save()
            self.show_chars(chat, mid, u)
        elif data == "scenes":
            self.show_scenes(chat, mid, u)
        elif data.startswith("sc:"):
            u.d["scene"] = data[3:]
            u.save()
            self.show_scenes(chat, mid, u)
        elif data in ("render", "preview"):
            job = u.d.get("last_job")
            if not job:
                return self.say(chat, "Сначала пришлите сценарий.")
            self.q.put((data, chat, uid, job))
            q = self.q.qsize()
            self.say(chat, "⏳ В очереди" + (f" (перед вами: {q - 1})" if q > 1 else "") + ".")
        elif data == "storyboard":
            job = u.d.get("last_job")
            if job:
                self.q.put(("storyboard", chat, uid, job))
        elif data == "timeline":
            self.on_command(chat, uid, u, "/timeline")
        else:
            CLOG.warning("неизвестная кнопка: %r", data)
            self.say(chat, "Эта кнопка устарела — вот свежее меню.", self.main_kb())

    def show_chars(self, chat, mid, u):
        ch = self.lib.d["characters"]
        if not ch:
            return self.edit(chat, mid, "🧑 В библиотеке нет персонажей. Админ может прислать .zip с .glb/.obj.",
                             {"inline_keyboard": [[{"text": "⬅️ Меню", "callback_data": "menu"}]]})
        rows = []
        for cid, c in ch.items():
            on = cid in u.d["chars"]
            n = (u.d["chars"].index(cid) + 1) if on else 0
            rows.append([{"text": f"{'✅ ' + str(n) + '. ' if on else '▫️ '}{c['name']}", "callback_data": f"cc:{cid}"}])
        rows.append([{"text": "⬅️ Меню", "callback_data": "menu"}])
        self.edit(chat, mid, "🧑 <b>Персонажи</b>\nОтметьте, кто играет (по порядку появления в сценарии). "
                             "Если героев больше — модель переиспользуется с другой одеждой.", {"inline_keyboard": rows})

    def show_scenes(self, chat, mid, u):
        rows = []
        for k, label in BUILTIN_SCENES.items():
            sel = u.d["scene"] == f"builtin:{k}"
            rows.append([{"text": ("✅ " if sel else "▫️ ") + label, "callback_data": f"sc:builtin:{k}"}])
        for sid, s in self.lib.d["scenes"].items():
            sel = u.d["scene"] == sid
            rows.append([{"text": ("✅ " if sel else "▫️ ") + "📦 " + s["name"], "callback_data": f"sc:{sid}"}])
        rows.append([{"text": "⬅️ Меню", "callback_data": "menu"}])
        self.edit(chat, mid, "🏙 <b>Сцены</b>", {"inline_keyboard": rows})

    def show_assets(self, chat):
        t = "📚 <b>Библиотека</b>\n\n<b>Персонажи:</b>\n"
        t += "\n".join(f"• <code>{k}</code> — {v['name']} ({v['info']})" for k, v in self.lib.d["characters"].items()) or "— пусто"
        t += "\n\n<b>Сцены:</b>\n"
        t += "\n".join(f"• <code>{k}</code> — {v['name']} ({v['info']})" for k, v in self.lib.d["scenes"].items()) or "— пусто (есть встроенные)"
        self.say(chat, t)

    # ---------- рабочий поток ----------
    def _worker(self):
        while True:
            task = self.q.get()
            try:
                kind = task[0]
                getattr(self, "job_" + kind)(*task[1:])
            except Exception:
                CLOG.error("job error:\n%s", traceback.format_exc())
                try:
                    self.say(task[1], "❌ Ошибка: " + traceback.format_exc().strip().splitlines()[-1][:300])
                except Exception:
                    pass
            finally:
                self.q.task_done()

    def job_archive(self, chat, uid, file_id, fname):
        tmpdir = os.path.join(CARTOON_DATA_DIR, "tmp")
        os.makedirs(tmpdir, exist_ok=True)
        zpath = os.path.join(tmpdir, f"{uid}_{int(time.time())}.zip")
        self.tg.download(file_id, zpath)
        stage = os.path.join(tmpdir, f"x_{int(time.time())}")
        safe_unzip(zpath, stage)
        info = classify_archive(stage)
        base = os.path.splitext(fname)[0]
        lines = [f"📦 <b>{fname}</b>"]
        made = False
        if info["character"]:
            nid = self.lib.add("char", base, os.path.join(LIB_DIR, "characters", "_tmp"), info["char_info"])
            dst = os.path.join(LIB_DIR, "characters", nid)
            shutil.copytree(stage, dst, dirs_exist_ok=True)
            self.lib.d["characters"][nid]["path"] = dst
            self.lib.save()
            lines.append(f"🧑 Персонаж создан: <code>{nid}</code> — {info['char_info']}\n   Скелет: голова/шея/челюсть, руки (плечо-локоть-кисть-пальцы), ноги (бедро-колено-стопа). Лицо: моргание, взгляд, брови, рот под озвучку.")
            self.user(uid).d["chars"].append(nid) if nid not in self.user(uid).d["chars"] else None
            self.user(uid).save()
            made = True
        if info["scene"]:
            nid = self.lib.add("scene", base, os.path.join(LIB_DIR, "scenes", "_tmp"), info["scene_info"])
            dst = os.path.join(LIB_DIR, "scenes", nid)
            shutil.copytree(stage, dst, dirs_exist_ok=True)
            self.lib.d["scenes"][nid]["path"] = dst
            self.lib.save()
            lines.append(f"🏙 Сцена создана: <code>{nid}</code> — {info['scene_info']}")
            u = self.user(uid); u.d["scene"] = nid; u.save()
            made = True
        for n in info["notes"]:
            lines.append("⚠️ " + n)
        if not made:
            lines.append("❌ Не нашёл ни персонажа (.glb/.obj), ни сцены (.py Blender / модель).")
        shutil.rmtree(stage, ignore_errors=True)
        try:
            os.remove(zpath)
        except Exception:
            pass
        self.say(chat, "\n".join(lines) + ("\n\nТеперь пришлите сценарий — снимаю мультфильм." if made else ""), self.main_kb())

    def _scene_and_assets(self, u):
        spec = u.d["scene"]
        if spec.startswith("builtin:"):
            scene_spec = spec
        elif spec in self.lib.d["scenes"]:
            scene_spec = self.lib.d["scenes"][spec]["path"]
        else:
            scene_spec = "builtin:street"
        chars = [c for c in u.d["chars"] if c in self.lib.d["characters"]] or list(self.lib.d["characters"].keys())[:1]
        if not chars:
            raise RuntimeError("В библиотеке нет персонажей. Админ: пришлите .zip с персонажем (.glb/.obj).")
        return scene_spec, chars

    def job_build(self, chat, uid, script):
        u = self.user(uid)
        scene_spec, chars = self._scene_and_assets(u)
        jid = f"{uid}_{int(time.time())}"
        job = os.path.join(JOBS_DIR, jid)
        os.makedirs(job, exist_ok=True)
        scene = load_scene_spec(scene_spec)
        proj = dict(scene=scene_spec, assets={c: self.lib.d["characters"][c]["path"] for c in chars})
        jsave(os.path.join(job, "project.json"), proj)
        music = u.d.get("music")
        if music and os.path.exists(music):
            shutil.copy(music, os.path.join(job, "music" + os.path.splitext(music)[1]))
            music = "music" + os.path.splitext(music)[1]
        else:
            music = None
        tts = TTS(dict(lang=u.d["lang"]))
        tl = build_timeline(script, scene, chars, tts, job, settings=dict(
            lang=u.d["lang"], subtitles=u.d["subtitles"], ambience=u.d["ambience"], music=music, voices=u.d["voices"]), log=CLOG.info)
        jsave(os.path.join(job, "timeline.json"), tl)
        open(os.path.join(job, "script.txt"), "w", encoding="utf-8").write(script)
        u.d["last_job"] = job
        u.save()
        cast = ", ".join(c["name"] for c in tl["cast"])
        self.say(chat, f"✅ <b>{tl['title']}</b>\n⏱ {tl['total']:.0f} с · планов: {len(tl['shots'])} · герои: {cast}\n"
                       f"🌦 Свет: {tl['light']}{' · ' + ', '.join(tl['weather']) if tl['weather'] else ''}", self.after_kb())
        self.job_storyboard(chat, uid, job)

    def _progress_text(self, label, pr, started):
        el = fmt_eta(time.time() - started)
        st, total, done = pr.get("stage"), int(pr.get("total") or 0), int(pr.get("done") or 0)
        if st == "render" and total:
            pct = min(100, int(100 * done / total))
            bar = "█" * (pct * 12 // 100) + "░" * (12 - pct * 12 // 100)
            fps = pr.get("fps") or 0
            t = f"🎬 {label}: {bar} <b>{pct}%</b>\n🎞 Кадр {done} из {total}"
            if fps:
                t += f" · видео {fmt_eta(done / fps)} из {fmt_eta(total / fps)}"
            t += f"\n⏱ Прошло {el}"
            if pr.get("eta") is not None:
                t += f" · осталось ~{fmt_eta(pr['eta'])}"
            return t
        names = {"prepare": "⚙️ Подготовка сцены и движений", "audio": "🔊 Сведение звука",
                 "finalize": "📦 Сборка видеофайла", "done": "✅ Готово"}
        return f"🎬 {label}: {names.get(st, '⚙️ Подготовка')}…\n⏱ Прошло {el}"

    def _run_sub(self, uid, args, chat, status_mid=None, job=None, label="Рендер"):
        proc = subprocess.Popen([sys.executable, os.path.abspath(__file__)] + args, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        self.cur_proc[uid] = proc
        self.cancel_flags.discard(uid)
        started, last, prev = time.time(), 0, ""
        while proc.poll() is None:
            time.sleep(1.0)
            if job and status_mid and time.time() - last > 3:
                pr = jload(os.path.join(job, "progress.json"), {})
                txt = self._progress_text(label, pr, started)
                if txt != prev:
                    self.edit(chat, status_mid, txt)
                    prev = txt
                last = time.time()
        out = proc.stdout.read().decode("utf-8", "ignore") if proc.stdout else ""
        self.cur_proc.pop(uid, None)
        return proc.returncode, out

    def job_render(self, chat, uid, job, preview=False):
        u = self.user(uid)
        quality = "preview" if preview else u.d["quality"]
        aspect = u.d["aspect"]
        out = os.path.join(job, "preview.mp4" if preview else "out.mp4")
        msg = self.say(chat, "🎬 Подготовка кадров…")
        mid = msg["message_id"] if msg else None
        t_start = time.time()
        rc, log = self._run_sub(uid, ["--render", job, "--out", out, "--quality", quality, "--aspect", aspect], chat, mid, job,
                                "Быстрый просмотр" if preview else "Рендер")
        if uid in self.cancel_flags:
            return
        if rc != 0 or not os.path.exists(out):
            return self.say(chat, "❌ Рендер не удался:\n<code>" + log[-600:].replace("<", "&lt;") + "</code>")
        took = fmt_eta(time.time() - t_start)
        pr = jload(os.path.join(job, "progress.json"), {})
        frames = f" · {pr['total']} кадров, {pr.get('fps', '?')} к/с" if pr.get("total") else ""
        if mid:
            self.edit(chat, mid, f"✅ Рендер завершён за <b>{took}</b>{frames}\nОтправляю видео…")
        size = os.path.getsize(out)
        tl = jload(os.path.join(job, "timeline.json"), {})
        cap = f"🎬 {tl.get('title', 'Мультфильм')} · {QUALITY[quality]['label']} · рендер {took}"
        if size < 49 * 1024 * 1024:
            self.tg.send_file("sendVideo", "video", out, chat_id=chat, caption=cap, supports_streaming=True)
        else:
            self.say(chat, f"Файл {size // 1048576} МБ — больше лимита Telegram (50 МБ). Выберите качество ниже в ⚙️ Настройках.")
        self.say(chat, "Что дальше?", self.after_kb())

    def job_preview(self, chat, uid, job):
        self.job_render(chat, uid, job, preview=True)

    def job_frame(self, chat, uid, job, n):
        u = self.user(uid)
        out = os.path.join(job, f"frame_{n}.png")
        rc, log = self._run_sub(uid, ["--frame", job, str(n), out, "--quality", u.d["quality"], "--aspect", u.d["aspect"]], chat)
        if rc == 0 and os.path.exists(out):
            self.tg.send_file("sendPhoto", "photo", out, chat_id=chat, caption=f"Кадр {n}")
        else:
            self.say(chat, "❌ " + log[-300:])

    def job_storyboard(self, chat, uid, job):
        out = os.path.join(job, "storyboard.png")
        rc, log = self._run_sub(uid, ["--storyboard", job, out], chat)
        if rc == 0 and os.path.exists(out):
            self.tg.send_file("sendPhoto", "photo", out, chat_id=chat, caption="🖼 Раскадровка (по кадру на каждый план). Если всё ок — жмите «Рендер».",
                              reply_markup=self.after_kb())
        else:
            self.say(chat, "❌ Раскадровка не получилась: " + log[-300:])


def cartoon_bot_main():
    if not CARTOON_BOT_TOKEN:
        print("Укажите CARTOON_BOT_TOKEN (и CARTOON_ADMIN_IDS) в переменных окружения.")
        sys.exit(1)
    os.makedirs(CARTOON_DATA_DIR, exist_ok=True)
    Bot().run()


def cartoon_cli():
    a = sys.argv[1:]
    def opt(name, default):
        return a[a.index(name) + 1] if name in a else default
    if not a:
        return cartoon_bot_main()
    if a[0] == "--render":
        render_video(a[1], opt("--out", os.path.join(a[1], "out.mp4")), opt("--quality", "normal"), opt("--aspect", "16:9"))
    elif a[0] == "--frame":
        render_single_frame(a[1], int(a[2]), a[3], opt("--quality", "normal"), opt("--aspect", "16:9"))
    elif a[0] == "--storyboard":
        render_storyboard(a[1], a[2])
    elif a[0] == "--demo":
        _demo(a[1], a[2] if len(a) > 3 else None, a[-1], opt("--quality", "low"))
    else:
        print(__doc__)


def run_cartoon_thread() -> None:
    """Запуск Cartoon-бота в отдельном потоке. Любая его ошибка не должна ронять остальных ботов."""
    if not CARTOON_BOT_TOKEN:
        log.warning("CARTOON_BOT_TOKEN не задан — Cartoon-бот не запущен.")
        return
    if not CARTOON_DEPS_OK:
        log.error("Cartoon-бот не запущен: нет numpy/opencv (%s). Добавьте numpy и opencv-python-headless в requirements.txt.",
                  CARTOON_DEPS_ERR)
        return
    if CARTOON_BOT_TOKEN in (os.environ.get("BOT_TOKEN", "").strip(), os.environ.get("LOGIN_BOT_TOKEN", "").strip()):
        log.error("Токен Cartoon-бота совпадает с токеном другого бота — нужен отдельный бот из @BotFather. Cartoon-бот не запущен.")
        return

    def _run() -> None:
        while True:
            try:
                os.makedirs(CARTOON_DATA_DIR, exist_ok=True)
                Bot().run()
            except Exception:
                log.exception("Cartoon-бот упал, перезапуск через 10 с")
                time.sleep(10)

    threading.Thread(target=_run, name="cartoon-bot", daemon=True).start()
    log.info("Cartoon-бот запущен (данные: %s)", CARTOON_DATA_DIR)


CARTOON_SUBCMDS = ("--render", "--frame", "--storyboard", "--demo")


def main() -> None:
    logging.basicConfig(level=logging.INFO, format="%(asctime)s %(levelname)s %(message)s")
    # Cartoon-бот запускает этот же файл как подпроцесс для рендера (python bot.py --render …): тогда ботов не стартуем
    if len(sys.argv) > 1 and sys.argv[1] in CARTOON_SUBCMDS:
        return cartoon_cli()
    load_env(os.path.join(os.path.dirname(os.path.abspath(__file__)), ".env"))
    cfg = Cfg()
    cfg.check()
    if not cfg.cred_json and not os.path.exists(cfg.cred_path):
        raise SystemExit(f"Нет ключа Firebase: задайте FIREBASE_CREDENTIALS_JSON или положите файл {cfg.cred_path} (см. README).")
    fb = Firebase(cfg.db_url, cfg.cred_path, cfg.cred_json)
    store = Store(cfg.sqlite)
    bot = PremiumBot(cfg, Telegram(cfg.token), store, fb)
    # уже оплаченные подписки Business → копия в premium/b<id> (однократно при каждом запуске, безвредно)
    try:
        now_ms = int(time.time() * 1000)
        for r in store.all_biz():
            if int(r["until"]) > now_ms:
                fb.set_business(int(r["user_id"]), int(r["until"]))
    except Exception:
        log.exception("Не удалось синхронизировать подписки Business в Firebase")
    if cfg.login_token:
        if cfg.login_token == cfg.token:
            raise SystemExit("LOGIN_BOT_TOKEN должен отличаться от BOT_TOKEN: это два разных бота.")
        login = LoginBot(cfg, Telegram(cfg.login_token), fb, store, AccessStore(cfg.access_sqlite))
        threading.Thread(target=login.run, daemon=True).start()
    else:
        log.warning("LOGIN_BOT_TOKEN не задан — бот входа не запущен, вход в приложение работать не будет.")
    run_cartoon_thread()
    try:
        bot.run()
    except KeyboardInterrupt:
        print("Остановлено.", file=sys.stderr)


if __name__ == "__main__":
    main()
