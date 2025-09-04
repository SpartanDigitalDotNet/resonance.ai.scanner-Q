#!/usr/bin/env python3
"""
Resonance.ai Breakout Scanner v12.7-Q — Python (Coinbase public feed) + Discord alerts

- Live websocket: Advanced Trade (wss://advanced-trade-ws.coinbase.com), channel=market_trades
- Builds 2-minute candles (configurable) and applies 12.7-Q gates
- Emits POTENTIAL/CONFIRMED at bar close to console and (if set) Discord webhook

ENV:
  DISCORD_WEBHOOK_URL=<your discord webhook>

Usage:
  python breakout_scanner.py --product TOSHI-USD --tf 120

Notes: ChatGPT-4 assisted with refactoring and optimizations.
https://chatgpt.com/c/68b909cb-ae10-832b-9f38-62f0b880a394
"""

import asyncio
import json
import math
import os
import signal
import sys
from dataclasses import dataclass
from datetime import datetime, timezone
from statistics import mean, pstdev

import requests
import websockets
import aiohttp  # <- async Discord posts

WS_URL = "wss://advanced-trade-ws.coinbase.com"
REST_CANDLES_V3 = "https://api.coinbase.com/api/v3/brokerage/products/{pid}/candles"
REST_CANDLES_EXCHANGE = "https://api.exchange.coinbase.com/products/{pid}/candles"

# ------------ Config (matches your Pine defaults / playbook) ------------
PRODUCT_ID = "TOSHI-USD"
TF_SEC = 120
SCAN_MODE = "fast"              # fast|medium|slow|custom
LOOKBACK_CUSTOM = 10
CUSTOM_BREAKOUT_PCT = 1.3       # %
CUSTOM_VOL_RATIO = 1.3          # x
MIN_DOLLAR_PER_MIN = 2000.0     # USD/min baseline
DV_MULTIPLIER = 2.0             # demand ≥2× baseline for timeframe
VOL_Z_MIN = 1.0
ATR_EXPAND_MIN = 1.25
PRE_COMPRESSION_MAX = 3.0       # %
RETEST_WINDOW = 3               # bars
RETEST_TOL_MULT = 0.10          # % of breakout threshold
USE_TREND_FILTER = True
MIN_QUALITY = 70
SEED_BARS = 200
WRITE_CSV = False

# ------------- Utilities -------------
def now_ts():
    return datetime.now(timezone.utc).isoformat()

def ema(prev, val, alpha):
    return val if prev is None else (alpha * val + (1 - alpha) * prev)

def fmt(x, digits=4):
    return f"{x:.{digits}f}"

def tf_minutes(tf_sec: int) -> float:
    return tf_sec / 60.0

# ------------- Data structures -------------
@dataclass
class Candle:
    t: int
    o: float
    h: float
    l: float
    c: float
    base_vol: float
    dollar_vol: float

class OhlcAggregator:
    def __init__(self, tf_sec: int):
        self.tf = tf_sec
        self.current: Candle | None = None
        self.completed: list[Candle] = []

    def _bucket_start(self, ts_ms: int) -> int:
        sec = ts_ms // 1000
        return sec - (sec % self.tf)

    def add_trade(self, ts_ms: int, price: float, size: float):
        bucket = self._bucket_start(ts_ms)
        if self.current is None or bucket != self.current.t:
            if self.current:
                self.completed.append(self.current)
            self.current = Candle(bucket, price, price, price, price, 0.0, 0.0)
        c = self.current
        c.h = max(c.h, price)
        c.l = min(c.l, price)
        c.c = price
        c.base_vol += size
        c.dollar_vol += size * price

    def pop_completed(self) -> list[Candle]:
        out = self.completed
        self.completed = []
        return out

# ------------- Historical seeding -------------
def seed_candles(product: str, tf_sec: int, limit: int) -> list[Candle]:
    candles: list[Candle] = []
    tf_map = {60: "ONE_MINUTE", 120: "TWO_MINUTE", 300: "FIVE_MINUTE"}
    try:
        gran = tf_map.get(tf_sec, "ONE_MINUTE")
        params = {"granularity": gran, "limit": str(limit)}
        r = requests.get(REST_CANDLES_V3.format(pid=product), params=params, timeout=10)
        if r.ok:
            data = r.json()
            items = data.get("candles", data) if isinstance(data, dict) else data
            for it in items:
                if isinstance(it, dict):
                    start_iso = it.get("start") or it.get("start_time")
                    t = int(datetime.fromisoformat(start_iso.replace("Z","+00:00")).timestamp())
                    o = float(it["open"]); h = float(it["high"]); l = float(it["low"]); c = float(it["close"])
                    vol = float(it.get("volume", 0.0))
                else:
                    t, l, h, o, c, vol = it
                    t = int(t); o=float(o); h=float(h); l=float(l); c=float(c); vol=float(vol)
                candles.append(Candle(t, o, h, l, c, vol, vol * ((o + h + l + c) / 4.0)))
            candles.sort(key=lambda x: x.t)
            return candles[-limit:]
    except Exception:
        pass
    try:
        gran = tf_sec
        r = requests.get(REST_CANDLES_EXCHANGE.format(pid=product), params={"granularity": gran}, timeout=10)
        if r.ok:
            arr = r.json()
            items = sorted(arr, key=lambda x: x[0])
            for it in items[-limit:]:
                t, l, h, o, c, vol = it
                t = int(t); o=float(o); h=float(h); l=float(l); c=float(c); vol=float(vol)
                candles.append(Candle(t, o, h, l, c, vol, vol * ((o + h + l + c) / 4.0)))
    except Exception:
        pass
    return candles[-limit:]

# ------------- Breakout scanner (v12.7-Q) -------------
class BreakoutScanner:
    def __init__(self, tf_sec: int):
        self.tf_sec = tf_sec
        if SCAN_MODE == "fast":
            self.candle_n, self.brk_thr, self.vol_thr = 10, 0.013, 1.3
        elif SCAN_MODE == "medium":
            self.candle_n, self.brk_thr, self.vol_thr = 15, 0.018, 1.7
        elif SCAN_MODE == "slow":
            self.candle_n, self.brk_thr, self.vol_thr = 20, 0.024, 2.2
        else:
            self.candle_n, self.brk_thr, self.vol_thr = LOOKBACK_CUSTOM, CUSTOM_BREAKOUT_PCT/100.0, CUSTOM_VOL_RATIO

        self.sig = 0; self.wins = 0; self.loss = 0
        self.last_entry = None
        self.last_bar_index = None
        self.eval_hh = None
        self.eval_ll = None

        self.rr_idx = None
        self.rr_vol = None
        self.rr_ok = False

        self._ema20 = None
        self._ema50 = None

    def _ema_update(self, price: float):
        a20 = 2/(20+1); a50 = 2/(50+1)
        self._ema20 = ema(self._ema20, price, a20)
        self._ema50 = ema(self._ema50, price, a50)

    def process(self, candles: list[Candle]) -> list[dict]:
        out = []
        self._ema20 = None; self._ema50 = None
        for c in candles:
            self._ema_update(c.c)

        if len(candles) < self.candle_n + 2:
            return out

        w = candles[-self.candle_n:]
        prev_w = candles[-(self.candle_n+1):-1]
        close = w[-1].c

        high = [x.h for x in w]; low = [x.l for x in w]
        vol  = [x.base_vol for x in w]; dvol = [x.dollar_vol for x in w]

        price_range = max(high) - min(low)
        band_width = (price_range / close) * 100.0 if close else 0.0

        avg_vol = mean(vol); vol_ratio = (vol[-1]/avg_vol) if avg_vol>0 else 0.0
        vol_sd = pstdev(vol) if len(vol) > 1 else 0.0
        vol_z = (vol[-1] - avg_vol) / vol_sd if vol_sd > 0 else 0.0

        dollar_volume = dvol[-1]
        scaled_min_dollar = MIN_DOLLAR_PER_MIN * tf_minutes(self.tf_sec) * DV_MULTIPLIER
        dollar_ok = dollar_volume >= scaled_min_dollar

        max_high_excl_curr = max([c.h for c in prev_w])
        brk_line = max_high_excl_curr
        first_close_above = close > brk_line * (1.0 + self.brk_thr)
        prev_close_above  = prev_w[-1].c > brk_line * (1.0 + self.brk_thr)

        c = w[-1]; rng = max(c.h - c.l, 1e-9)
        body = abs(c.c - c.o); upper_wick = c.h - max(c.o, c.c)
        body_pct = body / rng; upper_wick_pct = upper_wick / rng
        body_ok = body_pct >= 0.55; upper_wick_ok = upper_wick_pct <= 0.25

        def true_ranges(seq: list[Candle]) -> list[float]:
            trs = []; prev_close = None
            for cd in seq:
                tr = max(cd.h - cd.l,
                         abs(cd.h - (prev_close if prev_close is not None else cd.o)),
                         abs(cd.l - (prev_close if prev_close is not None else cd.o)))
                trs.append(tr); prev_close = cd.c
            return trs

        atr_n = mean(true_ranges(w))
        atrp = (atr_n / close) * 100.0 if close else 0.0
        base_seq = candles[-(self.candle_n*2):] if len(candles) >= self.candle_n*2 else candles[-self.candle_n:]
        base_trp = []
        prev = None
        for cd in base_seq:
            prc = cd.c or 1e-9
            tr = max(cd.h - cd.l,
                     abs(cd.h - (prev if prev is not None else cd.o)),
                     abs(cd.l - (prev if prev is not None else cd.o)))
            base_trp.append((tr/prc)*100.0); prev = cd.c
        atrp_base = mean(base_trp) if base_trp else atrp
        atr_expand = atrp_base > 0 and (atrp / atrp_base) >= ATR_EXPAND_MIN

        pre_hi = max([c.h for c in prev_w]); pre_lo = min([c.l for c in prev_w])
        pre_band = ((pre_hi - pre_lo) / close) * 100.0 if close else 0.0
        compression_ok = pre_band <= PRE_COMPRESSION_MAX

        two_close_ok = first_close_above and prev_close_above
        new_break = first_close_above and not prev_close_above

        if new_break:
            self.rr_idx = len(candles) - 1
            self.rr_vol = vol[-1]
            self.rr_ok = False
        in_rr = self.rr_idx is not None and (len(candles) - 1) <= self.rr_idx + RETEST_WINDOW
        ret_tol = self.brk_thr * RETEST_TOL_MULT
        touched = in_rr and (c.l <= brk_line * (1.0 + ret_tol))
        reclaimed = in_rr and touched and (c.c > brk_line) and (vol[-1] >= max(self.rr_vol or 0.0, avg_vol))
        if reclaimed:
            self.rr_ok = True
        if self.rr_idx is not None and (len(candles) - 1) > self.rr_idx + RETEST_WINDOW:
            self.rr_idx = None; self.rr_vol = None; self.rr_ok = False

        persist_ok = two_close_ok or self.rr_ok
        ema20 = self._ema20; ema50 = self._ema50
        trend_ok = (ema20 is not None and ema50 is not None and ema20 > ema50 and close > ema20)
        trend_gate = (trend_ok if USE_TREND_FILTER else True)
        vol_ok = (vol_ratio > (1.3 if SCAN_MODE=="fast" else 1.7 if SCAN_MODE=="medium" else 2.2 if SCAN_MODE=="slow" else CUSTOM_VOL_RATIO)) and (vol_z >= VOL_Z_MIN)

        price_margin = (close - brk_line) / (brk_line * self.brk_thr) if self.brk_thr > 0 else 0.0
        price_score = max(0.0, min(1.0, price_margin))
        vol_score = max(0.0, min(1.0, (vol_ratio - (1.3 if SCAN_MODE=="fast" else 1.7 if SCAN_MODE=="medium" else 2.2 if SCAN_MODE=="slow" else CUSTOM_VOL_RATIO)) / max((1.3 if SCAN_MODE=="fast" else 1.7 if SCAN_MODE=="medium" else 2.2 if SCAN_MODE=="slow" else CUSTOM_VOL_RATIO), 1e-6)))
        wick_score = max(0.0, min(1.0, (0.60 - upper_wick_pct) / 0.60))
        atr_denom = (ATR_EXPAND_MIN - 1.0 + 1e-6)
        atr_score = 0.0 if atr_denom <= 0 else max(0.0, min(1.0, (atrp / (atrp_base if atrp_base else 1e-6) - 1.0) / atr_denom))
        trend_score = 1.0 if trend_ok else 0.0
        comp_score = 1.0 if compression_ok else 0.0
        quality = price_score*30.0 + vol_score*20.0 + atr_score*15.0 + wick_score*10.0 + trend_score*15.0 + comp_score*10.0

        delta_vs_line_pct = (close - brk_line) / brk_line * 100.0 if brk_line else 0.0

        confirmed = ((first_close_above or self.rr_ok) and persist_ok and vol_ok and dollar_ok
                     and body_ok and upper_wick_ok and atr_expand and trend_gate and compression_ok)
        potential = (first_close_above and dollar_ok and (body_pct >= 0.45) and (upper_wick_pct <= 0.35)
                     and ((vol_ratio > ((1.3 if SCAN_MODE=="fast" else 1.7 if SCAN_MODE=="medium" else 2.2 if SCAN_MODE=="slow" else CUSTOM_VOL_RATIO)*0.7)) or (vol_z >= VOL_Z_MIN*0.5)))

        sig = None
        if confirmed and quality >= MIN_QUALITY:
            sig = "CONFIRMED"
        elif potential and not confirmed:
            sig = "POTENTIAL"

        if sig:
            out.append({
                "ts": now_ts(), "product": PRODUCT_ID, "signal": sig, "close": close,
                "brk_line": brk_line, "delta_vs_line_pct": delta_vs_line_pct,
                "quality": quality, "vol_ratio": vol_ratio, "vol_z": vol_z,
                "dollar_vol": dollar_volume, "scaled_min_dollar": scaled_min_dollar,
                "atrp": atrp, "atrp_base": atrp_base, "atr_expand": atr_expand,
                "band_width": band_width, "pre_band": pre_band,
                "body_pct": body_pct, "upper_wick_pct": upper_wick_pct,
                "persist_ok": persist_ok, "trend_ok": trend_ok, "rr_ok": self.rr_ok,
                "ema20": ema20, "ema50": ema50
            })

        # validation harness (rolling HH/LL)
        if confirmed and quality >= MIN_QUALITY:
            self.sig += 1
            self.last_entry = close
            self.last_bar_index = len(candles) - 1
            self.eval_hh = None; self.eval_ll = None

        if self.last_entry is not None:
            self.eval_hh = max(self.eval_hh, c.h) if self.eval_hh is not None else c.h
            self.eval_ll = min(self.eval_ll, c.l) if self.eval_ll is not None else c.l
            if len(candles) - 1 == self.last_bar_index + 12:
                hit_tp = self.eval_hh >= self.last_entry * (1.0 + 1.2/100.0)
                hit_sl = self.eval_ll <= self.last_entry * (1.0 - 0.6/100.0)
                self.wins += 1 if (hit_tp and not hit_sl) else 0
                self.loss += 1 if (hit_sl and not hit_tp) else 0
                self.last_entry = None; self.last_bar_index = None
                self.eval_hh = None; self.eval_ll = None

        return out

# ------------- Console + Discord -------------
def print_signal(sig: dict):
    kind = sig["signal"]; q = int(round(sig["quality"]))
    dv = fmt(sig["dollar_vol"], 0); need = fmt(sig["scaled_min_dollar"], 0)
    msg = (
        f"[{sig['ts']}] {kind} {sig['product']} @ {fmt(sig['close'], 6)} | "
        f"ΔLine {fmt(sig['delta_vs_line_pct'],2)}% | Q {q} | "
        f"VolR {fmt(sig['vol_ratio'],2)}x Z {fmt(sig['vol_z'],1)} | "
        f"$Vol {dv}/{need} | ATRx {fmt(sig['atrp']/sig['atrp_base'] if sig['atrp_base'] else 0,2)} | "
        f"BW {fmt(sig['band_width'],2)}% pre {fmt(sig['pre_band'],2)}% | "
        f"Persist {sig['persist_ok']} Trend {sig['trend_ok']} RR {sig['rr_ok']}"
    )
    print(msg, flush=True)

def build_discord_payload(sig: dict) -> dict:
    color = 0x00C853 if sig["signal"] == "CONFIRMED" else 0xFF9800
    q = int(round(sig["quality"]))
    title = f"{sig['signal']} • {sig['product']} @ {fmt(sig['close'],6)} • Q {q}"
    fields = [
        {"name": "Δ vs Line %", "value": f"{fmt(sig['delta_vs_line_pct'],2)}%", "inline": True},
        {"name": "VolR | Z", "value": f"{fmt(sig['vol_ratio'],2)}x | {fmt(sig['vol_z'],1)}", "inline": True},
        {"name": "$Vol (scaled)", "value": f"{fmt(sig['dollar_vol'],0)}/{fmt(sig['scaled_min_dollar'],0)}", "inline": True},
        {"name": "ATR×base", "value": f"{fmt(sig['atrp']/sig['atrp_base'] if sig['atrp_base'] else 0,2)}", "inline": True},
        {"name": "BW | Pre-BW", "value": f"{fmt(sig['band_width'],2)}% | {fmt(sig['pre_band'],2)}%", "inline": True},
        {"name": "Persist | Trend | Reclaim", "value": f"{sig['persist_ok']} | {sig['trend_ok']} | {sig['rr_ok']}", "inline": True},
    ]
    return {
        "content": "",
        "embeds": [{
            "title": title,
            "color": color,
            "timestamp": sig["ts"],
            "fields": fields
        }]
    }

async def post_discord(session: aiohttp.ClientSession, webhook_url: str, sig: dict):
    if not webhook_url:
        return
    payload = build_discord_payload(sig)
    for attempt in range(2):  # simple retry for 429
        async with session.post(webhook_url, json=payload, timeout=10) as resp:
            if resp.status == 204 or (200 <= resp.status < 300):
                return
            if resp.status == 429:
                data = await resp.json()
                await asyncio.sleep(float(data.get("retry_after", 1.0)))
                continue
            text = await resp.text()
            print(f"[{now_ts()}] Discord post failed ({resp.status}): {text}", file=sys.stderr)
            return

# ------------- Websocket loop -------------
async def run(product: str, tf_sec: int):
    seed = seed_candles(product, tf_sec, SEED_BARS)
    agg = OhlcAggregator(tf_sec)
    for c in seed:
        agg.add_trade((c.t + tf_sec - 1) * 1000, c.c, c.base_vol or 0.0)

    scanner = BreakoutScanner(tf_sec)
    webhook = os.getenv("DISCORD_WEBHOOK_URL", "").strip()
    async with aiohttp.ClientSession() as http:
        print(f"[{now_ts()}] Boot with {len(seed)} seeded candles for {product} | tf={tf_sec}s | discord={'on' if webhook else 'off'}")
        async for ws in websockets.connect(WS_URL, ping_interval=20, ping_timeout=20, max_size=2**22):
            try:
                await ws.send(json.dumps({"type": "subscribe", "channel": "market_trades", "product_ids": [product]}))
                print(f"[{now_ts()}] Subscribed market_trades {product}")
                while True:
                    raw = await ws.recv()
                    msg = json.loads(raw)
                    if msg.get("channel") != "market_trades":
                        continue
                    for e in msg.get("events", []):
                        for t in e.get("trades", []):
                            ts = t.get("time") or t.get("timestamp") or t.get("ts")
                            ts_ms = int(datetime.fromisoformat(ts.replace("Z","+00:00")).timestamp() * 1000) if isinstance(ts, str) else int(ts)
                            price = float(t["price"]); size = float(t.get("size") or t.get("qty") or 0.0)
                            agg.add_trade(ts_ms, price, size)

                    done = agg.pop_completed()
                    if done:
                        seed.extend(done)
                        signals = scanner.process(seed)
                        for s in signals:
                            print_signal(s)
                            if WRITE_CSV:
                                with open("signals.csv", "a", encoding="utf-8") as f:
                                    f.write(json.dumps(s) + "\n")
                            if webhook:
                                asyncio.create_task(post_discord(http, webhook, s))

            except (websockets.ConnectionClosedError, websockets.ConnectionClosedOK):
                print(f"[{now_ts()}] WS closed; reconnecting in 3s...")
                await asyncio.sleep(3)
                continue
            except Exception as ex:
                print(f"[{now_ts()}] Error: {ex}", file=sys.stderr)
                await asyncio.sleep(3)
                continue

def _handle_sig(*_):
    print("shutting down…", flush=True)
    sys.exit(0)

if __name__ == "__main__":
    prod = PRODUCT_ID; tf = TF_SEC
    args = sys.argv
    if "--product" in args:
        i = args.index("--product")
        if i+1 < len(args): prod = args[i+1]
    if "--tf" in args:
        i = args.index("--tf")
        if i+1 < len(args): tf = int(args[i+1])

    signal.signal(signal.SIGINT, _handle_sig)
    signal.signal(signal.SIGTERM, _handle_sig)
    asyncio.run(run(prod, tf))



