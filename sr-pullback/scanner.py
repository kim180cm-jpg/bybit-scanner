# -*- coding: utf-8 -*-
"""
지지·저항 눌림목 검색기 PC 버전
- 압축 풀고 run.bat 더블클릭하면 브라우저가 자동으로 열립니다.
- 바이비트 공개 API를 이 PC에서 직접 조회합니다. 계좌 정보는 쓰지 않습니다.
- 역할: 조건 맞는 종목 후보를 찾아주는 것. 최종 판단은 차트를 보고 직접 하세요.
규칙 (폰 버전과 동일):
- 강한 선: 양쪽 2봉 스윙 고점·저점 중 1% 안에 2개 이상 모인 자리 (일봉 180일 / 주봉 52주)
- 주봉 선이 현재가 8% 안에 있으면 주봉 선, 아니면 일봉 선
- 돌파: 4시간봉 종가가 선을 넘음. 추세: 일봉 HH+HL(숏 LH+LL) + 돌파 봉 ADX(14) 25 이상, DI 방향 일치
- 눌림: 돌파 후 7일 안에 1시간봉이 바뀐 선을 터치하고 선 위(숏 아래)에서 마감 -> 다음 봉 시가 진입 신호
- 무효: 1시간봉 종가가 선을 0.25ATR 이상 깨면 셋업 종료. 손절: 선 바깥 0.5ATR
- 비트: 일봉 종가 > EMA20이면 상승(숏 차단), 반대면 하락(롱 차단)
- 등급: S = 다음 선까지 4R 이상 + ADX 35 이상, A = 다음 선까지 4R 이상 + ADX 25~35. 그 아래는 표시 안 함
- 초기 돌파(별도 묶음): 1시간봉 종가가 직전 48개 1시간봉 횡보 상단(숏 하단)을 최근 3봉 안에서 처음 넘고,
  돌파 봉 거래량이 직전 20봉 평균 2배 이상이며, 현재가가 돌파선에서 3% 이내일 때만 후보 표시. 많이 벌어지면 제외.
  거래량 2배 미만은 "거래량 약함", 돌파 후 다음 봉에서 상승분 절반 이상 반납하면 "반납 중"으로 따로 구분 표시.
  손절 기준은 돌파선 아래(숏 위) 1시간봉 마감.
"""
import hashlib
import json
import os
import shutil
import subprocess
import sys
import threading
import time
import urllib.error
import urllib.request
import webbrowser
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer

BYBIT = "https://api.bybit.com"
LIQUIDITY_USD = 3_000_000
MAX_SYMBOLS = 160
DAY_MS = 86_400_000
PORT = 8765
SCANNER_VERSION = "2027.01.01.2"
# GitHub 공개 저장소 고정 주소 (기존 PC 스캐너와 같은 저장소, 폴더로 구분)
UPDATE_MANIFEST_URL = ("https://raw.githubusercontent.com/kim180cm-jpg/"
                       "bybit-scanner/main/sr-pullback/update-manifest.json")

# 요청 제한 방지: 동시 요청 수와 간격을 제한한다
_req_sem = threading.Semaphore(5)
_req_lock = threading.Lock()
_last_req = [0.0]


def fetch_json(url):
    last_err = None
    for attempt in range(3):
        try:
            with _req_sem:
                with _req_lock:
                    wait = 0.12 - (time.time() - _last_req[0])
                    if wait > 0:
                        time.sleep(wait)
                    _last_req[0] = time.time()
                req = urllib.request.Request(url, headers={"User-Agent": "sr-scanner-pc/1.0"})
                with urllib.request.urlopen(req, timeout=20) as res:
                    return json.loads(res.read().decode("utf-8"))
        except urllib.error.HTTPError as e:
            last_err = e
            if e.code == 429:
                time.sleep(1.5 * (attempt + 1))
                continue
            raise RuntimeError(f"바이비트 조회 실패 (HTTP {e.code}). 잠시 뒤 다시 스캔해 주세요.")
        except Exception as e:  # noqa: BLE001
            last_err = e
            time.sleep(0.6 * (attempt + 1))
    raise RuntimeError(f"바이비트 조회 실패: {last_err}. 인터넷 연결을 확인하고 다시 스캔해 주세요.")


def fetch_tickers():
    data = fetch_json(f"{BYBIT}/v5/market/tickers?category=linear")
    if data.get("retCode") != 0 or not data.get("result", {}).get("list"):
        raise RuntimeError(data.get("retMsg") or "종목 목록을 받지 못했어요")
    out = []
    for t in data["result"]["list"]:
        if not t["symbol"].endswith("USDT"):
            continue
        price = float(t["lastPrice"])
        if price > 0:
            out.append({"symbol": t["symbol"], "price": price,
                        "turnover24h": float(t["turnover24h"])})
    return out


def fetch_klines(symbol, interval, limit):
    data = fetch_json(
        f"{BYBIT}/v5/market/kline?category=linear&symbol={symbol}&interval={interval}&limit={limit}")
    if data.get("retCode") != 0 or not data.get("result", {}).get("list"):
        raise RuntimeError(f"{symbol} 캔들을 받지 못했어요")
    interval_ms = DAY_MS if interval == "D" else (4 * 3600_000 if interval == "240" else 3600_000)
    now = time.time() * 1000
    candles = [{"t": int(r[0]), "o": float(r[1]), "h": float(r[2]),
                "l": float(r[3]), "c": float(r[4]),
                "v": float(r[5]) if len(r) > 5 else 0.0} for r in data["result"]["list"]]
    candles = [c for c in candles if c["t"] + interval_ms <= now]  # 마감된 봉만
    candles.sort(key=lambda c: c["t"])
    return candles


def to_weekly(daily):
    import datetime
    weeks = {}
    for d in daily:
        date = datetime.datetime.utcfromtimestamp(d["t"] / 1000)
        monday = datetime.datetime(date.year, date.month, date.day) - datetime.timedelta(days=date.weekday())
        key = int(monday.replace(tzinfo=datetime.timezone.utc).timestamp() * 1000)
        w = weeks.get(key)
        if w is None:
            weeks[key] = {"t": key, "o": d["o"], "h": d["h"], "l": d["l"], "c": d["c"]}
        else:
            w["h"] = max(w["h"], d["h"])
            w["l"] = min(w["l"], d["l"])
            w["c"] = d["c"]
    now = time.time() * 1000
    return sorted([w for w in weeks.values() if w["t"] + 7 * DAY_MS <= now], key=lambda w: w["t"])


def swings(candles):
    out = []
    for i in range(2, len(candles) - 2):
        c = candles[i]
        m2, m1, p1, p2 = candles[i - 2], candles[i - 1], candles[i + 1], candles[i + 2]
        if c["h"] > m2["h"] and c["h"] > m1["h"] and c["h"] >= p1["h"] and c["h"] >= p2["h"]:
            out.append({"idx": i, "price": c["h"], "kind": "high"})
        if c["l"] < m2["l"] and c["l"] < m1["l"] and c["l"] <= p1["l"] and c["l"] <= p2["l"]:
            out.append({"idx": i, "price": c["l"], "kind": "low"})
    return out


def strong_lines(candles):
    points = sorted(s["price"] for s in swings(candles))
    lines = []
    i = 0
    while i < len(points):
        first = points[i]
        group = [first]
        j = i + 1
        while j < len(points) and points[j] <= first * 1.01:
            group.append(points[j])
            j += 1
        if len(group) >= 2:
            lines.append({"price": sum(group) / len(group), "touches": len(group)})
            i = j
        else:
            i += 1
    return lines


TF_WEIGHT = {"주봉": 3, "일봉": 2, "4시간봉": 1}


def sr_line_list(weekly_lines, daily_lines, price, h4_lines=None):
    """강한 지지·저항 목록. 주봉·일봉·4시간봉 선을 합치고 1% 안 중복은 강한 쪽만 남긴다.

    강도 점수 = 터치 횟수 × 타임프레임 가중치(주봉 3, 일봉 2, 4시간봉 1).
    반환: 현재가 아래 지지와 위 저항을 각각 강한 순서로 최대 5개씩.
    각 항목 {price, source(주봉/일봉/4시간봉), touches, kind(support/resistance), distPct}.
    """
    merged = []
    tagged = ([dict(l, source="주봉") for l in weekly_lines]
              + [dict(l, source="일봉") for l in daily_lines]
              + [dict(l, source="4시간봉") for l in (h4_lines or [])])
    for l in tagged:
        l["score"] = l["touches"] * TF_WEIGHT[l["source"]]
    tagged.sort(key=lambda l: (-l["score"], -TF_WEIGHT[l["source"]]))
    for l in tagged:
        if any(abs(l["price"] - m["price"]) / m["price"] <= 0.01 for m in merged):
            continue
        merged.append(l)
    out = []
    for kind in ("resistance", "support"):
        side = [l for l in merged
                if (l["price"] > price if kind == "resistance" else l["price"] < price)]
        side.sort(key=lambda l: (-l["score"], abs(l["price"] - price)))
        for l in side[:5]:
            out.append({"price": l["price"], "source": l["source"],
                        "touches": l["touches"], "kind": kind,
                        "distPct": (l["price"] - price) / price * 100})
    return out


def atr(candles, period=14):
    if len(candles) < period + 1:
        return 0.0
    total = 0.0
    for i in range(len(candles) - period, len(candles)):
        c, prev = candles[i], candles[i - 1]
        total += max(c["h"] - c["l"], abs(c["h"] - prev["c"]), abs(c["l"] - prev["c"]))
    return total / period


def adx_series(candles, period=14):
    out = [None] * len(candles)
    if len(candles) < period * 2 + 1:
        return out
    tr_sum = plus_sum = minus_sum = 0.0
    dx_list = []
    for i in range(1, len(candles)):
        c, prev = candles[i], candles[i - 1]
        up = c["h"] - prev["h"]
        down = prev["l"] - c["l"]
        plus_dm = up if (up > down and up > 0) else 0.0
        minus_dm = down if (down > up and down > 0) else 0.0
        tr = max(c["h"] - c["l"], abs(c["h"] - prev["c"]), abs(c["l"] - prev["c"]))
        if i <= period:
            tr_sum += tr
            plus_sum += plus_dm
            minus_sum += minus_dm
            if i < period:
                continue
        else:
            tr_sum = tr_sum - tr_sum / period + tr
            plus_sum = plus_sum - plus_sum / period + plus_dm
            minus_sum = minus_sum - minus_sum / period + minus_dm
        if tr_sum == 0:
            continue
        plus_di = 100 * plus_sum / tr_sum
        minus_di = 100 * minus_sum / tr_sum
        denom = plus_di + minus_di
        dx = 0.0 if denom == 0 else 100 * abs(plus_di - minus_di) / denom
        dx_list.append({"idx": i, "dx": dx, "plusDi": plus_di, "minusDi": minus_di})
    if len(dx_list) < period:
        return out
    adx = sum(p["dx"] for p in dx_list[:period]) / period
    for k in range(period - 1, len(dx_list)):
        point = dx_list[k]
        if k >= period:
            adx = (adx * (period - 1) + point["dx"]) / period
        out[point["idx"]] = {"adx": adx, "plusDi": point["plusDi"], "minusDi": point["minusDi"]}
    return out


def ema(values, period):
    if not values:
        return 0.0
    k = 2 / (period + 1)
    e = values[0]
    for v in values[1:]:
        e = v * k + e * (1 - k)
    return e


def daily_structure(daily, breakout_time):
    upto = [d for d in daily if d["t"] + DAY_MS <= breakout_time]
    sw = swings(upto)
    highs = [s for s in sw if s["kind"] == "high"][-2:]
    lows = [s for s in sw if s["kind"] == "low"][-2:]
    if len(highs) < 2 or len(lows) < 2:
        return {"long": False, "short": False, "label": "구조 확인 불가"}
    hh = highs[1]["price"] > highs[0]["price"]
    hl = lows[1]["price"] > lows[0]["price"]
    lh = highs[1]["price"] < highs[0]["price"]
    ll = lows[1]["price"] < lows[0]["price"]
    if hh and hl:
        label = "고점·저점 같이 높아짐 (HH+HL)"
    elif lh and ll:
        label = "고점·저점 같이 낮아짐 (LH+LL)"
    else:
        label = "고점·저점 방향 엇갈림"
    return {"long": hh and hl, "short": lh and ll, "label": label}


def find_breakouts(h4, lines):
    out = []
    start = max(1, len(h4) - 42)  # 최근 7일
    for line in lines:
        latest = None
        for i in range(start, len(h4)):
            prev, cur = h4[i - 1], h4[i]
            if prev["c"] <= line["price"] and cur["c"] > line["price"]:
                latest = {"direction": "long", "line": line, "idx": i, "time": cur["t"] + 4 * 3600_000}
            elif prev["c"] >= line["price"] and cur["c"] < line["price"]:
                latest = {"direction": "short", "line": line, "idx": i, "time": cur["t"] + 4 * 3600_000}
        if latest:
            out.append(latest)
    return sorted(out, key=lambda b: -b["time"])


EARLY_RANGE_BARS = 48      # 횡보 구간: 직전 48개 1시간봉 (2일)
EARLY_RECENT_BARS = 3      # 최근 3개 마감 1시간봉 안에서 돌파
EARLY_VOL_MULTIPLE = 2.0   # 돌파 봉 거래량 >= 직전 20봉 평균 2배
EARLY_MAX_DIST_PCT = 3.0   # 현재가가 돌파선에서 3% 이내일 때만 초기 돌파


def find_early_breakout(h1, price):
    """초기 돌파 탐지. 반환: None 또는 dict(state: candidate|tooFar|weakVolume|giveback, ...).

    롱: 돌파 봉 직전 48봉 고점 최고가(횡보 상단)를 최근 3봉 안에서 종가가 처음 넘음.
    숏: 직전 48봉 저점 최저가(횡보 하단)를 종가가 처음 하향 돌파.
    거래량 2배 이상이어야 하고, 현재가가 돌파선에서 3% 넘게 벌어졌으면 tooFar로 제외한다.
    """
    need = EARLY_RANGE_BARS + EARLY_RECENT_BARS + 1
    if len(h1) < need:
        return None
    best = None
    for idx in range(len(h1) - EARLY_RECENT_BARS, len(h1)):
        bar, prev = h1[idx], h1[idx - 1]
        window = h1[idx - EARLY_RANGE_BARS:idx]
        vol_window = h1[max(0, idx - 20):idx]
        avg_vol = sum(c.get("v", 0.0) for c in vol_window) / max(1, len(vol_window))
        if avg_vol <= 0:
            continue
        vol_multiple = bar.get("v", 0.0) / avg_vol
        top = max(c["h"] for c in window)
        bottom = min(c["l"] for c in window)
        direction = None
        line = None
        if prev["c"] <= top and bar["c"] > top:
            direction, line = "long", top
        elif prev["c"] >= bottom and bar["c"] < bottom:
            direction, line = "short", bottom
        if direction is None:
            continue
        dist_pct = (price - line) / line * 100
        in_range = (0 <= dist_pct <= EARLY_MAX_DIST_PCT) if direction == "long" \
            else (-EARLY_MAX_DIST_PCT <= dist_pct <= 0)
        # 반납 판정: 돌파 뒤 봉 종가가 선 반대편으로 돌아왔거나,
        # 돌파 봉 상승분(종가-선)의 절반 이상을 되돌렸으면 반납 중
        after = h1[idx + 1:]
        giveback = False
        if after:
            last_close = after[-1]["c"]
            if direction == "long":
                half = line + 0.5 * (bar["c"] - line)
                giveback = any(c["c"] < line for c in after) or last_close <= half
            else:
                half = line - 0.5 * (line - bar["c"])
                giveback = any(c["c"] > line for c in after) or last_close >= half
        if not in_range:
            state = "tooFar"
        elif vol_multiple < EARLY_VOL_MULTIPLE:
            state = "weakVolume"
        elif giveback:
            state = "giveback"
        else:
            state = "candidate"
        cand = {"direction": direction, "line": line, "idx": idx,
                "time": bar["t"] + 3600_000, "volMultiple": vol_multiple,
                "distPct": dist_pct, "state": state}
        if best is None or cand["time"] > best["time"]:
            best = cand
    return best


def run_scan(progress):
    tickers = fetch_tickers()
    liquid = sorted([t for t in tickers if t["turnover24h"] >= LIQUIDITY_USD],
                    key=lambda t: -t["turnover24h"])[:MAX_SYMBOLS]

    btc_daily = fetch_klines("BTCUSDT", "D", 120)
    btc_last = btc_daily[-1] if btc_daily else None
    btc_ema20 = ema([d["c"] for d in btc_daily], 20)
    btc_direction = "up" if (btc_last and btc_last["c"] > btc_ema20) else "down"

    failed = [0]
    done = [0]
    lock = threading.Lock()

    def stage1(ticker):
        try:
            with ThreadPoolExecutor(max_workers=3) as ex:
                f_daily = ex.submit(fetch_klines, ticker["symbol"], "D", 400)
                f_h4 = ex.submit(fetch_klines, ticker["symbol"], "240", 160)
                f_h1 = ex.submit(fetch_klines, ticker["symbol"], "60", 90)
                daily, h4 = f_daily.result(), f_h4.result()
                try:
                    h1_early = f_h1.result()
                except Exception:  # noqa: BLE001
                    h1_early = []
            if len(daily) < 60 or len(h4) < 50:
                return None
            weekly = to_weekly(daily)
            weekly_lines = strong_lines(weekly[-52:])
            daily_lines = strong_lines(daily[-180:])
            weekly_near = any(abs(l["price"] - ticker["price"]) / ticker["price"] <= 0.08
                              for l in weekly_lines)
            lines = weekly_lines if weekly_near else daily_lines
            line_source = "주봉" if weekly_near else "일봉"
            breakouts = find_breakouts(h4, lines)
            adx = adx_series(h4)
            adx_at = {}
            trend_passed = []
            structure_label = ""
            for b in breakouts:
                point = adx[b["idx"]]
                if not point:
                    continue
                adx_at[b["idx"]] = point
                structure = daily_structure(daily, b["time"])
                structure_label = structure["label"]
                structure_ok = structure["long"] if b["direction"] == "long" else structure["short"]
                di_ok = (point["plusDi"] > point["minusDi"]) if b["direction"] == "long" \
                    else (point["minusDi"] > point["plusDi"])
                if structure_ok and point["adx"] >= 25 and di_ok:
                    trend_passed.append(b)
            early = find_early_breakout(h1_early, ticker["price"])
            return {"ticker": ticker, "daily": daily, "h4": h4, "h1Early": h1_early,
                    "early": early, "lines": lines,
                    "srLines": sr_line_list(weekly_lines, daily_lines, ticker["price"],
                                            strong_lines(h4)),
                    "lineSource": line_source, "breakouts": breakouts,
                    "trendPassed": trend_passed, "adxAt": adx_at,
                    "structureLabel": structure_label}
        except Exception:  # noqa: BLE001
            with lock:
                failed[0] += 1
            return None
        finally:
            with lock:
                done[0] += 1
                progress(done[0], len(liquid), "종목 검사 중")

    with ThreadPoolExecutor(max_workers=5) as ex:
        stage1_results = list(ex.map(stage1, liquid))

    funnel = {"breakout": 0, "trendPass": 0, "waiting": 0, "touchConfirmed": 0,
              "btcBlocked": 0, "belowGrade": 0, "staleSignal": 0, "candidates": 0,
              "earlyDetected": 0, "earlyTooFar": 0, "earlyBtcBlocked": 0,
              "earlyWeakVolume": 0, "earlyGiveback": 0,
              "earlyCandidates": 0}
    candidates, waiting, early_candidates, early_caution = [], [], [], []

    # 초기 돌파 묶음 (눌림목 후보와 별도)
    for s in stage1_results:
        if not s or not s.get("early"):
            continue
        e = s["early"]
        funnel["earlyDetected"] += 1
        if e["state"] == "tooFar":
            funnel["earlyTooFar"] += 1
            continue
        if e["state"] in ("weakVolume", "giveback"):
            funnel["earlyWeakVolume" if e["state"] == "weakVolume"
                   else "earlyGiveback"] += 1
        is_long = e["direction"] == "long"
        if (is_long and btc_direction == "down") or (not is_long and btc_direction == "up"):
            if e["state"] == "candidate":
                funnel["earlyBtcBlocked"] += 1
            continue
        line = e["line"]
        price = s["ticker"]["price"]
        atr1h = atr(s["h1Early"]) if s["h1Early"] else 0.0
        stop = line - 0.25 * atr1h if is_long else line + 0.25 * atr1h
        next_cands = sorted(
            [l["price"] for l in s["lines"]
             if (l["price"] > price * 1.001 if is_long else l["price"] < price * 0.999)],
            reverse=not is_long)
        next_line = next_cands[0] if next_cands else None
        risk_dist = abs(price - stop)
        setup_early = {
            "symbol": s["ticker"]["symbol"], "base": s["ticker"]["symbol"][:-4],
            "kind": "early", "direction": e["direction"], "line": line,
            "lineSource": "횡보", "lineTouches": EARLY_RANGE_BARS,
            "breakoutTime": e["time"], "adx": 0.0,
            "structure": "초기 돌파 (눌림 대기 아님)", "price": price,
            "atr4h": atr(s["h4"]), "stop": stop, "nextLine": next_line,
            "entry": price, "signalTime": e["time"],
            "riskPct": risk_dist / price * 100 if price else None,
            "roomR": None if (next_line is None or risk_dist == 0)
                     else abs(next_line - price) / risk_dist,
            "grade": None, "state": "early",
            "distToLinePct": e["distPct"], "volMultiple": e["volMultiple"],
            "srLines": s.get("srLines", []),
            "daily": s["daily"][-90:], "h4": s["h4"][-90:],
            "h1": s["h1Early"][-90:],
            "caution": ("거래량 약함" if e["state"] == "weakVolume"
                        else "반납 중" if e["state"] == "giveback" else None),
        }
        if e["state"] == "candidate":
            early_candidates.append(setup_early)
            funnel["earlyCandidates"] += 1
        else:
            early_caution.append(setup_early)
    early_candidates.sort(key=lambda x: -x["volMultiple"])
    early_caution.sort(key=lambda x: -x["volMultiple"])
    now = time.time() * 1000
    with_trend = [s for s in stage1_results if s and s["trendPassed"]]
    funnel["breakout"] = len([s for s in stage1_results if s and s["breakouts"]])
    funnel["trendPass"] = len(with_trend)

    done2 = [0]

    def stage2(s):
        try:
            h1 = fetch_klines(s["ticker"]["symbol"], "60", 220)
        except Exception:  # noqa: BLE001
            h1 = []
        atr4h = atr(s["h4"])
        best = None
        for b in s["trendPassed"]:
            point = s["adxAt"].get(b["idx"])
            if not point:
                continue
            line = b["line"]["price"]
            is_long = b["direction"] == "long"
            stop = line - 0.5 * atr4h if is_long else line + 0.5 * atr4h
            next_cands = sorted(
                [l["price"] for l in s["lines"]
                 if (l["price"] > line * 1.001 if is_long else l["price"] < line * 0.999)],
                reverse=not is_long)
            next_line = next_cands[0] if next_cands else None

            signal = None
            invalidated = False
            after = [c for c in h1 if c["t"] >= b["time"]]
            for i, c in enumerate(after):
                if c["t"] > b["time"] + 7 * DAY_MS:
                    break
                broke = c["c"] < line - 0.25 * atr4h if is_long else c["c"] > line + 0.25 * atr4h
                if broke:
                    invalidated = True
                    break
                touched = c["l"] <= line * 1.001 if is_long else c["h"] >= line * 0.999
                held = c["c"] > line if is_long else c["c"] < line
                if touched and held:
                    entry = after[i + 1]["o"] if i + 1 < len(after) else s["ticker"]["price"]
                    signal = {"entry": entry, "time": c["t"] + 3600_000}
                    break
            if invalidated:
                continue

            setup = {
                "symbol": s["ticker"]["symbol"],
                "base": s["ticker"]["symbol"][:-4],
                "direction": b["direction"],
                "line": line, "lineSource": s["lineSource"],
                "lineTouches": b["line"]["touches"],
                "breakoutTime": b["time"], "adx": point["adx"],
                "structure": s["structureLabel"], "price": s["ticker"]["price"],
                "atr4h": atr4h, "stop": stop, "nextLine": next_line,
                "entry": signal["entry"] if signal else None,
                "signalTime": signal["time"] if signal else None,
                "riskPct": None, "roomR": None, "grade": None, "state": "waiting",
                "distToLinePct": (s["ticker"]["price"] - line) / line * 100,
                "srLines": s.get("srLines", []),
                "daily": s["daily"][-90:], "h4": s["h4"][-90:], "h1": h1[-90:],
            }
            if signal:
                risk_dist = abs(signal["entry"] - stop)
                setup["riskPct"] = risk_dist / signal["entry"] * 100
                setup["roomR"] = None if next_line is None else abs(next_line - signal["entry"]) / risk_dist
                room_ok = setup["roomR"] is None or setup["roomR"] >= 4
                setup["grade"] = ("S" if point["adx"] >= 35 else "A") if room_ok else None
                btc_blocked = (is_long and btc_direction == "down") or \
                              (not is_long and btc_direction == "up")
                fresh = now - signal["time"] <= 6 * 3600_000
                if btc_blocked:
                    setup["state"] = "blocked"
                elif not room_ok:
                    setup["state"] = "belowGrade"
                elif not fresh:
                    setup["state"] = "staleSignal"
                else:
                    setup["state"] = "candidate"

            def rank(x):
                return {"candidate": 4, "waiting": 3, "staleSignal": 2}.get(x["state"], 1)

            if best is None or rank(setup) > rank(best):
                best = setup

        with lock:
            done2[0] += 1
            progress(done2[0], max(1, len(with_trend)), "눌림 확인 중")
            if not best:
                return
            state = best["state"]
            if state == "candidate":
                funnel["touchConfirmed"] += 1
                funnel["candidates"] += 1
                candidates.append(best)
            elif state == "waiting":
                btc_blocked = (best["direction"] == "long" and btc_direction == "down") or \
                              (best["direction"] == "short" and btc_direction == "up")
                if btc_blocked:
                    funnel["btcBlocked"] += 1
                else:
                    funnel["waiting"] += 1
                    waiting.append(best)
            elif state == "blocked":
                funnel["touchConfirmed"] += 1
                funnel["btcBlocked"] += 1
            elif state == "belowGrade":
                funnel["touchConfirmed"] += 1
                funnel["belowGrade"] += 1
            elif state == "staleSignal":
                funnel["touchConfirmed"] += 1
                funnel["staleSignal"] += 1

    if with_trend:
        with ThreadPoolExecutor(max_workers=5) as ex:
            list(ex.map(stage2, with_trend))

    candidates.sort(key=lambda x: (0 if x["grade"] == "S" else 1, -(x["roomR"] or 99)))
    waiting.sort(key=lambda x: -x["breakoutTime"])
    return {
        "scannedAt": int(time.time() * 1000),
        "totalSymbols": len(tickers),
        "liquidSymbols": len(liquid),
        "liquidityThresholdUsd": LIQUIDITY_USD,
        "funnel": funnel,
        "btcDirection": btc_direction,
        "btcPrice": btc_last["c"] if btc_last else 0,
        "btcEma20": btc_ema20,
        "candidates": candidates,
        "earlyCandidates": early_candidates[:30],
        "earlyCaution": early_caution[:30],
        "waiting": waiting[:30],
        "failedSymbols": failed[0],
    }


# ---- 스캔 작업 상태 (진행률 표시용) ----
_job = {"running": False, "done": 0, "total": 0, "label": "", "result": None, "error": None}
_job_lock = threading.Lock()


def start_scan():
    with _job_lock:
        if _job["running"]:
            return False
        _job.update({"running": True, "done": 0, "total": 0, "label": "시작 중",
                     "result": None, "error": None})

    def progress(done, total, label):
        with _job_lock:
            _job.update({"done": done, "total": total, "label": label})

    def worker():
        try:
            result = run_scan(progress)
            with _job_lock:
                _job.update({"running": False, "result": result, "error": None})
        except Exception as e:  # noqa: BLE001
            with _job_lock:
                _job.update({"running": False, "error": str(e)})

    threading.Thread(target=worker, daemon=True).start()
    return True


# ---- 자동 업데이트 (GitHub raw 고정 주소) ----
# 매니페스트를 받아 새 버전인지 확인하고, 사용자가 확인한 경우에만
# 해시 검증 후 백업을 남기고 scanner.py를 교체한다. 다른 파일은 안 건드린다.
_UPDATE_MANUAL_MSG = ("업데이트 주소에 연결이 안 돼요. "
                      "새 파일은 대화에서 받아 덮어써 주세요.")


def _fetch_https(url, timeout=20, max_bytes=2_000_000):
    if not url.startswith("https://"):
        raise ValueError("업데이트 주소는 https:// 만 허용합니다.")
    req = urllib.request.Request(url, headers={"User-Agent": "sr-pullback-updater"})
    with urllib.request.urlopen(req, timeout=timeout) as r:
        data = r.read(max_bytes + 1)
    if len(data) > max_bytes:
        raise ValueError("업데이트 파일이 너무 큽니다.")
    return data


def _version_tuple(v):
    parts = []
    for chunk in str(v).split("."):
        digits = "".join(c for c in chunk if c.isdigit())
        parts.append(int(digits) if digits else 0)
    return tuple(parts)


def _is_newer(latest, current):
    return bool(latest) and _version_tuple(latest) > _version_tuple(current)


def _fetch_manifest():
    manifest = json.loads(_fetch_https(UPDATE_MANIFEST_URL, max_bytes=100_000).decode("utf-8"))
    if not isinstance(manifest, dict):
        raise ValueError("매니페스트 형식이 아닙니다.")
    return manifest


def update_check():
    try:
        manifest = _fetch_manifest()
    except Exception:  # noqa: BLE001
        return {"ok": False, "current": SCANNER_VERSION, "message": _UPDATE_MANUAL_MSG}
    latest = str(manifest.get("version") or "")
    available = _is_newer(latest, SCANNER_VERSION)
    return {"ok": True, "current": SCANNER_VERSION, "latest": latest,
            "updateAvailable": available,
            "notes": str(manifest.get("notes") or ""),
            "message": "새 버전이 있습니다." if available else "최신 버전입니다."}


def update_apply():
    try:
        manifest = _fetch_manifest()
        latest = str(manifest.get("version") or "")
        file_url = str(manifest.get("url") or "")
        expect = str(manifest.get("sha256") or "").lower()
        if not _is_newer(latest, SCANNER_VERSION):
            return {"ok": False, "message": "적용할 새 버전이 없습니다."}
        if not file_url or len(expect) != 64:
            return {"ok": False, "message": "매니페스트에 파일 주소/해시가 없습니다."}
        data = _fetch_https(file_url)
        if hashlib.sha256(data).hexdigest() != expect:
            return {"ok": False, "message": "해시 검증 실패 — 파일을 적용하지 않았습니다."}
        text = data.decode("utf-8")
        if "지지·저항 눌림목" not in text or f'SCANNER_VERSION = "{latest}"' not in text:
            return {"ok": False, "message": "검색기 파일이 아닌 것 같아 적용하지 않았습니다."}
        compile(text, "scanner.py", "exec")
        here = os.path.dirname(os.path.abspath(__file__))
        target = os.path.join(here, "scanner.py")
        backup = target + ".bak-" + datetime.now().strftime("%Y%m%d%H%M%S")
        if os.path.exists(target):
            with open(target, "rb") as f:
                old = f.read()
            with open(backup, "wb") as f:
                f.write(old)
        tmp = target + ".tmp"
        with open(tmp, "wb") as f:
            f.write(data)
        os.replace(tmp, target)
        return {"ok": True, "version": latest,
                "message": (f"{latest} 버전으로 교체했습니다. 검은 창을 닫고 "
                            "run.bat을 다시 실행하세요.")}
    except Exception:  # noqa: BLE001
        return {"ok": False, "message": _UPDATE_MANUAL_MSG}


PAGE = r"""<!DOCTYPE html>
<html lang="ko">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>지지·저항 눌림목 검색기</title>
<style>
  body{font-family:'Malgun Gothic',sans-serif;background:#eef1f6;color:#16213a;margin:0;padding:20px}
  .wrap{max-width:1100px;margin:0 auto}
  h1{font-size:28px;margin:0 0 4px}
  .sub{color:#5a6a8a;margin-bottom:16px}
  .card{background:#fff;border-radius:16px;padding:18px;margin-bottom:16px;box-shadow:0 2px 10px rgba(20,30,60,.08)}
  button.scan{background:#1d7a5f;color:#fff;border:0;border-radius:12px;padding:14px 28px;font-size:18px;font-weight:800;cursor:pointer}
  button.scan:disabled{background:#9db8b0;cursor:wait}
  .btc{font-size:20px;font-weight:900}
  a.bybit{display:inline-block;background:#16213a;color:#fff;text-decoration:none;border-radius:12px;padding:12px 22px;font-size:17px;font-weight:800}
  a.bybit:hover{background:#2456c8}
  .row{display:flex;flex-wrap:wrap;gap:10px}
  .sym{border:2px solid #d5dcea;background:#f7f9fd;border-radius:14px;padding:12px 18px;font-size:18px;font-weight:800;cursor:pointer}
  .sym:hover{border-color:#1d7a5f}
  .sym .grade{color:#b8860b}
  .sym .long{color:#1d7a5f}.sym .short{color:#c0392b}
  .detail{border-top:2px solid #e3e9f4;margin-top:14px;padding-top:14px}
  table{border-collapse:collapse;margin:10px 0}
  th,td{border:1px solid #d5dcea;padding:7px 12px;text-align:right}
  th{background:#f0f3f9}
  input{font-size:16px;padding:8px;border:1px solid #b9c4da;border-radius:8px;width:130px}
  .lev button{border:1px solid #b9c4da;background:#fff;border-radius:10px;padding:8px 16px;font-weight:800;cursor:pointer;margin-right:6px}
  .lev button.on{background:#16213a;color:#fff}
  .warn{color:#c0392b;font-weight:800}.ok{color:#1d7a5f;font-weight:800}
  .muted{color:#5a6a8a}
  canvas{background:#fbfcfe;border:1px solid #e3e9f4;border-radius:10px;margin:4px 8px 4px 0}
  .funnel td{text-align:left}
</style>
</head>
<body>
<div class="wrap">
  <h1>지지·저항 눌림목 검색기</h1>
  <div class="sub">조건 맞는 종목 후보를 찾아주는 검색기예요. 최종 판단은 차트 보고 직접 하세요.</div>
  <div class="card">
    <button class="scan" id="scanBtn" onclick="doScan()">스캔하기</button>
    <button class="scan" style="background:#fff;color:#16213a;border:2px solid #b9c4da;margin-left:8px" onclick="checkUpdate()">업데이트 확인</button>
    <span class="muted" style="margin-left:8px">v__VERSION__</span>
    <span id="status" class="muted" style="margin-left:12px"></span>
    <div id="btcLine" class="btc" style="margin-top:12px"></div>
    <div id="ruleLine" style="margin-top:6px"></div>
  </div>
  <div class="card">
    <h2 style="margin-top:0">초기 돌파 후보 (돌파 직후)</h2>
    <div class="muted" style="margin-bottom:10px">1시간봉 종가가 직전 48봉 횡보 상단(숏 하단)을 최근 3봉 안에서 넘고, 거래량이 평소 2배 이상이며, 현재가가 돌파선에서 3% 이내인 종목만 올려요. 이미 많이 오른 종목은 제외해요.</div>
    <div id="early" class="row"><span class="muted">스캔을 기다리는 중이에요…</span></div>
    <div id="earlyDetail"></div>
    <h3 style="margin:18px 0 6px">거래량 약함 · 반납 중 (후보 아님)</h3>
    <div class="muted" style="margin-bottom:10px">돌파는 했지만 돌파 봉 거래량이 평소 2배에 못 미치거나(거래량 약함), 돌파 후 다음 봉에서 상승분 절반 이상을 반납한(반납 중) 종목이에요. 거래량 없이 돌파하면 바로 반납하는 경우가 많아 후보에서 뺐어요.</div>
    <div id="earlyCaution" class="row"><span class="muted">-</span></div>
    <div id="earlyCautionDetail"></div>
  </div>
  <div class="card">
    <h2 style="margin-top:0">눌림목 후보 종목 (S·A등급만)</h2>
    <div id="candidates" class="row"><span class="muted">스캔을 기다리는 중이에요…</span></div>
    <div id="detail"></div>
  </div>
  <div class="card">
    <h2 style="margin-top:0">눌림 대기 중</h2>
    <div id="waiting" class="row"><span class="muted">-</span></div>
    <div id="waitDetail"></div>
  </div>
  <div class="card">
    <h2 style="margin-top:0">검사 단계별 숫자</h2>
    <div id="funnel"><span class="muted">-</span></div>
  </div>
  <div class="card">
    <h2 style="margin-top:0">설명서</h2>
    <p><strong>규칙 한 문장:</strong> 주봉·일봉 강한 지지·저항을 4시간봉이 돌파하고, 눌림에서 바뀐 지지선(숏은 저항선)을 터치한 1시간봉이 선 위(숏 아래)에서 마감하면 후보예요. 강한 추세(일봉 고점·저점 구조 + 돌파 시점 ADX 25 이상)가 꼭 동반돼야 하고, 비트 하락이면 롱, 비트 상승이면 숏은 막아요.</p>
    <p><strong>등급:</strong> S등급은 다음 선까지 4R 이상 + ADX 35 이상, A등급은 다음 선까지 4R 이상 + ADX 25~35예요. 그 아래는 화면에 안 올려요.</p>
    <p><strong>강한 지지·저항 표시:</strong> 종목 분석을 펼치면 강한 지지선과 저항선이 목록으로 떠요. 가격, 형성된 타임프레임(주봉·일봉·4시간봉), 터치 횟수, 현재가에서 거리 %가 표시돼요. 미니차트에도 선이 그어지는데, 보라선은 주봉, 청록선은 일봉, 주황선은 4시간봉에서 형성된 선이고 실선은 저항, 점선은 지지예요. 차트에는 저항·지지 각각 강한 순서로 최대 3개씩만 그려요.</p>
    <p><strong>손절:</strong> 바뀐 지지선 아래(숏은 저항선 위) 0.5ATR 지점이에요. 선이 깨지면 과감하게 손절하는 기준이에요.</p>
    <p><strong>초기 돌파:</strong> 눌림을 기다리면 이미 많이 오른 뒤라서, 돌파 직후 구간을 따로 찾아요. 1시간봉 종가가 직전 48봉 횡보 상단(숏은 하단)을 최근 3봉 안에서 처음 넘고, 돌파 봉 거래량이 평소 2배 이상이며, 현재가가 돌파선에서 3% 이내인 종목만 올려요. 3% 넘게 벌어진 종목은 이미 늦은 자리라 제외하고, 제외 개수는 단계별 숫자에 표시해요. 손절 기준은 돌파선 아래(숏 위) 1시간봉 마감이에요. 거래량이 핵심이라 돌파 봉 거래량이 평소 2배에 못 미치면 "거래량 약함", 돌파 후 다음 봉에서 상승분 절반 이상을 반납하면 "반납 중"으로 따로 표시하고 후보에서 빼요. 카드에 거래량 배수가 표시돼요.</p>
    <p><strong>솔직히:</strong> 이 규칙은 백테스트 판정 기준을 통과하지 못했어요. 그래서 이 검색기는 수익을 보장하는 도구가 아니라, 조건 맞는 종목을 찾아주는 역할만 해요. 하루 한 번만 진입하고, 후보가 있어도 차트 보고 직접 판단하세요.</p>
  </div>
</div>
<script>
let result=null, openSymbol=null, openWait=null, openEarly=null, openCaution=null;
let copyState={symbol:null,ok:false,text:''};
let calc={krw:80000, fx:1400, lev:5};
const fmtKrw=n=>Math.round(n).toLocaleString('ko-KR')+'원';
const fmtPrice=n=>n>=100?n.toLocaleString('en-US',{maximumFractionDigits:2}):n>=1?n.toFixed(4):n.toPrecision(4);
const dirKo=d=>d==='long'?'롱':'숏';

async function checkUpdate(){
  try{
    const r=await (await fetch('/api/update/check',{method:'POST'})).json();
    if(!r.updateAvailable){alert(r.message+' (현재 v'+r.current+')');return;}
    if(!confirm('새 버전 v'+r.latest+'가 있습니다.\n'+(r.notes||'')+'\n\n지금 적용할까요? 기존 파일은 백업됩니다.'))return;
    const a=await (await fetch('/api/update/apply',{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify({confirm:'UPDATE'})})).json();
    alert(a.message);
  }catch(e){alert('업데이트 주소에 연결이 안 돼요. 새 파일은 대화에서 받아 덮어써 주세요.');}
}

async function doScan(){
  const btn=document.getElementById('scanBtn');
  btn.disabled=true;
  document.getElementById('status').textContent='스캔 시작 중…';
  try{
    await fetch('/api/scan',{method:'POST'});
    while(true){
      await new Promise(r=>setTimeout(r,800));
      const st=await (await fetch('/api/status')).json();
      if(st.running){
        document.getElementById('status').textContent=
          st.label+' '+st.done+'/'+st.total+' 종목';
        continue;
      }
      if(st.error){ throw new Error(st.error); }
      result=st.result; render();
      const t=new Date(result.scannedAt);
      document.getElementById('status').textContent=
        '마지막 스캔 '+t.toLocaleTimeString('ko-KR')+' · 열어두면 15분마다 자동 재스캔';
      break;
    }
  }catch(e){
    document.getElementById('status').innerHTML='<span class="warn">스캔 실패: '+e.message+'</span>';
  }finally{ btn.disabled=false; }
}

function enteredToday(){
  try{
    const raw=localStorage.getItem('sr-entered');
    if(!raw) return null;
    const v=JSON.parse(raw);
    return v.date===new Date().toDateString()?v:null;
  }catch(e){ return null; }
}
function markEntered(sym){
  try{
    localStorage.setItem('sr-entered',JSON.stringify({date:new Date().toDateString(),symbol:sym}));
  }catch(e){
    alert('기록 저장에 실패했어요. 다시 눌러주세요.');
    return;
  }
  render(); renderDetail();
}
function clearEntered(){
  try{ localStorage.removeItem('sr-entered'); }catch(e){}
  render(); renderDetail();
}

function render(){
  if(!result) return;
  const btcUp=result.btcDirection==='up';
  document.getElementById('btcLine').textContent=
    '비트 방향 참고: 일봉 '+(btcUp?'상승':'하락')+' (현재가 '+fmtPrice(result.btcPrice)+
    ', 일봉 20선 '+fmtPrice(result.btcEma20)+') — '+(btcUp?'숏 신호 차단':'롱 신호 차단');
  const entered=enteredToday();
  document.getElementById('ruleLine').innerHTML=entered
    ? '<span class="warn">오늘 이미 진입 기록이 있어요 ('+entered.symbol+'). 하루 한 번 규칙, 오늘은 쉬는 날이에요.</span>'
    : '하루 한 번만 진입하는 규칙이에요. 후보가 있어도 차트 보고 직접 판단하세요.';

  const cBox=document.getElementById('candidates');
  if(result.candidates.length===0){
    cBox.innerHTML='<span class="muted">지금 조건 맞는 후보가 없어요. 억지로 들어갈 자리가 아니라는 뜻이에요. 아래 단계별 숫자로 검색이 됐는지 확인하세요.</span>';
  }else{
    cBox.innerHTML=result.candidates.map(s=>
      '<button class="sym" onclick="toggleDetail(\''+s.symbol+'\')">'+
      '<span class="grade">'+s.grade+'등급</span> '+s.base+
      ' <span class="'+s.direction+'">'+dirKo(s.direction)+'</span></button>').join('');
  }
  const eBox=document.getElementById('early');
  const earlyList=result.earlyCandidates||[];
  eBox.innerHTML=earlyList.length===0
    ? '<span class="muted">지금 초기 돌파 구간인 종목이 없어요. 돌파선에서 3% 넘게 벌어진 종목은 제외했어요.</span>'
    : earlyList.map(s=>
      '<button class="sym" onclick="toggleEarly(\''+s.symbol+'\')">'+s.base+
      ' <span class="'+s.direction+'">'+dirKo(s.direction)+'</span> 돌파선 '+
      (s.distToLinePct>=0?'+':'')+s.distToLinePct.toFixed(2)+'% · 거래량 '+
      s.volMultiple.toFixed(1)+'배</button>').join('');
  const cBox2=document.getElementById('earlyCaution');
  const cautionList=result.earlyCaution||[];
  cBox2.innerHTML=cautionList.length===0
    ? '<span class="muted">해당 종목 없음</span>'
    : cautionList.map(s=>
      '<button class="sym" onclick="toggleCaution(\''+s.symbol+'\')">'+s.base+
      ' <span class="'+s.direction+'">'+dirKo(s.direction)+'</span> <span class="warn">'+s.caution+'</span> 거래량 '+
      s.volMultiple.toFixed(1)+'배 (기준 2배)</button>').join('');
  const wBox=document.getElementById('waiting');
  wBox.innerHTML=result.waiting.length===0?'<span class="muted">대기 종목 없음</span>'
    :result.waiting.map(s=>
      '<button class="sym" onclick="toggleWait(\''+s.symbol+'\')">'+s.base+
      ' <span class="'+s.direction+'">'+dirKo(s.direction)+'</span> 선까지 '+
      (s.distToLinePct>=0?'+':'')+s.distToLinePct.toFixed(2)+'%</button>').join('');

  const f=result.funnel;
  const rows=[
    ['검사한 종목',result.liquidSymbols+'개 (전체 '+result.totalSymbols+'개 중 24시간 거래대금 300만 달러 이상)'],
    ['선 돌파 종목',f.breakout+'개'],
    ['강한 추세 통과',f.trendPass+'개'],
    ['눌림 대기 중',f.waiting+'개'],
    ['터치 확인',f.touchConfirmed+'개'],
    ['비트 방향으로 차단',f.btcBlocked+'개'],
    ['등급 미달 (다음 선 공간 부족)',f.belowGrade+'개'],
    ['신호 오래됨 (6시간 초과)',f.staleSignal+'개'],
    ['최종 후보 S·A등급',f.candidates+'개'],
    ['초기 돌파 감지 (거래량 2배 이상)',(f.earlyDetected||0)+'개'],
    ['초기 돌파 제외 (돌파선에서 3% 넘게 벌어짐)',(f.earlyTooFar||0)+'개'],
    ['초기 돌파 비트 방향으로 차단',(f.earlyBtcBlocked||0)+'개'],
    ['초기 돌파 거래량 약함 제외 (2배 미만)',(f.earlyWeakVolume||0)+'개'],
    ['초기 돌파 반납 중 제외',(f.earlyGiveback||0)+'개'],
    ['초기 돌파 후보',(f.earlyCandidates||0)+'개'],
    ['조회 실패 종목',result.failedSymbols+'개'],
  ];
  document.getElementById('funnel').innerHTML=
    '<table class="funnel">'+rows.map(r=>'<tr><td>'+r[0]+'</td><td><strong>'+r[1]+'</strong></td></tr>').join('')+'</table>';

  renderDetail();
}

function toggleDetail(sym){ openSymbol=openSymbol===sym?null:sym; renderDetail(); }
function toggleWait(sym){ openWait=openWait===sym?null:sym; renderDetail(); }
function toggleEarly(sym){ openEarly=openEarly===sym?null:sym; renderDetail(); }
function toggleCaution(sym){ openCaution=openCaution===sym?null:sym; renderDetail(); }

function calcPosition(depositKrw,fx,lev,entry,stop,direction){
  const depositUsdt=fx>0?depositKrw/fx:0;
  const positionUsdt=depositUsdt*lev;
  const qty=entry>0?positionUsdt/entry:0;
  const mmr=0.005;
  const liqPrice=direction==='long'?entry*(1-1/lev+mmr):entry*(1+1/lev-mmr);
  const liqLossUsdt=qty*Math.abs(entry-liqPrice);
  const stopLossUsdt=qty*Math.abs(entry-stop);
  return {depositUsdt,positionUsdt,qty,liqPrice,
    liqLossKrw:liqLossUsdt*fx,liqLossUsdt,
    liqDistPct:entry>0?Math.abs(liqPrice-entry)/entry*100:0,
    stopLossKrw:stopLossUsdt*fx,stopLossUsdt,
    stopBeforeLiq:direction==='long'?stop>liqPrice:stop<liqPrice};
}

const TF_COLOR={'주봉':'#7b2d8b','일봉':'#16a085','4시간봉':'#e67e22'};
function srListHtml(s){
  const lines=s.srLines||[];
  let h='<h4>강한 지지·저항선 (강한 순서)</h4>';
  if(!lines.length) return h+'<div class="muted">표시할 강한 선이 없어요.</div>';
  h+='<table><tr><th>구분</th><th>가격</th><th>형성 타임프레임</th><th>터치 횟수</th><th>현재가에서 거리</th></tr>';
  lines.forEach(l=>{
    h+='<tr><td><span style="color:'+TF_COLOR[l.source]+';font-weight:900">'+
      (l.kind==='resistance'?'저항':'지지')+'</span></td><td><strong>'+fmtPrice(l.price)+
      '</strong></td><td>'+l.source+'</td><td>'+l.touches+'회</td><td>'+
      (l.distPct>=0?'+':'')+l.distPct.toFixed(2)+'%</td></tr>';
  });
  h+='</table><div class="muted">강도는 터치 횟수와 타임프레임으로 봐요. 주봉 선이 일봉보다, 일봉 선이 4시간봉보다 무거워요.</div>';
  return h;
}

function drawChart(id,candles,line,stop,srLines){
  const cv=document.getElementById(id); if(!cv||!candles.length) return;
  const ctx=cv.getContext('2d'), W=cv.width, H=cv.height;
  let hi=-1e18, lo=1e18;
  candles.forEach(c=>{hi=Math.max(hi,c.h);lo=Math.min(lo,c.l);});
  hi=Math.max(hi,line,stop); lo=Math.min(lo,line,stop);
  const pad=(hi-lo)*0.05||1; hi+=pad; lo-=pad;
  const y=v=>H-(v-lo)/(hi-lo)*H;
  const bw=W/candles.length;
  candles.forEach((c,i)=>{
    const x=i*bw+bw/2, up=c.c>=c.o;
    ctx.strokeStyle=up?'#1d7a5f':'#c0392b'; ctx.fillStyle=ctx.strokeStyle;
    ctx.beginPath(); ctx.moveTo(x,y(c.h)); ctx.lineTo(x,y(c.l)); ctx.stroke();
    const top=y(Math.max(c.o,c.c)), bot=y(Math.min(c.o,c.c));
    ctx.fillRect(x-bw*0.35,top,bw*0.7,Math.max(1,bot-top));
  });
  ctx.strokeStyle='#2456c8'; ctx.setLineDash([]);
  ctx.beginPath(); ctx.moveTo(0,y(line)); ctx.lineTo(W,y(line)); ctx.stroke();
  ctx.strokeStyle='#c0392b'; ctx.setLineDash([5,4]);
  ctx.beginPath(); ctx.moveTo(0,y(stop)); ctx.lineTo(W,y(stop)); ctx.stroke();
  // 강한 지지·저항: 저항/지지 각각 강한 순서 최대 3개, 타임프레임별 색 + 라벨
  const sr=srLines||[];
  const pick=['resistance','support'].flatMap(k=>sr.filter(l=>l.kind===k).slice(0,3));
  ctx.font='bold 10px sans-serif'; ctx.textAlign='right';
  pick.forEach(l=>{
    if(l.price<lo||l.price>hi) return;
    ctx.strokeStyle=TF_COLOR[l.source]||'#888';
    ctx.lineWidth=l.source==='주봉'?2:1;
    ctx.setLineDash(l.kind==='support'?[2,3]:[]);
    ctx.beginPath(); ctx.moveTo(0,y(l.price)); ctx.lineTo(W,y(l.price)); ctx.stroke();
    ctx.fillStyle=TF_COLOR[l.source]||'#888';
    ctx.fillText(l.source+' '+(l.kind==='resistance'?'저항':'지지'),W-3,y(l.price)-3);
  });
  ctx.lineWidth=1; ctx.setLineDash([]);
}

function buildCopyText(s,isWait,isEarly){
  const entry=s.entry||s.price;
  const btcUp=result.btcDirection==='up';
  const r=calcPosition(calc.krw,calc.fx,calc.lev,entry,s.stop,s.direction);
  const lines=[];
  lines.push(s.base+' ('+s.symbol+') 현재가 '+fmtPrice(s.price));
  lines.push('등급: '+(isEarly?'초기 돌파':s.grade?s.grade+'등급':'대기 종목')+(s.caution?' ('+s.caution+')':''));
  lines.push('방향: '+dirKo(s.direction));
  lines.push('비트 방향: 일봉 '+(btcUp?'상승':'하락'));
  lines.push('진입 가격: '+fmtPrice(entry));
  lines.push('손절 가격: '+fmtPrice(s.stop));
  lines.push('익절 가격: '+(s.nextLine?fmtPrice(s.nextLine)+' (다음 '+(s.direction==='long'?'저항':'지지')+'선)':'없음 (다음 선 없음, 공간 큼)'));
  if(s.riskPct!=null) lines.push('손절폭: '+s.riskPct.toFixed(2)+'%');
  lines.push('다음 '+(s.direction==='long'?'저항':'지지')+'선: '+(s.nextLine?fmtPrice(s.nextLine)+(s.roomR!=null?' (공간 '+s.roomR.toFixed(1)+'R)':''):'없음 (공간 큼)'));
  if(s.volMultiple!=null) lines.push('거래량 배수: 평소 '+s.volMultiple.toFixed(1)+'배 (기준 2배 이상)');
  if(!isEarly && s.adx!=null) lines.push('추세 강도: ADX '+s.adx.toFixed(1)+' · '+(s.structure||''));
  lines.push('강한 지지·저항 목록:');
  const sr=s.srLines||[];
  if(sr.length){
    sr.forEach(l=>{
      lines.push('- '+(l.kind==='resistance'?'저항':'지지')+' '+fmtPrice(l.price)+' · '+l.source+' 형성 · 터치 '+l.touches+'회 · 현재가에서 '+(l.distPct>=0?'+':'')+l.distPct.toFixed(2)+'%');
    });
  }else{
    lines.push('- 표시할 강한 선 없음');
  }
  lines.push('계산기: 원화 입금 '+fmtKrw(calc.krw)+' = 약 '+r.depositUsdt.toFixed(2)+' USDT · 레버리지 '+calc.lev+'배 · 대략 청산가 '+fmtPrice(r.liqPrice));
  return lines.join('\n');
}

async function copyAnalysis(sym,isWait,isEarly){
  let s=null;
  if(isEarly){
    s=(result.earlyCandidates||[]).find(x=>x.symbol===sym)||(result.earlyCaution||[]).find(x=>x.symbol===sym);
  }else if(isWait){
    s=result.waiting.find(x=>x.symbol===sym);
  }else{
    s=result.candidates.find(x=>x.symbol===sym);
  }
  if(!s) return;
  const text=buildCopyText(s,isWait,isEarly);
  let ok=false;
  try{
    await navigator.clipboard.writeText(text);
    ok=true;
  }catch(e){
    try{
      const ta=document.createElement('textarea');
      ta.value=text; ta.style.position='fixed'; ta.style.opacity='0';
      document.body.appendChild(ta); ta.select();
      ok=document.execCommand('copy');
      document.body.removeChild(ta);
    }catch(e2){ ok=false; }
  }
  copyState={symbol:sym,ok:ok,text:text};
  renderDetail();
}

function detailHtml(s,isWait,isEarly){
  const entry=s.entry||s.price;
  const btcUp=result.btcDirection==='up';
  let h='<div class="detail"><h3 style="margin:0 0 8px">'+
    (isEarly?'초기 돌파 ':s.grade?s.grade+'등급 ':'')+s.base+' '+dirKo(s.direction)+' 분석</h3>';
  h+='<div class="btc">비트 방향 참고: 일봉 '+(btcUp?'상승':'하락')+'</div>';
  h+='<div style="margin:12px 0"><a class="bybit" href="https://www.bybit.com/trade/usdt/'+
    encodeURIComponent(s.symbol)+'" target="_blank" rel="noopener noreferrer">바이비트에서 '+s.base+' 열기 ↗</a></div>';
  h+='<div style="margin:12px 0"><button class="scan" onclick="copyAnalysis(\''+s.symbol+'\','+(isWait?'true':'false')+','+(isEarly?'true':'false')+')">분석 복사</button>';
  if(copyState.symbol===s.symbol && copyState.ok){
    h+=' <span class="ok" style="font-weight:900">복사됐어요</span>';
  }
  h+='</div>';
  if(copyState.symbol===s.symbol && !copyState.ok){
    h+='<div class="warn">자동 복사가 안 됐어요. 아래 글자를 직접 선택해서 복사해 주세요.</div>'+
      '<textarea readonly rows="12" style="width:100%;margin-top:8px" onclick="this.select()">'+
      copyState.text.replace(/&/g,'&amp;').replace(/</g,'&lt;')+'</textarea>';
  }
  h+='<table>'+
    (isEarly
      ? '<tr><td>돌파선 (직전 48봉 횡보 '+(s.direction==='long'?'상단':'하단')+')</td><td><strong>'+fmtPrice(s.line)+'</strong></td></tr>'+
        '<tr><td>현재가와 돌파선 거리</td><td><strong>'+(s.distToLinePct>=0?'+':'')+s.distToLinePct.toFixed(2)+'%</strong> (3% 이내만 표시)</td></tr>'+
        '<tr><td>돌파 봉 거래량</td><td>평소 <strong>'+s.volMultiple.toFixed(1)+'배</strong> (기준 2배 이상)</td></tr>'+
        (s.caution?'<tr><td>구분</td><td><span class="warn">'+s.caution+' — 후보에서 제외</span></td></tr>':'')
      : '<tr><td>'+s.lineSource+' 강한 선 (터치 '+s.lineTouches+'회)</td><td><strong>'+fmtPrice(s.line)+'</strong></td></tr>')+
    '<tr><td>현재가</td><td>'+fmtPrice(s.price)+'</td></tr>'+
    (isWait?'':'<tr><td>'+(isEarly?'현재가 (진입 판단 기준)':'진입가 (신호 다음 봉 시가)')+'</td><td><strong>'+fmtPrice(entry)+'</strong></td></tr>')+
    '<tr><td>손절 기준</td><td><strong>'+(isEarly
      ? '돌파선 '+fmtPrice(s.line)+' '+(s.direction==='long'?'아래':'위')+' 1시간봉 마감 (계산용 손절가 '+fmtPrice(s.stop)+')'
      : '손절가 '+fmtPrice(s.stop)+' (선 바깥 0.5ATR)')+'</strong></td></tr>'+
    (s.riskPct!=null?'<tr><td>손절폭</td><td>'+s.riskPct.toFixed(2)+'%</td></tr>':'')+
    '<tr><td>다음 '+(s.direction==='long'?'저항':'지지')+'선</td><td>'+
      (s.nextLine?fmtPrice(s.nextLine)+(s.roomR!=null?' (공간 '+s.roomR.toFixed(1)+'R)':''):'없음 (공간 큼)')+'</td></tr>'+
    (isEarly?'':'<tr><td>추세 강도</td><td>ADX '+s.adx.toFixed(1)+' · '+s.structure+'</td></tr>')+
    '</table>';
  h+=srListHtml(s);
  h+='<div>파란 선 = '+(isEarly?'돌파선':'기준 지지·저항선')+', 빨간 점선 = 손절 기준<br>'+
    '<span style="color:#7b2d8b;font-weight:900">보라선 = 주봉</span>, '+
    '<span style="color:#16a085;font-weight:900">청록선 = 일봉</span>, '+
    '<span style="color:#e67e22;font-weight:900">주황선 = 4시간봉</span>에서 형성된 강한 선이에요. '+
    '실선은 저항, 점선은 지지예요. 차트에는 저항·지지 각각 강한 순서로 최대 3개씩만 그려요.</div>';
  h+='<div>일봉<br><canvas id="chD" width="320" height="140"></canvas></div>';
  h+='<div>4시간봉<br><canvas id="ch4" width="320" height="140"></canvas></div>';
  h+='<div>1시간봉<br><canvas id="ch1" width="320" height="140"></canvas></div>';

  // 레버리지 원화 금액 (리스크 고정 아님: 입금액 기준 표는 계산기에서, 여기선 1R 기준)
  if(!isWait && !isEarly && s.riskPct!=null){
    const riskKrw=15000;
    h+='<h4>레버리지별 필요 증거금 (손절 손실 15,000원 기준)</h4><table>'+
      '<tr><th>레버리지</th><th>포지션 금액</th><th>필요 증거금</th><th>손절 손실</th></tr>';
    [3,5,7,10,20].forEach(lev=>{
      const posUsd=(riskKrw/calc.fx)/(s.riskPct/100);
      h+='<tr><td>'+lev+'배</td><td>약 '+fmtKrw(posUsd*calc.fx)+'</td><td>약 '+
         fmtKrw(posUsd*calc.fx/lev)+'</td><td>-15,000원</td></tr>';
    });
    h+='</table><div class="muted">레버리지는 필요 증거금만 바꿔요. 손절 손실은 수량이 정해요.</div>';
  }

  // 입금액 계산기
  const r=calcPosition(calc.krw,calc.fx,calc.lev,entry,s.stop,s.direction);
  h+='<h4>입금액 계산기</h4>'+
    '<label>원화 입금액 <input id="calcKrw" type="number" value="'+calc.krw+'" onchange="calc.krw=+this.value;renderDetail()"></label> '+
    '<label>환율(1달러) <input id="calcFx" type="number" value="'+calc.fx+'" onchange="calc.fx=+this.value;renderDetail()"></label>'+
    '<div style="margin:10px 0">'+fmtKrw(calc.krw)+' = 약 <strong>'+r.depositUsdt.toFixed(2)+' USDT</strong></div>'+
    '<div class="lev">'+[3,5,7,10].map(lev=>
      '<button class="'+(calc.lev===lev?'on':'')+'" onclick="calc.lev='+lev+';renderDetail()">'+lev+'배</button>').join('')+'</div>'+
    '<table>'+
    '<tr><td>포지션 금액</td><td>약 '+r.positionUsdt.toFixed(2)+' USDT ('+fmtKrw(r.positionUsdt*calc.fx)+')</td></tr>'+
    '<tr><td>대략 청산가</td><td><strong>'+fmtPrice(r.liqPrice)+'</strong> (진입가에서 '+r.liqDistPct.toFixed(1)+'%)</td></tr>'+
    '<tr><td>청산 시 손실</td><td>약 '+fmtKrw(r.liqLossKrw)+' ('+r.liqLossUsdt.toFixed(2)+' USDT)</td></tr>'+
    '<tr><td>손절 시 손실</td><td>약 '+fmtKrw(r.stopLossKrw)+' ('+r.stopLossUsdt.toFixed(2)+' USDT)</td></tr>'+
    '</table>'+
    (r.stopBeforeLiq
      ? '<div class="ok">손절가 '+fmtPrice(s.stop)+'가 청산가보다 먼저 닿아요.</div>'
      : '<div class="warn">주의: 청산가 '+fmtPrice(r.liqPrice)+'가 손절가 '+fmtPrice(s.stop)+'보다 먼저 닿아요. 레버리지를 낮추거나 입금액을 줄이세요.</div>')+
    '<div class="muted">격리 마진 기준 대략값이에요. 수수료는 뺀 계산이에요.</div>';

  if(!isWait){
    const ent=enteredToday();
    if(ent && ent.symbol===s.base){
      h+='<div style="margin-top:14px"><button class="scan" disabled>\u2713 오늘 진입 기록됨 ('+s.base+')</button>'+
        '<div class="warn" style="margin-top:8px">기록됐어요. 하루 한 번 규칙 — 오늘은 쉬는 날이에요.</div>'+
        '<button style="margin-top:8px" onclick="clearEntered()">기록 취소</button></div>';
    }else if(ent){
      h+='<div style="margin-top:14px"><button class="scan" disabled>오늘 이미 진입 기록이 있어요 ('+ent.symbol+')</button>'+
        '<div class="warn" style="margin-top:8px">하루 한 번 규칙 — 오늘은 쉬는 날이에요.</div>'+
        '<button style="margin-top:8px" onclick="clearEntered()">기록 취소</button></div>';
    }else{
      h+='<div style="margin-top:14px"><button class="scan" onclick="markEntered(\''+s.base+'\')">이 종목으로 오늘 진입했어요 (기록하기)</button></div>';
    }
  }
  h+='</div>';
  return h;
}

function renderDetail(){
  if(!result) return;
  const s=result.candidates.find(x=>x.symbol===openSymbol);
  document.getElementById('detail').innerHTML=s?detailHtml(s,false):'';
  if(s){ drawChart('chD',s.daily,s.line,s.stop,s.srLines); drawChart('ch4',s.h4,s.line,s.stop,s.srLines); drawChart('ch1',s.h1,s.line,s.stop,s.srLines); }
  const e=(result.earlyCandidates||[]).find(x=>x.symbol===openEarly);
  document.getElementById('earlyDetail').innerHTML=e?detailHtml(e,false,true):'';
  if(e && !s){ drawChart('chD',e.daily,e.line,e.stop,e.srLines); drawChart('ch4',e.h4,e.line,e.stop,e.srLines); drawChart('ch1',e.h1,e.line,e.stop,e.srLines); }
  const cau=(result.earlyCaution||[]).find(x=>x.symbol===openCaution);
  document.getElementById('earlyCautionDetail').innerHTML=cau?detailHtml(cau,false,true):'';
  if(cau && !s && !e){ drawChart('chD',cau.daily,cau.line,cau.stop,cau.srLines); drawChart('ch4',cau.h4,cau.line,cau.stop,cau.srLines); drawChart('ch1',cau.h1,cau.line,cau.stop,cau.srLines); }
  const w=result.waiting.find(x=>x.symbol===openWait);
  document.getElementById('waitDetail').innerHTML=w?detailHtml(w,true):'';
  if(w && !s && !e && !cau){ drawChart('chD',w.daily,w.line,w.stop,w.srLines); drawChart('ch4',w.h4,w.line,w.stop,w.srLines); drawChart('ch1',w.h1,w.line,w.stop,w.srLines); }
}

// 환율 자동 조회 (실패하면 기본값 유지, 직접 수정 가능)
fetch('https://open.er-api.com/v6/latest/USD').then(r=>r.json()).then(d=>{
  if(d && d.rates && d.rates.KRW){ calc.fx=Math.round(d.rates.KRW); renderDetail(); }
}).catch(()=>{});

// 첫 스캔 자동 + 15분 자동 재스캔
doScan();
setInterval(doScan,15*60*1000);
</script>
</body>
</html>
"""


class Handler(BaseHTTPRequestHandler):
    def log_message(self, *args):
        pass

    def _send(self, code, body, content_type):
        data = body.encode("utf-8") if isinstance(body, str) else body
        self.send_response(code)
        self.send_header("Content-Type", content_type)
        self.send_header("Content-Length", str(len(data)))
        self.end_headers()
        self.wfile.write(data)

    def do_GET(self):
        if self.path == "/" or self.path.startswith("/?"):
            self._send(200, PAGE.replace("__VERSION__", SCANNER_VERSION),
                       "text/html; charset=utf-8")
        elif self.path == "/api/status":
            with _job_lock:
                payload = {"running": _job["running"], "done": _job["done"],
                           "total": _job["total"], "label": _job["label"],
                           "result": _job["result"], "error": _job["error"]}
            self._send(200, json.dumps(payload, ensure_ascii=False),
                       "application/json; charset=utf-8")
        else:
            self._send(404, "없어요", "text/plain; charset=utf-8")

    def do_POST(self):
        if self.path == "/api/scan":
            started = start_scan()
            self._send(200, json.dumps({"started": started}),
                       "application/json; charset=utf-8")
        elif self.path == "/api/update/check":
            self._send(200, json.dumps(update_check(), ensure_ascii=False),
                       "application/json; charset=utf-8")
        elif self.path == "/api/update/apply":
            length = int(self.headers.get("Content-Length") or 0)
            try:
                params = json.loads(self.rfile.read(length) or b"{}")
            except Exception:  # noqa: BLE001
                params = {}
            if params.get("confirm") != "UPDATE":
                self._send(400, json.dumps({"ok": False, "message": "확인 문구가 필요합니다."},
                                           ensure_ascii=False),
                           "application/json; charset=utf-8")
            else:
                self._send(200, json.dumps(update_apply(), ensure_ascii=False),
                           "application/json; charset=utf-8")
        else:
            self._send(404, "없어요", "text/plain; charset=utf-8")


def open_browser(url):
    """크롬으로 열고, 못 찾으면 기본 브라우저로 연다."""
    candidates = []
    for env in ("ProgramFiles", "ProgramFiles(x86)", "LOCALAPPDATA"):
        base = os.environ.get(env)
        if base:
            candidates.append(os.path.join(base, "Google", "Chrome", "Application", "chrome.exe"))
    found = shutil.which("chrome") or shutil.which("google-chrome")
    if found:
        candidates.append(found)
    for path in candidates:
        if path and os.path.exists(path):
            try:
                subprocess.Popen([path, url])
                return "크롬"
            except Exception:  # noqa: BLE001
                pass
    webbrowser.open(url)
    return "기본 브라우저"


def main():
    port = PORT
    no_browser = "--no-browser" in sys.argv
    if "--port" in sys.argv:
        port = int(sys.argv[sys.argv.index("--port") + 1])
    server = None
    for p in range(port, port + 10):
        try:
            server = ThreadingHTTPServer(("127.0.0.1", p), Handler)
            port = p
            break
        except OSError:
            continue
    if server is None:
        print("포트를 열 수 없어요. 이미 실행 중인지 확인해 주세요.")
        input("엔터를 누르면 닫혀요.")
        return
    url = f"http://localhost:{port}"
    print("지지·저항 눌림목 검색기가 켜졌어요.")
    print(f"주소: {url}")
    print("이 검은 창을 닫으면 검색기도 꺼져요.")
    if not no_browser:
        threading.Timer(0.8, lambda: print(f"{open_browser(url)}으로 열었어요.")).start()
    try:
        server.serve_forever()
    except KeyboardInterrupt:
        pass


if __name__ == "__main__":
    main()
