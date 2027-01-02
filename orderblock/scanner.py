#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
오더블록 독립 검색기 (PC 버전)
- 형성된 오더블록/FVG 구간 중 아직 되돌아오지 않은 종목을 전부 보여주는 검색기
- S·A등급+손익비 3:1 이상+비트 방향 일치는 메인 후보, 먼 거리/낮은 등급/
  손익비 부족/비트 반대 방향은 경고 붙인 대기 후보로 구분
- 이미 구간에 되돌아와 터치했거나 진행 중인 종목은 후보에서 제외
- 후보를 찾아주는 도구입니다. 수익을 보장하지 않습니다.
- 바이비트 공개 데이터만 읽습니다. 계좌 정보는 다루지 않습니다.
"""
import hashlib
import json
import math
import os
import shutil
import subprocess
import sys
import threading
import time
import urllib.parse
import urllib.request
import webbrowser
from concurrent.futures import ThreadPoolExecutor, as_completed
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path

VERSION = "v2027.01.02.1"
APP_NAME = "오더블록 검색기"
BASE_DIR = Path(__file__).resolve().parent
RECORDS_FILE = BASE_DIR / "records.json"
MANIFEST_URL = "https://raw.githubusercontent.com/kim180cm-jpg/bybit-scanner/main/orderblock/update-manifest.json"
BYBIT = "https://api.bybit.com"
MIN_TURNOVER_USD = 3_000_000  # 24시간 거래대금 300만 달러 이상
MIN_RR = 3.0
RISK_KRW = 15_000  # 하루 한 번, 리스크 10% 기준 손절 손실
PORT_START = 18766

# ---------------- 기본 계산 ----------------

def calc_usdt(krw, rate):
    """원화를 USDT로 바꾼다. 예: 80,000원 / 1,400 = 57.14 USDT"""
    if not rate:
        return 0.0
    return krw / rate


def liquidation_price(entry, leverage, direction):
    """청산가 근사값. 유지증거금 0.5%를 가정한 참고 숫자다."""
    if entry <= 0 or leverage <= 0:
        return 0.0
    mmr = 0.005
    if direction == "long":
        return entry * (1 - 1.0 / leverage + mmr)
    return entry * (1 + 1.0 / leverage - mmr)


def ema(values, period):
    if not values:
        return []
    k = 2.0 / (period + 1)
    out = [values[0]]
    for v in values[1:]:
        out.append(v * k + out[-1] * (1 - k))
    return out


def atr_series(candles, period=14):
    out = [0.0] * len(candles)
    trs = []
    for i, c in enumerate(candles):
        if i == 0:
            tr = c["h"] - c["l"]
        else:
            pc = candles[i - 1]["c"]
            tr = max(c["h"] - c["l"], abs(c["h"] - pc), abs(c["l"] - pc))
        trs.append(tr)
        if i >= period - 1:
            out[i] = sum(trs[i - period + 1:i + 1]) / period
        elif i > 0:
            out[i] = sum(trs[:i + 1]) / (i + 1)
        else:
            out[i] = tr
    return out


def daily_direction(candles):
    """일봉 방향: 종가가 20일선 위 + 20일선 상승 = 상승, 반대 = 하락, 그 외 횡보."""
    if len(candles) < 25:
        return "sideways"
    closes = [c["c"] for c in candles]
    line = ema(closes, 20)
    last, prev = closes[-1], line[-1]
    slope = line[-1] - line[-6] if len(line) >= 6 else 0
    if last > prev and slope > 0:
        return "up"
    if last < prev and slope < 0:
        return "down"
    return "sideways"


# ---------------- 오더블록 탐지 ----------------

def find_fvg(candles, start, end, direction):
    """구간 start~end 안에서 갭(FVG)을 찾는다. (갭 아래, 갭 위) 또는 None."""
    for j in range(max(1, start), min(end, len(candles) - 1)):
        if direction == "long" and candles[j + 1]["l"] > candles[j - 1]["h"]:
            return (candles[j - 1]["h"], candles[j + 1]["l"])
        if direction == "short" and candles[j + 1]["h"] < candles[j - 1]["l"]:
            return (candles[j + 1]["h"], candles[j - 1]["l"])
    return None


def detect_order_blocks(candles):
    """
    4시간봉 오더블록 탐지.
    조건: 강하게 움직이기 직전 마지막 반대 캔들(몸통 구간)
          + 갭(FVG) 존재 + 구조 돌파(BOS/CHoCH) 확인
          + 강한 움직임(3봉 안에 1.5 x ATR 이상 이동)
    반환: 구간 목록 (터치 여부는 classify_zone에서 따로 판정)
    """
    zones = []
    if len(candles) < 30:
        return zones
    atrs = atr_series(candles)
    n = len(candles)
    for i in range(20, n - 4):
        c = candles[i]
        a = atrs[i]
        if a <= 0:
            continue
        window = candles[i + 1:i + 4]  # 강한 움직임 3봉
        # ---- 롱 오더블록: 강하게 오르기 직전 마지막 하락 캔들 ----
        if c["c"] < c["o"] and window[0]["c"] > window[0]["o"]:
            ob_high, ob_low = c["o"], c["c"]  # 몸통 구간
            prior_high = max(x["h"] for x in candles[i - 20:i])
            max_close = max(x["c"] for x in window)
            # 강한 움직임은 구간 위쪽 끝에서 잰다 (구간 높이까지 세면 부풀려진다)
            displacement = max_close - ob_high
            bos = max_close > prior_high  # 구조 돌파: 직전 20봉 고점 종가 돌파
            gap = find_fvg(candles, i + 1, i + 3, "long")  # 강한 움직임 3봉 안의 갭
            strong_body = any(x["c"] > x["o"] and (x["c"] - x["o"]) >= 0.8 * a for x in window)
            # 형성 3봉이 전부 구간 위에서 마감해야 한다. 한 봉이라도 구간 안에
            # 마감하면 아직 구간을 못 벗어난 것이라 오더블록으로 보지 않는다.
            clean = all(x["c"] > ob_high for x in window)
            gap_ok = bool(gap) and (gap[1] - gap[0]) >= 0.15 * a
            height_ok = 0.25 * a <= (ob_high - ob_low) <= 2.5 * a
            if bos and gap_ok and displacement >= 1.5 * a and strong_body and clean and height_ok:
                zones.append({
                    "direction": "long", "index": i, "time": c["t"],
                    "ob_high": ob_high, "ob_low": ob_low,
                    "gap_low": gap[0], "gap_high": gap[1],
                    "atr": a, "displacement_atr": displacement / a,
                    "bos_margin_atr": (max_close - prior_high) / a,
                    "gap_atr": (gap[1] - gap[0]) / a,
                    "extreme": max(x["h"] for x in window),
                    "formation_end": i + 3,
                })
        # ---- 숏 오더블록: 강하게 내리기 직전 마지막 양봉 ----
        if c["c"] > c["o"] and window[0]["c"] < window[0]["o"]:
            ob_high, ob_low = c["c"], c["o"]
            prior_low = min(x["l"] for x in candles[i - 20:i])
            min_close = min(x["c"] for x in window)
            displacement = ob_low - min_close
            bos = min_close < prior_low
            gap = find_fvg(candles, i + 1, i + 3, "short")  # 강한 움직임 3봉 안의 갭
            strong_body = any(x["c"] < x["o"] and (x["o"] - x["c"]) >= 0.8 * a for x in window)
            clean = all(x["c"] < ob_low for x in window)
            gap_ok = bool(gap) and (gap[1] - gap[0]) >= 0.15 * a
            height_ok = 0.25 * a <= (ob_high - ob_low) <= 2.5 * a
            if bos and gap_ok and displacement >= 1.5 * a and strong_body and clean and height_ok:
                zones.append({
                    "direction": "short", "index": i, "time": c["t"],
                    "ob_high": ob_high, "ob_low": ob_low,
                    "gap_low": gap[0], "gap_high": gap[1],
                    "atr": a, "displacement_atr": displacement / a,
                    "bos_margin_atr": (prior_low - min_close) / a,
                    "gap_atr": (gap[1] - gap[0]) / a,
                    "extreme": min(x["l"] for x in window),
                    "formation_end": i + 3,
                })
    # 같은 방향에서 구간이 겹치면 더 최근 것만 남긴다
    zones.sort(key=lambda z: z["index"], reverse=True)
    kept = []
    for z in zones:
        overlap = False
        for k in kept:
            if k["direction"] == z["direction"] and not (z["ob_high"] < k["ob_low"] or z["ob_low"] > k["ob_high"]):
                overlap = True
                break
        if not overlap:
            kept.append(z)
    return kept


def classify_zone(zone, candles4h, candles1h, price=None):
    """
    구간 상태 판정. 이 검색기는 아직 되돌아오지 않은 구간만 찾는다.
    - waiting: 형성 완료 뒤 4시간봉·1시간봉 꼬리 터치가 한 번도 없고,
               현재가도 아직 구간에 닿지 않음 -> 후보
    - used: 이미 터치했거나(꼬리 포함), 구간을 관통했거나, 현재가가
            구간 안/반대편에 있음 -> 제외. 진입 신호가 발생해 진행 중인
            종목도 여기서 제외된다. 이미 되돌아온 종목은 타이밍이 지난 것이다.
    """
    start = zone["formation_end"] + 1
    for idx in range(start, len(candles4h)):
        c = candles4h[idx]
        if c["l"] <= zone["ob_high"] and c["h"] >= zone["ob_low"]:
            return "used"
    # 1시간봉 터치도 사용으로 본다 (형성 완료 시각 이후 봉만)
    complete_ms = zone["time"] + 16 * 3600_000
    for c in candles1h or []:
        if c["t"] >= complete_ms and c["l"] <= zone["ob_high"] and c["h"] >= zone["ob_low"]:
            return "used"
    if price is not None:
        if zone["direction"] == "long" and price <= zone["ob_high"]:
            return "used"
        if zone["direction"] == "short" and price >= zone["ob_low"]:
            return "used"
    return "waiting"

def pivot_levels(candles, kind):
    """고점/저점 피벗(양쪽 2봉보다 높거나 낮은 자리) 목록. (가격, 시각, 봉번호)"""
    out = []
    for i in range(2, len(candles) - 2):
        c = candles[i]
        if kind == "high" and c["h"] == max(x["h"] for x in candles[i - 2:i + 3]):
            out.append((c["h"], c["t"], i))
        if kind == "low" and c["l"] == min(x["l"] for x in candles[i - 2:i + 3]):
            out.append((c["l"], c["t"], i))
    return out


def opposite_liquidity(candles, direction, entry, zone=None):
    price, _label = opposite_liquidity_info(candles, direction, entry, zone)
    return price


def opposite_liquidity_info(candles, direction, entry, zone=None):
    """익절 자리와 그 이름: 반대쪽 유동성 = 다음 고점(롱)/다음 저점(숏).

    구간 형성 뒤에 생긴 가장 가까운 고점/저점을 먼저 본다. 형성 전 자리만
    보면 구간 바로 옆의 자잘한 고저점이 익절로 잡히고, 반대로 먼 자리만
    보면 손익비가 부풀려진다. 형성 전 자리는 강한 움직임이 만든 극값
    너머에 있을 때만 후보로 넣는다.
    이름은 표시 전용이다. 익절 자리 고르는 기준은 바꾸지 않는다.
    """
    kind = "high" if direction == "long" else "low"
    pivots = pivot_levels(candles, kind)
    after = zone.get("formation_end", -1) if zone else -1
    extreme = zone.get("extreme") if zone else None
    cands = []
    for price, _t, idx in pivots:
        if direction == "long" and price <= entry * 1.001:
            continue
        if direction == "short" and price >= entry * 0.999:
            continue
        if idx > after:
            cands.append(price)
        elif extreme is not None and (
            (direction == "long" and price > extreme)
            or (direction == "short" and price < extreme)
        ):
            cands.append(price)
    if cands:
        price = min(cands) if direction == "long" else max(cands)
        label = "직전 고점 유동성" if direction == "long" else "직전 저점 유동성"
        return price, label
    if direction == "long":
        recent_max = max(x["h"] for x in candles[-100:])
        if recent_max > entry:
            return recent_max, "최근 고점"
        return None, None
    recent_min = min(x["l"] for x in candles[-100:])
    if recent_min < entry:
        return recent_min, "최근 저점"
    return None, None


def fractal_stop_reference(candles, zone):
    """스윙 프렉탈 손절 참고 가격 (표시 전용, 손절 기준은 바꾸지 않는다).

    3캔들 프렉탈(가운데 캔들 꼬리 끝이 양쪽보다 낮거나 높은 자리) 중
    구간 손절 쪽 가장자리에서 1×ATR 안에 있는 가장 가까운 자리를 돌려준다.
    롱은 구간 아래 프렉탈 저점, 숏은 구간 위 프렉탈 고점이다.
    없으면 None.
    """
    long = zone["direction"] == "long"
    edge = zone["ob_low"] if long else zone["ob_high"]
    limit = zone["atr"]
    best = None
    for i in range(1, len(candles) - 1):
        prev_c, cur, next_c = candles[i - 1], candles[i], candles[i + 1]
        if long:
            if not (cur["l"] < prev_c["l"] and cur["l"] < next_c["l"]):
                continue
            price = cur["l"]
            if price > edge or edge - price > limit:
                continue
        else:
            if not (cur["h"] > prev_c["h"] and cur["h"] > next_c["h"]):
                continue
            price = cur["h"]
            if price < edge or price - edge > limit:
                continue
        if best is None or abs(price - edge) < abs(best - edge):
            best = price
    return best


def strong_sr_list(daily, h4, price):
    """강한 지지·저항 목록: 가격, 형성 타임프레임, 터치 횟수, 거리%."""
    raw = []
    for p, _t, _i in pivot_levels(daily, "high") + pivot_levels(daily, "low"):
        raw.append((p, "일봉"))
    for p, _t, _i in pivot_levels(h4, "high") + pivot_levels(h4, "low"):
        raw.append((p, "4시간봉"))
    # 0.5% 이내로 가까운 가격은 하나로 묶고 터치 횟수로 센다
    clusters = []
    for p, tf in sorted(raw):
        found = None
        for cl in clusters:
            if abs(p - cl["price"]) / cl["price"] <= 0.005:
                found = cl
                break
        if found:
            found["touches"] += 1
            if tf == "일봉":
                found["tf"] = "일봉"
        else:
            clusters.append({"price": p, "tf": tf, "touches": 1})
    for cl in clusters:
        cl["kind"] = "저항" if cl["price"] > price else "지지"
        cl["dist_pct"] = (cl["price"] - price) / price * 100 if price else 0
    clusters.sort(key=lambda cl: abs(cl["dist_pct"]))
    return clusters[:6]


def grade_zone(zone, rr, daily_dir, age_bars):
    """
    등급 기준 (8점 만점, 설명서에 명시):
    강한 움직임 2.5ATR 이상 2점 / 1.8ATR 이상 1점
    갭 크기 0.3ATR 이상 1점, 구조 돌파 여유 0.5ATR 이상 1점
    일봉 방향 일치 2점 (횡보면 1점), 신선도 30봉 이내 1점, 손익비 4 이상 1점
    S등급 7점 이상, A등급 5~6점, B등급 3~4점, C등급 2점 이하.
    낮은 등급도 숨기지 않고 대기 후보로 보여준다 (형성된 구간은 스캔에 떠야 한다).
    """
    score = 0
    if zone["displacement_atr"] >= 2.5:
        score += 2
    elif zone["displacement_atr"] >= 1.8:
        score += 1
    if zone["gap_atr"] >= 0.3:
        score += 1
    if zone["bos_margin_atr"] >= 0.5:
        score += 1
    want = "up" if zone["direction"] == "long" else "down"
    if daily_dir == want:
        score += 2
    elif daily_dir == "sideways":
        score += 1
    if age_bars <= 30:
        score += 1
    if rr >= 4:
        score += 1
    grade = "S" if score >= 7 else ("A" if score >= 5 else ("B" if score >= 3 else "C"))
    return grade, score


def classify_pattern(candles, zone):
    """구간 형성 뒤 조정 모양 판정 (참고 배지용, 등급·선정에 영향 없음).

    형성 완료 다음 봉부터 최근 봉까지의 조정 구간을 본다. 조정 봉이
    6개 미만이면 판정하지 않는다(None).
    - 유동성 쓸기: 조정 중 생긴 스윙 저점(롱)/고점(숏)을 꼬리가
      0.1×ATR 이상 찌르고 종가가 그 자리 안쪽으로 돌아온 경우.
      구간 자체를 터치한 경우는 이미 사용된 구간이라 여기 오지 않는다.
    - 하락 깃발(숏은 상승 깃발): 조정 봉 6개 이상, 종가 기울기가
      반대 방향이고, 앞 절반 대비 뒤 절반의 고점·저점 평균이 둘 다
      0.3×ATR 이상 같은 방향으로 내려간(숏은 올라간) 기울어진 채널.
    - 박스 횡보: 조정 봉 6개 이상, 종가 기울기 총변화 0.5×ATR 미만,
      앞/뒤 절반 고점·저점 평균 차이 0.3×ATR 미만, 조정 범위
      0.8~3.5×ATR인 네모 횡보.
    판정 순서는 유동성 쓸기 → 깃발 → 박스. 어느 것도 아니면 None.
    """
    start = zone["formation_end"] + 1
    adj = candles[start:]
    if len(adj) < 6:
        return None
    a = zone["atr"]
    if a <= 0:
        return None
    long = zone["direction"] == "long"

    # 유동성 쓸기: 조정 중 스윙 자리(양쪽 2봉 기준)를 찌르고 돌아옴
    kind = "low" if long else "high"
    for price, _t, idx in pivot_levels(adj, kind):
        for c in adj[idx + 3:]:
            if long and c["l"] < price - 0.1 * a and c["c"] > price:
                return {"key": "sweep", "label": "유동성 쓸기"}
            if not long and c["h"] > price + 0.1 * a and c["c"] < price:
                return {"key": "sweep", "label": "유동성 쓸기"}

    # 종가 기울기 (최소제곱, 봉당 변화)
    n = len(adj)
    xs = list(range(n))
    ys = [c["c"] for c in adj]
    mx = sum(xs) / n
    my = sum(ys) / n
    denom = sum((x - mx) ** 2 for x in xs)
    slope = sum((x - mx) * (y - my) for x, y in zip(xs, ys)) / denom if denom else 0.0

    half = n // 2
    first, second = adj[:half], adj[half:]
    hi_diff = (sum(c["h"] for c in second) / len(second)
               - sum(c["h"] for c in first) / len(first))
    lo_diff = (sum(c["l"] for c in second) / len(second)
               - sum(c["l"] for c in first) / len(first))

    # 깃발: 기울어진 채널 (롱은 하락 깃발, 숏은 상승 깃발)
    if long and slope < 0 and hi_diff <= -0.3 * a and lo_diff <= -0.3 * a:
        return {"key": "flag", "label": "하락 깃발"}
    if not long and slope > 0 and hi_diff >= 0.3 * a and lo_diff >= 0.3 * a:
        return {"key": "flag", "label": "상승 깃발"}

    # 박스 횡보: 기울기 작고 고점·저점이 평평한 네모
    rng = max(c["h"] for c in adj) - min(c["l"] for c in adj)
    if (abs(slope) * n < 0.5 * a and abs(hi_diff) < 0.3 * a
            and abs(lo_diff) < 0.3 * a and 0.8 * a <= rng <= 3.5 * a):
        return {"key": "box", "label": "박스 횡보"}
    return None


def plan_trade(zone, candles4h, current_price, state):
    """진입/손절/익절/손익비 계산.

    형성된 구간은 스캔에 떠야 하므로 손익비 3:1 미만이어도 계획을 돌려준다.
    대신 rr_ok=False로 표시해 대기 후보로 구분한다. 익절 자리가 없으면
    target=None, rr=None으로 표시한다.
    """
    a = zone["atr"]
    # 익절 자리는 진입가 너머 가장 가까운 고점/저점이다. 가까운 저항을
    # 건너뛰고 먼 고점을 잡으면 손익비가 부풀려져 가짜 S등급이 된다.
    if zone["direction"] == "long":
        entry = zone["ob_high"]  # 지정가 자리 (구간 상단)
        stop = zone["ob_low"] - max(0.1 * a, entry * 0.001)
        target, target_label = opposite_liquidity_info(candles4h, "long", entry, zone)
    else:
        entry = zone["ob_low"]  # 지정가 자리 (구간 하단)
        stop = zone["ob_high"] + max(0.1 * a, entry * 0.001)
        target, target_label = opposite_liquidity_info(candles4h, "short", entry, zone)
    # 표시 전용 2개: 익절 목표 이름, 스윙 프렉탈 손절 참고 가격.
    # 후보 선정·등급·메인/대기·손절 기준은 바꾸지 않는다.
    fractal_ref = fractal_stop_reference(candles4h, zone)
    if entry == stop:
        return None
    # 손절폭이 0.35xATR보다 좁으면 흔들림에 바로 걸리는 자리라 경고 표시
    narrow_stop = abs(entry - stop) < 0.35 * a
    rr = None
    if target:
        rr = abs(target - entry) / abs(entry - stop)
    return {"entry": entry, "stop": stop, "target": target, "rr": rr,
            "target_label": target_label, "fractal_ref": fractal_ref,
            "rr_ok": bool(rr is not None and rr >= MIN_RR and not narrow_stop),
            "narrow_stop": narrow_stop}


# ---------------- 바이비트 데이터 ----------------

def http_get_json(url, timeout=15, retries=3):
    """실패하면 간격을 늘려가며 재시도한다. 요청 제한(429)이면 더 오래 쉰다.
    조회 실패 종목이 한꺼번에 쏟아지는 것을 막기 위한 것이다."""
    last_err = None
    for attempt in range(retries):
        try:
            req = urllib.request.Request(url, headers={"User-Agent": "orderblock-scanner/" + VERSION})
            with urllib.request.urlopen(req, timeout=timeout) as resp:
                return json.loads(resp.read().decode("utf-8"))
        except Exception as e:
            last_err = e
            if attempt < retries - 1:
                code = getattr(e, "code", None)
                time.sleep(2.0 * (attempt + 1) if code == 429 else 0.6 * (attempt + 1))
    raise last_err


def fetch_tickers():
    data = http_get_json(BYBIT + "/v5/market/tickers?category=linear")
    return data["result"]["list"]


INTERVAL_MS = {"60": 3600_000, "240": 4 * 3600_000, "D": 24 * 3600_000}


def fetch_klines(symbol, interval, limit=200):
    q = urllib.parse.urlencode({
        "category": "linear", "symbol": symbol, "interval": interval, "limit": limit,
    })
    data = http_get_json(BYBIT + "/v5/market/kline?" + q)
    rows = data["result"]["list"]
    candles = []
    for r in rows:
        candles.append({
            "t": int(r[0]), "o": float(r[1]), "h": float(r[2]),
            "l": float(r[3]), "c": float(r[4]), "v": float(r[5]),
        })
    candles.sort(key=lambda x: x["t"])
    # 아직 마감 안 된 마지막 봉은 뺀다
    now_ms = int(time.time() * 1000)
    step = INTERVAL_MS.get(interval, 0)
    if candles and step and candles[-1]["t"] + step > now_ms:
        candles = candles[:-1]
    return candles


def fetch_usdt_krw():
    """업비트 KRW-USDT 현재가를 환율로 쓴다. 실패하면 1,400으로 시작."""
    try:
        data = http_get_json("https://api.upbit.com/v1/ticker?markets=KRW-USDT", timeout=8)
        return float(data[0]["trade_price"])
    except Exception:
        return 1400.0


# ---------------- 스캔 ----------------

_scan_cache = {"time": 0, "data": None}
_scan_lock = threading.Lock()


def scan_symbol(symbol, price, btc_dir):
    """종목 하나 검사. (후보 목록, 단계 도달 여부) 반환.

    형성된 오더블록/FVG 중 아직 닿지 않은 구간은 전부 돌려준다.
    먼 거리/낮은 등급/손익비 부족/비트·일봉 반대 방향은 숨기지 않고
    대기 후보(tier="wait")로 이유를 붙여 구분한다. 이미 닿았거나
    관통했거나 진행 중인 구간만 제외한다.
    """
    stages = {"ob": False, "untouched": False, "shown": False, "main": False, "wait": False}
    h4 = fetch_klines(symbol, "240", 200)
    if len(h4) < 40:
        return [], stages
    zones = detect_order_blocks(h4)
    if not zones:
        return [], stages
    stages["ob"] = True
    daily = fetch_klines(symbol, "D", 90)
    ddir = daily_direction(daily)
    h1 = None
    out = []
    for zone in zones:
        if h1 is None:
            h1 = fetch_klines(symbol, "60", 80)
        state = classify_zone(zone, h4, h1, price)
        if state != "waiting":
            continue  # 이미 닿음/관통/진행 중은 제외 (이전 지시 유지)
        stages["untouched"] = True
        # 오래된 구간(4시간봉 60개=10일 초과)은 힘이 약해 제외한다
        age = len(h4) - 1 - zone["index"]
        if age > 60:
            continue
        plan = plan_trade(zone, h4, price, state)
        if not plan:
            continue
        edge = zone["ob_high"] if zone["direction"] == "long" else zone["ob_low"]
        dist_pct = (edge - price) / price * 100 if price else 0
        grade, score = grade_zone(zone, plan["rr"] or 0, ddir, age)
        # 경고 사유: 숨기지 않고 카드에 붙인다
        reasons = []
        btc_warn = (btc_dir == "down" and zone["direction"] == "long") or \
                   (btc_dir == "up" and zone["direction"] == "short")
        if btc_warn:
            reasons.append("비트 반대 방향")
        daily_warn = (ddir == "up" and zone["direction"] == "short") or \
                     (ddir == "down" and zone["direction"] == "long")
        if daily_warn:
            reasons.append("일봉 반대 방향")
        if abs(dist_pct) > 10:
            reasons.append("먼 구간")
        if grade in ("B", "C"):
            reasons.append("낮은 등급")
        if plan["target"] is None:
            reasons.append("익절 자리 없음")
        elif plan["rr"] is not None and plan["rr"] < MIN_RR:
            reasons.append("손익비 3:1 미만")
        if plan["narrow_stop"]:
            reasons.append("손절폭 좁음")
        tier = "main" if not reasons else "wait"
        stages["shown"] = True
        stages[tier] = True
        out.append({
            "symbol": symbol, "price": price, "direction": zone["direction"],
            "state": state, "grade": grade, "score": score, "tier": tier,
            "wait_reasons": reasons, "btc_warn": btc_warn,
            "ob_high": zone["ob_high"], "ob_low": zone["ob_low"],
            "gap_low": zone["gap_low"], "gap_high": zone["gap_high"],
            "formed_time": zone["time"], "formed_tf": "4시간봉",
            "entry": plan["entry"], "stop": plan["stop"],
            "target": plan["target"], "target_label": plan["target_label"],
            "fractal_ref": plan["fractal_ref"],
            "rr": round(plan["rr"], 2) if plan["rr"] is not None else None,
            "dist_pct": round(dist_pct, 2), "daily_dir": ddir,
            "sr": strong_sr_list(daily, h4, price),
            "chart": [[c["t"], c["o"], c["h"], c["l"], c["c"]] for c in h4[-80:]],
            "chart_from": max(0, len(h4) - 80), "zone_index": zone["index"],
            "pattern": classify_pattern(h4, zone),
        })
    return out, stages


def run_scan():
    started = time.time()
    tickers = fetch_tickers()
    total = len(tickers)
    liquid = []
    for t in tickers:
        sym = t.get("symbol", "")
        if not sym.endswith("USDT") or sym == "BTCUSDT":
            continue
        try:
            turnover = float(t.get("turnover24h") or 0)
            price = float(t.get("lastPrice") or 0)
        except ValueError:
            continue
        if turnover >= MIN_TURNOVER_USD and price > 0:
            liquid.append((sym, price, turnover))
    liquid.sort(key=lambda x: -x[2])

    btc_daily = fetch_klines("BTCUSDT", "D", 90)
    btc_dir = daily_direction(btc_daily)
    btc_price = btc_daily[-1]["c"] if btc_daily else 0

    counts = {"total": total, "liquid": len(liquid), "checked": 0,
              "ob": 0, "untouched": 0, "shown": 0, "main": 0, "wait": 0,
              "errors": 0}
    candidates = []
    # 요청 제한에 걸리지 않게 동시 요청을 줄이고(4개), 10종목씩 나눠 쉬면서 보낸다.
    # 실패한 요청은 http_get_json이 간격을 늘려 재시도한다.
    for i in range(0, len(liquid), 10):
        batch = liquid[i:i + 10]
        with ThreadPoolExecutor(max_workers=4) as pool:
            futures = {pool.submit(scan_symbol, s, p, btc_dir): s for s, p, _ in batch}
            for fut in as_completed(futures):
                counts["checked"] += 1
                try:
                    found, stages = fut.result()
                except Exception:
                    counts["errors"] += 1
                    continue
                for key in ("ob", "untouched", "shown", "main", "wait"):
                    if stages.get(key):
                        counts[key] += 1
                candidates.extend(found)
        if i + 10 < len(liquid):
            time.sleep(0.5)

    # 같은 종목·같은 방향은 등급 높은 것 하나만 (롱·숏은 둘 다 보여준다)
    grade_rank = {"S": 0, "A": 1, "B": 2, "C": 3}
    best = {}
    for c in candidates:
        key = (c["symbol"], c["direction"])
        cur = best.get(key)
        rank = (0 if c["tier"] == "main" else 1, grade_rank[c["grade"]],
                -c["score"], abs(c["dist_pct"]))
        if cur is None or rank < cur[0]:
            best[key] = (rank, c)
    # 메인 후보 먼저, 등급 높은 순, 그다음 구간까지 가까운 순.
    result = [c for _rank, c in sorted(best.values(), key=lambda rc: rc[0])]
    counts["main_candidates"] = sum(1 for c in result if c["tier"] == "main")
    counts["wait_candidates"] = sum(1 for c in result if c["tier"] == "wait")
    return {
        "version": VERSION,
        "scanned_at": int(time.time() * 1000),
        "elapsed_sec": round(time.time() - started, 1),
        "btc_dir": btc_dir, "btc_price": btc_price,
        "min_turnover_usd": MIN_TURNOVER_USD,
        "counts": counts,
        "candidates": result,
        "usdt_krw": fetch_usdt_krw(),
    }


# ---------------- 진입 기록 ----------------

def load_records():
    try:
        return json.loads(RECORDS_FILE.read_text(encoding="utf-8"))
    except Exception:
        return []


def save_records(records):
    RECORDS_FILE.write_text(json.dumps(records, ensure_ascii=False, indent=2), encoding="utf-8")


# ---------------- 업데이트 ----------------

def check_update():
    manifest = http_get_json(MANIFEST_URL + "?t=" + str(int(time.time())), timeout=15)
    remote_version = manifest.get("version", "")
    return {
        "current": VERSION, "latest": remote_version,
        "has_update": bool(remote_version) and remote_version > VERSION,  # 옛 버전으로 되돌리지 않음
        "notes": manifest.get("notes", ""),
        "manifest": manifest,
    }


def apply_update():
    info = check_update()
    if not info["has_update"]:
        return {"ok": False, "message": "이미 최신 버전입니다."}
    manifest = info["manifest"]
    url = manifest["scanner_url"] + "?t=" + str(int(time.time()))
    req = urllib.request.Request(url, headers={"User-Agent": "orderblock-scanner/" + VERSION})
    with urllib.request.urlopen(req, timeout=30) as resp:
        content = resp.read()
    digest = hashlib.sha256(content).hexdigest()
    if digest != manifest.get("sha256"):
        return {"ok": False, "message": "받은 파일이 원본과 달라서 업데이트를 멈췄습니다. 다시 시도해 주세요."}
    target = Path(__file__).resolve()
    backup = target.with_suffix(".py.bak")
    shutil.copyfile(target, backup)
    target.write_bytes(content)
    return {"ok": True, "message": "업데이트 완료. 검은 창을 닫고 run.bat을 다시 실행해 주세요."}


# ---------------- 화면 ----------------

PAGE = r"""<!DOCTYPE html>
<html lang="ko"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>오더블록 검색기</title>
<style>
body{font-family:'Malgun Gothic',sans-serif;background:#f4f6f8;color:#17202a;margin:0;padding:16px}
h1{font-size:22px;margin:0 0 4px}
.sub{color:#5b6b7a;font-size:13px;margin-bottom:12px}
.bar{display:flex;gap:8px;flex-wrap:wrap;align-items:center;margin-bottom:12px}
button{background:#1f6feb;color:#fff;border:0;border-radius:8px;padding:9px 14px;font-size:14px;cursor:pointer}
button.gray{background:#e8edf2;color:#17202a}
button:disabled{opacity:.5}
.btc{font-size:20px;font-weight:800;padding:12px 16px;border-radius:12px;background:#fff;margin-bottom:12px}
.btc.up{color:#0a7d33}.btc.down{color:#c62828}.btc.sideways{color:#8a6d00}
.meta{background:#fff;border-radius:12px;padding:12px 16px;font-size:13px;line-height:1.7;margin-bottom:12px}
.cards{display:flex;gap:12px;overflow-x:auto;padding-bottom:10px}
.card{min-width:230px;background:#fff;border-radius:14px;padding:14px;box-shadow:0 1px 4px rgba(0,0,0,.08);cursor:pointer}
.card.open{outline:3px solid #1f6feb;outline-offset:2px}
.card.S{border:3px solid #f2b705}.card.A{border:3px solid #9db8d2}.card.B,.card.C{border:3px solid #d5dbe2;opacity:.92}
.warn{background:#fdecea;color:#b71c1c;border-radius:8px;padding:6px 8px;font-size:13px;font-weight:800;margin:8px 0}
.section{font-size:17px;font-weight:800;margin:14px 0 8px}
.sym{font-size:19px;font-weight:800;cursor:pointer;color:#1f6feb}
.grade{font-weight:800}
.long{color:#0a7d33;font-weight:800}.short{color:#c62828;font-weight:800}
.trig{background:#fff3cd;border-radius:8px;padding:6px 8px;font-size:13px;font-weight:700;margin:8px 0}
.detail{display:none;background:#fff;border-radius:14px;padding:16px;margin:12px 0;line-height:1.8;font-size:14px}
.detail.open{display:block}
table{border-collapse:collapse}td,th{border:1px solid #dde3ea;padding:4px 10px;font-size:13px}
input,select{padding:7px;border:1px solid #c9d3dd;border-radius:8px;font-size:14px}
.manual{background:#fff;border-radius:12px;padding:14px 18px;line-height:1.8;font-size:14px;margin-top:16px}
canvas{width:100%;max-width:760px;height:260px;background:#0e1620;border-radius:10px}
.err{background:#fdecea;color:#8b1a1a;border-radius:12px;padding:14px;line-height:1.7}
.pattern{display:inline-flex;align-items:center;gap:5px;background:#eef3fb;border:1px solid #c7d7ee;color:#24466e;border-radius:999px;padding:2px 9px 2px 6px;font-size:12px;font-weight:700;margin:4px 0}
.pattern svg{display:block}
</style></head><body>
<h1>오더블록 검색기 <span style="font-size:13px;color:#5b6b7a">__VERSION__</span></h1>
<div class="sub">형성된 오더블록/FVG 중 아직 되돌아오지 않은 종목을 전부 보여줍니다. 메인 후보와 대기 후보(먼 거리·낮은 등급·손익비 부족·비트 반대 방향 경고)를 구분합니다. 이미 되돌아와 터치했거나 진행 중인 종목은 제외합니다. 수익을 보장하지 않습니다.</div>
<div class="bar">
  <button id="scanBtn" onclick="scan(true)">지금 스캔</button>
  <button class="gray" onclick="checkUpdate()">업데이트 확인</button>
  <span id="status">첫 스캔을 자동으로 시작합니다…</span>
</div>
<div id="btc" class="btc">비트코인 방향 확인 중…</div>
<div id="meta" class="meta">검사 기준: 24시간 거래대금 300만 달러 이상 종목만 검사합니다.</div>
<div id="cards" class="cards"></div>
<div id="detail"></div>

<div class="manual">
<h3>설명서 (규칙과 숫자 기준)</h3>
<ul>
<li><b>목적:</b> 오더블록/FVG가 형성된 종목은 스캔에 전부 뜹니다. 차트를 보고 돌아올 자리에 지정가를 걸어둘 수 있게 하기 위해서입니다. 아직 구간에 닿지 않은 구간만 보여주며, 이미 닿았거나 관통했거나 진행 중인 구간은 제외합니다.</li>
<li><b>메인 후보와 대기 후보:</b> S·A등급 + 손익비 3:1 이상 + 비트·일봉 방향 일치 + 구간까지 10% 이내면 메인 후보입니다. 먼 구간, 낮은 등급(B·C), 손익비 3:1 미만, 비트 반대 방향, 일봉 반대 방향, 손절폭 좁음, 익절 자리 없음은 숨기지 않고 빨간 경고 이유를 붙여 아래 대기 후보 묶음으로 보여줍니다. 비트 반대 방향은 차단이 아니라 경고입니다. 지정가를 걸 때는 경고 이유를 먼저 보세요.</li>
<li><b>시간봉:</b> 일봉으로 방향을 정하고, 4시간봉에서 오더블록 구간을 찾습니다.</li>
<li><b>오더블록 구간:</b> 강하게 움직이기 직전 마지막 반대 캔들의 몸통 구간입니다. 강한 움직임은 3봉 안에 1.5×ATR 이상 이동, 몸통 0.8×ATR 이상인 캔들 포함으로 정했습니다.</li>
<li><b>갭(FVG):</b> 강한 움직임 3봉 안에 갭이 있어야 합니다(롱은 상승 갭, 숏은 하락 갭). 갭이 없으면 후보에서 뺍니다.</li>
<li><b>구조 돌파(BOS/CHoCH):</b> 강한 움직임이 직전 10봉 고점(롱)/저점(숏)을 종가로 넘어야 합니다.</li>
<li><b>아직 안 온 구간만:</b> 형성 뒤 4시간봉·1시간봉 꼬리 터치가 한 번이라도 있었거나, 현재가가 이미 구간에 닿았거나 지나간 종목은 전부 제외합니다. 진입 신호가 발생해 진행 중인 종목도 올리지 않습니다. 이미 되돌아온 종목은 타이밍이 지난 것입니다.</li>
<li><b>지정가 자리:</b> 카드의 진입가는 구간 상단(롱)/하단(숏) 지정가 자리, 손절가는 구간 반대편 밖, 익절가는 반대쪽 다음 고점/저점입니다. 구간까지 남은 거리(%)를 보고 지정가를 걸어둘지 판단하세요. 10% 넘게 먼 구간도 숨기지 않고 "먼 구간" 경고를 붙여 대기 후보로 보여줍니다.</li>
<li><b>비트 방향 경고:</b> 비트 하락인데 롱, 비트 상승인데 숏이면 숨기지 않고 "비트 반대 방향" 빨간 경고를 붙여 대기 후보로 보여줍니다. 비트 방향은 일봉 종가와 20일선으로 정합니다.</li>
<li><b>손익비:</b> 익절은 강한 움직임이 만든 고점/저점 너머의 다음 고점/저점, 손절은 구간 반대편 밖(0.1×ATR 여유). 손익비 3:1 미만도 숨기지 않고 대기 후보로 보여줍니다.</li>
<li><b>익절 목표·프렉탈 참고선 (표시 전용):</b> 펼친 분석에 익절 자리가 직전 고점/저점 유동성인지 표시하고, 구간 근처 3캔들 프렉탈(꼬리 끝 기준) 고점/저점이 있으면 손절 참고 가격으로 표시합니다. 둘 다 참고 표시일 뿐 후보 선정·등급·메인/대기·손절 기준을 바꾸지 않습니다.</li>
<li><b>유동성:</b> 24시간 거래대금 300만 달러 이상 종목만 검사합니다.</li>
<li><b>등급 (8점 만점):</b> 강한 움직임 2.5ATR 이상 2점(1.8ATR 이상 1점), 갭 0.3ATR 이상 1점, 구조 돌파 여유 0.5ATR 이상 1점, 일봉 방향 일치 2점(횡보 1점), 구간 나이 30봉 이내 1점, 손익비 4 이상 1점. <b>S등급 7점 이상, A등급 5~6점</b>은 메인 후보로 가로 나열하고, <b>B등급 3~4점, C등급 2점 이하</b>는 대기 후보 묶음으로 보여줍니다.</li>
<li><b>리스크:</b> 하루 한 번, 리스크 10% 기준. 손절 손실 15,000원을 기준으로 수량을 계산합니다.</li>
<li><b>패턴 배지 (참고 표시):</b> 구간 형성 뒤 조정 모양을 이름과 작은 그림으로 표시합니다. 조정 봉 6개 이상일 때만 판정합니다. 유동성 쓸기는 조정 중 스윙 저점(롱)/고점(숏)을 꼬리가 0.1×ATR 이상 찌르고 종가가 안쪽으로 돌아온 경우, 하락 깃발(숏은 상승 깃발)은 종가 기울기가 반대 방향이고 앞 절반 대비 뒤 절반 고점·저점 평균이 둘 다 0.3×ATR 이상 같은 방향으로 움직인 기울어진 채널, 박스 횡보는 기울기 총변화 0.5×ATR 미만·고점/저점 평균 차이 0.3×ATR 미만·범위 0.8~3.5×ATR인 경우입니다. 판정 안 되면 배지를 붙이지 않습니다. <b>배지는 참고 표시일 뿐 등급·점수·후보 선정을 바꾸지 않으며, 패턴별 우위는 표본이 작아 확정할 수 없습니다.</b></li>
<li><b>주의:</b> 영상에서 본 오더블록 주장은 아직 검증되지 않았습니다. 이 검색기는 조건에 맞는 후보를 찾아주는 역할만 합니다. 최종 판단은 직접 차트를 보고 하세요. 수익을 보장하지 않습니다.</li>
<li><b>업데이트:</b> 이 파일은 공개 GitHub 저장소(kim180cm-jpg/bybit-scanner)의 orderblock 폴더에서 받습니다. 누구나 볼 수 있는 공개 저장소이므로 계좌 정보와 기록 파일은 올리지 않습니다.</li>
</ul>
</div>

<script>
let DATA=null, OPEN=null, RECORDS={};
const fmt=(n,d=6)=>{ if(n===null||n===undefined) return '-'; const a=Math.abs(n);
  const digits = a>=100?2:(a>=1?4:6); return Number(n).toLocaleString('en-US',{maximumFractionDigits:digits}); };
const dirKo=d=>d==='up'?'상승':(d==='down'?'하락':'횡보');
const timeKo=t=>new Date(t).toLocaleString('ko-KR');

// 패턴 배지: 이름 + 작은 모양 그림. 차트를 가리지 않게 배지 안에만 그린다.
// 숏은 롱 그림을 위아래로 뒤집어 반대 방향으로 표시한다.
function patternBadge(x){
  if(!x.pattern) return '';
  const flip = x.direction==='short' ? ' transform="translate(0,16) scale(1,-1)"' : '';
  let shape='';
  if(x.pattern.key==='flag'){
    // 기울어진 채널: 평행한 두 선 사이 지그재그 (롱은 아래로 기울어짐)
    shape='<path d="M2 3 L34 9 M2 9 L34 15" stroke="#7aa2d6" stroke-width="1.2" fill="none"/>'
         +'<polyline points="3,6 9,4.5 15,8.5 21,7 27,11 33,9.5" stroke="#24466e" stroke-width="1.6" fill="none"/>';
  }else if(x.pattern.key==='box'){
    // 네모 횡보: 상자 안 지그재그
    shape='<rect x="2" y="3" width="32" height="10" stroke="#7aa2d6" stroke-width="1.2" fill="none"/>'
         +'<polyline points="3,11 9,5 15,11 21,5 27,11 33,6" stroke="#24466e" stroke-width="1.6" fill="none"/>';
  }else if(x.pattern.key==='sweep'){
    // 유동성 쓸기: 저점 선 아래로 찌르고 올라오는 모양
    shape='<line x1="2" y1="10" x2="34" y2="10" stroke="#7aa2d6" stroke-width="1.2" stroke-dasharray="3 2"/>'
         +'<polyline points="3,4 12,9 18,14.5 24,8 33,3" stroke="#24466e" stroke-width="1.6" fill="none"/>';
  }
  return '<span class="pattern"><svg width="36" height="16" viewBox="0 0 36 16" aria-hidden="true"><g'+flip+'>'+shape+'</g></svg>'+x.pattern.label+'</span>';
}

async function scan(force){
  const btn=document.getElementById('scanBtn'); btn.disabled=true;
  document.getElementById('status').textContent='스캔 중입니다. 종목이 많아 1분쯤 걸릴 수 있어요…';
  try{
    const r=await fetch('/api/scan'+(force?'?force=1':'')); const d=await r.json();
    if(d.error) throw new Error(d.error);
    DATA=d; render();
    document.getElementById('status').textContent='스캔 완료 '+timeKo(d.scanned_at)+' ('+d.elapsed_sec+'초) · 15분마다 자동 재스캔';
  }catch(e){
    document.getElementById('status').innerHTML='';
    document.getElementById('cards').innerHTML='<div class="err">바이비트에서 데이터를 받지 못했습니다. 인터넷 연결을 확인하고 잠시 뒤 다시 스캔해 주세요.<br>('+e.message+')</div>';
  }
  btn.disabled=false;
}

function render(){
  const d=DATA, c=d.counts;
  const btc=document.getElementById('btc');
  btc.className='btc '+d.btc_dir;
  let block = d.btc_dir==='down' ? '비트 하락이라 롱은 빨간 경고와 함께 대기 후보로 보입니다' :
              d.btc_dir==='up' ? '비트 상승이라 숏은 빨간 경고와 함께 대기 후보로 보입니다' : '비트 횡보라 양쪽 모두 봅니다';
  btc.textContent='비트코인 방향: '+dirKo(d.btc_dir)+' ('+fmt(d.btc_price)+' USDT) — '+block;
  document.getElementById('meta').innerHTML=
    '검사 기준: 24시간 거래대금 300만 달러 이상 · 전체 '+c.total+'종목 중 기준 통과 '+c.liquid+'종목, 실제 검사 '+c.checked+'종목'+
    (c.errors?' (조회 실패 '+c.errors+'종목)':'')+'<br>'+
    '단계별 숫자: 오더블록+갭+구조돌파 형성 '+c.ob+'종목 → 아직 닿지 않은 구간 '+c.untouched+
    '종목 → 화면 표시 '+c.shown+'종목 (메인 후보 '+c.main_candidates+'개 · 대기 후보 '+c.wait_candidates+'개)<br>'+
    '리스크 기준: 하루 한 번 · 리스크 10% · 손절 손실 15,000원 기준';
  const wrap=document.getElementById('cards');
  if(!d.candidates.length){
    wrap.innerHTML='<div class="meta">지금은 형성된 오더블록/FVG 중 아직 닿지 않은 구간이 없습니다. 위 단계별 숫자를 보면 어디서 걸러졌는지 알 수 있어요. 이미 닿은 종목은 보여주지 않습니다.</div>';
    document.getElementById('detail').innerHTML=''; return;
  }
  const cardHtml=(x,i)=>`
    <div class="card ${x.grade}${OPEN===i?' open':''}" onclick="toggle(${i})" role="button" aria-expanded="${OPEN===i}">
      <div class="sym">${x.symbol.replace('USDT','')}</div>
      <div><span class="grade">${x.grade}등급</span> (${x.score}/8점) · <span class="${x.direction}">${x.direction==='long'?'롱':'숏'}</span></div>
      ${patternBadge(x)?'<div>'+patternBadge(x)+'</div>':''}
      ${x.wait_reasons && x.wait_reasons.length?'<div class="warn">⚠ '+x.wait_reasons.join(' · ')+'</div>':''}
      <div class="trig">아직 안 옴 · 구간까지 ${x.dist_pct}%</div>
      <div>현재가 ${fmt(x.price)}</div>
      <div>지정가 진입 ${fmt(x.entry)} · 손절 ${fmt(x.stop)} · 익절 ${x.target?fmt(x.target):'자리 없음'}</div>
      <div>구간 ${fmt(x.ob_low)} ~ ${fmt(x.ob_high)}</div>
      <div>손익비 ${x.rr!==null&&x.rr!==undefined?x.rr+' : 1':'계산 불가'}</div>
      <div style="color:#1f6feb;font-size:13px;font-weight:800">${OPEN===i?'분석 펼쳐짐 · 다시 누르면 닫힙니다 ▲':'카드 누르면 분석 펼쳐집니다 ▼'}</div>
    </div>`;
  const main=d.candidates.map((x,i)=>({x,i})).filter(o=>o.x.tier==='main');
  const wait=d.candidates.map((x,i)=>({x,i})).filter(o=>o.x.tier!=='main');
  let html='';
  html+='<div class="section">메인 후보 '+main.length+'개 (S·A등급 · 손익비 3:1 이상 · 방향 일치)</div>';
  html+= main.length? '<div class="cards">'+main.map(o=>cardHtml(o.x,o.i)).join('')+'</div>'
                     : '<div class="meta">메인 후보는 없습니다. 아래 대기 후보에서 차트 보고 지정가 자리를 판단하세요.</div>';
  html+='<div class="section">대기 후보 '+wait.length+'개 (형성됐지만 먼 거리·낮은 등급·손익비 부족·반대 방향 경고)</div>';
  html+= wait.length? '<div class="cards">'+wait.map(o=>cardHtml(o.x,o.i)).join('')+'</div>'
                     : '<div class="meta">대기 후보도 없습니다.</div>';
  wrap.innerHTML=html;
  wrap.className='';
  if(OPEN!==null && d.candidates[OPEN]) showDetail(OPEN);
  else document.getElementById('detail').innerHTML='';
}

function toggle(i){ OPEN = (OPEN===i? null : i); render();
  if(OPEN!==null){ const el=document.getElementById('detail');
    if(el && el.scrollIntoView) el.scrollIntoView({behavior:'smooth',block:'start'}); } }

function showDetail(i){
  const x=DATA.candidates[i];
  const riskPct=Math.abs(x.entry-x.stop)/x.entry*100;
  const qty = 15000/(DATA.usdt_krw*Math.abs(x.entry-x.stop)); // 손절 손실 15,000원 기준 수량
  const srRows=x.sr.map(s=>`<tr><td>${s.kind}</td><td>${fmt(s.price)}</td><td>${s.tf}</td><td>${s.touches}회</td><td>${s.dist_pct.toFixed(2)}%</td></tr>`).join('');
  const rec=RECORDS[x.symbol];
  document.getElementById('detail').innerHTML=`
  <div class="detail open">
    <div style="font-size:20px;font-weight:800">${x.symbol} <span class="${x.direction}">${x.direction==='long'?'롱':'숏'}</span> ${x.grade}등급 (${x.score}/8점) ${patternBadge(x)}</div>
    ${x.pattern?'<div style="font-size:13px;color:#5b6b7a">조정 패턴: '+x.pattern.label+' (참고 표시, 등급·신호에 영향 없음)</div>':''}
    <div style="margin:8px 0;display:flex;gap:8px;flex-wrap:wrap">
      <button class="gray" id="copySym${i}" onclick="copySymbol(${i})">종목명 복사</button>
      <button class="gray" onclick="copyAnalysis(${i})">분석 복사</button>
    </div>
    <div>현재 가격: ${fmt(x.price)} USDT · 일봉 방향: ${dirKo(x.daily_dir)} · 상태: 아직 되돌아오지 않음 (구간까지 ${x.dist_pct}%)</div>
    <div>오더블록 구간: ${fmt(x.ob_low)} ~ ${fmt(x.ob_high)} (형성: ${x.formed_tf}, ${timeKo(x.formed_time)})</div>
    <div>갭(FVG) 구간: ${fmt(x.gap_low)} ~ ${fmt(x.gap_high)}</div>
    ${x.wait_reasons && x.wait_reasons.length?'<div class="warn">⚠ 대기 후보 이유: '+x.wait_reasons.join(' · ')+' — 지정가 걸기 전에 먼저 확인하세요</div>':''}
    <div>진입가 ${fmt(x.entry)} · 손절가 ${fmt(x.stop)} · 익절가 ${x.target?fmt(x.target):'자리 없음'} · 손익비 ${x.rr!==null&&x.rr!==undefined?x.rr+' : 1':'계산 불가'}</div>
    <div>익절 목표: ${x.target?(x.target_label||'반대쪽 유동성')+' '+fmt(x.target):'자리 없음'}</div>
    <div>스윙 프렉탈 손절 참고선: ${x.fractal_ref?fmt(x.fractal_ref)+' (참고 가격, 손절 기준은 구간 반대편 밖 그대로)':'구간 근처에 없음'}</div>
    <div>리스크: 하루 한 번 · 리스크 10% · 손절 손실 15,000원 기준이면 수량 약 ${qty.toFixed(4)}개 (손절 거리 ${riskPct.toFixed(2)}%)</div>
    <canvas id="chart" width="760" height="260"></canvas>
    <div style="font-size:12px;color:#5b6b7a">차트: 4시간봉 최근 80봉 · 노란 띠=오더블록 구간, 청록 띠=갭, 선=진입/손절/익절</div>
    <h4>강한 지지·저항</h4>
    <table><tr><th>종류</th><th>가격</th><th>형성 타임프레임</th><th>터치 횟수</th><th>거리</th></tr>${srRows}</table>
    <h4>계산기</h4>
    <div>원화 금액 <input id="krw" type="number" value="80000" style="width:110px"> 원 ·
    환율(USDT/KRW) <input id="rate" type="number" value="${Math.round(DATA.usdt_krw)}" style="width:90px"> ·
    레버리지 <select id="lev"><option>3</option><option>5</option><option selected>7</option><option>10</option></select>배
    <button class="gray" onclick="calc(${i})">계산</button></div>
    <div id="calcOut"></div>
    <div style="margin-top:12px;display:flex;gap:8px;flex-wrap:wrap">
      <button onclick="window.open('https://www.bybit.com/trade/usdt/${x.symbol}','_blank')">바이비트 열기</button>
      <button class="gray" onclick="copyAnalysis(${i})">분석 복사</button>
      ${rec?`<span style="font-weight:800;color:#0a7d33">기록됨 (${timeKo(rec.time)})</span><button class="gray" onclick="cancelRecord('${x.symbol}')">기록 취소</button>`
           :`<button onclick="recordEntry(${i})">진입 기록</button>`}
    </div>
  </div>`;
  drawChart(x); calc(i);
}

function calc(i){
  const x=DATA.candidates[i];
  const krw=parseFloat(document.getElementById('krw').value)||0;
  const rate=parseFloat(document.getElementById('rate').value)||0;
  const lev=parseFloat(document.getElementById('lev').value)||1;
  const usdt=rate?krw/rate:0;
  const notional=usdt*lev, qty=x.entry?notional/x.entry:0;
  const stopLossKrw=qty*Math.abs(x.entry-x.stop)*rate;
  const liq=x.direction==='long'?x.entry*(1-1/lev+0.005):x.entry*(1+1/lev-0.005);
  document.getElementById('calcOut').innerHTML=
    krw.toLocaleString()+'원 ÷ 환율 '+rate.toLocaleString()+' = <b>'+usdt.toFixed(2)+' USDT</b> (증거금)<br>'+
    '레버리지 '+lev+'배면 명목금액 '+notional.toFixed(2)+' USDT, 수량 약 '+qty.toFixed(4)+'개<br>'+
    '이 수량으로 손절하면 손실 약 '+Math.round(stopLossKrw).toLocaleString()+'원 · 청산가 근사 '+fmt(liq)+' (유지증거금 0.5% 가정 참고값)';
}

function drawChart(x){
  const cv=document.getElementById('chart'); if(!cv) return;
  const ctx=cv.getContext('2d'), W=cv.width, H=cv.height;
  const data=x.chart; if(!data.length) return;
  let lo=Math.min(...data.map(c=>c[3]),x.stop,x.ob_low,x.gap_low,x.entry), hi=Math.max(...data.map(c=>c[2]),x.ob_high,x.gap_high,x.entry); if(x.target){lo=Math.min(lo,x.target);hi=Math.max(hi,x.target);} if(x.fractal_ref){lo=Math.min(lo,x.fractal_ref);hi=Math.max(hi,x.fractal_ref);}
  const pad=(hi-lo)*0.05||1; lo-=pad; hi+=pad;
  const Y=p=>H-(p-lo)/(hi-lo)*H;
  ctx.clearRect(0,0,W,H);
  // 오른쪽 여백에 가격 라벨을 작게 둔다. 캔들 영역(plotW)을 침범하지 않는다.
  const plotW=W-96;
  // 갭(청록) 띠는 캔들 아래에 옅게
  const bw0=plotW/data.length;
  const zoneX=Math.max(0,((x.zone_index||0)-(x.chart_from||0))*bw0);
  ctx.fillStyle='rgba(0,200,220,.22)';
  ctx.fillRect(zoneX,Y(x.gap_high),plotW-zoneX,Math.max(3,Y(x.gap_low)-Y(x.gap_high)));
  const bw=plotW/data.length;
  data.forEach((c,idx)=>{
    const up=c[4]>=c[1]; ctx.strokeStyle=up?'#2ecc71':'#e74c3c'; ctx.fillStyle=ctx.strokeStyle;
    const cx=idx*bw+bw/2;
    ctx.beginPath(); ctx.moveTo(cx,Y(c[2])); ctx.lineTo(cx,Y(c[3])); ctx.stroke();
    const y1=Y(Math.max(c[1],c[4])), y2=Y(Math.min(c[1],c[4]));
    ctx.fillRect(idx*bw+1,y1,Math.max(1,bw-2),Math.max(1,y2-y1));
  });
  // 오더블록 구간(노란 띠): 구간이 얇아도 최소 10px 두께 보장, 캔들 위에 진하게 + 테두리 + 라벨
  const obTop=Y(x.ob_high), obBot=Y(x.ob_low), obMid=(obTop+obBot)/2;
  const obH=Math.max(10,obBot-obTop), obY=Math.min(H-obH,Math.max(0,obMid-obH/2));
  ctx.fillStyle='rgba(250,204,21,.45)'; ctx.fillRect(zoneX,obY,plotW-zoneX,obH);
  ctx.strokeStyle='#f59e0b'; ctx.lineWidth=2; ctx.setLineDash([]);
  ctx.beginPath(); ctx.moveTo(zoneX,obY); ctx.lineTo(plotW,obY); ctx.moveTo(zoneX,obY+obH); ctx.lineTo(plotW,obY+obH); ctx.stroke();
  ctx.lineWidth=1;
  // 구간/갭 이름은 띠 안쪽 작은 글씨 한 번만, 상자 없이 반투명하게
  ctx.font='11px sans-serif';
  ctx.fillStyle='rgba(253,224,71,.85)';
  ctx.fillText('오더블록',zoneX+6,obY+obH/2+4);
  ctx.fillStyle='rgba(34,211,238,.8)';
  const gapMidY=(Y(x.gap_high)+Y(x.gap_low))/2;
  if(Math.abs(gapMidY-(obY+obH/2))>14) ctx.fillText('갭',zoneX+6,Math.min(H-4,Math.max(12,gapMidY+4)));
  const usedLabelY=[];
  const line=(p,color,label)=>{ctx.strokeStyle=color;ctx.setLineDash([6,4]);
    ctx.beginPath();ctx.moveTo(0,Y(p));ctx.lineTo(plotW,Y(p));ctx.stroke();ctx.setLineDash([]);
    let ly=Y(p)+4; ly=Math.min(H-4,Math.max(12,ly));
    while(usedLabelY.some(u=>Math.abs(u-ly)<13)) ly+=13;
    if(ly>H-4){ly=H-4; while(usedLabelY.some(u=>Math.abs(u-ly)<13)) ly-=13;}
    usedLabelY.push(ly);
    ctx.fillStyle=color;ctx.font='11px sans-serif';ctx.fillText(label+' '+fmt(p),plotW+6,ly);};
  line(x.entry,'#ffffff','진입'); line(x.stop,'#ff6b6b','손절'); if(x.target) line(x.target,'#51cf66','익절'); if(x.fractal_ref) line(x.fractal_ref,'#b197fc','프렉탈 참고');
}

async function copySymbol(i){
  const x=DATA.candidates[i];
  try{ await navigator.clipboard.writeText(x.symbol); }
  catch(e){ prompt('종목명을 복사하세요', x.symbol); return; }
  const b=document.getElementById('copySym'+i);
  if(b){ const old=b.textContent; b.textContent='복사됐어요'; setTimeout(()=>b.textContent=old,2000); }
}
async function copyAnalysis(i){
  const x=DATA.candidates[i];
  const text=[
    x.symbol+' 현재 가격 '+fmt(x.price)+' USDT',
    (x.direction==='long'?'롱':'숏')+' '+x.grade+'등급 ('+x.score+'/8점) · '+'아직 되돌아오지 않음 · 구간까지 '+x.dist_pct+'%'+(x.pattern?' · 조정 패턴 '+x.pattern.label+' (참고 표시)':''),
    '오더블록 구간 '+fmt(x.ob_low)+' ~ '+fmt(x.ob_high)+' (형성 '+x.formed_tf+' '+timeKo(x.formed_time)+')',
    '갭(FVG) '+fmt(x.gap_low)+' ~ '+fmt(x.gap_high),
    '지정가 진입가 '+fmt(x.entry)+' · 손절가 '+fmt(x.stop)+' · 익절가 '+(x.target?fmt(x.target):'자리 없음')+' · 손익비 '+(x.rr!==null&&x.rr!==undefined?x.rr+' : 1':'계산 불가')+(x.wait_reasons&&x.wait_reasons.length?' · ⚠ '+x.wait_reasons.join(' · '):''),
    '익절 목표: '+(x.target?(x.target_label||'반대쪽 유동성')+' '+fmt(x.target):'자리 없음'),
    '스윙 프렉탈 손절 참고선: '+(x.fractal_ref?fmt(x.fractal_ref)+' (참고 가격, 손절 기준은 구간 반대편 밖 그대로)':'구간 근처에 없음'),
    '비트 방향 '+dirKo(DATA.btc_dir)+' · 일봉 방향 '+dirKo(x.daily_dir),
    '리스크: 하루 한 번, 리스크 10%, 손절 손실 15,000원 기준',
    '강한 지지·저항: '+x.sr.map(s=>s.kind+' '+fmt(s.price)+' ('+s.tf+', 터치 '+s.touches+'회, '+s.dist_pct.toFixed(2)+'%)').join(' / '),
    '후보 찾기 도구 결과이며 수익을 보장하지 않습니다.'
  ].join('\n');
  try{ await navigator.clipboard.writeText(text); alert('분석이 복사됐습니다.'); }
  catch(e){ prompt('아래 내용을 복사하세요', text); }
}

async function recordEntry(i){
  const x=DATA.candidates[i];
  const r=await fetch('/api/record',{method:'POST',headers:{'Content-Type':'application/json'},
    body:JSON.stringify({symbol:x.symbol,direction:x.direction,entry:x.entry,stop:x.stop,target:x.target,rr:x.rr,grade:x.grade})});
  const d=await r.json();
  if(d.ok){ RECORDS[x.symbol]=d.record; showDetail(i); }
  else alert('기록에 실패했습니다: '+(d.error||''));
}
async function cancelRecord(sym){
  const r=await fetch('/api/record/cancel',{method:'POST',headers:{'Content-Type':'application/json'},
    body:JSON.stringify({symbol:sym})});
  const d=await r.json();
  if(d.ok){ delete RECORDS[sym]; if(OPEN!==null) showDetail(OPEN); }
}
async function loadRecords(){
  try{ const r=await fetch('/api/records'); const d=await r.json();
    (d.records||[]).forEach(rec=>{ if(!rec.cancelled) RECORDS[rec.symbol]=rec; });
  }catch(e){}
}
async function checkUpdate(){
  document.getElementById('status').textContent='업데이트 확인 중…';
  try{
    const r=await fetch('/api/update'); const d=await r.json();
    if(d.error) throw new Error(d.error);
    if(!d.has_update){ document.getElementById('status').textContent='이미 최신 버전입니다 ('+d.current+')'; return; }
    if(confirm('새 버전 '+d.latest+' 이 있습니다. 지금 업데이트할까요?\n'+(d.notes||''))){
      const r2=await fetch('/api/update/apply',{method:'POST'}); const d2=await r2.json();
      alert(d2.message||d2.error||'');
    } else document.getElementById('status').textContent='새 버전 '+d.latest+' 있음 (현재 '+d.current+')';
  }catch(e){ document.getElementById('status').textContent='업데이트 확인 실패: 인터넷 연결을 확인해 주세요.'; }
}

loadRecords().then(()=>scan(false));
setInterval(()=>scan(true), 15*60*1000);  // 15분 자동 재스캔
</script></body></html>
"""


class Handler(BaseHTTPRequestHandler):
    def log_message(self, *args):
        pass

    def send_json(self, obj, status=200):
        body = json.dumps(obj, ensure_ascii=False).encode("utf-8")
        self.send_response(status)
        self.send_header("Content-Type", "application/json; charset=utf-8")
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)

    def do_GET(self):
        parsed = urllib.parse.urlparse(self.path)
        path = parsed.path
        qs = urllib.parse.parse_qs(parsed.query)
        try:
            if path == "/":
                body = PAGE.replace("__VERSION__", VERSION).encode("utf-8")
                self.send_response(200)
                self.send_header("Content-Type", "text/html; charset=utf-8")
                self.send_header("Content-Length", str(len(body)))
                self.end_headers()
                self.wfile.write(body)
            elif path == "/api/scan":
                force = qs.get("force", ["0"])[0] == "1"
                with _scan_lock:
                    fresh = time.time() - _scan_cache["time"] < 60
                    if force or not fresh or _scan_cache["data"] is None:
                        _scan_cache["data"] = run_scan()
                        _scan_cache["time"] = time.time()
                    self.send_json(_scan_cache["data"])
            elif path == "/api/records":
                self.send_json({"records": load_records()})
            elif path == "/api/update":
                info = check_update()
                info.pop("manifest", None)
                self.send_json(info)
            else:
                self.send_json({"error": "없는 주소입니다."}, 404)
        except Exception as e:
            self.send_json({"error": "데이터를 받지 못했습니다. 인터넷 연결을 확인해 주세요. (" + str(e) + ")"}, 500)

    def do_POST(self):
        path = urllib.parse.urlparse(self.path).path
        try:
            length = int(self.headers.get("Content-Length") or 0)
            payload = json.loads(self.rfile.read(length).decode("utf-8") or "{}") if length else {}
            if path == "/api/record":
                records = load_records()
                record = {
                    "symbol": payload.get("symbol"), "direction": payload.get("direction"),
                    "entry": payload.get("entry"), "stop": payload.get("stop"),
                    "target": payload.get("target"), "rr": payload.get("rr"),
                    "grade": payload.get("grade"), "time": int(time.time() * 1000),
                    "risk_krw": RISK_KRW, "cancelled": False,
                }
                records.append(record)
                save_records(records)
                self.send_json({"ok": True, "record": record})
            elif path == "/api/record/cancel":
                records = load_records()
                for rec in reversed(records):
                    if rec.get("symbol") == payload.get("symbol") and not rec.get("cancelled"):
                        rec["cancelled"] = True
                        break
                save_records(records)
                self.send_json({"ok": True})
            elif path == "/api/update/apply":
                self.send_json(apply_update())
            else:
                self.send_json({"error": "없는 주소입니다."}, 404)
        except Exception as e:
            self.send_json({"error": str(e)}, 500)


def open_browser(url):
    """크롬을 먼저 찾고, 못 찾으면 기본 브라우저로 연다."""
    candidates = []
    for name in ("chrome", "google-chrome", "chromium"):
        found = shutil.which(name)
        if found:
            candidates.append(found)
    if os.name == "nt":
        roots = [os.environ.get("ProgramFiles", ""), os.environ.get("ProgramFiles(x86)", ""),
                 os.environ.get("LOCALAPPDATA", "")]
        for root in roots:
            if root:
                candidates.append(os.path.join(root, "Google", "Chrome", "Application", "chrome.exe"))
    for exe in candidates:
        if exe and os.path.exists(exe):
            try:
                subprocess.Popen([exe, url])
                return "크롬"
            except Exception:
                pass
    webbrowser.open(url)
    return "기본 브라우저"


def main():
    server = None
    port = PORT_START
    for port in range(PORT_START, PORT_START + 20):
        try:
            server = ThreadingHTTPServer(("127.0.0.1", port), Handler)
            break
        except OSError:
            continue
    if server is None:
        print("빈 포트를 찾지 못했습니다. 다른 검색기 창을 닫고 다시 실행해 주세요.")
        input("엔터를 누르면 닫힙니다.")
        return
    url = "http://127.0.0.1:%d/" % port
    print("=" * 50)
    print(APP_NAME, VERSION)
    print("브라우저가 자동으로 열립니다. 주소를 직접 입력하지 않아도 됩니다.")
    print("이 검은 창을 닫으면 검색기가 종료됩니다.")
    print("=" * 50)
    browser = open_browser(url)
    print(browser + "으로 열었습니다.")
    try:
        server.serve_forever()
    except KeyboardInterrupt:
        pass


if __name__ == "__main__":
    main()
