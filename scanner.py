#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
바이비트 선물 종목 스캐너 — 파이썬 로컬 웹앱 (표준 라이브러리만 사용)

실행:  python scanner.py   →  http://localhost:8765 크롬으로 자동 열림
원본 Muse Space 스캐너(scanner.ts / App.tsx / Backtest.tsx)의 로직과 화면을
그대로 이식했다. 점수 가중치·임계값은 원본과 동일하며 검증 대상 가설이다.
데이터는 이 PC에서 바이비트 공개 API를 직접 호출해 가져온다 (API 키 불필요).
"""

import bisect
import hashlib
import json
import os
import math
import re
import shutil
import subprocess
import sys
import threading
import time
import urllib.error
import urllib.parse
import urllib.request
import webbrowser
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer

# ★ 고정 체크리스트 (수정할 때마다 반드시 지킬 것 — CHECKLIST.md 참고)
# 아래 항목은 접거나 빼지 않는다. 수정 후에는 verify_checklist.py를 실행해
# 전부 통과해야 배포한다 (하나라도 빠지면 빌드 실패로 취급):
#  1) BTC 분석 차트: 일봉60+4h80, 접지 않고 바로 표시
#  2) 종목 카드 미니차트: 추세·200/60/20선 돌파 눌림 카드마다 일봉60+4h80
#     (EMA20/50/200, 4h는 진입·손절선만), 접지 않고 바로 표시
#  3) 오늘의 1등 종목 판정 카드 (실시간 후보 중 5체크 진입/보류,
#     BTC 방향은 체크에서 빼고 카드에 굵은 참고 줄로만 표시)
#  4) 레버리지 선택(3·5·7·10·20배)과 손절·익절·증거금 원화 금액
#  5) 가상 기록/성적표 (paper_trades.json 보존, 내보내기/가져오기)
#  6) 백테스트 결과 글자 복사
#  7) 캔들 패턴 배지: 추세·돌파 눌림 카드 + 오늘의 1등 (아이콘+이름,
#     반대 패턴 참고 경고, 1등 동률 시 패턴 겹침 우선, 점수 무변경)
#  8) 실시간 본선 (2026-12-31): 진입자리 전체 카드는 스캔 누른 순간
#     실시간 조건(추세 실시간 60–69점·돌파 아님·과열 아님, BTC 조건
#     없음 / 선돌파눌림은 지금도 유효할 때만) 맞는 것만. 마감봉만
#     맞는 종목은 '마감봉 참고'로 나머지 후보 묶음에만 둔다. 기본
#     목록은 실시간 진입 후보만 전체 카드 + 나머지는 분석글 미리보기
#     묶음·펼치면 전체 분석글+미니차트. 필터는 '★ 실시간 진입 후보만'
#     하나. 역행 숨기기·빨간 역행 배지·왼쪽 빨간 띠 없음
#  9) 시장 종합 분석: BTC 배너보다 먼저 맨 위에 오늘 흐름(롱/숏/쉬는 날)
#     강조 표시. BTC·도미넌스·토탈 시총·거래량·알트 상승 비율·공포탐욕·
#     변동성 종합, 못 가져온 항목은 빼고 표시. 표시 전용(점수 무변경)
# 10) v35: 펀딩 간격 연환산·체크 펀딩 연30%·상대강도 상위30 기준·
#     EMA500 점수 입력·실시간 거래량 환산·상단 고정 바·카드 첫 줄·
#     체크 탈락 이유·검증/참고/관찰 라벨·옛 수치 재검증 표시
# 11) 돌파 직후 추격 진입 백테스트 모드는 검증 실패(525건 -0.081R)로
#     삭제했다. 선택지·실행 분기·전용 결과/가이드 문구를 두지 않는다.
#     돌파 확인 탐지(arrow_signals)는 12번 눌림 재진입의 셋업이라 유지한다.
# 12) 화살표 눌림 재진입 백테스트 탭: 화살표 확인 봉 뒤 12봉 안 눌림 +
#     18봉 안 재개 확인일 때만 신호. 판정 기준은 사전 고정(거래 30건
#     이상 + 전체/전반/후반/비용 2배 기대값 모두 플러스),
#     결과 글자 복사(셋업/눌림/확인/제외 수)·누적 R·생존편향 경고.
#     백테스트는 롱·숏 모두 계산한다
# 13) 화살표 눌림 재진입 롱만 실전 후보 (2026-12-28 검증 통과):
#     365일 상위30 전체 232건 +0.068R·전반 +0.108R·후반 +0.026R·
#     비용 2배 +0.031R, 롱 96건 +0.198R PF 1.47, 숏 136건 -0.024R로
#     약해 실전 카드는 롱만 표시한다 (숏 신호는 절대 표시·기록 금지).
#     재개 확인 봉이 마지막 마감 4시간봉일 때만 카드 표시(오래된 신호
#     숨김), 분홍 '화살표 눌림' 배지+검증됨 라벨, 진입자리 좋은 종목
#     전체 카드 그룹 포함, 가상 기록 mode=arrow_pullback 자동 기록.
#     오늘의 1등 선정에는 넣지 않는다
# 14) 60선·20선 돌파 눌림 실전 후보 (2026-12-28 검증 통과):
#     60선 566건 +0.099R(롱 +0.143R·숏 +0.073R), 20선 904건
#     +0.067R(롱 +0.064R·숏 +0.069R)로 롱·숏 둘 다 표시한다.
#     배지는 '60선돌파후 눌림'·'20선돌파후 눌림', 200선 배지
#     '화살표 눌림'(롱만)은 그대로다. 재개 확인 봉이 마지막 마감
#     4시간봉일 때만 표시(오래된 신호 숨김), 진입자리 좋은 종목
#     그룹+전용 탭, 검증됨 라벨, 가상 기록 자동 기록
#     (mode=arrow_pullback60/arrow_pullback20). 백테스트 탭의
#     200/60/20선 돌파 눌림은 그대로 유지한다.
# 15) 눌림목 재진입·구조전환(돌파 체크4) 매매법 삭제 (2026-12-28
#     김대표님 결정): 실전 카드/탭/필터·오늘의 1등·신규 가상 기록·
#     백테스트에서 제거한다. 매매법은 추세(실시간 60-69점) /
#     200선 화살표 눌림(롱만) / 60선돌파후 눌림 / 20선돌파후 눌림.
#     기존 눌림목·구조전환 가상 기록은 지우지 않고 원래 규칙대로
#     판정·집계·가져오기를 유지한다 (paper_trades.json 보존).
# 17) 화면·코드 정리 (v42, 점수·판정 규칙 무변경): 성적표 옛 모드
#     (박스/EMA200/눌림목/구조전환/스테이지6) 종료 기록이 0건이면
#     compare·byMode 행과 등급별/종류별/체크별 표를 숨긴다(기록이
#     있으면 기존대로 표시·판정). 죽은 함수 4개, 방향별 1위 중복
#     카드 섹션, 역행 전용 필터 삭제. 리스크 빠른 버튼 5%/10%.
#     전략 근거 등급표는 실전 항목만.
#     가이드 삭제 기록 문장은 '제거한 모드' 한곳에만 둔다.
# 20) BTC 게이트 제거 + 실시간 본선 (v47, 2026-12-31 김대표님 요구):
#     비트 방향은 선정(진입 후보·오늘의 1등·순위·필터)에 영향 없이
#     모든 카드에 '비트 방향 참고: 지금 24시간 ±x.x% · 4시간봉 상승 ·
#     일봉 하락' 굵은 줄로만 표시한다. 점수 안 상대강도(비트 대비)는
#     유지. 백테스트 정의·BTC 국면 분해 통계는 그대로 두고(마감봉
#     검증 수치 보존), 실시간 본선은 진입시점이 달라 재검증이
#     필요하다는 점을 가이드에 솔직히 적는다. 가상 기록은 실시간
#     진입후보만 현재가 진입으로 기록한다.
API = "https://api.bybit.com"
SCANNER_VERSION = "2026.12.24.47"
# 업데이트 매니페스트 주소(JSON). GitHub 공개 저장소 kim180cm-jpg/bybit-scanner의
# raw 고정 주소라 만료되지 않는다. 새 버전 배포 절차(에이전트용): scanner.py 등
# 파일을 저장소에 업로드하고, 버전·raw 주소·sha256을 담은 update-manifest.json을
# 함께 갱신한다. 같은 폴더 update_url.txt 첫 줄 주소가 있으면 우선.
# 매니페스트 형식: {"version":"...","url":"https://.../scanner.py","sha256":"...","notes":"..."}
UPDATE_MANIFEST_URL = "https://raw.githubusercontent.com/kim180cm-jpg/bybit-scanner/main/update-manifest.json"
MIN_TURNOVER = 5_000_000
MAX_SPREAD_PCT = 0.15
BAR_4H_MS = 4 * 3600_000
DAY_MS = 24 * 3600_000

TRADFI_SYMBOL_TYPES = ["stock", "ETF", "commodity", "forex"]
STABLE_BASES = {
    "USDC", "FDUSD", "TUSD", "DAI", "USDE", "PYUSD", "USD1", "RLUSD",
    "GUSD", "BUSD", "USTC", "USDD", "FRAX",
}


class ScanError(Exception):
    def __init__(self, message, detail=""):
        super().__init__(message)
        self.message = message
        self.detail = detail


def now_ms():
    return int(time.time() * 1000)


def iso_now():
    return datetime.now(timezone.utc).isoformat().replace("+00:00", "Z")


def iso_of(ms):
    return datetime.fromtimestamp(ms / 1000, timezone.utc).isoformat().replace("+00:00", "Z")


# ---------- Bybit fetch (PC에서 직접, 동시 요청 제한 + 간격 조절) ----------

MAX_CONCURRENT_REQUESTS = 12
REQUEST_PACE_MS = 15
_req_sem = threading.Semaphore(MAX_CONCURRENT_REQUESTS)
_pace_lock = threading.Lock()
_last_request_start = [0.0]


def _pace():
    with _pace_lock:
        wait = _last_request_start[0] + REQUEST_PACE_MS / 1000 - time.time()
        if wait > 0:
            time.sleep(wait)
        _last_request_start[0] = time.time()


def bybit(path):
    attempt = 0
    while True:
        retry_wait = 0
        with _req_sem:
            _pace()
            req = urllib.request.Request(
                API + path,
                headers={"User-Agent": "Mozilla/5.0 (bybit-scanner-python)", "Accept": "application/json"},
            )
            try:
                with urllib.request.urlopen(req, timeout=20) as res:
                    body = res.read().decode("utf-8", "replace")
            except urllib.error.HTTPError as e:
                if e.code == 429 and attempt < 3:
                    retry_wait = [2, 5, 10][attempt]
                elif e.code == 403:
                    raise ScanError(
                        "바이비트가 이 접속 IP를 국가 차단했습니다(HTTP 403). "
                        "요청 과다(레이트리밋) 가능성도 있으니 잠시 뒤 재시도하고, "
                        "계속되면 VPN을 끄거나 한국 IP로 접속한 뒤 다시 시도하세요.",
                        f"HTTP 403 {path}",
                    )
                elif e.code == 429:
                    raise ScanError(
                        "바이비트 요청 한도에 걸렸습니다(HTTP 429). 1분쯤 뒤에 다시 시도하세요.",
                        f"HTTP 429 {path}",
                    )
                else:
                    raise ScanError(
                        f"바이비트 API 오류입니다(HTTP {e.code}). 잠시 뒤 다시 시도하세요.",
                        f"HTTP {e.code} {path}",
                    )
            except (urllib.error.URLError, TimeoutError, OSError) as e:
                raise ScanError(
                    "바이비트 서버에 연결하지 못했습니다. 접속 국가 차단(HTTP 403)이거나 "
                    "네트워크 문제일 수 있습니다. VPN을 쓰고 있다면 끄거나 한국 IP로 "
                    "접속한 뒤 다시 시도하세요. 회사·학교 네트워크나 보안 프로그램이 "
                    "api.bybit.com 접속을 막고 있는지도 확인하세요.",
                    f"{type(e).__name__}: {e}",
                )
            else:
                try:
                    data = json.loads(body)
                except json.JSONDecodeError:
                    raise ScanError("바이비트 응답을 해석하지 못했습니다. 잠시 뒤 다시 시도하세요.", path)
                if data.get("retCode") != 0:
                    raise ScanError(
                        f"바이비트 API가 오류를 반환했습니다: {data.get('retMsg')}",
                        f"retCode {data.get('retCode')} {path}",
                    )
                return data.get("result") or {}
        if retry_wait:
            time.sleep(retry_wait)
            attempt += 1
            continue


def parse_candle(k):
    return {
        "start": int(float(k[0])), "open": float(k[1]), "high": float(k[2]),
        "low": float(k[3]), "close": float(k[4]), "volume": float(k[5]),
    }


_kline_cache = {}
_kline_cache_lock = threading.Lock()


def klines(symbol, interval, limit, interval_ms):
    bucket = now_ms() // interval_ms
    key = f"{symbol}|{interval}|{limit}"
    with _kline_cache_lock:
        hit = _kline_cache.get(key)
        if hit and hit[0] == bucket:
            return list(hit[1])
    r = bybit(f"/v5/market/kline?category=linear&symbol={symbol}&interval={interval}&limit={limit}")
    now = now_ms()
    candles = [c for c in (parse_candle(k) for k in r.get("list", []))
               if c["start"] + interval_ms <= now]
    candles.reverse()
    with _kline_cache_lock:
        if len(_kline_cache) > 800:
            _kline_cache.clear()
        _kline_cache[key] = (bucket, candles)
    return list(candles)


def klines_with_current(symbol, interval, limit, interval_ms):
    """마감봉 목록(limit개)과 진행 중 봉(없으면 None)을 한 번에 받는다.

    실시간 임시봉 거래량 환산용. 진행 중 봉을 못 구하면 None이라
    호출 쪽이 직전 마감봉 거래량을 쓴다.
    """
    bucket = now_ms() // interval_ms
    key = f"cur|{symbol}|{interval}|{limit}"
    with _kline_cache_lock:
        hit = _kline_cache.get(key)
        if hit and hit[0] == bucket:
            closed, current = hit[1]
            return list(closed), (dict(current) if current else None)
    r = bybit(f"/v5/market/kline?category=linear&symbol={symbol}&interval={interval}&limit={limit + 1}")
    now = now_ms()
    all_candles = [parse_candle(k) for k in r.get("list", [])]
    all_candles.reverse()
    closed = [c for c in all_candles if c["start"] + interval_ms <= now][-limit:]
    current = next((c for c in all_candles
                    if c["start"] + interval_ms > now), None)
    with _kline_cache_lock:
        if len(_kline_cache) > 800:
            _kline_cache.clear()
        _kline_cache[key] = (bucket, (closed, current))
    return list(closed), (dict(current) if current else None)


def klines_range(symbol, interval, interval_ms, start_ms, end_ms):
    now = now_ms()
    by_start = {}
    end = end_ms
    for _ in range(12):
        if end < start_ms:
            break
        r = bybit(
            f"/v5/market/kline?category=linear&symbol={symbol}&interval={interval}"
            f"&start={start_ms}&end={end}&limit=1000"
        )
        lst = r.get("list", [])
        if not lst:
            break
        oldest = math.inf
        for k in lst:
            c = parse_candle(k)
            oldest = min(oldest, c["start"])
            if c["start"] >= start_ms and c["start"] + interval_ms <= now:
                by_start[c["start"]] = c
        if oldest <= start_ms or len(lst) < 1000:
            break
        end = oldest - 1
    return [by_start[t] for t in sorted(by_start)]


def funding_history(symbol, start_ms, end_ms):
    by_ts = {}
    end_time = end_ms
    for _ in range(20):
        if end_time < start_ms:
            break
        r = bybit(
            f"/v5/market/funding/history?category=linear&symbol={symbol}"
            f"&startTime={start_ms}&endTime={end_time}&limit=200"
        )
        lst = r.get("list", [])
        if not lst:
            break
        oldest = math.inf
        for f in lst:
            ts = int(float(f["fundingRateTimestamp"]))
            oldest = min(oldest, ts)
            if ts >= start_ms:
                by_ts[ts] = {"ts": ts, "rate": float(f["fundingRate"])}
        if oldest <= start_ms or len(lst) < 200:
            break
        end_time = oldest - 1
    return [by_ts[t] for t in sorted(by_ts)]


def funding_interval_min(inst):
    """instruments-info fundingInterval(분). 0/없음/형식 오류는 기본 480분."""
    try:
        v = float((inst or {}).get("fundingInterval") or 0)
    except (TypeError, ValueError):
        v = 0
    return int(v) if v > 0 else 480


def funding_annual_factor(interval_min):
    """펀딩 1회 요율을 연환산하는 배수: 525600분(365일)/간격(분)."""
    try:
        v = float(interval_min or 0)
    except (TypeError, ValueError):
        v = 0
    return 525600 / (v if v > 0 else 480)


def funding_annual_rate(rate, interval_min):
    return rate * funding_annual_factor(interval_min)


def oi_daily_history(symbol, start_ms, end_ms):
    try:
        by_ts = {}
        cursor = ""
        for _ in range(10):
            path = (
                f"/v5/market/open-interest?category=linear&symbol={symbol}&intervalTime=1d"
                f"&startTime={start_ms}&endTime={end_ms}&limit=200"
            )
            if cursor:
                path += "&cursor=" + urllib.parse.quote(cursor)
            r = bybit(path)
            added = 0
            for o in r.get("list", []):
                ts = int(float(o["timestamp"]))
                if ts not in by_ts:
                    added += 1
                by_ts[ts] = {"ts": ts, "oi": float(o["openInterest"])}
            cursor = r.get("nextPageCursor") or ""
            if not cursor or not r.get("list") or added == 0:
                break
        return [by_ts[t] for t in sorted(by_ts)]
    except Exception:
        return []


# ---------- 코인 유니버스 (TradFi·스테이블코인 제외) ----------

def fetch_instruments(extra):
    out = []
    cursor = ""
    for _ in range(10):
        path = f"/v5/market/instruments-info?category=linear&limit=1000{extra}"
        if cursor:
            path += "&cursor=" + urllib.parse.quote(cursor)
        r = bybit(path)
        out.extend(r.get("list", []))
        cursor = r.get("nextPageCursor") or ""
        if not cursor or not r.get("list"):
            break
    return out


def fetch_coin_universe(on_progress):
    on_progress("코인 종목 분류 중… (주식·ETF·원자재·외환 TradFi 제외)")
    jobs = [lambda: bybit("/v5/market/tickers?category=linear"),
            lambda: fetch_instruments("")]
    for t in TRADFI_SYMBOL_TYPES:
        jobs.append(lambda t=t: fetch_instruments(f"&symbolType={t}"))
    jobs.append(lambda: fetch_instruments("&symbolType=stock&status=PreLaunch"))
    with ThreadPoolExecutor(max_workers=len(jobs)) as ex:
        results = list(ex.map(lambda f: f(), jobs))
    tickers_res, all_instruments = results[0], results[1]
    tradfi_lists = results[2:]

    symbol_type_excluded = set()
    for lst in tradfi_lists:
        for inst in lst:
            symbol_type_excluded.add(inst["symbol"])

    instrument_map = {i["symbol"]: i for i in all_instruments}
    tradfi_types = {t.lower() for t in TRADFI_SYMBOL_TYPES}

    def build_excluded(use_region):
        excluded = set(symbol_type_excluded)
        for inst in all_instruments:
            typ = (inst.get("symbolType") or "").lower()
            if typ in tradfi_types:
                excluded.add(inst["symbol"])
            elif use_region and (inst.get("marketRegion") or inst.get("underlyingTicker")):
                excluded.add(inst["symbol"])
        return excluded

    usdt_tickers = [t for t in tickers_res.get("list", []) if t["symbol"].endswith("USDT")]

    def is_coin(t, excluded):
        if t["symbol"] in excluded:
            return False
        base = t["symbol"][:-4]
        if base in STABLE_BASES:
            return False
        inst = instrument_map.get(t["symbol"])
        if (not inst or inst.get("status") != "Trading"
                or inst.get("contractType") != "LinearPerpetual"
                or inst.get("quoteCoin") != "USDT"):
            return False
        return True

    excluded = build_excluded(True)
    coin_tickers = [t for t in usdt_tickers if is_coin(t, excluded)]
    if len(coin_tickers) < 10:
        excluded = build_excluded(False)
        coin_tickers = [t for t in usdt_tickers if is_coin(t, excluded)]
    if not coin_tickers:
        raise ScanError(
            "코인 종목 분류에 실패했습니다. 바이비트 종목 정보 형식이 바뀌었을 수 있습니다.",
            f"usdtTickers {len(usdt_tickers)}, excluded {len(excluded)}, instruments {len(all_instruments)}",
        )

    tradfi_excluded = sum(1 for t in usdt_tickers if t["symbol"] in excluded)
    stable_excluded = sum(
        1 for t in usdt_tickers
        if t["symbol"] not in excluded and t["symbol"][:-4] in STABLE_BASES
    )

    passed = []
    for t in coin_tickers:
        bid = float(t.get("bid1Price") or 0)
        ask = float(t.get("ask1Price") or 0)
        spread = ((ask - bid) / ((ask + bid) / 2)) * 100 if bid > 0 and ask > 0 else 999
        passed.append({"ticker": t, "spreadPct": spread, "turnover": float(t.get("turnover24h") or 0),
                       "fundingIntervalMin": funding_interval_min(instrument_map.get(t["symbol"]))})
    passed = [x for x in passed
              if x["turnover"] >= MIN_TURNOVER and x["spreadPct"] <= MAX_SPREAD_PCT
              and float(x["ticker"].get("lastPrice") or 0) > 0]
    passed.sort(key=lambda x: -x["turnover"])

    btc = next((t for t in coin_tickers if t["symbol"] == "BTCUSDT"), None)
    return {
        "totalUsdt": len(usdt_tickers),
        "coinTotal": len(coin_tickers),
        "tradfiExcluded": tradfi_excluded,
        "stableExcluded": stable_excluded,
        "passed": passed,
        "btcChange24h": float(btc["price24hPcnt"]) if btc else None,
        "btcPrice": float(btc["lastPrice"]) if btc else None,
    }


# ---------- indicators ----------

def clamp(v, lo, hi):
    return min(hi, max(lo, v))


def round1(v):
    return round(v * 10) / 10


def round2(v):
    return round(v * 100) / 100


def ema_series(values, period):
    k = 2 / (period + 1)
    out = []
    prev = values[0] if values else 0
    for i, v in enumerate(values):
        prev = v if i == 0 else v * k + prev * (1 - k)
        out.append(prev)
    return out


def _sig(v, digits=6):
    """표시용 반올림: 유효숫자 digits자리 (localStorage 저장 용량 절약)."""
    return float(f"{v:.{digits}g}") if v else v


def mini_chart_data(candles, bars=80, sig=6):
    """미니 차트용 표시 전용 데이터: 최근 캔들 OHLC + EMA20/50/200.

    4h는 최근 80봉, 일봉은 최근 60일(bars=60, 용량 절약 위해 sig=5).
    스캔 때 이미 받은 캔들을 재사용하므로 추가 API 조회가 없다.
    EMA는 받은 전체 캔들로 계산하고, 마지막 bars봉만 유효숫자로
    반올림해 저장한다 (브라우저 저장 복원용).
    EMA200은 워밍업 200봉이 쌓이기 전 구간(전체 캔들 기준 인덱스
    199 미만)을 None으로 비워 선이 끊겨 보이게 한다. 가짜 값으로
    잇지 않으며, 상장 초기 등 데이터가 모자란 종목은 EMA200 선이
    늦게 시작하거나 아예 없을 수 있다.
    점수·신호·백테스트·가상 기록 로직에는 쓰이지 않는다.
    """
    if not candles or len(candles) < 2:
        return None
    closes = [c["close"] for c in candles]
    e20 = ema_series(closes, 20)
    e50 = ema_series(closes, 50)
    e200 = ema_series(closes, 200)
    tail = candles[-bars:]
    n = len(tail)
    start = len(candles) - n
    return {
        "o": [_sig(c["open"], sig) for c in tail],
        "h": [_sig(c["high"], sig) for c in tail],
        "l": [_sig(c["low"], sig) for c in tail],
        "c": [_sig(c["close"], sig) for c in tail],
        "e20": [_sig(v, sig) for v in e20[-n:]],
        "e50": [_sig(v, sig) for v in e50[-n:]],
        "e200": [_sig(v, sig) if start + i >= 199 else None
                 for i, v in enumerate(e200[-n:])],
    }


def atr(candles, period=14):
    trs = []
    for i in range(1, len(candles)):
        c, p = candles[i], candles[i - 1]
        trs.append(max(c["high"] - c["low"], abs(c["high"] - p["close"]), abs(c["low"] - p["close"])))
    tail = trs[-period:]
    return sum(tail) / len(tail) if tail else 0


def vwap_of(candles, fallback):
    pv = sum(((c["high"] + c["low"] + c["close"]) / 3) * c["volume"] for c in candles)
    vv = sum(c["volume"] for c in candles)
    return pv / vv if vv > 0 else fallback


def daily_trend_of(c1d):
    if len(c1d) < 60:
        return None
    closes = [c["close"] for c in c1d]
    e20 = ema_series(closes, 20)
    e50 = ema_series(closes, 50)
    last = c1d[-1]
    slope = (e20[-1] / e20[-6] - 1) * 100 if e20[-6] > 0 else None
    return {"lastClose": last["close"], "ema20": e20[-1], "ema50": e50[-1],
            "ema20SlopePct": round2(slope) if slope is not None else None}



# ---------- BTC 시장 국면 판정 ----------

def btc_direction(close, ema20, ema50):
    if close > ema20 and ema20 > ema50:
        return "up"
    if close < ema20 and ema20 < ema50:
        return "down"
    return "sideways"


def btc_regime_kind(dir4h, dir1d, close4h=None, ema20_4h=None):
    # 기본: 일봉 가중 2 + 4h 가중 1. 단, 반등/꺾임 초입을 놓치지 않게
    # 4h 마감 종가가 4h EMA20 위/아래인지 추가로 본다 (2026-12-31 수정).
    # 하락 국면인데 4h 종가가 EMA20 위면 반등 중이라 횡보로 내리고,
    # 상승 국면인데 4h 종가가 EMA20 아래면 꺾이는 중이라 횡보로 내린다.
    score = lambda d: 1 if d == "up" else -1 if d == "down" else 0
    total = score(dir1d) * 2 + score(dir4h)
    kind = "up" if total >= 2 else "down" if total <= -2 else "sideways"
    if close4h is not None and ema20_4h is not None:
        if kind == "down" and close4h > ema20_4h:
            return "sideways"
        if kind == "up" and close4h < ema20_4h:
            return "sideways"
    return kind


def btc_alignment(direction, kind):
    if kind == "sideways":
        return "sideways"
    return "aligned" if (kind == "up") == (direction == 1) else "against"


def direction_of_candles(candles):
    if len(candles) < 55:
        return None
    closes = [c["close"] for c in candles]
    e20 = ema_series(closes, 20)
    e50 = ema_series(closes, 50)
    return btc_direction(candles[-1]["close"], e20[-1], e50[-1])


def close_above_ema20(candles):
    """마지막 마감 종가가 EMA20 위인지 (국면 반등/꺾임 판정·배너 표시용)."""
    if len(candles) < 55:
        return None
    closes = [c["close"] for c in candles]
    e20 = ema_series(closes, 20)
    return candles[-1]["close"] > e20[-1], candles[-1]["close"], e20[-1]


def judge_btc_regime(c4h, c1d, price, change24h_pct):
    # 국면 판정: 일봉 가중 2 + 4h 가중 1, EMA20/50 배열 기준.
    # 여기에 4h 마감 종가가 EMA20 위/아래인지를 더해, 일봉 하락 중
    # 4h가 20선 위로 올라선 반등 초입은 하락 국면이 아니라 횡보
    # (반등 중)로, 일봉 상승 중 4h가 20선 아래로 밀린 꺾임 초입은
    # 상승 국면이 아니라 횡보(꺾이는 중)로 본다 (2026-12-31 수정).
    # 배너 차트 데이터(chart/chart1d)는 run_scan에서 표시 전용으로 붙인다.
    dir4h = direction_of_candles(c4h)
    dir1d = direction_of_candles(c1d)
    above = close_above_ema20(c4h)
    if not dir4h or not dir1d or not price > 0 or above is None:
        return None
    above_ema20, close4h, ema20_4h = above
    return {
        "kind": btc_regime_kind(dir4h, dir1d, close4h, ema20_4h),
        "price": price,
        "change24h": change24h_pct,
        "dir4h": dir4h,
        "dir1d": dir1d,
        # 선택 필드: 옛 저장 스캔에는 없어도 화면이 깨지지 않는다.
        "close4hAboveEma20": above_ema20,
        "judgedAt": iso_now(),
    }


# ---------- metrics & scoring (실시간 스캔·백테스트 공용, 원본 scanner.ts 동일) ----------

def build_metrics(inp):
    c4h = inp["c4h"]
    if len(c4h) < 60:
        return None
    closes = [c["close"] for c in c4h]
    price = inp["price"]
    atr_val = atr(c4h)
    if not atr_val or price <= 0:
        return None
    e20 = ema_series(closes, 20)
    e50 = ema_series(closes, 50)
    e200 = ema_series(closes, min(200, len(closes)))
    last, prev = c4h[-1], c4h[-2]
    prior20 = c4h[-21:-1]
    high20 = max(c["high"] for c in prior20)
    low20 = min(c["low"] for c in prior20)
    last10 = c4h[-10:]
    broke_high = None
    broke_low = None
    for i in range(3):
        c = c4h[-1 - i]
        if broke_high is None and c["close"] > high20:
            broke_high = i
        if broke_low is None and c["close"] < low20:
            broke_low = i
    vols = [c["volume"] for c in c4h[-21:-1]]
    avg_vol = sum(vols) / max(1, len(vols))
    atr_pct = (atr_val / price) * 100
    rs_raw = (
        (inp["change24h"] * 100) / max(atr_pct, 0.1)
        + 0.7 * (((inp["change7d"] or 0) * 100) / max(atr_pct * 2.5, 0.1))
        + ((inp["change24h"] - (inp["btcChange24h"] or 0)) * 100) / max(atr_pct, 0.1)
    )
    return {
        "symbol": inp["symbol"], "price": price,
        "change24h": inp["change24h"], "change7d": inp["change7d"],
        "turnover": inp["turnover"], "spreadPct": inp["spreadPct"],
        "funding": inp["funding"],
        "fundingIntervalMin": inp.get("fundingIntervalMin") or 480,
        "oiChg": inp["oiChg"],
        "atrVal": atr_val, "atrPct": atr_pct,
        "ema20": e20[-1], "ema50": e50[-1], "ema200": e200[-1],
        "ema50SlopeAtr": (e50[-1] - e50[-11]) / atr_val,
        "volRatio": last["volume"] / avg_vol if avg_vol > 0 else 1,
        "high20": high20, "low20": low20,
        "swingHigh10": max(c["high"] for c in last10),
        "swingLow10": min(c["low"] for c in last10),
        "brokeHighBarsAgo": broke_high, "brokeLowBarsAgo": broke_low,
        "lastClose": last["close"], "prevClose": prev["close"],
        "prevHigh": prev["high"], "prevLow": prev["low"],
        "lastUp": last["close"] > last["open"],
        "vwap": inp["vwap"],
        "vwapDistAtr": (price - inp["vwap"]) / atr_val,
        "rsRaw": rs_raw,
        "daily": daily_trend_of(inp["c1d"]) if inp.get("c1d") else None,
    }


def score_side(m, direction, rs_percentile):
    reasons, warnings = [], []
    d = lambda v: direction * v

    trend = 0
    trend += 8 * clamp(0.5 + d(m["ema20"] - m["ema50"]) / (2 * m["atrVal"]), 0, 1)
    trend += 8 * clamp(0.5 + d(m["ema50"] - m["ema200"]) / (4 * m["atrVal"]), 0, 1)
    trend += 7 * clamp(0.5 + d(m["price"] - m["ema200"]) / (4 * m["atrVal"]), 0, 1)
    trend += 7 * clamp(0.5 + d(m["ema50SlopeAtr"]) / 2, 0, 1)
    if direction == 1 and m["ema20"] > m["ema50"] > m["ema200"]:
        reasons.append("4h EMA 20>50>200 상승 정렬")
    if direction == -1 and m["ema20"] < m["ema50"] < m["ema200"]:
        reasons.append("4h EMA 20<50<200 하락 정렬")
    if d(m["price"] - m["ema200"]) < 0:
        warnings.append("가격이 EMA200 아래" if direction == 1 else "가격이 EMA200 위")

    strength = ((rs_percentile if direction == 1 else 100 - rs_percentile) / 100) * 20
    if strength >= 16:
        pct_top = round(100 - (rs_percentile if direction == 1 else 100 - rs_percentile))
        reasons.append(f"상대강도 상위 {pct_top}%")

    broke = m["brokeHighBarsAgo"] if direction == 1 else m["brokeLowBarsAgo"]
    dist_to_level = ((m["high20"] - m["price"]) / m["atrVal"] if direction == 1
                     else (m["price"] - m["low20"]) / m["atrVal"])
    breakout = 0
    if broke is not None:
        breakout = 15 + 7 * clamp((m["volRatio"] - 0.8) / 1.2, 0, 1) + (3 - broke)
        when = "직전 마감봉" if broke == 0 else f"{broke}봉 전"
        label = "20봉 고점 돌파" if direction == 1 else "20봉 저점 이탈"
        reasons.append(f"{label} ({when}, 거래량 {m['volRatio']:.1f}배)")
    elif 0 <= dist_to_level <= 0.6:
        breakout = 11 * (1 - dist_to_level / 0.6) + 4 * clamp((m["volRatio"] - 0.8) / 1.2, 0, 1)
        reasons.append(
            f"20봉 고점까지 {dist_to_level:.2f} ATR — 돌파 임박" if direction == 1
            else f"20봉 저점까지 {dist_to_level:.2f} ATR — 이탈 임박")

    pullback = 0
    ema_dist = d(m["price"] - m["ema20"]) / m["atrVal"]
    trend_ok = d(m["ema20"] - m["ema50"]) > 0
    if trend_ok and -0.4 <= ema_dist <= 0.9:
        pullback = 10 * (1 - abs(ema_dist - 0.2) / 1.1)
        reclaim = (m["lastUp"] and m["lastClose"] > m["prevHigh"]) if direction == 1 \
            else (not m["lastUp"] and m["lastClose"] < m["prevLow"])
        if reclaim:
            pullback += 9 + 4 * clamp((m["volRatio"] - 0.8) / 1.2, 0, 1)
            reasons.append("EMA20 눌림 후 직전 고점 재돌파" if direction == 1
                           else "EMA20 반등 후 직전 저점 재이탈")
        else:
            reasons.append("EMA20 눌림 구간 (재돌파 대기)" if direction == 1
                           else "EMA20 반등 구간 (재이탈 대기)")
    trigger = max(breakout, pullback)
    if trigger == 0:
        trigger_kind = "없음"
    elif breakout >= pullback:
        trigger_kind = "돌파" if broke is not None else "돌파 임박"
    else:
        trigger_kind = "눌림 재돌파"

    vwap_score = 5 + 5 * clamp(d(m["vwapDistAtr"]), -1, 1)
    if ema_dist > 2.5:
        vwap_score -= clamp((ema_dist - 2.5) * 2, 0, 5)
        warnings.append(f"EMA20에서 {ema_dist:.1f} ATR 과확장 — 추격 주의")
    vwap_score = clamp(vwap_score, 0, 10)
    if d(m["vwapDistAtr"]) > 0.3:
        reasons.append("24h VWAP 위" if direction == 1 else "24h VWAP 아래")

    penalty = 0
    # 펀딩 연환산은 종목별 정산 간격(fundingInterval, 기본 480분)으로 한다.
    # 감점 시작 기준 연 10%는 바꾸지 않는다 (점수 변경 최소화). 체크
    # 탈락 한도만 연 30%로 올렸다 (아래 top_pick_checks 주석 참고).
    funding_cost_annual = d(funding_annual_rate(
        m["funding"], m.get("fundingIntervalMin") or 480))
    if funding_cost_annual > 0.1:
        penalty += 7 * clamp((funding_cost_annual - 0.1) / 0.9, 0, 1)
        warnings.append(f"펀딩 보유비용 연 {funding_cost_annual * 100:.0f}% 수준 — 과밀 가능")
    if m["oiChg"] is not None and m["oiChg"] > 0.3:
        penalty += 5 * clamp((m["oiChg"] - 0.3) / 0.7, 0, 1)
        warnings.append(f"미결제약정 24h +{m['oiChg'] * 100:.0f}% 급증")
    # 스프레드는 실시간 값이라 같은 마감 구간 안에서도 점수가 흔들린다.
    # 유동성 필터(<=0.15%)로만 쓰고 점수 감점에서는 뺀다 (2026-12-27 고정).
    penalty = clamp(penalty, 0, 15)

    structural = m["swingLow10"] if direction == 1 else m["swingHigh10"]
    struct_dist_atr = d(m["price"] - structural) / m["atrVal"]
    if 0.5 <= struct_dist_atr <= 2.5:
        stop = structural
        stop_kind = "10봉 저점" if direction == 1 else "10봉 고점"
    else:
        stop = m["price"] - direction * 2 * m["atrVal"]
        stop_kind = "2×ATR"
    risk = abs(m["price"] - stop)

    return {
        "score": round1(clamp(trend + strength + trigger + vwap_score - penalty, 0, 85)),
        "trend": round1(trend), "strength": round1(strength),
        "trigger": round1(trigger), "triggerKind": trigger_kind,
        "vwap": round1(vwap_score), "penalty": round1(penalty),
        "stop": stop, "stopKind": stop_kind,
        "target2r": m["price"] + direction * 2 * risk,
        "riskPct": round2((risk / m["price"]) * 100),
        "reasons": reasons, "warnings": warnings,
    }



# ---------- 실시간 본선 (2026-12-31부터 진입 후보 선정 기준) ----------
# 스캔을 누른 그 순간 "지금 진행 중인 4시간봉이 현재가로 마감하면"
# 점수가 어떻게 되는지를 계산해, 지금 조건 맞는 종목만 진입자리
# 전체 카드·오늘의 1등·가상 기록 대상으로 삼는다. 1~2시간 전
# 마감봉 조건만 맞는 종목은 진입 후보로 뜨지 않고 '마감봉 참고'로
# 나머지 후보 묶음에만 둔다. 계산법: 마감봉 배열 뒤에 임시봉
# (open=마감종가, high=max(open,현재가), low=min(open,현재가),
# close=현재가, volume=진행분 환산 거래량)을 붙여 같은 build_metrics/
# score_side로 재계산한다. 24h/7d 변화는 현재가 기준, 상대강도
# 백분위는 실시간 값들끼리 매기고, VWAP 가격·펀딩·OI는 마감 기준을
# 유지한다. 후보 조건은 60 이상 70 미만 · 트리거 '돌파' 아님 ·
# 과열 아님(마감종가에서 방향 쪽 0.5×ATR 이상 추격 제외, EMA20에서
# 방향 쪽 1.5×ATR 이상 제외)이며 BTC 방향 조건은 없다 (비트 방향은
# 카드에 굵은 참고 줄로만 표시). 백테스트는 마감봉 정의 그대로라
# 실시간 본선은 진입시점이 달라 재검증이 필요하다 (가이드 명시).

def live_temp_candle(candles, live_price, current_volume=None,
                     elapsed_ratio=None):
    """진행 중인 4시간봉이 현재가로 마감한다고 가정한 임시봉.

    거래량은 진행 중 봉의 실제 거래량을 경과시간 비율로 환산해
    (예: 1시간 지났으면 4배) 쓰고, 직전 마감봉의 3배를 상한으로 둔다.
    실제 거래량을 못 구하면 직전 마감봉 거래량을 그대로 쓴다
    (화면에 "실시간 거래량은 진행분 환산" 표시).
    """
    if not candles or not live_price or live_price <= 0:
        return None
    last = candles[-1]
    open_price = last["close"]
    start = (last.get("start") or 0) + BAR_4H_MS
    volume = last["volume"]
    estimated = False
    if current_volume is not None and current_volume >= 0:
        ratio = elapsed_ratio
        if ratio is None:
            ratio = (now_ms() - start) / BAR_4H_MS
        ratio = clamp(ratio, 0.01, 1.0)
        volume = min(current_volume / ratio, last["volume"] * 3)
        estimated = True
    return {
        "start": start,
        "open": open_price,
        "high": max(open_price, live_price),
        "low": min(open_price, live_price),
        "close": live_price,
        "volume": volume,
        "volumeEstimated": estimated,
    }


def live_move_atr(direction, closed_price, live_price, atr_val):
    """마감종가에서 현재가까지 방향 쪽 이동 거리 (ATR 단위, 반대면 음수)."""
    if not atr_val or atr_val <= 0 or not closed_price or not live_price:
        return None
    return direction * (live_price - closed_price) / atr_val


LIVE_EMA20_MAX_ATR = 1.5  # 실시간 후보 EMA20 거리 상한 (방향 쪽, ATR 단위)


def live_ema20_dist_atr(direction, ema20, live_price, atr_val):
    """현재가가 마감 EMA20에서 신호 방향 쪽으로 벌어진 거리 (ATR 단위).

    롱은 EMA20 위로, 숏은 EMA20 아래로 벌어질수록 양수가 커진다.
    이미 너무 올라간 롱·너무 내려간 숏(추격 자리)을 거르는 값이다.
    """
    if not atr_val or atr_val <= 0 or not ema20 or not live_price:
        return None
    return direction * (live_price - ema20) / atr_val


def live_candidate_ok(score, trigger_kind, move_atr, ema20_dist_atr=None):
    """실시간 진입 후보 조건: 60–69점 · 돌파 아님 · 과열 아님.

    BTC 방향은 조건에 넣지 않는다 (2026-12-31: 비트는 참고 표시만).
    과열은 두 가지다: ① 마감 종가에서 방향 쪽 0.5×ATR 이상 더 감
    ② 현재가가 EMA20에서 방향 쪽 1.5×ATR 이상 벌어짐(이미 너무
    올라간 롱·너무 내려간 숏). 둘 중 하나라도 걸리면 후보에서 뺀다.
    """
    return (60 <= score < 70
            and trigger_kind != "돌파"
            and move_atr is not None and move_atr < 0.5
            and ema20_dist_atr is not None
            and ema20_dist_atr < LIVE_EMA20_MAX_ATR)


def pullback_live_validity(direction, entry_ref, stop, live_price, atr_val):
    """선돌파후눌림 신호가 지금 가격에서도 유효한지 판정한다.

    재개 확인 봉이 마지막 마감봉인 신호라도, 스캔 순간 현재가가
    손절을 이미 깼거나 확인 봉 종가(entry_ref)에서 방향 쪽
    0.5×ATR 이상 추격했거나 반대쪽 0.5×ATR 이상 이탈했으면
    진입자리에서 빼고 참고로만 둔다. 유효하면 진입가=현재가,
    손절은 그대로, 1R/2R은 현재가 기준으로 다시 계산한다.
    BTC 방향은 조건에 넣지 않는다.
    """
    out = {"valid": False, "reason": None, "entry": None,
           "tp1": None, "tp2": None, "riskPct": None}
    if not live_price or live_price <= 0:
        out["reason"] = "현재가 확인 불가 — 다시 스캔하면 지금 유효한지 판정합니다"
        return out
    if not atr_val or atr_val <= 0 or not entry_ref or not stop:
        out["reason"] = "ATR·기준가 확인 불가 — 다시 스캔하세요"
        return out
    if direction * (live_price - stop) <= 0:
        out["reason"] = "현재가가 이미 손절가를 깼습니다 — 진입자리 아님"
        return out
    move_atr = direction * (live_price - entry_ref) / atr_val
    if move_atr >= 0.5:
        out["reason"] = (f"확인 봉 종가에서 방향 쪽 {move_atr:.2f}×ATR "
                         "추격한 자리 — 지금은 진입자리 아님")
        return out
    if move_atr <= -0.5:
        out["reason"] = (f"확인 봉 종가에서 반대쪽 {abs(move_atr):.2f}×ATR "
                         "이탈한 자리 — 신호가 약해져 진입자리 아님")
        return out
    risk = abs(live_price - stop)
    if risk <= 0:
        out["reason"] = "손절폭 확인 불가 — 다시 스캔하세요"
        return out
    out.update({"valid": True, "entry": live_price,
                "tp1": live_price + direction * risk,
                "tp2": live_price + direction * 2 * risk,
                "riskPct": round2(risk / live_price * 100)})
    return out


# ---------- 오늘의 1등 체크 (실시간 5체크 본선 / 백테스트 6체크 보존) ----------
# 실전 오늘의 1등은 실시간 진입 후보(실시간 60–69점·돌파 아님·과열
# 아님) 중에서만 고르고, BTC 방향을 뺀 5체크(일봉 흐름·실시간
# 60–69점·손절폭/2R 공간 실시간 기준·펀딩 연30% 이하·EMA20 거리)로
# 진입/보류를 판정한다 (top_pick_checks_live, 화면 JS와 동일 기준).
# 아래 top_pick_checks(6체크·금색)는 추세 백테스트 분해 전용으로
# 정의를 바꾸지 않는다 (마감봉 검증 수치 보존).
#  ① BTC 방향 일치: 순행 또는 횡보(역행 아님)면 통과, 역행·확인 불가는 실패.
#  ② 일봉 흐름 일치: 일봉 EMA20/50 배열 + 마감 종가 위치로 본 흐름이
#     방향과 같을 때만 통과 (횡보·혼조·반대·데이터 부족은 실패).
#  ③ 60–69점: 60 <= 점수 < 70.
#  ④ 손절폭 적정 + 2R 공간: 손절폭 0.5~2.5×ATR(추세 손절 구조 기준
#     구간)이고, 반대쪽 20봉 고점/저점까지 거리가 2R 필요 거리
#     (2×손절폭) 이상이거나 이미 그 선을 넘었으면 통과.
#  ⑤ 펀딩 과열 아님: 방향 기준 펀딩 보유비용 연환산이 연 30% 이하이면
#     통과 (롱은 양의 펀딩, 숏은 음의 펀딩 기준). 기본 펀딩
#     0.01%/8h = 연 10.95%는 정상 중립이라 탈락시키면 안 되고,
#     연 30%(≈0.027%/8h)부터 과밀로 본다. 점수 감점 시작 기준
#     연 10%는 그대로 둔다 (점수 변경 최소화).
#  ⑥ EMA 과열 아님: 방향 기준 EMA20 거리가 기존 과확장 경고 기준인
#     2.5×ATR 이하이면 통과.
TOP_PICK_STOP_MIN_ATR = 0.5
TOP_PICK_STOP_MAX_ATR = 2.5
TOP_PICK_FUNDING_ANNUAL_MAX = 0.3  # 연 30% (위 주석 참고)
TOP_PICK_EMA_DIST_MAX_ATR = 2.5


def top_pick_daily_kind(daily):
    """일봉 흐름 종류 (화면 dailyFlowKind와 동일 기준)."""
    if not daily or not daily.get("ema20") or not daily.get("ema50"):
        return None
    if daily["ema20"] > daily["ema50"] and daily["lastClose"] > daily["ema20"]:
        return "up"
    if daily["ema20"] < daily["ema50"] and daily["lastClose"] < daily["ema20"]:
        return "down"
    return "sideways"


def top_pick_checks(direction, score, trigger_kind, alignment, daily,
                    price, stop, atr_val, funding, ema20, dist_level_atr,
                    funding_interval_min=480):
    """6체크 통과 여부 목록 [bool×6]과 금색 여부를 돌려준다.

    alignment는 "aligned"/"sideways"/"against"/None(확인 불가),
    dist_level_atr는 반대쪽 20봉 고점(롱)/저점(숏)까지 거리(ATR 단위,
    이미 넘었으면 음수)다. 데이터가 없으면 해당 체크는 실패로 본다.
    """
    gold = (60 <= score < 70 and alignment in ("aligned", "sideways")
            and trigger_kind != "돌파")
    daily_kind = top_pick_daily_kind(daily)
    width_atr = (abs(price - stop) / atr_val
                 if atr_val and atr_val > 0 and price and stop else None)
    checks = [
        alignment in ("aligned", "sideways"),
        daily_kind is not None and daily_kind != "sideways"
        and (daily_kind == "up") == (direction == 1),
        60 <= score < 70,
        width_atr is not None
        and TOP_PICK_STOP_MIN_ATR <= width_atr <= TOP_PICK_STOP_MAX_ATR
        and dist_level_atr is not None
        and (dist_level_atr <= 0 or dist_level_atr >= 2 * width_atr),
        funding is not None
        and direction * funding_annual_rate(funding, funding_interval_min)
        <= TOP_PICK_FUNDING_ANNUAL_MAX,
        bool(atr_val and atr_val > 0 and ema20)
        and direction * (price - ema20) / atr_val <= TOP_PICK_EMA_DIST_MAX_ATR,
    ]
    return {"gold": gold, "checks": checks, "pass": all(checks)}


def top_pick_checks_live(direction, live_score, trigger_kind, daily,
                         live_price, stop, atr_val, funding, ema20,
                         dist_level_atr, funding_interval_min=480):
    """실전 오늘의 1등 5체크 (BTC 방향 제외, 실시간 기준).

    ① 일봉 흐름 일치 ② 실시간 60–69점 ③ 손절폭 0.5~2.5×ATR +
    2R 공간(실시간 진입가 기준) ④ 펀딩 연30% 이하 ⑤ EMA20 거리
    2.5×ATR 이하. dist_level_atr는 현재가에서 반대쪽 20봉
    고점(롱)/저점(숏)까지 거리(ATR 단위, 이미 넘었으면 음수)다.
    화면(JS) topPickChecks와 같은 기준을 쓴다.
    """
    daily_kind = top_pick_daily_kind(daily)
    width_atr = (abs(live_price - stop) / atr_val
                 if atr_val and atr_val > 0 and live_price and stop else None)
    checks = [
        daily_kind is not None and daily_kind != "sideways"
        and (daily_kind == "up") == (direction == 1),
        60 <= live_score < 70 and trigger_kind != "돌파",
        width_atr is not None
        and TOP_PICK_STOP_MIN_ATR <= width_atr <= TOP_PICK_STOP_MAX_ATR
        and dist_level_atr is not None
        and (dist_level_atr <= 0 or dist_level_atr >= 2 * width_atr),
        funding is not None
        and direction * funding_annual_rate(funding, funding_interval_min)
        <= TOP_PICK_FUNDING_ANNUAL_MAX,
        bool(atr_val and atr_val > 0 and ema20 and live_price)
        and direction * (live_price - ema20) / atr_val
        <= TOP_PICK_EMA_DIST_MAX_ATR,
    ]
    return {"checks": checks, "pass": all(checks),
            "passCount": sum(1 for c in checks if c)}



# ---------- 캔들 패턴 배지 (옛 방식 검증 통과, 새 방식 재검증 필요, 점수 무변경) ----------
# 검증: 금색 추세 후보 기준 365일 백테스트에서 카드 방향과 같은 방향
# 패턴이 겹친 거래 564건 기대값 +0.134R, 패턴 없는 거래 866건 +0.079R
# (옛 방식 수치 — 재검증 필요),
# 전반·후반·비용 2배 모두 플러스로 판정 기준 통과. 그래서 배지는
# "패턴 겹침" 표시와 오늘의 1등 동률 우선순위에만 쓰고, 점수 자체
# (금색 60-69점 구간 포함)는 바꾸지 않는다. 돌파 눌림 카드 배지는
# 같은 탐지를 참고 표시로만 붙인다 (그 모드 기준 검증 아님).
# 아래 _pinbar/detect_patterns는 캔들 패턴 백테스트
# (candle_pattern_backtest.py)의 탐지 규칙을 그대로 이식한 것이다.
# 규칙을 바꾸면 백테스트 수치와 어긋나므로 임의 변경 금지 (바꾸려면
# 새 가설로 다시 백테스트).
def _pinbar(b, direction):
    rng = b[2] - b[3]
    if rng <= 0: return False
    body = abs(b[4] - b[1])
    if direction > 0:
        lower = min(b[1], b[4]) - b[3]
        return lower >= 0.6*rng and body <= 0.3*rng and b[4] >= b[3] + 2*rng/3
    upper = b[2] - max(b[1], b[4])
    return upper >= 0.6*rng and body <= 0.3*rng and b[4] <= b[3] + rng/3

def detect_patterns(bars, i, atr):
    """반환: (롱 패턴 이름 목록, 숏 패턴 이름 목록). 마감봉 i까지만 사용."""
    longs, shorts = [], []
    if i < 25 or not atr or atr <= 0: return longs, shorts
    b, p = bars[i], bars[i-1]
    o, h, l, c = b[1], b[2], b[3], b[4]
    # 핀바 / 윗꼬리핀바
    if _pinbar(b, 1): longs.append("핀바")
    if _pinbar(b, -1): shorts.append("윗꼬리핀바")
    # 음봉 장악형 / (참고) 양봉 장악형은 표에 없어 제외
    if c < o and p[4] > p[1] and o >= p[4] and c <= p[1]: shorts.append("음봉장악형")
    # 흑삼병=삼까마귀 (합침)
    last3 = bars[i-2:i+1]
    if all(x[4] < x[1] for x in last3) and last3[0][4] > last3[1][4] > last3[2][4] \
       and all((x[1]-x[4]) >= 0.5*atr for x in last3):
        shorts.append("흑삼병")
    # 윗꼬리 연발: 최근 3봉 중 2봉 이상 윗꼬리 >= 몸통 2배
    cnt = 0
    for x in last3:
        body = abs(x[4]-x[1]); upper = x[2]-max(x[1], x[4])
        if upper >= 2*max(body, 0.05*atr) and upper >= 0.3*atr: cnt += 1
    if cnt >= 2: shorts.append("윗꼬리연발")
    # 눌림 스파이크 로우: 직전 봉 핀바 + 이번 봉 양봉이 직전 고점 돌파 마감
    if _pinbar(p, 1) and c > o and c > p[2]: longs.append("눌림스파이크로우")
    # 역V자: 최근 6봉 1.5ATR 이상 급등 후 고점 대비 0.5ATR 되돌림 음봉 마감
    win6 = bars[i-6:i+1]
    peak = max(x[2] for x in win6); trough_before = min(x[3] for x in bars[i-12:i-5])
    if peak - trough_before >= 1.5*atr and peak - c >= 0.5*atr and c < o and h >= peak - 0.2*atr:
        shorts.append("역V자")
    # 더블바텀 / 더블탑: 최근 20봉 두 극점 비슷 + 넥라인 종가 돌파(이번 봉에서 처음)
    win = bars[i-20:i]
    if len(win) == 20:
        lows = sorted(range(20), key=lambda j: win[j][3])[:6]
        done = False
        for a in lows:
            for bb in lows:
                if bb - a >= 4 and abs(win[a][3]-win[bb][3]) <= 0.3*atr:
                    neck = max(x[2] for x in win[a:bb+1])
                    if c > neck and p[4] <= neck and not done:
                        longs.append("더블바텀"); done = True
        highs = sorted(range(20), key=lambda j: -win[j][2])[:6]
        done = False
        for a in highs:
            for bb in highs:
                if bb - a >= 4 and abs(win[a][2]-win[bb][2]) <= 0.3*atr:
                    neck = min(x[3] for x in win[a:bb+1])
                    if c < neck and p[4] >= neck and not done:
                        shorts.append("더블탑"); done = True
    # 상승플래그 돌파: 12~4봉 전 2ATR 이상 상승, 최근 4봉 좁은 횡보, 이번 봉 상단 돌파 마감
    impulse_low = min(x[3] for x in bars[i-14:i-8])
    impulse_high = max(x[2] for x in bars[i-10:i-3])
    flag = bars[i-4:i]
    if impulse_high - impulse_low >= 2*atr and max(x[2] for x in flag) - min(x[3] for x in flag) <= 1.2*atr \
       and c > max(x[2] for x in flag) and p[4] <= max(x[2] for x in flag):
        longs.append("상승플래그돌파")
    # 디센딩트라이앵글 하방돌파: 최근 12봉 저점 평평, 고점 낮아짐, 지지 종가 이탈
    win12 = bars[i-12:i]
    sup = min(x[3] for x in win12)
    first_h = max(x[2] for x in win12[:6]); second_h = max(x[2] for x in win12[6:])
    low_spread = max(x[3] for x in win12) - sup
    if second_h < first_h - 0.3*atr and low_spread <= 1.5*atr and c < sup and p[4] >= sup:
        shorts.append("디센딩트라이앵글돌파")
    # 상승쐐기 상방돌파: 최근 12봉 고점·저점 모두 상승하며 폭 축소, 상단 돌파 마감
    fh = max(x[2] for x in win12[:6]); sh = max(x[2] for x in win12[6:])
    fl = min(x[3] for x in win12[:6]); sl = min(x[3] for x in win12[6:])
    if sh > fh and sl > fl and (sh-sl) < (fh-fl) and c > sh and p[4] <= sh:
        longs.append("상승쐐기돌파")
    # 역헤드앤숄더: 왼어깨/머리/오른어깨 저점 + 넥라인 종가 돌파
    left = min(x[3] for x in bars[i-18:i-12]); head = min(x[3] for x in bars[i-12:i-6])
    right = min(x[3] for x in bars[i-6:i])
    neck = max(max(x[2] for x in bars[i-12:i-6]), max(x[2] for x in bars[i-6:i])) - 0.5*atr
    if head < left - 0.2*atr and head < right - 0.2*atr and abs(left-right) <= 0.8*atr \
       and c > neck and p[4] <= neck:
        longs.append("역헤드앤숄더")
    return longs, shorts


def candle_patterns(candles):
    """마감 4시간봉 기준 패턴 탐지. 반환 {"long": [...], "short": [...]}.

    스캐너 캔들(dict)을 백테스트 bars 형식 [시각, 시가, 고가, 저가,
    종가]로 바꿔 detect_patterns를 그대로 호출한다. ATR은 백테스트의
    atr_series 마지막 값과 같은 계산(최근 14개 TR 평균)인 atr()를 쓴다.
    candles는 klines()가 마감봉만 남긴 목록이라 미마감 봉은 안 들어간다.
    """
    if not candles or len(candles) < 26:
        return {"long": [], "short": []}
    bars = [[c["start"], c["open"], c["high"], c["low"], c["close"]]
            for c in candles]
    longs, shorts = detect_patterns(bars, len(bars) - 1, atr(candles))
    return {"long": longs, "short": shorts}

# ---------- 삭제된 매매법 (눌림목 재진입·구조전환) ----------
# 2026-12-28 김대표님 결정으로 실전 카드/탭·신규 가상 기록·백테스트에서
# 삭제했다. 기존 가상 기록(mode=pullback/structure)은 지우지 않고
# paper_update의 원래 판정(손절·1R 절반+2R·42봉)과 성적표 집계·
# 가져오기를 그대로 유지한다. 아래 종류 이름표는 기존 기록 집계용이다.
STRUCTURE_KIND_LABELS = {
    "continuation": "추세 이어짐", "reversal": "추세 바뀜",
    "sideways": "횡보 돌파",
}


def atr_series(candles, period=14):
    """봉별 ATR(14). atr(candles[:i+1])와 같은 값(최근 최대 14개 TR 평균)."""
    out = []
    trs = []
    for i, c in enumerate(candles):
        if i == 0:
            out.append(0.0)
            continue
        prev = candles[i - 1]
        trs.append(max(c["high"] - c["low"], abs(c["high"] - prev["close"]),
                       abs(c["low"] - prev["close"])))
        tail = trs[-period:]
        out.append(sum(tail) / len(tail))
    return out

# ---------- 돌파 확인 탐지 (돌파 눌림 재진입 셋업, 공유 코드) ----------
# 아래 확인 봉 탐지는 200/60/20선 돌파 눌림 백테스트와 실전 후보가
# 함께 쓰는 셋업이다. 돌파 직후 바로 진입하는 모드는 검증 실패로
# 삭제했으므로, 이 탐지만으로는 진입 신호를 만들지 않는다.
# 롱: 직전 봉 종가 <= 직전 EMA200 이고 i봉 종가 > i봉 EMA200이면 셋업 시작.
#     다음 봉(i+1) 시가도 i봉 EMA200 위여야 한다. i~i+3봉 사이 마감봉 j에서
#     EMA20이 EMA200을 위로 돌파(직전 EMA20<=직전 EMA200, j EMA20>j EMA200)
#     하고 j 종가도 EMA200 위면 j가 확인 봉(신호 봉)이다. i봉에서 이미
#     EMA20>EMA200이면 j=i로 인정한다. 숏은 전부 반대다.
#     확인 봉에서 기존 추세강도(trend 부분 30점 만점 공식 그대로)가
#     15/30 이상이어야 신호다. 셋업 1개는 확인 1번으로 소모되며, 확인
#     봉에서 추세강도가 모자라도 같은 셋업으로 다시 확인하지 않는다.
#     셋업이 살아 있는 동안(i~i+3) 같은 방향 새 셋업은 시작하지 않는다.
# EMA20/50/200은 기존 방식 그대로 최근 500봉 창으로 계산한다 (EMA200도
#     최근 500봉 창 기준과 일치). 신호 봉은 워밍업 510봉 이상 쌓인 뒤만
#     인정한다. ATR은 기존 ATR14 정의 그대로다.
# 확인 봉 신호의 stop/widthOk는 셋업 정보로만 남긴다. 실제 진입·손절은
#     눌림 뒤 재개 확인 봉 기준으로 arrow_pullback_signals가 다시 정한다.
# 판정 기준(사전 고정): 거래 30건 이상 + 전체/전반/후반/비용 2배 기대값이
#     모두 플러스면 통과, 아니면 실전 후보 아님.
ARROW_EMA_WINDOW = 500
ARROW_WARMUP_BARS = 510
ARROW_CONFIRM_BARS = 3
ARROW_TREND_MIN = 15
ARROW_STOP_ATR = 0.5
ARROW_MIN_WIDTH_ATR = 0.5
ARROW_MAX_WIDTH_ATR = 2.5
# 돌파 눌림 재진입 (백테스트+실전, 아래 arrow_pullback_signals 참고)
ARROW_PULLBACK_TOUCH_BARS = 12
ARROW_PULLBACK_RESUME_BARS = 18
ARROW_PULLBACK_TOUCH_ATR = 0.5
ARROW_PULLBACK_STOP_ATR = 0.5
# 돌파 눌림 백테스트 선 종류: 기준선(돌파·무효 판정) -> 확인선
# (돌파 확인·눌림 터치·재개 확인). 200선은 기존 화살표 눌림 재진입
# 그대로(EMA20 확인), 60선은 EMA20 확인, 20선은 EMA10 확인이다.
# 60선·20선은 2026-12-28 검증 통과로 롱·숏 둘 다 실전 후보이고,
# 200선은 롱만 실전 후보이다 (아래 BREAKOUT_PULLBACK_LIVE 참고).
ARROW_PULLBACK_LINES = {200: 20, 60: 20, 20: 10}


def _rolling_window_ema(closes, period, window=ARROW_EMA_WINDOW):
    """봉마다 최근 window봉 창으로 계산한 EMA (기존 ema_series와 동일 값).

    각 봉 t의 값은 ema_series(closes[t-window+1:t+1], period)[-1]과 같다.
    창을 한 칸 밀 때 생기는 차이를 보정해 O(n)으로 계산한다:
    새 창 EMA = k*종가 + (1-k)*옛 창 EMA
               + (1-k)**window * (새 창 첫 종가 - 옛 창 첫 종가).
    window봉이 쌓이기 전 구간은 None이다.
    """
    n = len(closes)
    out = [None] * n
    if n < window:
        return out
    k = 2 / (period + 1)
    r = 1 - k
    e = ema_series(closes[:window], period)[-1]
    out[window - 1] = e
    corr = r ** window
    for t in range(window, n):
        s = t - window  # 옛 창의 첫 봉
        e = k * closes[t] + r * e + corr * (closes[s + 1] - closes[s])
        out[t] = e
    return out


def arrow_trend_strength(candles, idx, direction):
    """확인 봉 idx의 추세강도 (기존 trend 부분 30점 만점 공식 그대로).

    최근 500봉 창을 build_metrics/score_side에 그대로 넣어 trend만 읽는다.
    상대강도·펀딩 등 trend와 무관한 입력은 0으로 둔다 (trend 계산에
    들어가지 않음). 반환값은 카드에 보이는 소수 1자리 trend다.
    """
    window = candles[idx - ARROW_EMA_WINDOW + 1:idx + 1]
    if len(window) < ARROW_EMA_WINDOW:
        return None
    close = candles[idx]["close"]
    m = build_metrics({
        "symbol": "ARROW", "price": close, "change24h": 0, "change7d": 0,
        "turnover": 0, "spreadPct": 0, "funding": 0, "oiChg": 0,
        "c4h": window, "c1d": [], "vwap": close, "btcChange24h": 0})
    if not m:
        return None
    return score_side(m, direction, 50)["trend"]


def arrow_signals(candles, period_start=None, period_end=None,
                  base_period=200, short_period=20):
    """돌파 확인 봉 목록과 제외 카운터 (눌림 재진입 셋업).

    base_period/short_period 기본값은 200/20이다. 60선·20선 돌파
    눌림은 기준선만 바꿔
    같은 구조를 재사용한다 (60선: EMA60 돌파 + EMA20 확인,
    20선: EMA20 돌파 + EMA10 확인). 아래 e200/e20 변수는 각각
    기준선/확인선 EMA를 뜻한다.

    period_start/period_end(ms)가 있으면 확인 봉 j가 그 기간 안에 마감한
    신호만 낸다 (셋업 i는 기간 시작 최대 3봉 전부터 인정). 기간이 없으면
    워밍업 510봉 이후 전부 낸다. 신호에는 계획 손절폭 검사 결과(widthOk)가
    들어 있으며, 폭 범위 밖 신호도 목록에 남겨 제외 수를 셀 수 있게 한다.
    """
    n = len(candles)
    closes = [c["close"] for c in candles]
    e20 = _rolling_window_ema(closes, short_period)
    e200 = _rolling_window_ema(closes, base_period)
    atr_s = atr_series(candles)
    if period_start is None:
        first_emit = ARROW_WARMUP_BARS
    else:
        first_emit = next(
            (i for i, c in enumerate(candles) if c["start"] >= period_start),
            n)
        first_emit = max(first_emit, ARROW_WARMUP_BARS)
    start_iter = max(ARROW_EMA_WINDOW, first_emit - ARROW_CONFIRM_BARS)
    signals = []
    counters = {"setupCount": 0, "confirmedCount": 0, "trendExcluded": 0,
                "nextOpenExcluded": 0}
    pending = {1: None, -1: None}

    def in_period(t):
        if t < first_emit:
            return False
        if period_end is not None and candles[t]["start"] + BAR_4H_MS > period_end:
            return False
        return True

    def _eps(t):
        # 롤링 EMA의 부동소수점 오차(가격 대비 1e-15 수준)가 경계 비교를
        # 뒤집지 않게 하는 최소 허용오차. 틱 크기보다 훨씬 작다.
        return 1e-9 * max(1.0, abs(e200[t] or 0))

    def confirmed(t, direction, setup_idx):
        if e20[t] is None or e200[t] is None or e20[t - 1] is None \
                or e200[t - 1] is None:
            return False
        if direction * (closes[t] - e200[t]) <= _eps(t):
            return False
        if t == setup_idx and direction * (e20[t] - e200[t]) > _eps(t):
            return True
        return (direction * (e20[t - 1] - e200[t - 1]) <= _eps(t - 1)
                and direction * (e20[t] - e200[t]) > _eps(t))

    def emit(t, direction, setup_idx):
        if not in_period(t):
            return
        counters["confirmedCount"] += 1
        trend = arrow_trend_strength(candles, t, direction)
        atr_val = atr_s[t]
        if trend is None or trend < ARROW_TREND_MIN or not atr_val:
            counters["trendExcluded"] += 1
            return
        stop = e200[t] - direction * ARROW_STOP_ATR * atr_val
        planned = closes[t]
        width_atr = direction * (planned - stop) / atr_val
        signals.append({
            "idx": t, "dir": direction, "setupIdx": setup_idx,
            "trend": trend, "stop": stop, "plannedEntry": planned,
            "atrVal": atr_val, "widthAtr": width_atr,
            "widthOk": ARROW_MIN_WIDTH_ATR <= width_atr <= ARROW_MAX_WIDTH_ATR,
            "ema20": e20[t], "ema200": e200[t],
            "basePeriod": base_period, "shortPeriod": short_period,
        })

    for t in range(start_iter, n):
        if period_end is not None and candles[t]["start"] >= period_end:
            break
        for direction in (1, -1):
            setup_idx = pending[direction]
            if setup_idx is not None and t > setup_idx + ARROW_CONFIRM_BARS:
                pending[direction] = None
                setup_idx = None
            if setup_idx is not None:
                if confirmed(t, direction, setup_idx):
                    pending[direction] = None
                    emit(t, direction, setup_idx)
                continue
            # 셋업 시작: 종가가 EMA200을 방향 쪽으로 처음 넘어 마감
            if e200[t] is None or e200[t - 1] is None:
                continue
            if not (direction * (closes[t - 1] - e200[t - 1]) <= _eps(t - 1)
                    and direction * (closes[t] - e200[t]) > _eps(t)):
                continue
            # 다음 봉 시가도 EMA200 방향 쪽이어야 셋업이 살아난다
            if t + 1 >= n or direction * (candles[t + 1]["open"] - e200[t]) <= _eps(t):
                if in_period(t):
                    counters["nextOpenExcluded"] += 1
                continue
            if in_period(t):
                counters["setupCount"] += 1
            if confirmed(t, direction, t):
                emit(t, direction, t)
            else:
                pending[direction] = t
    return {"signals": signals, **counters}


def arrow_pullback_signals(candles, period_start=None, period_end=None,
                           base_period=200, short_period=20):
    """화살표 눌림 재진입 신호 목록과 셋업/눌림/확인/제외 카운터.

    돌파 확인 봉 j(EMA20 돌파 + 추세강도 15/30 이상)를
    그대로 셋업으로 쓴다. 돌파 직후 추격하지 않고 눌림 뒤 재진입만 본다.
    롱: j 뒤 12봉 안에 저가가 EMA20+0.5×ATR 이하로 내려오는 눌림
    터치가 있어야 하고, 그 사이 종가가 EMA200 아래(반대편)로 마감하면
    셋업 무효/소모다. 터치 봉 다음 봉부터 j 뒤 18봉 안에 종가>EMA20,
    종가>직전 봉 고가, 양봉인 재개 확인 봉 k가 나오면 신호다 (터치 봉
    자체는 확인 봉이 될 수 없다). 숏은 전부 반대다. 셋업 1개는 1회만
    소모된다 (무효·눌림 없음·재개 없음으로 끝나도 다시 쓰지 않는다).
    손절은 눌림 구간(터치 봉~확인 봉) 극값 바깥 0.5×ATR(확인 봉 ATR),
    계획 진입가는 k 종가이고 계획 손절폭 0.5~2.5×ATR 밖 신호는 목록에
    남겨(widthOk=False) 제외 수를 셀 수 있게 한다. 진입은 k 다음 봉
    시가, 청산은 기존 simulate_trade 재사용 (1R 절반 + 2R 나머지,
    최대 42봉, 같은 봉 손절 우선, 수수료·슬리피지·펀딩 포함).
    기간이 있으면 화살표 확인 봉 j와 재개 확인 봉 k가 모두 기간 안에
    마감한 신호만 낸다.
    base_period/short_period 기본값(200/20)은 기존 규칙 그대로다.
    60선(EMA60 기준·EMA20 확인)과 20선(EMA20 기준·EMA10 확인)은
    같은 구조로, 눌림 터치·재개 확인은 확인선, 무효 판정은 기준선
    반대 마감으로 본다. 아래 e20/e200은 확인선/기준선 EMA다.
    실전 후보: 200선은 롱만, 60선·20선은 롱·숏 둘 다
    (2026-12-28 검증: 60선 566건 +0.099R 롱 +0.143R 숏 +0.073R,
    20선 904건 +0.067R 롱 +0.064R 숏 +0.069R).
    """
    base = arrow_signals(candles, period_start, period_end,
                         base_period=base_period,
                         short_period=short_period)
    n = len(candles)
    closes = [c["close"] for c in candles]
    e20 = _rolling_window_ema(closes, short_period)
    e200 = _rolling_window_ema(closes, base_period)
    atr_s = atr_series(candles)
    counters = {
        "setupCount": base["setupCount"],
        "confirmedCount": base["confirmedCount"],
        "trendExcluded": base["trendExcluded"],
        "pullbackCount": 0, "resumeConfirmedCount": 0,
        "invalidatedCount": 0, "noPullbackCount": 0, "noResumeCount": 0,
    }
    signals = []
    for sig in base["signals"]:
        j = sig["idx"]
        direction = sig["dir"]
        touch_idx = None
        extreme = None
        outcome = None
        last_t = min(j + ARROW_PULLBACK_RESUME_BARS, n - 1)
        for t in range(j + 1, last_t + 1):
            if period_end is not None and candles[t]["start"] + BAR_4H_MS > period_end:
                break
            if e20[t] is None or e200[t] is None or not atr_s[t]:
                continue
            eps = 1e-9 * max(1.0, abs(e200[t]))
            # EMA200 반대편 마감이면 눌림 전이든 후든 셋업 무효/소모
            if direction * (closes[t] - e200[t]) <= eps:
                counters["invalidatedCount"] += 1
                outcome = "invalidated"
                break
            bar = candles[t]
            if touch_idx is None:
                if t <= j + ARROW_PULLBACK_TOUCH_BARS:
                    touched = (
                        bar["low"] <= e20[t] + ARROW_PULLBACK_TOUCH_ATR * atr_s[t]
                        if direction == 1 else
                        bar["high"] >= e20[t] - ARROW_PULLBACK_TOUCH_ATR * atr_s[t])
                    if touched:
                        touch_idx = t
                        extreme = bar["low"] if direction == 1 else bar["high"]
                        counters["pullbackCount"] += 1
                        continue  # 확인은 터치 이후 봉에서만
                if t >= j + ARROW_PULLBACK_TOUCH_BARS and touch_idx is None:
                    counters["noPullbackCount"] += 1
                    outcome = "noPullback"
                    break
                continue
            # 눌림 구간 극값 갱신 (터치 봉~확인 봉 포함)
            extreme = (min(extreme, bar["low"]) if direction == 1
                       else max(extreme, bar["high"]))
            prev = candles[t - 1]
            resumed = (
                closes[t] > e20[t] and closes[t] > prev["high"]
                and closes[t] > bar["open"] if direction == 1 else
                closes[t] < e20[t] and closes[t] < prev["low"]
                and closes[t] < bar["open"])
            if not resumed:
                continue
            atr_val = atr_s[t]
            stop = extreme - direction * ARROW_PULLBACK_STOP_ATR * atr_val
            planned = closes[t]
            width_atr = direction * (planned - stop) / atr_val
            counters["resumeConfirmedCount"] += 1
            signals.append({
                "idx": t, "dir": direction, "setupIdx": sig["setupIdx"],
                "arrowIdx": j, "touchIdx": touch_idx,
                "trend": sig["trend"], "stop": stop,
                "plannedEntry": planned, "atrVal": atr_val,
                "widthAtr": width_atr,
                "widthOk": ARROW_MIN_WIDTH_ATR <= width_atr <= ARROW_MAX_WIDTH_ATR,
                "ema20": e20[t], "ema200": e200[t],
                "basePeriod": base_period, "shortPeriod": short_period,
                "pullbackExtreme": extreme,
            })
            outcome = "confirmed"
            break
        if outcome is None:
            # 18봉 안에 재개 확인이 없거나 데이터/기간이 먼저 끝난 경우
            if touch_idx is None:
                counters["noPullbackCount"] += 1
            else:
                counters["noResumeCount"] += 1
    signals.sort(key=lambda x: (x["idx"], x["dir"]))
    return {"signals": signals, **counters}


# 돌파 눌림 실전 후보 (2026-12-28 검증 통과):
#  - 200선 화살표 눌림: 전체 232건 +0.068R, 롱 96건 +0.198R
#    PF 1.47, 숏 136건 -0.024R로 약해 롱만 표시·기록한다.
#  - 60선돌파후 눌림: 566건 +0.099R, 롱 +0.143R·숏 +0.073R로
#    롱·숏 둘 다 표시·기록한다.
#  - 20선돌파후 눌림: 904건 +0.067R, 롱 +0.064R·숏 +0.069R로
#    롱·숏 둘 다 표시·기록한다.
# 탐지는 백테스트와 같은 arrow_pullback_signals를 그대로 재사용하고,
# 재개 확인 봉 k가 마지막 마감 4시간봉인 신호만 실전 후보로 낸다
# (오래된 신호를 계속 띄우지 않음). 계획 손절폭 0.5~2.5×ATR 밖
# (widthOk=False)도 제외한다. 오늘의 1등에는 넣지 않는다.
ARROW_PULLBACK_LIVE_BARS = 560  # 워밍업 510 + 확인 봉까지 최대 18봉 여유
BREAKOUT_PULLBACK_LIVE = {
    200: {"mode": "arrow_pullback", "badge": "화살표 눌림",
          "dirs": (1,), "backtestR": 0.198, "trades": 96},
    60: {"mode": "arrow_pullback60", "badge": "60선돌파후 눌림",
         "dirs": (1, -1), "backtestR": 0.099, "trades": 566},
    20: {"mode": "arrow_pullback20", "badge": "20선돌파후 눌림",
         "dirs": (1, -1), "backtestR": 0.067, "trades": 904},
}


def breakout_pullback_live_candidates(candles, base_period):
    """실전용 돌파 눌림 후보 목록 (방향별 최대 1개).

    candles는 마감 4시간봉 목록이다. 재개 확인 봉이 마지막 봉이고
    손절폭이 규칙 범위 안인 신호만 인정한다. 200선은 롱만,
    60선·20선은 롱·숏 둘 다 인정한다. 같은 봉·같은 방향에서
    신호가 여럿이면 백테스트에서 먼저 진입했을 가장 이른 확인 봉
    셋업을 고른다.
    """
    meta = BREAKOUT_PULLBACK_LIVE.get(base_period)
    if not candles or meta is None:
        return []
    short_period = ARROW_PULLBACK_LINES[base_period]
    last_idx = len(candles) - 1
    found = arrow_pullback_signals(
        candles, base_period=base_period, short_period=short_period)
    out = []
    for direction in meta["dirs"]:
        live = [sig for sig in found["signals"]
                if sig["dir"] == direction and sig["idx"] == last_idx
                and sig["widthOk"]]
        if not live:
            continue
        sig = min(live, key=lambda x: x["arrowIdx"])
        entry = sig["plannedEntry"]
        stop = sig["stop"]
        risk = abs(entry - stop)
        if risk <= 0 or direction * (entry - stop) <= 0:
            continue
        out.append({
            "mode": meta["mode"], "badge": meta["badge"],
            "basePeriod": base_period, "shortPeriod": short_period,
            "dir": direction, "status": "confirmed", "idx": sig["idx"],
            "arrowIdx": sig["arrowIdx"], "touchIdx": sig["touchIdx"],
            "touchBarsAgo": sig["idx"] - sig["touchIdx"],
            "signalTime": candles[sig["idx"]]["start"],
            "touchTime": candles[sig["touchIdx"]]["start"],
            "arrowTime": candles[sig["arrowIdx"]]["start"],
            "trend": sig["trend"], "emaShort": sig["ema20"],
            "emaBase": sig["ema200"],
            # 기존 200선 카드 호환용 별칭
            "ema20": sig["ema20"], "ema200": sig["ema200"],
            "atr": sig["atrVal"], "extreme": sig["pullbackExtreme"],
            "stop": stop, "entry": entry, "entryRef": entry,
            "tp1": entry + direction * risk,
            "tp2": entry + direction * 2 * risk,
            "riskPct": round2(risk / entry * 100) if entry > 0 else None,
            "stopWidthAtr": round2(sig["widthAtr"]),
        })
    return out


def _settled_funding(symbol, bar_close_ms):
    """마감시각 이전 마지막 정산 펀딩. 예정 요율(ticker)은 실시간이라 안 쓴다."""
    pts = funding_history(symbol, bar_close_ms - DAY_MS, bar_close_ms)
    pts = [x for x in pts if x["ts"] <= bar_close_ms]
    return pts[-1]["rate"] if pts else 0.0


def _oi_change_asof(symbol, bar_close_ms):
    """백테스트와 동일: 마감시각 이전 일봉 OI 최근 두 점의 변화."""
    pts = [x for x in oi_daily_history(symbol, bar_close_ms - 3 * DAY_MS, bar_close_ms)
           if x["ts"] <= bar_close_ms]
    if len(pts) >= 2:
        cur, prev = pts[-1], pts[-2]
        if prev["oi"] > 0 and cur["ts"] - prev["ts"] <= 36 * 3600_000:
            return cur["oi"] / prev["oi"] - 1
    return None


# ---------- 시장 종합 분석 (표시 전용, 점수·1등 선정 무변경) ----------
# BTC 방향·도미넌스·토탈 시총·거래량·알트 상승 비율·공포탐욕·변동성을
# 종합해 맨 위에 오늘 흐름(롱/숏/쉬는 날)을 강조 표시한다. 외부 데이터
# (CoinGecko global, Alternative.me 공포탐욕)를 못 가져오면 그 항목만
# 빼고 표시하며, 스캔 자체는 실패시키지 않는다. 공포탐욕·도미넌스는
# 검증된 진입 규칙이 아니라 시장 분위기 참고 표시다.

def _fetch_json_url(url, timeout=8):
    req = urllib.request.Request(
        url,
        headers={"User-Agent": "Mozilla/5.0 (bybit-scanner-python)",
                 "Accept": "application/json"},
    )
    with urllib.request.urlopen(req, timeout=timeout) as res:
        return json.loads(res.read().decode("utf-8", "replace"))


def fetch_market_external():
    """CoinGecko global + 공포탐욕. 실패한 쪽은 None (항목만 빠짐)."""
    out = {"global": None, "fearGreed": None}

    def _global():
        try:
            data = _fetch_json_url("https://api.coingecko.com/api/v3/global")
            d = data.get("data") or {}
            total_cap = (d.get("total_market_cap") or {}).get("usd")
            total_vol = (d.get("total_volume") or {}).get("usd")
            dom = (d.get("market_cap_percentage") or {}).get("btc")
            change = d.get("market_cap_change_percentage_24h_usd")
            if total_cap is None and dom is None:
                return None
            return {
                "totalMarketCapUsd": float(total_cap) if total_cap else None,
                "totalVolumeUsd": float(total_vol) if total_vol else None,
                "dominancePct": float(dom) if dom is not None else None,
                "totalChange24h": float(change) if change is not None else None,
            }
        except Exception:
            return None

    def _fng():
        try:
            data = _fetch_json_url("https://api.alternative.me/fng/?limit=1")
            rows = data.get("data") or []
            if not rows:
                return None
            return {"value": int(float(rows[0]["value"])),
                    "classification": rows[0].get("value_classification") or ""}
        except Exception:
            return None

    with ThreadPoolExecutor(max_workers=2) as ex:
        f_g = ex.submit(_global)
        f_f = ex.submit(_fng)
        out["global"] = f_g.result()
        out["fearGreed"] = f_f.result()
    return out


def _fear_greed_label(value):
    if value <= 24:
        return "극단적 공포"
    if value <= 44:
        return "공포"
    if value <= 55:
        return "중립"
    if value <= 74:
        return "탐욕"
    return "극단적 탐욕"


def build_market_summary(rows, btc_regime, btc_change_pct, external):
    """rows/btc는 스캔 결과, external은 fetch_market_external() 결과.

    방향 점수 규칙은 폰 Space와 동일하게 맞춘다 (표시 전용).
    """
    external = external or {}
    glob = external.get("global") or {}
    fng = external.get("fearGreed") or {}

    alt_rows = [r for r in rows if r.get("symbol") != "BTCUSDT"]
    alt_up_ratio = None
    if alt_rows:
        up = sum(1 for r in alt_rows if (r.get("change24h") or 0) > 0)
        alt_up_ratio = round1(up / len(alt_rows) * 100)
    atrs = sorted(r["atrPct"] for r in rows if r.get("atrPct") is not None)
    median_atr = None
    if atrs:
        mid = len(atrs) // 2
        median_atr = round2(atrs[mid] if len(atrs) % 2
                             else (atrs[mid - 1] + atrs[mid]) / 2)
    if median_atr is None:
        vol_label = None
    elif median_atr < 1.2:
        vol_label = "낮음"
    elif median_atr < 2.2:
        vol_label = "보통"
    elif median_atr < 3.5:
        vol_label = "높음"
    else:
        vol_label = "매우 높음"

    dominance = glob.get("dominancePct")
    total_change = glob.get("totalChange24h")
    dominance_delta = None
    if (dominance is not None and total_change is not None
            and btc_change_pct is not None and (1 + btc_change_pct / 100) > 0):
        prior = dominance * (1 + total_change / 100) / (1 + btc_change_pct / 100)
        dominance_delta = round2(dominance - prior)

    total_volume = glob.get("totalVolumeUsd")
    volume_source = "global" if total_volume else None
    if not total_volume and rows:
        total_volume = sum(r.get("turnover24h") or 0 for r in rows) or None
        volume_source = "scan" if total_volume else None

    score = 0.0
    kind = (btc_regime or {}).get("kind")
    if kind == "up":
        score += 2
    elif kind == "down":
        score -= 2
    if btc_change_pct is not None:
        if btc_change_pct > 1:
            score += 1
        elif btc_change_pct < -1:
            score -= 1
    if total_change is not None:
        if total_change > 0.3:
            score += 1
        elif total_change < -0.3:
            score -= 1
    if alt_up_ratio is not None:
        if alt_up_ratio >= 60:
            score += 2
        elif alt_up_ratio >= 55:
            score += 1
        elif alt_up_ratio <= 40:
            score -= 2
        elif alt_up_ratio <= 45:
            score -= 1
    fg_value = fng.get("value")
    if fg_value is not None:
        if 55 <= fg_value <= 74:
            score += 0.5
        elif 26 <= fg_value <= 44:
            score -= 0.5
    if dominance_delta is not None and total_change is not None:
        if dominance_delta <= -0.2 and total_change > 0:
            score += 1  # 토탈 상승 + 도미넌스 하락 = 알트로 돈 유입
        elif dominance_delta >= 0.2 and total_change < 0:
            score -= 1  # 토탈 하락 + 도미넌스 상승 = 위험회피

    if score >= 3:
        direction, dir_label = "long", "롱 우세"
    elif score >= 1.5:
        direction, dir_label = "weakLong", "약한 롱 우세"
    elif score <= -3:
        direction, dir_label = "short", "숏 우세"
    elif score <= -1.5:
        direction, dir_label = "weakShort", "약한 숏 우세"
    else:
        direction, dir_label = "mixed", "방향 혼조"

    extreme_sentiment = fg_value is not None and (fg_value <= 20 or fg_value >= 80)
    rest = (vol_label == "매우 높음"
            or (vol_label == "높음" and extreme_sentiment)
            or direction == "mixed")
    if rest:
        verdict = "rest"
        headline = "오늘 시장: 쉬는 날"
        if vol_label == "매우 높음":
            reason = "변동성이 매우 커서"
        elif vol_label == "높음" and extreme_sentiment:
            reason = "변동성이 크고 심리도 극단이라"
        else:
            reason = "방향이 한쪽으로 모이지 않아"
        conclusion = (f"결론: {reason} 오늘은 무리하지 말고 쉬는 쪽이 좋아요."
                      + (f" 방향만 보면 {dir_label} 쪽이에요."
                         if direction != "mixed" else ""))
    elif direction in ("long", "weakLong"):
        verdict = "long"
        headline = f"오늘 시장: {dir_label}"
        conclusion = "결론: 알트 롱 후보 위주로 보세요. 무리한 추격은 주의하세요."
    else:
        verdict = "short"
        headline = f"오늘 시장: {dir_label}"
        conclusion = "결론: 알트 숏 후보 위주로 보세요. 반등 추격은 주의하세요."

    sources = ["바이비트 스캔"]
    if glob:
        sources.append("CoinGecko")
    if fng:
        sources.append("Alternative.me")
    return {
        "verdict": verdict,
        "direction": direction,
        "headline": headline,
        "conclusion": conclusion,
        "score": round1(score),
        "btcKind": kind,
        "btcChange24h": btc_change_pct,
        "dominancePct": round2(dominance) if dominance is not None else None,
        "dominanceDeltaPp": dominance_delta,
        "totalMarketCapUsd": glob.get("totalMarketCapUsd"),
        "totalChange24h": round2(total_change) if total_change is not None else None,
        "totalVolumeUsd": total_volume,
        "volumeSource": volume_source,
        "altUpRatio": alt_up_ratio,
        "altCount": len(alt_rows),
        "fearGreed": fg_value,
        "fearGreedLabel": _fear_greed_label(fg_value) if fg_value is not None else None,
        "volatilityLabel": vol_label,
        "medianAtrPct": median_atr,
        "sources": sources,
    }


RS_REFERENCE_TOP_N = 30  # 상대강도 백분위 기준집합: 거래대금 상위 30종목


def rs_percentiles(metrics_list, reference_symbols):
    """상대강도 백분위: 거래대금 상위 30종목을 기준집합으로 삼는다.

    전 종목은 그 분포에 끼워 넣어 순위를 매긴다 (기준집합보다 강하면
    100, 약하면 0에 가깝다). 실시간도 같은 기준집합을 쓴다.
    백테스트는 기존 상위 N종목 집합 안에서 매긴다 (기본 30).
    """
    ref = sorted(m["rsRaw"] for m in metrics_list
                 if m["symbol"] in reference_symbols)
    if not ref:
        ref = sorted(m["rsRaw"] for m in metrics_list)
    out = {}
    for m in metrics_list:
        if len(ref) <= 1:
            out[m["symbol"]] = 50
        else:
            rank = bisect.bisect_left(ref, m["rsRaw"])
            out[m["symbol"]] = clamp(rank / (len(ref) - 1) * 100, 0, 100)
    return out


def run_scan(on_progress):
    # 스캔 버튼을 누를 때마다 매번 새로 조회한다 (같은 4시간 마감 구간이어도
    # 저장해 둔 옛 결과를 돌려주지 않는다). 진입 후보·오늘의 1등·가상
    # 기록은 스캔 누른 순간의 실시간 조건(현재가 임시봉 점수)으로 정하고,
    # 마감봉 점수는 작은 참고로만 붙인다 (2026-12-31 실시간 본선).
    # BTC 방향은 선정에 넣지 않고 카드 굵은 참고 줄로만 표시한다.
    bar_close_ms = (now_ms() // BAR_4H_MS) * BAR_4H_MS
    return _run_scan_fresh(on_progress, bar_close_ms)


def _run_scan_fresh(on_progress, bar_close_ms):
    # 시장 종합 분석용 외부 데이터는 스캔과 병렬로 받는다 (실패해도
    # 그 항목만 빠지고 스캔은 계속된다).
    _market_pool = ThreadPoolExecutor(max_workers=1)
    _market_future = _market_pool.submit(fetch_market_external)
    universe = fetch_coin_universe(on_progress)
    candidates = universe["passed"]
    btc_change = None  # 마감봉으로 아래에서 계산 (실시간 등락률 금지)

    on_progress("BTC 시장 국면 판정 중… (4h·일봉 마감봉)")
    btc_regime = None
    try:
        # 배너 미니 차트(일봉 60일·4h 80봉, EMA200 워밍업)용으로 500봉까지
        # 받되, 국면 판정은 예전과 같은 최근 160봉만 넣어 판정 결과가
        # 바뀌지 않게 한다. 차트는 종목 카드와 같은 mini_chart_data 재사용.
        with ThreadPoolExecutor(max_workers=2) as ex:
            f4 = ex.submit(klines, "BTCUSDT", "240", 500, BAR_4H_MS)
            f1 = ex.submit(klines, "BTCUSDT", "D", 500, DAY_MS)
            btc4h, btc1d = f4.result(), f1.result()
        last_close = btc4h[-1]["close"] if btc4h else 0
        if len(btc4h) >= 7 and btc4h[-7]["close"]:
            btc_change = last_close / btc4h[-7]["close"] - 1
        btc_regime = judge_btc_regime(
            btc4h[-160:], btc1d[-160:],
            last_close,
            None if btc_change is None else round2(btc_change * 100),
        )
        if btc_regime is not None:
            # 비트 현재가·24시간 변화는 티커 기준 실시간 값으로 채워
            # 카드 '비트 방향 참고' 굵은 줄에 쓴다 (선정에는 안 넣음).
            # 티커를 못 구하면 None이라 화면이 마감 기준 대체 표기를 한다.
            btc_regime["livePrice"] = universe.get("btcPrice")
            _btc_live_chg = universe.get("btcChange24h")
            btc_regime["liveChange24hPct"] = (
                round2(_btc_live_chg * 100)
                if _btc_live_chg is not None else None)
            btc_regime["chart"] = mini_chart_data(btc4h)
            btc_regime["chart1d"] = mini_chart_data(btc1d, bars=60, sig=5)
    except Exception:
        btc_regime = None

    done = [0]
    done_lock = threading.Lock()
    on_progress(f"필터 통과 코인 {len(candidates)}종목 전부 정밀 스캔 중… 0/{len(candidates)}")

    def work(cand):
        t = cand["ticker"]
        try:
            for attempt in range(2):
                try:
                    with ThreadPoolExecutor(max_workers=4) as ex:
                        f_c4h = ex.submit(klines_with_current, t["symbol"], "240", ARROW_PULLBACK_LIVE_BARS, BAR_4H_MS)
                        f_c1d = ex.submit(klines, t["symbol"], "D", 500, DAY_MS)
                        f_oi = ex.submit(_oi_change_asof, t["symbol"], bar_close_ms)
                        f_fund = ex.submit(_settled_funding, t["symbol"], bar_close_ms)
                        (c4h_all, current_candle), c1d, oi_chg, funding = (
                            f_c4h.result(), f_c1d.result(),
                            f_oi.result(), f_fund.result())
                    # 돌파 눌림 실전 탐지는 워밍업 510봉이 필요해
                    # 560봉을 받되, 기존 점수·차트·패턴 입력은 예전과
                    # 같은 최근 500봉(c4h)만 써서 결과가 바뀌지 않게 한다.
                    c4h = c4h_all[-500:]
                    # 점수 metrics 입력은 4h 최근 500봉으로 차트 EMA와
                    # 통일한다 (EMA200이 차트와 같은 값). 예전 220봉
                    # 기준보다 점수가 바뀔 수 있어 옛 백테스트 수치는
                    # 재검증이 필요하다.
                    # 일봉은 차트 EMA200용으로 500봉까지 받되, 추세
                    # 점수는 예전과 같은 최근 160봉만 써서 결과가
                    # 바뀌지 않게 한다. 일봉 차트도 전체 500봉으로
                    # EMA200까지 계산한다 (표시는 최근 60일).
                    c1d_recent = c1d[-160:]
                    # 점수 입력은 전부 마지막 마감 4h봉 기준 (백테스트와 동일).
                    # 실시간 현재가·24h등락·예정펀딩을 쓰면 같은 구간 안에서도
                    # 점수와 오늘의 1등이 바뀐다 (2026-12-27 RIVER 사례).
                    price = c4h[-1]["close"] if c4h else 0
                    change24h = (price / c4h[-7]["close"] - 1
                                 if len(c4h) >= 7 and c4h[-7]["close"] else 0)
                    change7d = (price / c4h[-43]["close"] - 1
                                if len(c4h) >= 43 and c4h[-43]["close"] else None)
                    turnover_closed = sum(c["volume"] * c["close"] for c in c4h[-6:])
                    vwap_price = vwap_of(c4h[-6:], price)
                    metrics = build_metrics({
                        "symbol": t["symbol"], "price": price,
                        "change24h": change24h,
                        "change7d": change7d,
                        "turnover": turnover_closed,
                        "spreadPct": cand["spreadPct"],
                        "funding": funding,
                        "fundingIntervalMin": cand.get("fundingIntervalMin") or 480,
                        "oiChg": oi_chg, "c4h": c4h[-500:],
                        "c1d": c1d_recent,
                        "vwap": vwap_price,
                        "btcChange24h": btc_change,
                    })
                    if metrics is None:
                        return None
                    # 돌파 눌림 실전 후보: 200선 롱만, 60선·20선은
                    # 롱·숏 둘 다 (오래된 신호·손절폭 범위 밖 제외).
                    # 눌림목 재진입·구조전환은 삭제된 매매법이라
                    # 스캔에서 계산하지 않는다.
                    breakout_pullbacks = (
                        breakout_pullback_live_candidates(c4h_all, 200)
                        + breakout_pullback_live_candidates(c4h_all, 60)
                        + breakout_pullback_live_candidates(c4h_all, 20))
                    # 캔들 패턴: 마지막 마감 4h봉 기준 탐지 (배지 표시와
                    # 오늘의 1등 동률 우선순위 전용, 점수에는 안 들어감).
                    patterns = candle_patterns(c4h)
                    # 실시간 가격: 진행 중 봉 종가가 있으면 그걸 쓰고
                    # (티커보다 신선), 없으면 티커 lastPrice를 쓴다.
                    # 이 가격이 실시간 점수·진입 후보·1등·기록의 기준이다.
                    live_price = None
                    if current_candle and current_candle.get("close"):
                        live_price = float(current_candle["close"]) or None
                    if not live_price:
                        try:
                            live_price = float(t.get("lastPrice") or 0) or None
                        except (TypeError, ValueError):
                            live_price = None
                    live_metrics = None
                    # 실시간 임시봉 거래량: 진행 중 봉 실제 거래량을
                    # 경과시간 비율로 환산 (상한 직전봉 3배). 못 구하면
                    # 직전봉 값을 쓰고 화면에 환산 표시를 남긴다.
                    current_volume = (current_candle["volume"]
                                      if current_candle else None)
                    temp = live_temp_candle(c4h[-500:], live_price,
                                            current_volume=current_volume)
                    if temp is not None:
                        # 24h/7d 변화만 현재가 기준으로 바꾸고, VWAP
                        # 가격·펀딩·OI·BTC 변화(국면)는 마감 기준 유지.
                        live_metrics = build_metrics({
                            "symbol": t["symbol"], "price": live_price,
                            "change24h": (live_price / c4h[-7]["close"] - 1
                                          if len(c4h) >= 7 and c4h[-7]["close"]
                                          else 0),
                            "change7d": (live_price / c4h[-43]["close"] - 1
                                         if len(c4h) >= 43 and c4h[-43]["close"]
                                         else None),
                            "turnover": turnover_closed,
                            "spreadPct": cand["spreadPct"],
                            "funding": funding,
                            "fundingIntervalMin": cand.get("fundingIntervalMin") or 480,
                            # 임시봉 포함 마지막 500봉 (EMA 차트와 통일)
                            "oiChg": oi_chg, "c4h": c4h[-499:] + [temp],
                            "c1d": c1d_recent,
                            "vwap": vwap_price,
                            "btcChange24h": btc_change,
                        })
                    return {"liveVolumeEstimated": bool(
                                temp and temp.get("volumeEstimated")),
                            "metrics": metrics,
                            "breakoutPullbacks": breakout_pullbacks,
                            "patterns": patterns,
                            "livePrice": live_price,
                            "liveMetrics": live_metrics,
                            "chart": mini_chart_data(c4h),
                            "chart1d": mini_chart_data(c1d, bars=60, sig=5),
                            "turnover": turnover_closed}
                except Exception:
                    if attempt >= 1:
                        raise
                    time.sleep(1)
        except Exception:
            return None
        finally:
            with done_lock:
                done[0] += 1
                on_progress(f"필터 통과 코인 {len(candidates)}종목 전부 정밀 스캔 중… {done[0]}/{len(candidates)}")

    with ThreadPoolExecutor(max_workers=10) as ex:
        scanned = list(ex.map(work, candidates))
    valid = [x["metrics"] for x in scanned if x is not None]
    if not valid:
        raise ScanError(
            "티커는 받았지만 종목별 캔들 데이터를 가져오지 못했습니다. 잠시 뒤 다시 스캔하세요.",
            f"candidates {len(candidates)}, valid 0",
        )
    # 상대강도 백분위 기준집합은 거래대금 상위 30종목 (candidates는
    # 거래대금순). 전 종목은 그 분포에 끼워 순위를 매긴다.
    reference_symbols = {c["ticker"]["symbol"]
                         for c in candidates[:RS_REFERENCE_TOP_N]}
    rs_pct = rs_percentiles(valid, reference_symbols)

    # 실시간 상대강도도 같은 상위 30종목 기준집합으로 매긴다.
    # 실시간 점수가 진입 후보·오늘의 1등·가상 기록의 본선 기준이다.
    live_valid = [x["liveMetrics"] for x in scanned
                  if x is not None and x.get("liveMetrics") is not None]
    live_rs_pct = rs_percentiles(live_valid, reference_symbols)
    live_metrics_by_symbol = {m["symbol"]: m for m in live_valid}

    chart_by_symbol = {x["metrics"]["symbol"]: (x.get("chart"), x.get("chart1d"))
                       for x in scanned if x is not None}
    live_by_symbol = {x["metrics"]["symbol"]: x.get("livePrice")
                      for x in scanned if x is not None}
    patterns_by_symbol = {x["metrics"]["symbol"]: x.get("patterns")
                          for x in scanned if x is not None}
    live_vol_by_symbol = {x["metrics"]["symbol"]: x.get("liveVolumeEstimated")
                          for x in scanned if x is not None}
    rows = []
    for m in valid:
        pct = rs_pct.get(m["symbol"], 50)
        # 실시간 본선: 방향별 실시간 점수·손절·익절·후보 여부.
        # 카드 주 점수·진입가·손절·1R/2R·수량은 이 실시간 값 기준이고,
        # BTC 방향은 후보 조건에 넣지 않는다.
        live = None
        lm = live_metrics_by_symbol.get(m["symbol"])
        if lm is not None:
            lpct = live_rs_pct.get(m["symbol"], 50)
            live = {}
            for dir_name, direction in (("long", 1), ("short", -1)):
                live_side = score_side(lm, direction, lpct)
                move = live_move_atr(direction, m["price"],
                                     live_by_symbol.get(m["symbol"]),
                                     m["atrVal"])
                ema_dist = live_ema20_dist_atr(
                    direction, m["ema20"],
                    live_by_symbol.get(m["symbol"]), m["atrVal"])
                live[dir_name] = {
                    "score": live_side["score"],
                    "trend": live_side["trend"],
                    "strength": live_side["strength"],
                    "trigger": live_side["trigger"],
                    "triggerKind": live_side["triggerKind"],
                    "vwap": live_side["vwap"],
                    "penalty": live_side["penalty"],
                    "stop": live_side["stop"],
                    "stopKind": live_side["stopKind"],
                    "target2r": live_side["target2r"],
                    "riskPct": live_side["riskPct"],
                    "reasons": live_side["reasons"],
                    "warnings": live_side["warnings"],
                    "moveAtr": (round2(move) if move is not None else None),
                    "ema20DistAtr": (round2(ema_dist)
                                      if ema_dist is not None else None),
                    "candidate": live_candidate_ok(
                        live_side["score"], live_side["triggerKind"],
                        move, ema_dist),
                }
        rows.append({
            "symbol": m["symbol"],
            "base": m["symbol"][:-4],
            "price": m["price"],
            "livePrice": live_by_symbol.get(m["symbol"]),
            "change24h": round2(m["change24h"] * 100),
            "change7d": None if m["change7d"] is None else round2(m["change7d"] * 100),
            "turnover24h": m["turnover"],
            "spreadPct": round2(m["spreadPct"]),
            "fundingRate": m["funding"],
            "fundingIntervalMin": m.get("fundingIntervalMin") or 480,
            "fundingAnnualPct": round1(funding_annual_rate(
                m["funding"], m.get("fundingIntervalMin") or 480) * 100),
            "liveVolumeEstimated": live_vol_by_symbol.get(m["symbol"]),
            "oiChange24h": None if m["oiChg"] is None else round1(m["oiChg"] * 100),
            "atrPct": round2(m["atrPct"]),
            # 오늘의 1등 5체크 표시용 정확한 ATR 값.
            "atr": m["atrVal"],
            "volRatio": round2(m["volRatio"]),
            "distHighAtr": round2((m["high20"] - m["price"]) / m["atrVal"]),
            "distLowAtr": round2((m["price"] - m["low20"]) / m["atrVal"]),
            "vwapDistAtr": round2(m["vwapDistAtr"]),
            "ema20": m["ema20"],
            "vwapPrice": m["vwap"],
            "emaAligned": ("상승 정렬" if m["ema20"] > m["ema50"] > m["ema200"]
                           else "하락 정렬" if m["ema20"] < m["ema50"] < m["ema200"]
                           else "혼조"),
            "daily": m["daily"],
            "chart": chart_by_symbol.get(m["symbol"], (None, None))[0],
            "chart1d": chart_by_symbol.get(m["symbol"], (None, None))[1],
            "patterns": patterns_by_symbol.get(m["symbol"]),
            "long": score_side(m, 1, pct),
            "short": score_side(m, -1, pct),
            "live": live,
            "scoreDelta": None,
        })
    def _live_best(r):
        lv = r.get("live") or {}
        vals = [(lv.get(d) or {}).get("score") for d in ("long", "short")]
        vals = [v for v in vals if v is not None]
        return max(vals) if vals else -1
    rows.sort(key=lambda r: (-_live_best(r),
                             -max(r["long"]["score"], r["short"]["score"])))

    # 돌파 눌림 실전 후보: 재개 확인 봉이 마지막 마감 4시간봉인
    # 신호만 들어온다 (탐지 단계에서 오래된 신호·손절폭 범위 밖
    # 제외, 200선은 숏 제외·60선/20선은 롱·숏 둘 다). 진입자리는
    # 지금 가격에서도 유효할 때만(pullback_live_validity)이고,
    # 유효하지 않으면 참고로 내려 이유를 표시한다. 오늘의 1등
    # 선정에는 넣지 않는다.
    arrow_pullback_rows = []
    for x in scanned:
        if x is None:
            continue
        m = x["metrics"]
        for ap in x.get("breakoutPullbacks") or []:
            base_period = ap.get("basePeriod")
            meta = BREAKOUT_PULLBACK_LIVE.get(base_period)
            if meta is None or ap.get("dir") not in meta["dirs"]:
                continue  # 200선 숏 등 허용 안 된 방향은 절대 표시 금지
            direction = ap["dir"]
            dir_name = "long" if direction == 1 else "short"
            dir_ko = "롱" if direction == 1 else "숏"
            short_period = ap["shortPeriod"]
            if direction == 1:
                reason = (
                    f"종가가 EMA{base_period}을 위로 처음 넘어 마감한 뒤 "
                    f"EMA{short_period}도 EMA{base_period}을 위로 돌파"
                    f"(추세강도 {ap['trend']:.1f}/30)했고, "
                    f"{ap['touchBarsAgo']}봉 전 EMA{short_period} 근처까지 "
                    f"눌렸다가 마지막 마감봉에서 종가>EMA{short_period} + "
                    f"직전 봉 고가 돌파 + 양봉으로 재개 확인 — "
                    f"{meta['badge']} {dir_ko} 신호 확정")
            else:
                reason = (
                    f"종가가 EMA{base_period}을 아래로 처음 넘어 마감한 뒤 "
                    f"EMA{short_period}도 EMA{base_period}을 아래로 돌파"
                    f"(추세강도 {ap['trend']:.1f}/30)했고, "
                    f"{ap['touchBarsAgo']}봉 전 EMA{short_period} 근처까지 "
                    f"반등했다가 마지막 마감봉에서 종가<EMA{short_period} + "
                    f"직전 봉 저가 돌파 + 음봉으로 재개 확인 — "
                    f"{meta['badge']} {dir_ko} 신호 확정")
            validity = pullback_live_validity(
                direction, ap.get("entryRef", ap["entry"]), ap["stop"],
                x.get("livePrice"), ap["atr"])
            arrow_pullback_rows.append({
                "symbol": m["symbol"], "base": m["symbol"][:-4],
                "mode": meta["mode"], "badge": meta["badge"],
                "basePeriod": base_period, "shortPeriod": short_period,
                "dir": dir_name, "status": "confirmed",
                "price": m["price"], "livePrice": x.get("livePrice"),
                "entryRef": ap.get("entryRef", ap["entry"]),
                "liveValid": validity["valid"],
                "liveInvalidReason": validity["reason"],
                "liveEntry": validity["entry"],
                "liveTp1": validity["tp1"], "liveTp2": validity["tp2"],
                "liveRiskPct": validity["riskPct"],
                "change24h": round2(m["change24h"] * 100),
                "turnover24h": x["turnover"],
                "emaShort": ap["emaShort"], "emaBase": ap["emaBase"],
                "ema20": ap["ema20"], "ema200": ap["ema200"],
                "atr": ap["atr"], "trend": ap["trend"],
                "touchBarsAgo": ap["touchBarsAgo"],
                "signalTime": ap["signalTime"],
                "touchTime": ap["touchTime"], "arrowTime": ap["arrowTime"],
                "entry": ap["entry"], "stop": ap["stop"],
                "tp1": ap["tp1"], "tp2": ap["tp2"],
                "riskPct": ap["riskPct"],
                "stopWidthAtr": ap["stopWidthAtr"],
                "daily": m["daily"], "reason": reason,
                "chart": x.get("chart"), "chart1d": x.get("chart1d"),
                "patterns": x.get("patterns"),
            })
    # 표시 순서: 지금 유효한 진입자리 먼저, 그다음 200선 → 60선 →
    # 20선, 같은 선은 거래대금순.
    _line_order = {200: 0, 60: 1, 20: 2}
    arrow_pullback_rows.sort(
        key=lambda r: (0 if r.get("liveValid") else 1,
                       _line_order.get(r["basePeriod"], 9),
                       -r["turnover24h"]))

    try:
        market_external = _market_future.result(timeout=12)
    except Exception:
        market_external = {"global": None, "fearGreed": None}
    finally:
        _market_pool.shutdown(wait=False)
    btc_change_pct = None if btc_change is None else round2(btc_change * 100)
    return {
        "asOf": iso_now(),
        "signalBarCloseMs": bar_close_ms,
        "universeTotal": universe["coinTotal"],
        "universePassed": len(universe["passed"]),
        "scanned": len(rows),
        "btcChange24h": btc_change_pct,
        "btcRegime": btc_regime,
        "marketSummary": build_market_summary(
            rows, btc_regime, btc_change_pct, market_external),
        "tradfiExcluded": universe["tradfiExcluded"],
        "stableExcluded": universe["stableExcluded"],
        "totalUsdt": universe["totalUsdt"],
        "failedCount": len(candidates) - len(rows),
        "rows": rows,
        "arrowPullbackRows": arrow_pullback_rows,
    }


# ---------- 백테스트 (원본 scanner.ts 동일 규칙) ----------

MAX_HOLD_BARS = 42


def last_index_le(sorted_ts, t):
    return bisect.bisect_right(sorted_ts, t) - 1


def stat_of(trades):
    ordered = sorted(trades, key=lambda x: (x["exitTime"], x["entryTime"]))
    cum = peak = max_dd = win_sum = loss_sum = 0
    wins = losses = 0
    for tr in ordered:
        cum += tr["netR"]
        peak = max(peak, cum)
        max_dd = max(max_dd, peak - cum)
        if tr["netR"] > 0:
            wins += 1
            win_sum += tr["netR"]
        elif tr["netR"] < 0:
            losses += 1
            loss_sum += tr["netR"]
    n = len(trades)
    return {
        "trades": n, "wins": wins,
        "winRate": round1(wins / n * 100) if n else None,
        "expectancyR": round(cum / n * 1000) / 1000 if n else None,
        "totalR": round2(cum),
        "profitFactor": round2(win_sum / abs(loss_sum)) if loss_sum < 0 else None,
        "maxDrawdownR": round2(max_dd),
        "avgWinR": round2(win_sum / wins) if wins else None,
        "avgLossR": round2(loss_sum / losses) if losses else None,
    }


def _funding_r(funding, funding_ts, entry_time, exit_end, direction, entry, risk):
    total = 0
    f_from = last_index_le(funding_ts, entry_time) + 1
    f_to = last_index_le(funding_ts, exit_end)
    for fi in range(f_from, f_to + 1):
        total += funding[fi]["rate"]
    return direction * total * (entry / risk)


def simulate_trade(candles, sig, funding, funding_ts, cost_pct_round_trip):
    entry_idx = sig["idx"] + 1
    if entry_idx >= len(candles):
        return "gap"
    entry_bar = candles[entry_idx]
    entry = entry_bar["open"]
    direction = sig["dir"]
    risk = abs(entry - sig["stop"])
    # 돌파 눌림은 실제 진입가 기준 정확히 2R이 목표다. 추세는 기존 목표가 그대로.
    target = (entry + direction * sig["targetR"] * risk
              if sig.get("targetR") else sig["target"])
    tp1_price = entry + direction * risk
    tp1_hit = False
    valid = risk > 0 and (
        sig["stop"] < entry < target if direction == 1
        else target < entry < sig["stop"])
    if not valid:
        return "gap"

    remaining = 1.0
    weighted_exit = 0.0
    exit_idx = -1
    reason = "timeout"
    partial_idx = -1  # 1R에서 절반 익절한 봉
    tp1_before_target = direction * (target - tp1_price) > 0
    last_hold_idx = min(entry_idx + MAX_HOLD_BARS - 1, len(candles) - 1)

    def close_fraction(frac, price):
        nonlocal remaining, weighted_exit
        weighted_exit += frac * price
        remaining -= frac

    for j in range(entry_idx, last_hold_idx + 1):
        if remaining <= 0:
            break
        bar = candles[j]
        stop_hit = bar["low"] <= sig["stop"] if direction == 1 else bar["high"] >= sig["stop"]
        target_hit = bar["high"] >= target if direction == 1 else bar["low"] <= target
        tp1_now = bar["high"] >= tp1_price if direction == 1 else bar["low"] <= tp1_price
        if j > entry_idx:
            if (bar["open"] <= sig["stop"]) if direction == 1 else (bar["open"] >= sig["stop"]):
                close_fraction(remaining, bar["open"])
                exit_idx, reason = j, "stop"
                break
            if (bar["open"] >= target) if direction == 1 else (bar["open"] <= target):
                close_fraction(remaining, bar["open"])
                exit_idx, reason = j, "target"
                tp1_hit = True
                break
            if (partial_idx < 0 and tp1_before_target
                    and direction * (bar["open"] - tp1_price) >= 0):
                close_fraction(0.5, bar["open"])
                partial_idx, tp1_hit = j, True
        if stop_hit:  # 같은 봉 손절·익절 동시 도달 시 손절 우선 (기존 규칙 동일)
            close_fraction(remaining, sig["stop"])
            exit_idx, reason = j, "stop"
            break
        if tp1_now:
            tp1_hit = True
            if partial_idx < 0 and tp1_before_target:
                close_fraction(0.5, tp1_price)
                partial_idx = j
        if target_hit:
            close_fraction(remaining, target)
            exit_idx, reason = j, "target"
            tp1_hit = True
            break
    if remaining > 0:
        if last_hold_idx - entry_idx + 1 < MAX_HOLD_BARS:
            return "unresolved"
        close_fraction(remaining, candles[last_hold_idx]["close"])
        exit_idx, reason = last_hold_idx, "timeout"

    gross_r = direction * (weighted_exit - entry) / risk
    cost_r = (cost_pct_round_trip / 100) * (entry / risk)
    entry_time = entry_bar["start"]
    exit_bar = candles[exit_idx]
    funding_r = _funding_r(funding, funding_ts, entry_time, exit_bar["start"] + BAR_4H_MS,
                           direction, entry, risk)
    if partial_idx >= 0:  # 절반 익절 뒤에는 남은 절반에만 펀딩
        partial_funding_r = _funding_r(
            funding, funding_ts, entry_time, candles[partial_idx]["start"] + BAR_4H_MS,
            direction, entry, risk)
        funding_r = 0.5 * funding_r + 0.5 * partial_funding_r
    return {
        "entryTime": entry_time, "exitTime": exit_bar["start"], "exitIdx": exit_idx,
        "netR": gross_r - cost_r - funding_r, "costR": cost_r, "reason": reason,
        "tp1Hit": tp1_hit, "entry": entry, "stop": sig["stop"], "target": target,
    }



def _equity_of(trades):
    by_exit = sorted(trades, key=lambda x: (x["exitTime"], x["entryTime"]))
    cum = max_cum = min_cum = 0
    equity_all = []
    for tr in by_exit:
        cum += tr["netR"]
        max_cum = max(max_cum, cum)
        min_cum = min(min_cum, cum)
        equity_all.append({"t": tr["exitTime"], "cumR": round2(cum)})
    if len(equity_all) <= 240:
        equity = equity_all
    else:
        step = math.ceil(len(equity_all) / 240)
        equity = [pt for i, pt in enumerate(equity_all)
                  if i % step == 0 or i == len(equity_all) - 1]
    return equity, round2(max_cum), round2(min_cum)


def _arrow_backtest_result(valid, timeline, period_start, now, params,
                           universe, failed_symbols, on_progress,
                           base_period=200, short_period=20):
    """돌파 눌림(200·60·20선) 백테스트.

    확인 봉 뒤 눌림+재개 확인 신호만 쓴다 (arrow_pullback_signals).
    200선은 화살표 눌림 재진입과 같은 규칙·결과이고, 60선·20선은
    기준선/확인선만 바꾼 같은 구조의 규칙이다 (200선 롱만·60/20선
    롱숏 실전 후보).

    비용 반영은 기존 백테스트와 동일하다: 수수료·슬리피지 왕복 비용 +
    실제 펀딩 정산 히스토리, 기존 simulate_trade 재사용 (1R 절반 익절 +
    2R 나머지, 최대 42봉, 같은 봉 손절 우선). 계획 손절폭(계획 진입가
    재개 확인 봉 종가 기준 0.5~2.5×ATR) 검사는 신호 단계에서 끝났으므로, 실제
    진입 시가 기준으로 폭을 다시 검사하지 않는다.
    """
    cost_round_trip = (params["feePctPerSide"] + params["slippagePctPerSide"]) * 2
    all_signals = {}
    signal_count = 0
    trend_excluded = 0
    confirmed_count = 0
    setup_count = 0
    pullback_count = 0
    resume_confirmed_count = 0
    invalidated_count = 0
    no_pullback_count = 0
    no_resume_count = 0
    for data in valid:
        found = arrow_pullback_signals(
            data["candles"], period_start, now,
            base_period=base_period, short_period=short_period)
        sigs = []
        for sig in found["signals"]:
            sigs.append({
                "idx": sig["idx"], "dir": sig["dir"], "score": 0,
                "stop": sig["stop"],
                "target": sig["plannedEntry"] + sig["dir"] * 2 * abs(
                    sig["plannedEntry"] - sig["stop"]),
                "targetR": 2, "trend": sig["trend"],
                "widthOk": sig["widthOk"],
                "triggerKind": f"{base_period}선 돌파 눌림",
            })
            signal_count += 1
        all_signals[data["symbol"]] = sigs
        trend_excluded += found["trendExcluded"]
        confirmed_count += found["confirmedCount"]
        setup_count += found["setupCount"]
        pullback_count += found.get("pullbackCount", 0)
        resume_confirmed_count += found.get("resumeConfirmedCount", 0)
        invalidated_count += found.get("invalidatedCount", 0)
        no_pullback_count += found.get("noPullbackCount", 0)
        no_resume_count += found.get("noResumeCount", 0)
    on_progress(f"거래 시뮬레이션 중… ({base_period}선 돌파 눌림)")

    trades = []
    counters = {"skippedGap": 0, "unresolved": 0, "skippedStopWidth": 0}
    for data in valid:
        last_end_idx = -1
        for sig in all_signals[data["symbol"]]:
            if sig["idx"] < last_end_idx:
                continue
            if not sig["widthOk"]:
                counters["skippedStopWidth"] += 1
                continue
            sim = simulate_trade(data["candles"], sig, data["funding"],
                                 data["fundingTs"], cost_round_trip)
            if sim == "gap":
                counters["skippedGap"] += 1
                continue
            if sim == "stopwidth":  # atr 키가 없어 나오지 않지만 방어
                counters["skippedStopWidth"] += 1
                continue
            if sim == "unresolved":
                counters["unresolved"] += 1
                last_end_idx = len(data["candles"])
                continue
            trades.append({
                "symbol": data["symbol"], "dir": sig["dir"], "score": 0,
                "trend": sig["trend"], "triggerKind": sig["triggerKind"],
                "entryTime": sim["entryTime"], "exitTime": sim["exitTime"],
                "netR": sim["netR"], "costR": sim["costR"],
                "reason": sim["reason"], "tp1Hit": sim["tp1Hit"],
            })
            last_end_idx = sim["exitIdx"]

    split_at = period_start + (now - period_start) / 2
    first = [t for t in trades if t["entryTime"] < split_at]
    second = [t for t in trades if t["entryTime"] >= split_at]
    stress = [dict(t, netR=t["netR"] - t["costR"]) for t in trades]
    validation = {
        "splitAt": iso_of(int(split_at)),
        "first": {"overall": stat_of(first)},
        "second": {"overall": stat_of(second)},
        "stress": {"overall": stat_of(stress)},
    }
    equity, max_cum, min_cum = _equity_of(trades)
    tp1 = sum(1 for t in trades if t["tp1Hit"])
    return {
        "mode": ("arrowPullback" if base_period == 200
                 else f"arrowPullback{base_period}"),
        "basePeriod": base_period,
        "shortPeriod": short_period,
        "asOf": iso_now(), "days": params["days"],
        "topN": params["topN"], "minScore": None,
        "feePctPerSide": params["feePctPerSide"],
        "slippagePctPerSide": params["slippagePctPerSide"],
        "periodStart": iso_of(period_start), "periodEnd": iso_of(now),
        "symbols": [x["symbol"][:-4] for x in valid],
        "failedSymbols": failed_symbols,
        "tradfiExcluded": universe["tradfiExcluded"],
        "signalCount": signal_count,
        "setupCount": setup_count, "confirmedCount": confirmed_count,
        "trendExcluded": trend_excluded,
        "pullbackCount": pullback_count,
        "resumeConfirmedCount": resume_confirmed_count,
        "invalidatedCount": invalidated_count,
        "noPullbackCount": no_pullback_count,
        "noResumeCount": no_resume_count,
        "skippedGap": counters["skippedGap"],
        "unresolved": counters["unresolved"],
        "skippedStopWidth": counters["skippedStopWidth"],
        "exitReasons": {
            "target": sum(1 for t in trades if t["reason"] == "target"),
            "stop": sum(1 for t in trades if t["reason"] == "stop"),
            "timeout": sum(1 for t in trades if t["reason"] == "timeout"),
        },
        "tp1HitCount": tp1,
        "tp1HitRate": round1(tp1 / len(trades) * 100) if trades else None,
        "overall": stat_of(trades),
        "long": stat_of([t for t in trades if t["dir"] == 1]),
        "short": stat_of([t for t in trades if t["dir"] == -1]),
        "buckets": [],
        "byTrigger": [],
        "byTrend": [
            {"label": "추세강도 15~17.9/30",
             "stat": stat_of([t for t in trades if t["trend"] < 18])},
            {"label": "추세강도 18~23.9/30",
             "stat": stat_of([t for t in trades if 18 <= t["trend"] < 24])},
            {"label": "추세강도 24+/30",
             "stat": stat_of([t for t in trades if t["trend"] >= 24])},
        ],
        "validation": validation,
        "equity": equity,
        "maxCumR": max_cum, "minCumR": min_cum,
    }


def run_backtest(params, on_progress):
    universe = fetch_coin_universe(on_progress)
    candidates = universe["passed"][:params["topN"]]
    if len(candidates) < 3:
        raise ScanError("백테스트 대상 코인 종목이 너무 적습니다.", f"candidates {len(candidates)}")
    now = now_ms()
    period_start = now - params["days"] * DAY_MS
    warmup_bars = 510  # EMA500 점수 입력 + 여유 (window는 idx-499)
    fetch_start = period_start - warmup_bars * BAR_4H_MS

    fetched = [0]
    fetched_lock = threading.Lock()
    on_progress(f"과거 데이터 조회 중… 0/{len(candidates)}종목 (4h 캔들·펀딩·OI)")

    def fetch_symbol(cand):
        try:
            symbol = cand["ticker"]["symbol"]
            with ThreadPoolExecutor(max_workers=4) as ex:
                f_c = ex.submit(klines_range, symbol, "240", BAR_4H_MS, fetch_start, now)
                f_f = ex.submit(funding_history, symbol, fetch_start, now)
                f_o = ex.submit(oi_daily_history, symbol, fetch_start, now)
                # 일봉은 예전 범위(170일 전부터)로 잘라 써서 추세
                # 백테스트 결과가 바뀌지 않게 한다.
                f_d = ex.submit(klines_range, symbol, "D", DAY_MS,
                                period_start - 500 * DAY_MS, now)
                candles, funding, oi_daily = f_c.result(), f_f.result(), f_o.result()
                try:
                    daily_long = f_d.result()
                except Exception:
                    daily_long = []
                daily = [c for c in daily_long
                         if c["start"] >= period_start - 170 * DAY_MS]
            if len(candles) < 100:
                return None
            return {
                "symbol": symbol, "spreadPct": cand["spreadPct"], "turnover": cand["turnover"],
                "fundingIntervalMin": cand.get("fundingIntervalMin") or 480,
                "candles": candles,
                "indexByStart": {c["start"]: i for i, c in enumerate(candles)},
                "funding": funding, "fundingTs": [f["ts"] for f in funding],
                "oiDaily": oi_daily, "oiTs": [o["ts"] for o in oi_daily],
                "daily": daily, "dailyStarts": [c["start"] for c in daily],
                "dailyLong": daily_long,
                "signals": [],
            }
        except Exception:
            return None
        finally:
            with fetched_lock:
                fetched[0] += 1
                on_progress(f"과거 데이터 조회 중… {fetched[0]}/{len(candidates)}종목 (4h 캔들·펀딩·OI)")

    with ThreadPoolExecutor(max_workers=3) as ex:
        symbol_data = list(ex.map(fetch_symbol, candidates))
    valid = [s for s in symbol_data if s is not None]
    failed_symbols = len(candidates) - len(valid)
    if len(valid) < 3:
        raise ScanError("과거 데이터를 가져온 종목이 너무 적어 백테스트를 실행할 수 없습니다.",
                        f"valid {len(valid)}/{len(candidates)}")

    btc_data = next((s for s in valid if s["symbol"] == "BTCUSDT"), None)
    btc_candles = btc_data["candles"] if btc_data else None
    if not btc_candles:
        try:
            btc_candles = klines_range("BTCUSDT", "240", BAR_4H_MS, fetch_start, now)
        except Exception:
            btc_candles = []
    btc_index = {c["start"]: i for i, c in enumerate(btc_candles)}

    def btc_change_at(t):
        i = btc_index.get(t)
        if i is None or i < 6:
            return None
        return btc_candles[i]["close"] / btc_candles[i - 6]["close"] - 1

    try:
        btc_daily = klines_range("BTCUSDT", "D", DAY_MS, period_start - 170 * DAY_MS, now)
    except Exception:
        btc_daily = []
    btc_regime_available = len(btc_candles) >= 55 and len(btc_daily) >= 55
    btc4h_starts = [c["start"] for c in btc_candles]
    btc1d_starts = [c["start"] for c in btc_daily]
    btc4h_e20 = ema_series([c["close"] for c in btc_candles], 20)
    btc4h_e50 = ema_series([c["close"] for c in btc_candles], 50)
    btc1d_e20 = ema_series([c["close"] for c in btc_daily], 20)
    btc1d_e50 = ema_series([c["close"] for c in btc_daily], 50)

    def btc_regime_kind_at(signal_start):
        if not btc_regime_available:
            return "sideways"
        close_time = signal_start + BAR_4H_MS
        i4 = last_index_le(btc4h_starts, signal_start)
        i1 = last_index_le(btc1d_starts, close_time - DAY_MS)
        if i4 < 50 or i1 < 50 or i4 >= len(btc_candles) or i1 >= len(btc_daily):
            return "sideways"
        dir4h = btc_direction(btc_candles[i4]["close"], btc4h_e20[i4], btc4h_e50[i4])
        dir1d = btc_direction(btc_daily[i1]["close"], btc1d_e20[i1], btc1d_e50[i1])
        # 실전과 같은 반등/꺾임 규칙: 그 시점 4h 종가와 EMA20만 쓴다.
        return btc_regime_kind(dir4h, dir1d,
                               btc_candles[i4]["close"], btc4h_e20[i4])

    master = max(valid, key=lambda s: len(s["candles"]))
    timeline = [c["start"] for c in master["candles"]
                if c["start"] >= period_start and c["start"] + BAR_4H_MS <= now]

    if params.get("mode") in ("arrowPullback",
                              "arrowPullback60", "arrowPullback20"):
        _base = {"arrowPullback": 200, "arrowPullback60": 60,
                 "arrowPullback20": 20}[params.get("mode")]
        on_progress(f"{_base}선 돌파 눌림 신호 계산 중…")
        return _arrow_backtest_result(
            valid, timeline, period_start, now, params, universe,
            failed_symbols, on_progress,
            base_period=_base,
            short_period=ARROW_PULLBACK_LINES[_base])
    signal_count = 0
    for ti, t in enumerate(timeline):
        btc_change = btc_change_at(t)
        regime_kind = btc_regime_kind_at(t)
        scored = []
        for data in valid:
            idx = data["indexByStart"].get(t)
            if idx is None or idx < 59:
                continue
            candle = data["candles"][idx]
            c24base = data["candles"][idx - 6]
            c7base = data["candles"][idx - 42] if idx >= 42 else None
            window = data["candles"][max(0, idx - 499):idx + 1]  # EMA500 통일
            fi = last_index_le(data["fundingTs"], t + BAR_4H_MS)
            funding_rate = data["funding"][fi]["rate"] if fi >= 0 else 0
            oi_chg = None
            oi_idx = last_index_le(data["oiTs"], t + BAR_4H_MS)
            if oi_idx >= 1:
                cur, prev = data["oiDaily"][oi_idx], data["oiDaily"][oi_idx - 1]
                if prev["oi"] > 0 and cur["ts"] - prev["ts"] <= 36 * 3600_000:
                    oi_chg = cur["oi"] / prev["oi"] - 1
            d_idx = last_index_le(data["dailyStarts"], t + BAR_4H_MS - DAY_MS)
            c1d = data["daily"][max(0, d_idx - 159):d_idx + 1] if d_idx >= 0 else []
            m = build_metrics({
                "symbol": data["symbol"], "price": candle["close"],
                "change24h": candle["close"] / c24base["close"] - 1,
                "change7d": candle["close"] / c7base["close"] - 1 if c7base else None,
                "turnover": data["turnover"], "spreadPct": data["spreadPct"],
                "funding": funding_rate,
                "fundingIntervalMin": data.get("fundingIntervalMin") or 480,
                "oiChg": oi_chg,
                "c4h": window, "c1d": c1d,
                "vwap": vwap_of(window[-6:], candle["close"]),
                "btcChange24h": btc_change,
            })
            if m:
                scored.append((data, idx, m))
        if len(scored) >= 3:
            # 백테스트 상대강도는 기존 상위 N종목 집합 안에서 매긴다.
            sorted_rs = sorted(scored, key=lambda x: x[2]["rsRaw"])
            rs_pct = {}
            for i, (data, idx, m) in enumerate(sorted_rs):
                rs_pct[data["symbol"]] = (i / (len(scored) - 1)) * 100 if len(scored) > 1 else 50
            for data, idx, m in scored:
                pct = rs_pct.get(data["symbol"], 50)
                long_side = score_side(m, 1, pct)
                short_side = score_side(m, -1, pct)
                if long_side["score"] >= short_side["score"]:
                    best, direction = long_side, 1
                else:
                    best, direction = short_side, -1
                if best["score"] >= params["minScore"]:
                    align = btc_alignment(direction, regime_kind)
                    # 오늘의 1등 6체크 분해용: 신호 시점 값으로만 판정한다
                    # (BTC 국면을 못 가져왔으면 확인 불가로 실패 처리).
                    dist_level_atr = ((m["high20"] - m["price"]) / m["atrVal"]
                                      if direction == 1 else
                                      (m["price"] - m["low20"]) / m["atrVal"])
                    six = top_pick_checks(
                        direction, best["score"], best["triggerKind"],
                        align if btc_regime_available else None, m["daily"],
                        m["price"], best["stop"], m["atrVal"], m["funding"],
                        m["ema20"], dist_level_atr,
                        m.get("fundingIntervalMin") or 480)
                    data["signals"].append({
                        "idx": idx, "dir": direction, "score": best["score"],
                        "stop": best["stop"], "target": best["target2r"],
                        "triggerKind": best["triggerKind"],
                        "alignment": align,
                        "gold": six["gold"], "sixCheckPass": six["pass"],
                    })
                    signal_count += 1
        if ti % 60 == 0:
            on_progress(f"신호 계산 중… {round(ti / max(1, len(timeline)) * 100)}%")

    on_progress("거래 시뮬레이션 중…")
    trades = []
    counters = {"skippedGap": 0, "unresolved": 0}
    cost_round_trip = (params["feePctPerSide"] + params["slippagePctPerSide"]) * 2

    def run_signals(data, signals, out):
        last_end_idx = -1
        for sig in signals:
            if sig["idx"] < last_end_idx:
                continue
            sim = simulate_trade(data["candles"], sig, data["funding"],
                                 data["fundingTs"], cost_round_trip)
            if sim == "gap":
                counters["skippedGap"] += 1
                continue
            if sim == "unresolved":
                counters["unresolved"] += 1
                last_end_idx = len(data["candles"])
                continue
            out.append({
                "symbol": data["symbol"], "dir": sig["dir"], "score": sig["score"],
                "triggerKind": sig["triggerKind"], "alignment": sig["alignment"],
                "gold": sig.get("gold", False),
                "sixCheckPass": sig.get("sixCheckPass", False),
                "entryTime": sim["entryTime"], "exitTime": sim["exitTime"],
                "netR": sim["netR"], "costR": sim["costR"], "reason": sim["reason"],
            })
            last_end_idx = sim["exitIdx"]

    for data in valid:
        run_signals(data, data["signals"], trades)

    bucket_defs = []
    if params["minScore"] < 40:
        bucket_defs.append(("40 미만", lambda s: s < 40))
    bucket_defs += [
        ("40–49", lambda s: 40 <= s < 50),
        ("50–59", lambda s: 50 <= s < 60),
        ("60–69", lambda s: 60 <= s < 70),
        ("70+", lambda s: s >= 70),
    ]
    trigger_kinds = ["돌파", "돌파 임박", "눌림 재돌파", "없음"]

    by_exit = sorted(trades, key=lambda x: (x["exitTime"], x["entryTime"]))
    cum = max_cum = min_cum = 0
    equity_all = []
    for tr in by_exit:
        cum += tr["netR"]
        max_cum = max(max_cum, cum)
        min_cum = min(min_cum, cum)
        equity_all.append({"t": tr["exitTime"], "cumR": round2(cum)})
    if len(equity_all) <= 240:
        equity = equity_all
    else:
        step = math.ceil(len(equity_all) / 240)
        equity = [p for i, p in enumerate(equity_all) if i % step == 0 or i == len(equity_all) - 1]

    split_at = period_start + (now - period_start) / 2

    def bucket_stats(lst):
        return [{"label": label, "stat": stat_of([t for t in lst if test(t["score"])])}
                for label, test in bucket_defs]

    first_trades = [t for t in trades if t["entryTime"] < split_at]
    second_trades = [t for t in trades if t["entryTime"] >= split_at]
    stress_trades = [dict(t, netR=t["netR"] - t["costR"]) for t in trades]
    validation = {
        "splitAt": iso_of(int(split_at)),
        "first": {"overall": stat_of(first_trades), "buckets": bucket_stats(first_trades)},
        "second": {"overall": stat_of(second_trades), "buckets": bucket_stats(second_trades)},
        "stress": {"overall": stat_of(stress_trades), "buckets": bucket_stats(stress_trades)},
    }

    by_trigger = [{"label": k, "stat": stat_of([t for t in trades if t["triggerKind"] == k])}
                  for k in trigger_kinds]
    by_trigger = [x for x in by_trigger if x["stat"]["trades"] > 0]

    # 오늘의 1등 6체크 분해: 기존 추세 거래(최고점 방향·종목당 1포지션)
    # 안에서 금색 전체 / 6체크 전부 통과 / 금색 중 미통과를 나눠 본다.
    # 별도 시뮬레이션이 아니라 같은 거래의 분해이므로 본 결과는 불변이다.
    def six_entry(label, lst):
        return {"label": label, "stat": stat_of(lst),
                "first": stat_of([t for t in lst if t["entryTime"] < split_at]),
                "second": stat_of([t for t in lst if t["entryTime"] >= split_at])}

    gold_trades = [t for t in trades if t.get("gold")]
    by_six_check = [
        six_entry("금색 전체 (60–69점·BTC 역행 아님·돌파 아님)", gold_trades),
        six_entry("금색 중 6체크 전부 통과",
                  [t for t in gold_trades if t.get("sixCheckPass")]),
        six_entry("금색 중 6체크 미통과",
                  [t for t in gold_trades if not t.get("sixCheckPass")]),
    ]

    return {
        "mode": "trend", "asOf": iso_now(), "days": params["days"],
        "topN": params["topN"], "minScore": params["minScore"],
        "feePctPerSide": params["feePctPerSide"],
        "slippagePctPerSide": params["slippagePctPerSide"],
        "periodStart": iso_of(period_start), "periodEnd": iso_of(now),
        "symbols": [s["symbol"][:-4] for s in valid],
        "failedSymbols": failed_symbols,
        "tradfiExcluded": universe["tradfiExcluded"],
        "signalCount": signal_count,
        "skippedGap": counters["skippedGap"],
        "unresolved": counters["unresolved"],
        "exitReasons": {
            "target": sum(1 for t in trades if t["reason"] == "target"),
            "stop": sum(1 for t in trades if t["reason"] == "stop"),
            "timeout": sum(1 for t in trades if t["reason"] == "timeout"),
        },
        "overall": stat_of(trades),
        "long": stat_of([t for t in trades if t["dir"] == 1]),
        "short": stat_of([t for t in trades if t["dir"] == -1]),
        "buckets": bucket_stats(trades),
        "byTrigger": by_trigger,
        "bySixCheck": by_six_check,
        "byBtcRegime": ([
            {"label": "시장 순행", "stat": stat_of([t for t in trades if t["alignment"] == "aligned"])},
            {"label": "시장 역행", "stat": stat_of([t for t in trades if t["alignment"] == "against"])},
            {"label": "시장 횡보", "stat": stat_of([t for t in trades if t["alignment"] == "sideways"])},
        ] if btc_regime_available else None),
        "validation": validation,
        "equity": equity,
        "maxCumR": round2(max_cum), "minCumR": round2(min_cum),
    }


# ---------- 가상 진입 기록 + 성적표 (페이퍼 포워드 테스트) ----------
# 스캔 후보를 카드 계획 그대로 가상 진입해 paper_trades.json에 영구 기록하고,
# 이후 4h 봉으로 손절/익절/시간청산/트레일링을 소급 판정한다.
# 실전 진입 여부와 무관하게 신호 성적을 쌓는 것이 목적이다.

PAPER_FILE = os.path.join(os.path.dirname(os.path.abspath(__file__)), "paper_trades.json")
PAPER_COST_PCT_ROUND_TRIP = (0.055 + 0.02) * 2  # 수수료+슬리피지 편도 합산의 왕복
# 기존 박스 돌파 기록 판정용 (새 박스 기록은 만들지 않음)
TRAILING_BARS = 20
_paper_lock = threading.Lock()
_paper_notice = [None]
# 옛 백테스트 기준값(전량 2R 방식)은 절반익절(1R 절반+2R 나머지) +
# EMA500 + 펀딩 간격 연환산 변경으로 무효라 비워 둔다. 성적표에는
# "재검증 필요"로 표시하고, 새 방식 재검증 뒤에만 숫자를 다시 넣는다.
PAPER_BACKTEST_REF = None


def _paper_load():
    if not os.path.exists(PAPER_FILE):
        return {"version": 1, "trades": []}
    try:
        with open(PAPER_FILE, "r", encoding="utf-8") as f:
            data = json.load(f)
        if not isinstance(data, dict) or not isinstance(data.get("trades"), list):
            raise ValueError("형식 오류")
        return data
    except Exception:
        backup = PAPER_FILE + ".bak-" + datetime.now().strftime("%Y%m%d%H%M%S")
        try:
            os.replace(PAPER_FILE, backup)
            _paper_notice[0] = (
                f"기록 파일이 깨져 있어 {os.path.basename(backup)} 로 백업하고 새로 시작했습니다."
            )
        except OSError:
            _paper_notice[0] = "기록 파일을 읽지 못해 새로 시작했습니다."
        return {"version": 1, "trades": []}


def _paper_save(data):
    tmp = PAPER_FILE + ".tmp"
    with open(tmp, "w", encoding="utf-8") as f:
        json.dump(data, f, ensure_ascii=False, indent=1)
    os.replace(tmp, PAPER_FILE)


def _alignment_label(direction, regime):
    if not regime:
        return "판정불가"
    al = btc_alignment(1 if direction == "long" else -1, regime.get("kind"))
    return {"aligned": "순행", "against": "역행", "sideways": "횡보"}[al]


def paper_exit_mode(trade):
    """청산 방식: 새 기록 half1r(1R 절반+2R 나머지), 필드 없는 옛 기록 full2r."""
    return "half1r" if (trade or {}).get("exitMode") == "half1r" else "full2r"


def paper_record_scan(scan):
    """스캔 결과에서 가상 진입 후보를 기록한다. 새로 기록한 건수를 반환."""
    entry_ms = int(datetime.fromisoformat(scan["asOf"].replace("Z", "+00:00")).timestamp() * 1000)
    regime = scan.get("btcRegime")
    added = 0
    with _paper_lock:
        data = _paper_load()
        # 새 기록은 실시간 진입후보만: 추세는 실시간 60–69점·돌파
        # 아님·과열 아님(BTC 조건 없음)인 방향을 현재가 진입으로,
        # 돌파 눌림은 지금도 유효한 신호만 현재가 진입으로 기록한다.
        # 마감봉만 맞는 종목은 새 진입으로 기록하지 않는다
        # (2026-12-31 실시간 본선). 삭제된 눌림목·구조전환과 기존
        # 박스/EMA200/스테이지6 기록은 지우지 않고 성적표에서 구분
        # 표시하며, 열린 기존 기록(모드 무관)과 중복 기록하지 않는다.
        # 양방향 다 실시간 후보면 실시간 점수 높은 쪽 하나만 기록하고,
        # 같은 4시간 구간에 이미 기록한 종목·방향은 다시 기록하지 않는다.
        open_keys = {(t["symbol"], t["dir"]) for t in data["trades"]
                     if t["status"] == "open"}
        bar_close_ms = scan.get("signalBarCloseMs")
        seen_trend_bar = {
            (t["symbol"], t["dir"]) for t in data["trades"]
            if t.get("mode") == "trend"
            and bar_close_ms is not None
            and t.get("signalBarCloseMs") == bar_close_ms}
        for row in scan["rows"]:
            live = row.get("live") or {}
            cand_dirs = [d for d in ("long", "short")
                         if (live.get(d) or {}).get("candidate")]
            if not cand_dirs:
                continue
            dir_name = max(cand_dirs, key=lambda d: live[d]["score"])
            side = live[dir_name]
            key = (row["symbol"], dir_name)
            if key in open_keys or key in seen_trend_bar:
                continue
            entry = row.get("livePrice")
            if not entry or entry <= 0 or not side.get("stop"):
                continue
            sign = 1 if dir_name == "long" else -1
            risk = abs(entry - side["stop"])
            if risk <= 0 or sign * (entry - side["stop"]) <= 0:
                continue
            data["trades"].append({
                "id": f"{entry_ms}-{row['symbol']}-{dir_name}-trend",
                "mode": "trend", "symbol": row["symbol"], "base": row["base"],
                "dir": dir_name, "score": side["score"],
                "closedScore": (row.get(dir_name) or {}).get("score"),
                "trigger": side["triggerKind"],
                "btcAlign": _alignment_label(dir_name, regime),
                "entryTime": entry_ms, "entry": entry, "stop": side["stop"],
                "tp1": entry + sign * risk,
                "tp2": entry + sign * 2 * risk,
                "risk": risk, "status": "open", "tp1Hit": False,
                "exitMode": "half1r",
                "signalBarCloseMs": bar_close_ms,
                "entryBasis": "live",
                "exitTime": None, "exitPrice": None, "reason": None, "netR": None,
            })
            open_keys.add(key)
            seen_trend_bar.add(key)
            added += 1
        # 돌파 눌림 실전 후보: 재개 확인 봉이 마지막 마감봉이고
        # 지금 가격에서도 유효한(liveValid) 카드만 기록한다
        # (200선 롱만, 60선·20선 롱·숏 둘 다). 손절 이탈·추격·이탈로
        # 유효하지 않은 신호는 기록하지 않는다. 허용 안 된 방향은
        # 여기서도 다시 거른다 (이전 버전/복원 데이터가 섞여도
        # 200선 숏 기록이 생기면 안 됨). 삭제된 눌림목·구조전환은
        # 신규 기록하지 않는다 (기존 기록 보존).
        # 진입은 현재가, 손절 유지, 1R/2R은 현재가 기준 재계산,
        # 판정은 다음 4h 봉부터, 1R 절반 + 2R 나머지·손절·42봉·
        # 같은 봉 손절 우선·비용 포함 (기존 evaluate_paper_trend
        # half1r 판정 재사용). 열린 기록과 같은 종목·방향이면 모드와
        # 무관하게 중복 기록하지 않고, 같은 모드·같은 신호 봉은 이미
        # 종료된 기록이 있어도 다시 기록하지 않는다.
        seen_breakout = {(t["mode"], t["symbol"], t.get("signalTime"))
                         for t in data["trades"]
                         if t["mode"] in ("arrow_pullback",
                                          "arrow_pullback60",
                                          "arrow_pullback20")}
        for row in scan.get("arrowPullbackRows") or []:
            meta = BREAKOUT_PULLBACK_LIVE.get(row.get("basePeriod"))
            if meta is None or row.get("mode") != meta["mode"]:
                continue
            dir_name = row.get("dir")
            direction = 1 if dir_name == "long" else -1 \
                if dir_name == "short" else None
            if direction not in meta["dirs"]:
                continue
            key = (row["symbol"], dir_name)
            if key in open_keys:
                continue
            seen_key = (meta["mode"], row["symbol"],
                        row.get("signalTime"))
            if seen_key in seen_breakout:
                continue
            if not row.get("liveValid"):
                continue
            entry = row.get("liveEntry") or row.get("livePrice")
            stop = row["stop"]
            if not entry or entry <= 0:
                continue
            risk = abs(entry - stop)
            if risk <= 0:
                continue
            trigger = ("화살표 눌림 재진입 롱"
                       if meta["mode"] == "arrow_pullback"
                       else f"{meta['badge']} "
                            f"{'롱' if direction == 1 else '숏'}")
            data["trades"].append({
                "id": f"{entry_ms}-{row['symbol']}-{dir_name}-{meta['mode']}",
                "mode": meta["mode"], "symbol": row["symbol"],
                "base": row["base"], "dir": dir_name, "score": None,
                "basePeriod": row.get("basePeriod"),
                "arrowTrend": row.get("trend"),
                "trigger": trigger,
                "btcAlign": _alignment_label(dir_name, regime),
                "entryTime": entry_ms, "entry": entry, "stop": stop,
                "tp1": entry + direction * risk,
                "tp2": entry + direction * 2 * risk,
                "risk": risk, "status": "open", "tp1Hit": False,
                "exitMode": "half1r", "entryBasis": "live",
                "entryRef": row.get("entryRef", row.get("entry")),
                "signalTime": row.get("signalTime"),
                "entryBarStart": row["signalTime"] + BAR_4H_MS,
                "exitTime": None, "exitPrice": None, "reason": None,
                "netR": None,
            })
            open_keys.add(key)
            seen_breakout.add(seen_key)
            added += 1
        if added:
            _paper_save(data)
    return added


def _net_r(trade, exit_price):
    sign = 1 if trade["dir"] == "long" else -1
    if paper_exit_mode(trade) == "half1r" and trade.get("partialExit"):
        # 절반은 1R, 나머지는 최종 청산가 (옛 full2r 기록은 전량 기준)
        exit_price = 0.5 * trade["partialExit"] + 0.5 * exit_price
    gross = sign * (exit_price - trade["entry"]) / trade["risk"]
    cost = (PAPER_COST_PCT_ROUND_TRIP / 100) * (trade["entry"] / trade["risk"])
    return gross - cost


def evaluate_paper_trend(trade, candles):
    """진입 이후 봉들로 추세 가상 포지션을 판정. candles는 진입 후 시작 봉만.
    종료면 (exitTime, exitPrice, reason, tp1Hit), 아니면 None."""
    sign = 1 if trade["dir"] == "long" else -1
    half = paper_exit_mode(trade) == "half1r"
    tp1_hit = False
    partial = None  # 진입 후 봉을 처음부터 다시 훑어 계산
    trade.pop("partialExit", None)
    for i, bar in enumerate(candles[:MAX_HOLD_BARS]):
        stop_hit = bar["low"] <= trade["stop"] if sign == 1 else bar["high"] >= trade["stop"]
        tp2_hit = bar["high"] >= trade["tp2"] if sign == 1 else bar["low"] <= trade["tp2"]
        tp1_now = bar["high"] >= trade["tp1"] if sign == 1 else bar["low"] <= trade["tp1"]
        # 갭: 봉 시작부터 손절/목표 밖이면 시가 청산 (백테스트와 동일)
        if i > 0 or bar["start"] > trade["entryTime"]:
            if (bar["open"] <= trade["stop"]) if sign == 1 else (bar["open"] >= trade["stop"]):
                return bar["start"], bar["open"], "손절", tp1_hit
            if (bar["open"] >= trade["tp2"]) if sign == 1 else (bar["open"] <= trade["tp2"]):
                if half and partial is None:
                    trade["partialExit"] = bar["open"]
                return bar["start"], bar["open"], "2R 익절", True
            if half and partial is None and sign * (bar["open"] - trade["tp1"]) >= 0:
                partial = trade["partialExit"] = bar["open"]
                tp1_hit = True
        if half and tp1_now and not stop_hit and partial is None:
            # 시가가 1R을 넘어 시작하면 시가 체결
            past = i > 0 and sign * (bar["open"] - trade["tp1"]) >= 0
            partial = bar["open"] if past else trade["tp1"]
            trade["partialExit"] = partial
        if stop_hit:  # 같은 봉 둘 다 닿으면 손절 우선
            return bar["start"], trade["stop"], "손절", tp1_hit
        if tp1_now:
            tp1_hit = True
        if tp2_hit:
            return bar["start"], trade["tp2"], "2R 익절", True
        if i == MAX_HOLD_BARS - 1:
            return bar["start"], bar["close"], "시간청산(7일)", tp1_hit
    trade["_tp1HitSeen"] = tp1_hit
    return None


def evaluate_paper_box(trade, candles):
    """박스 돌파 가상 포지션 판정. candles는 진입 전 20봉 포함 전체,
    진입 시각 이후 시작 봉부터 판정하고 트레일링은 직전 20봉으로 갱신."""
    sign = 1 if trade["dir"] == "long" else -1
    stop = trade["stop"]
    trailing_active = False
    tp1_hit = trade.get("tp1Hit", False)
    for j, bar in enumerate(candles):
        if bar["start"] <= trade["entryTime"]:
            continue
        window = candles[max(0, j - TRAILING_BARS):j]
        if window:
            candidate = (min(c["low"] for c in window) if sign == 1
                         else max(c["high"] for c in window))
            if (candidate > stop) if sign == 1 else (candidate < stop):
                stop = candidate
                trailing_active = True
        trade["_trailingStop"] = stop
        if (bar["open"] <= stop) if sign == 1 else (bar["open"] >= stop):
            return bar["start"], bar["open"], "트레일링" if trailing_active else "초기손절", tp1_hit
        if (bar["high"] >= trade["tp1"]) if sign == 1 else (bar["low"] <= trade["tp1"]):
            tp1_hit = True
        stop_hit = bar["low"] <= stop if sign == 1 else bar["high"] >= stop
        if stop_hit:
            return bar["start"], stop, "트레일링" if trailing_active else "초기손절", tp1_hit
    trade["_tp1HitSeen"] = tp1_hit
    return None


def paper_update(on_progress=None):
    """열린 가상 포지션을 최신 봉으로 판정하고 성적표 데이터를 반환."""
    with _paper_lock:
        data = _paper_load()
        trades = data["trades"]
        open_trades = [t for t in trades if t["status"] == "open"]
        changed = False
        if open_trades:
            if on_progress:
                on_progress(f"가상 포지션 {len(open_trades)}건 판정 중…")
            now = now_ms()

            def fetch(trade):
                start = trade["entryTime"] - TRAILING_BARS * BAR_4H_MS
                try:
                    candles = klines_range(trade["symbol"], "240", BAR_4H_MS, start, now)
                except Exception:
                    candles = []
                price = None
                try:
                    r = bybit(f"/v5/market/tickers?category=linear&symbol={trade['symbol']}")
                    lst = r.get("list", [])
                    if lst:
                        price = float(lst[0]["lastPrice"])
                except Exception:
                    price = None
                return trade, candles, price

            with ThreadPoolExecutor(max_workers=10) as ex:
                results = list(ex.map(fetch, open_trades))
            for trade, candles, price in results:
                if trade["mode"] in ("pullback", "stage6", "structure",
                                     "arrow_pullback", "arrow_pullback60",
                                     "arrow_pullback20") \
                        and trade.get("entryBarStart"):
                    # 진입 봉(신호 다음 봉)부터 판정한다. 마감된 봉만 들어온다.
                    after = [c for c in candles
                             if c["start"] >= trade["entryBarStart"]]
                else:
                    after = [c for c in candles if c["start"] > trade["entryTime"]]
                if trade["mode"] == "box":
                    outcome = evaluate_paper_box(trade, candles)
                else:  # trend / ema200 / 기존 pullback·stage6·structure / 돌파 눌림 200·60·20선: 손절·1R절반+2R·42봉, 동시 도달 시 손절 우선
                    outcome = evaluate_paper_trend(trade, after)
                seen_tp1 = trade.pop("_tp1HitSeen", None)
                trailing_stop = trade.pop("_trailingStop", None)
                if outcome:
                    exit_time, exit_price, reason, tp1_hit = outcome
                    trade.update(status="closed", exitTime=exit_time,
                                 exitPrice=exit_price, reason=reason,
                                 tp1Hit=tp1_hit, netR=round(_net_r(trade, exit_price), 4))
                    changed = True
                else:
                    if trade.get("partialExit"):
                        changed = True
                    if seen_tp1 and not trade.get("tp1Hit"):
                        trade["tp1Hit"] = True
                        changed = True
                    if trailing_stop is not None:
                        trade["trailingLevel"] = trailing_stop
                    trade["_currentPrice"] = price if price else (
                        after[-1]["close"] if after else trade["entry"])
        if changed:
            _paper_save(data)
        return _paper_report(data)


def _paper_report(data):
    trades = data["trades"]
    closed = [t for t in trades if t["status"] == "closed"]
    open_trades = [t for t in trades if t["status"] == "open"]

    def bucket(label, subset):
        return {"label": label, "stat": stat_of(subset)}

    def band_of(t):
        score = t.get("score") or 0
        return "50–59" if score < 60 else "60–69" if score < 70 else "70+"

    trend_closed = [t for t in closed if t["mode"] == "trend"]
    ordered = sorted(closed, key=lambda x: (x["exitTime"], x["entryTime"]))
    cum = 0
    equity = [{"cumR": 0}]
    for t in ordered:
        cum += t["netR"]
        equity.append({"cumR": round2(cum)})

    open_rows = []
    for t in sorted(open_trades, key=lambda x: -x["entryTime"]):
        cur = t.pop("_currentPrice", t["entry"])
        sign = 1 if t["dir"] == "long" else -1
        cur_r = _net_r(t, cur)
        stop_level = t.get("trailingLevel", t["stop"]) if t["mode"] == "box" else t["stop"]
        open_rows.append({
            "symbol": t["symbol"], "base": t["base"], "mode": t["mode"],
            "dir": t["dir"], "score": t["score"], "trigger": t["trigger"],
            "grade": t.get("grade"), "kind": t.get("kind"),
            "kindLabel": t.get("kindLabel"),
            "checkScore": t.get("checkScore"),
            "btcAlign": t["btcAlign"], "entryTime": t["entryTime"],
            "exitMode": paper_exit_mode(t),
            "entry": t["entry"], "current": cur, "currentR": round2(cur_r),
            "stop": t["stop"], "stopLevel": stop_level,
            "tp1": t["tp1"], "tp2": t["tp2"], "tp1Hit": t.get("tp1Hit", False),
            "stopDistPct": round2(abs(cur - stop_level) / cur * 100),
            "tp2DistPct": None if t["tp2"] is None else round2(abs(t["tp2"] - cur) / cur * 100),
        })

    closed_rows = [{
        "symbol": t["symbol"], "base": t["base"], "mode": t["mode"],
        "dir": t["dir"], "score": t["score"], "trigger": t["trigger"],
        "grade": t.get("grade"), "kind": t.get("kind"),
        "kindLabel": t.get("kindLabel"), "checkScore": t.get("checkScore"),
        "btcAlign": t["btcAlign"], "entryTime": t["entryTime"],
        "exitMode": paper_exit_mode(t),
        "exitTime": t["exitTime"], "entry": t["entry"],
        "exitPrice": t["exitPrice"], "reason": t["reason"],
        "tp1Hit": t.get("tp1Hit", False), "netR": t["netR"],
    } for t in sorted(closed, key=lambda x: -x["exitTime"])[:50]]

    bands = [bucket(b, [t for t in trend_closed if band_of(t) == b])
             for b in ("50–59", "60–69", "70+")]
    compare = []
    for b in bands:
        compare.append({
            "label": b["label"], "backtestR": (PAPER_BACKTEST_REF or {}).get(b["label"]),
            "paperR": b["stat"]["expectancyR"], "trades": b["stat"]["trades"],
        })
    box_closed = [t for t in closed if t["mode"] == "box"]
    if box_closed:
        compare.append({
            "label": "박스 돌파 (기존 기록)", "backtestR": (PAPER_BACKTEST_REF or {}).get("box"),
            "paperR": stat_of(box_closed)["expectancyR"], "trades": len(box_closed),
        })
    ema_closed = [t for t in closed if t["mode"] == "ema200"]
    if ema_closed:
        compare.append({
            "label": "EMA200 눌림 (기존 기록)", "backtestR": None,
            "paperR": stat_of(ema_closed)["expectancyR"], "trades": len(ema_closed),
        })
    pullback_closed = [t for t in closed if t["mode"] == "pullback"]
    if pullback_closed:
        compare.append({
            "label": "눌림목 (기존 기록)", "backtestR": (PAPER_BACKTEST_REF or {}).get("pullback"),
            "paperR": stat_of(pullback_closed)["expectancyR"],
            "trades": len(pullback_closed),
        })
    structure_closed = [t for t in closed if t["mode"] == "structure"]
    if structure_closed:
        compare.append({
            "label": "구조전환 (기존 기록)", "backtestR": None,
            "paperR": stat_of(structure_closed)["expectancyR"],
            "trades": len(structure_closed),
        })
    arrow_closed = [t for t in closed if t["mode"] == "arrow_pullback"]
    compare.append({
        # 2026-12-28 검증값: 롱 96건 +0.198R (숏은 실전 제외)
        "label": "화살표 눌림 (롱만)", "backtestR": 0.198,
        "paperR": stat_of(arrow_closed)["expectancyR"],
        "trades": len(arrow_closed),
    })
    arrow60_closed = [t for t in closed
                      if t["mode"] == "arrow_pullback60"]
    compare.append({
        # 2026-12-28 검증값: 566건 +0.099R (롱 +0.143R·숏 +0.073R)
        "label": "60선돌파후 눌림", "backtestR": 0.099,
        "paperR": stat_of(arrow60_closed)["expectancyR"],
        "trades": len(arrow60_closed),
    })
    arrow20_closed = [t for t in closed
                      if t["mode"] == "arrow_pullback20"]
    compare.append({
        # 2026-12-28 검증값: 904건 +0.067R (롱 +0.064R·숏 +0.069R)
        "label": "20선돌파후 눌림", "backtestR": 0.067,
        "paperR": stat_of(arrow20_closed)["expectancyR"],
        "trades": len(arrow20_closed),
    })
    stage6_closed = [t for t in closed if t["mode"] == "stage6"]
    if stage6_closed:
        compare.append({
            "label": "스테이지6 (기존 기록)", "backtestR": None,
            "paperR": stat_of(stage6_closed)["expectancyR"],
            "trades": len(stage6_closed),
        })
    # 눌림목 등급별 (등급은 검증 전 가설). 등급이 없는 기존 기록은
    # "등급 없음 (기존 기록)"으로 따로 구분해 합계가 전체와 맞게 한다.
    by_pullback_grade = [
        b for b in (bucket(f"눌림목 {g}등급",
                           [t for t in pullback_closed
                            if t.get("grade") == g])
                    for g in ("A", "B", "C"))
        if b["stat"]["trades"]]
    ungraded = [t for t in pullback_closed
                if t.get("grade") not in ("A", "B", "C")]
    if ungraded:
        by_pullback_grade.append(bucket("등급 없음 (기존 기록)", ungraded))
    # 구조전환 종류별·객관 체크점수별 (기존 기록 집계용, 삭제된
    # 매매법이라 신규 기록은 없고 기존 기록만 보존·집계한다).
    by_structure_kind = [
        b for b in (bucket(STRUCTURE_KIND_LABELS[k],
                           [t for t in structure_closed
                            if t.get("kind") == k])
                    for k in ("continuation", "reversal", "sideways"))
        if b["stat"]["trades"]]
    by_structure_check = [
        b for b in (bucket("체크 4점 (강함)",
                           [t for t in structure_closed
                            if (t.get("checkScore") or 0) >= 4]),
                    bucket("체크 3점 (보통)",
                           [t for t in structure_closed
                            if t.get("checkScore") == 3]),
                    bucket("체크 2점 이하 (주의)",
                           [t for t in structure_closed
                            if t.get("checkScore") is not None
                            and t.get("checkScore") <= 2]))
        if b["stat"]["trades"]]
    triggers = sorted({t["trigger"] for t in closed})
    aligns = ["순행", "역행", "횡보", "판정불가"]
    return {
        "notice": _paper_notice[0],
        "overall": stat_of(closed),
        "equity": equity,
        "maxCumR": max((p["cumR"] for p in equity), default=0),
        "minCumR": min((p["cumR"] for p in equity), default=0),
        "byBand": bands,
        "byMode": [bucket("추세", trend_closed),
                   bucket("화살표 눌림 (롱만)", arrow_closed),
                   bucket("60선돌파후 눌림", arrow60_closed),
                   bucket("20선돌파후 눌림", arrow20_closed)]
                  + [bucket(label, subset) for label, subset in (
                      ("눌림목 (기존 기록)", pullback_closed),
                      ("구조전환 (기존 기록)", structure_closed),
                      ("스테이지6 (기존 기록)", stage6_closed),
                      ("박스 돌파 (기존 기록)", box_closed),
                      ("EMA200 눌림 (기존 기록)", ema_closed)) if subset],
        "byDir": [bucket("롱", [t for t in closed if t["dir"] == "long"]),
                  bucket("숏", [t for t in closed if t["dir"] == "short"])],
        "byTrigger": [bucket(tr, [t for t in closed if t["trigger"] == tr]) for tr in triggers],
        "byBtcAlign": [bucket(a, [t for t in closed if t["btcAlign"] == a])
                       for a in aligns if any(t["btcAlign"] == a for t in closed)],
        "compare": compare,
        "byExitMode": [
            bucket("옛 방식 전량 2R (full2r)",
                   [t for t in closed if paper_exit_mode(t) == "full2r"]),
            bucket("새 방식 1R 절반 + 2R 나머지 (half1r)",
                   [t for t in closed if paper_exit_mode(t) == "half1r"]),
        ],
        "byPullbackGrade": by_pullback_grade,
        "byStructureKind": by_structure_kind,
        "byStructureCheck": by_structure_check,
        "open": open_rows,
        "closedRecent": closed_rows,
        "openCount": len(open_trades),
        "closedCount": len(closed),
        "totalRecorded": len(trades),
    }


def paper_reset():
    with _paper_lock:
        _paper_save({"version": 1, "trades": []})
        _paper_notice[0] = None
        return _paper_report({"version": 1, "trades": []})


# ---------- 폰 Space와 기록 교환 (JSON 파일 병합) ----------
# Space 액션은 인증 세션 전용이라 외부 PC에서 직접 호출할 수 없어,
# paper_trades.json 파일({version: 1, trades: [...]})을 주고받는 것이
# 폰·PC 기록을 맞추는 다리다. 가져오기는 덮어쓰기가 아니라 병합이다:
#  - 같은 기록 판정: 모드+종목+방향+signalTime(없으면 entryTime)
#  - 같은 기록이 이미 종료(closed)면 절대 덮어쓰지 않음
#  - 열린(open) 기록에 종료본이 오면 종료 필드만 반영
#  - 새 열린 기록은 같은 종목·방향 열린 기록이 있으면 중복 차단
#  - 병합 뒤 기존 paper_update 판정 로직으로 다시 판정
# 기존 스캔 기록·판정 로직은 바꾸지 않는다.
# pullback/structure는 삭제된 매매법의 기존 기록 가져오기·판정용으로만
# 남긴다 (신규 스캔 기록은 만들지 않음).
PAPER_MODES = {"trend", "pullback", "structure", "box", "ema200", "stage6",
               "arrow_pullback", "arrow_pullback60", "arrow_pullback20"}


def _paper_num(value):
    if isinstance(value, bool) or not isinstance(value, (int, float)):
        return None
    value = float(value)
    return value if math.isfinite(value) else None


def _paper_trade_key(trade):
    """중복 판정 키: 모드+종목+방향+signalTime(없으면 entryTime).

    모드를 넣어야 같은 종목·같은 신호 봉의 60선/20선 기록이 서로
    중복으로 사라지지 않는다.
    """
    if not isinstance(trade, dict):
        return None
    symbol, direction = trade.get("symbol"), trade.get("dir")
    when = _paper_num(trade.get("signalTime")) or _paper_num(trade.get("entryTime"))
    if not isinstance(symbol, str) or direction not in ("long", "short") or not when:
        return None
    return trade.get("mode") or "trend", symbol, direction, int(when)


def _paper_normalize_import(raw):
    """가져온 기록 1건을 기존 판정 로직이 읽을 수 있는 형태로 정리한다.

    판정에 꼭 필요한 값(종목·방향·진입 시각·진입가·손절가, 종료본은
    종료 시각·가격)이 없으면 None을 돌려 건너뛴다. 등급·종류 같은
    부가 필드는 그대로 보존하고, 내부용 _ 필드는 버린다.
    """
    if not isinstance(raw, dict):
        return None
    symbol = raw.get("symbol")
    if not isinstance(symbol, str):
        return None
    symbol = symbol.strip().upper()
    if not re.fullmatch(r"[A-Z0-9]{2,24}USDT", symbol):
        return None
    direction = raw.get("dir")
    if direction not in ("long", "short"):
        return None
    mode = raw.get("mode") or "trend"
    if mode not in PAPER_MODES:
        return None
    if mode == "arrow_pullback" and direction != "long":
        return None  # 200선 화살표 눌림은 롱만 (숏 기록 금지, 60/20선은 둘 다)
    entry_time = _paper_num(raw.get("entryTime"))
    entry = _paper_num(raw.get("entry"))
    stop = _paper_num(raw.get("stop"))
    if (not entry_time or entry_time <= 0 or not entry or entry <= 0
            or not stop or stop <= 0 or entry == stop):
        return None
    sign = 1 if direction == "long" else -1
    risk = abs(entry - stop)
    status = raw.get("status")
    if status not in ("open", "closed"):
        status = ("closed" if _paper_num(raw.get("exitTime"))
                  and _paper_num(raw.get("exitPrice")) else "open")
    trade = {k: json.loads(json.dumps(v)) for k, v in raw.items()
             if not k.startswith("_")}
    tp1 = _paper_num(raw.get("tp1"))
    tp2 = _paper_num(raw.get("tp2"))
    trade.update({
        "id": raw.get("id") if isinstance(raw.get("id"), str) and raw.get("id")
              else f"{int(entry_time)}-{symbol}-{direction}-{mode}-import",
        "mode": mode, "symbol": symbol,
        "base": raw.get("base") if isinstance(raw.get("base"), str) and raw.get("base")
                else symbol[:-4],
        "dir": direction, "score": _paper_num(raw.get("score")),
        "trigger": raw.get("trigger")
                   if isinstance(raw.get("trigger"), str) and raw.get("trigger") else mode,
        "btcAlign": raw.get("btcAlign")
                    if isinstance(raw.get("btcAlign"), str) and raw.get("btcAlign")
                    else "판정불가",
        "entryTime": int(entry_time), "entry": entry, "stop": stop,
        "tp1": tp1 if tp1 and tp1 > 0 else entry + sign * risk,
        # 박스 기존 기록은 tp2가 없을 수 있다 (트레일링 판정이라 불필요).
        "tp2": (tp2 if tp2 and tp2 > 0 else None) if mode == "box"
               else (tp2 if tp2 and tp2 > 0 else entry + sign * 2 * risk),
        "risk": risk, "status": status, "tp1Hit": bool(raw.get("tp1Hit")),
    })
    if raw.get("exitMode") in ("half1r", "full2r"):
        trade["exitMode"] = raw["exitMode"]  # 병합 시 청산 방식 보존
    else:
        trade.pop("exitMode", None)  # 없는 옛 기록은 full2r로 간주
    signal_time = _paper_num(raw.get("signalTime"))
    if signal_time:
        trade["signalTime"] = int(signal_time)
    else:
        trade.pop("signalTime", None)
    entry_bar = _paper_num(raw.get("entryBarStart"))
    if entry_bar:
        trade["entryBarStart"] = int(entry_bar)
    else:
        trade.pop("entryBarStart", None)
    if status == "closed":
        exit_time = _paper_num(raw.get("exitTime"))
        exit_price = _paper_num(raw.get("exitPrice"))
        if not exit_time or exit_time <= 0 or not exit_price or exit_price <= 0:
            return None
        net_r = _paper_num(raw.get("netR"))
        trade.update(
            exitTime=int(exit_time), exitPrice=exit_price,
            reason=raw.get("reason")
                   if isinstance(raw.get("reason"), str) and raw.get("reason") else "종료",
            netR=round(net_r, 4) if net_r is not None
                 else round(_net_r(trade, exit_price), 4))
    else:
        trade.update(exitTime=None, exitPrice=None, reason=None, netR=None)
    return trade


def paper_import_merge(existing, incoming):
    """기존 기록에 가져온 기록을 병합한다. (병합 목록, 건수 dict) 반환.

    입력 목록은 바꾸지 않는다. 건수는 added(새로 추가)/updated(열린
    기록에 종료 반영)/skipped(중복·형식 오류로 건너뜀)다.
    """
    merged = [{k: json.loads(json.dumps(v)) for k, v in t.items()
               if not k.startswith("_")} if isinstance(t, dict) else t
              for t in existing]
    by_key = {}
    open_counts = {}
    for trade in merged:
        key = _paper_trade_key(trade)
        if key and key not in by_key:
            by_key[key] = trade
        if (isinstance(trade, dict) and trade.get("status") == "open"
                and isinstance(trade.get("symbol"), str)
                and trade.get("dir") in ("long", "short")):
            open_key = (trade["symbol"], trade["dir"])
            open_counts[open_key] = open_counts.get(open_key, 0) + 1
    added = updated = skipped = 0
    for raw in incoming:
        trade = _paper_normalize_import(raw)
        if trade is None:
            skipped += 1
            continue
        key = _paper_trade_key(trade)
        current = by_key.get(key)
        if current is not None:
            if current.get("status") == "closed":
                skipped += 1  # 종료 기록은 덮어쓰지 않음 (되살리기도 없음)
                continue
            if trade["status"] != "closed":
                skipped += 1  # 같은 열린 기록 중복
                continue
            # open -> closed: 종료 필드만 반영, 진입 계획은 기존 것 유지.
            current.update(
                status="closed", exitTime=trade["exitTime"],
                exitPrice=trade["exitPrice"], reason=trade["reason"],
                netR=trade["netR"],
                tp1Hit=bool(current.get("tp1Hit")) or trade["tp1Hit"])
            if _paper_num(trade.get("trailingLevel")):
                current["trailingLevel"] = trade["trailingLevel"]
            if "exitMode" not in current and trade.get("exitMode"):
                current["exitMode"] = trade["exitMode"]
            open_key = (current["symbol"], current["dir"])
            if open_counts.get(open_key):
                open_counts[open_key] -= 1
            updated += 1
            continue
        if (trade["status"] == "open"
                and open_counts.get((trade["symbol"], trade["dir"]))):
            skipped += 1  # 열린 종목·방향 중복 차단
            continue
        merged.append(trade)
        by_key[key] = trade
        if trade["status"] == "open":
            open_key = (trade["symbol"], trade["dir"])
            open_counts[open_key] = open_counts.get(open_key, 0) + 1
        added += 1
    return merged, {"added": added, "updated": updated, "skipped": skipped}


def paper_import(payload):
    """내보낸 기록 파일({version: 1, trades: [...]})을 병합하고 판정한다."""
    if isinstance(payload, list):
        incoming = payload
    elif isinstance(payload, dict) and isinstance(payload.get("trades"), list):
        if payload.get("version") not in (None, 1):
            raise ValueError("기록 파일 버전이 맞지 않습니다. "
                             "폰/PC 성적표에서 내보낸 paper_trades.json 파일을 선택하세요.")
        incoming = payload["trades"]
    else:
        raise ValueError("기록 파일 형식이 아닙니다. "
                         "폰/PC 성적표에서 내보낸 paper_trades.json 파일을 선택하세요.")
    with _paper_lock:
        data = _paper_load()
        merged, counts = paper_import_merge(data["trades"], incoming)
        if counts["added"] or counts["updated"]:
            _paper_save({"version": 1, "trades": merged})
    # 가져온 열린 기록도 기존 판정 로직으로 바로 판정한다.
    report = paper_update()
    return {"ok": True, **counts, "total": len(incoming), "paper": report}


def paper_export():
    """기록 전체를 {version: 1, trades: [...]} 형식으로 내보낸다.

    내보내기 전에 열린 기록을 최신 봉으로 판정해 종료 결과가 반영된
    파일을 주고, 내부용 _ 필드는 빼고 내보낸다.
    """
    paper_update()
    with _paper_lock:
        data = _paper_load()
    trades = [{k: v for k, v in t.items() if not k.startswith("_")}
              if isinstance(t, dict) else t for t in data["trades"]]
    return {"version": 1, "trades": trades}


# ---------- 웹 화면 (원본 App.tsx / Backtest.tsx 구성 이식) ----------

PAGE = r"""<!DOCTYPE html>
<html lang="ko">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>바이비트 선물 종목 스캐너 (파이썬 로컬)</title>
<style>
/* v40 화면 리디자인 (표시 전용): 밝은 배경·흰 카드·둥근 모서리·넉넉한 여백.
   겹침 방지 규칙: 모든 가로줄은 flex-wrap, 배지는 줄바꿈 허용, 표는 가로 스크롤
   상자(.table-wrap), 차트는 너비 100% 반응형, 긴 글자·숫자는 overflow-wrap. */
:root{color-scheme:light;--bg:#f4f6f8;--surface:#fff;--surface2:#eef2f5;--text:#14181d;--dim:#5d6874;--border:#dde3e9;--accent:#0a8a5f;--on-accent:#fff;--long:#0a8a5f;--short:#d92d3a;--warn:#b7791f;--entry:#0969da;--gold:#9a6b00;--gold-strong:#b8860b;--ema50:#6d28d9;--teal:#0f766e;--teal-strong:#0b5f57;--arrow:#be185d;--line60:#7c3aed;--line20:#0e7490;--shadow:0 2px 10px rgba(20,24,29,.07),0 1px 3px rgba(20,24,29,.05)}
*{box-sizing:border-box}
html,body{overflow-x:clip}
body{margin:0;background:var(--bg);color:var(--text);font-family:-apple-system,"Segoe UI","Malgun Gothic",sans-serif;font-size:16px;line-height:1.55;overflow-wrap:break-word}
main{max-width:880px;margin:0 auto;padding:20px 18px 48px;min-width:0}
h1,h2,h3{line-height:1.3;overflow-wrap:anywhere}
.num{font-family:ui-monospace,SFMono-Regular,Menlo,Consolas,monospace;font-variant-numeric:tabular-nums}
button,select,input{min-height:44px;font:inherit;color:inherit;max-width:100%}
button{cursor:pointer;border:0;background:none}
button:focus-visible,input:focus-visible,select:focus-visible,summary:focus-visible{outline:3px solid color-mix(in srgb,var(--entry) 55%,transparent);outline-offset:2px}
.card{background:var(--surface);border:1px solid var(--border);border-radius:16px;padding:18px;box-shadow:var(--shadow);min-width:0;overflow-wrap:break-word}
.hl{display:inline-block;border-radius:6px;padding:1px 6px;font-weight:700;overflow-wrap:anywhere}
.btn{background:var(--accent);color:var(--on-accent);border-radius:12px;padding:8px 20px;font-weight:800;font-size:16px;box-shadow:var(--shadow)}
.btn:disabled{opacity:.5;cursor:default}
.btn-outline{background:var(--surface);border:1.5px solid var(--accent);color:var(--accent);border-radius:12px;padding:8px 16px;font-weight:700}
.dim{color:var(--dim)}.small{font-size:14px}.xs{font-size:13px}
input,select{border:1px solid var(--border);background:var(--surface);border-radius:10px;padding:8px 12px;min-width:0}
.chiprow{display:flex;flex-wrap:wrap;gap:8px;margin-top:10px}
.chiprow button{flex:1 1 140px;border:1px solid var(--border);border-radius:12px;padding:8px 10px;font-size:15px;font-weight:700;background:var(--surface);color:var(--dim);overflow-wrap:anywhere;line-height:1.35}
.chiprow button.on{color:var(--text);border-color:currentColor;box-shadow:inset 0 0 0 1.5px currentColor;font-weight:800}
ul.rows{list-style:none;margin:0;padding:0;display:flex;flex-direction:column;gap:16px;min-width:0}
.plan{background:var(--surface2);border-radius:14px;padding:14px;margin-top:12px;min-width:0}
.plan-grid{display:grid;gap:8px;margin-top:8px;grid-template-columns:repeat(auto-fit,minmax(min(150px,100%),1fr))!important}
.cell{border-radius:10px;padding:10px 12px;text-align:left;min-width:0;width:100%;overflow-wrap:anywhere}
.cell .lab{display:block;font-size:12.5px;font-weight:800;line-height:1.35}
.cell .val{display:block;font-weight:800;white-space:normal;overflow-wrap:anywhere;line-height:1.3}
.cell .sub{display:block;font-size:12.5px;color:var(--dim);line-height:1.4;overflow-wrap:anywhere}
.warnbox{border-radius:10px;padding:10px 12px;font-size:14px;font-weight:700;color:var(--warn);line-height:1.55;overflow-wrap:anywhere}
.market-chip{display:inline-block;border-radius:999px;padding:3px 10px;font-size:12.5px;font-weight:800;margin-top:8px;overflow-wrap:anywhere;line-height:1.4}
.badge{display:inline-flex;align-items:center;gap:4px;max-width:100%;border-radius:999px;padding:3px 10px;font-size:12.5px;font-weight:800;line-height:1.4;white-space:normal;overflow-wrap:anywhere;vertical-align:middle}
.badge svg{flex:none}
.scorebar{display:flex;align-items:center;gap:8px;margin-top:8px;min-width:0}
.scorebar .track{display:flex;height:8px;flex:1;min-width:0;overflow:hidden;border-radius:99px;background:var(--surface2)}
details.guide{background:var(--surface);border:1px solid var(--border);border-radius:16px;margin-top:16px;box-shadow:var(--shadow);min-width:0}
details.guide>summary{padding:16px 18px;font-weight:800;font-size:16px;cursor:pointer;list-style:none;line-height:1.45;overflow-wrap:anywhere;display:flex;flex-wrap:wrap;gap:6px 8px;align-items:center}
details.guide>summary>span:last-child{margin-left:auto}
details.guide .body{border-top:1px solid var(--border);padding:16px 18px;line-height:1.65;font-size:15px;overflow-wrap:break-word}
details.guide h2{font-size:16.5px;margin:18px 0 6px}details.guide h2:first-child{margin-top:0}
details.guide ul,details.guide ol{margin:6px 0;padding-left:22px;color:var(--dim)}
details.guide p{color:var(--dim);margin:6px 0}
details.fold-note{margin-top:10px;border:1px solid var(--border);border-radius:12px;background:var(--surface2);padding:4px 14px}
details.fold-note>summary{padding:10px 0;font-weight:800;font-size:15px;cursor:pointer;list-style:none}
.note{background:var(--surface2);border-radius:12px;padding:12px 14px;font-size:14px;color:var(--dim);line-height:1.65;overflow-wrap:break-word}
.table-wrap{overflow-x:auto;-webkit-overflow-scrolling:touch;max-width:100%;border:1px solid var(--border);border-radius:12px;margin-top:8px;background:var(--surface)}
table.stat{width:100%;min-width:560px;border-collapse:collapse;font-size:14px}
table.stat th,table.stat td{border-bottom:1px solid var(--border);padding:9px 10px;text-align:right;white-space:nowrap;vertical-align:top}
table.stat th:first-child,table.stat td:first-child{text-align:left;white-space:normal;min-width:150px;overflow-wrap:anywhere;line-height:1.45}
table.stat tr:last-child td{border-bottom:0}
table.stat th{color:var(--dim);font-weight:700;background:var(--surface2)}
.grid4{display:grid;grid-template-columns:repeat(4,minmax(0,1fr));gap:10px;text-align:center}
.grid2{display:grid;grid-template-columns:repeat(2,minmax(0,1fr));gap:12px}
a{color:var(--accent)}
.sticky-bar{position:sticky;top:8px;z-index:50;background:var(--surface);border:1px solid var(--border);border-radius:16px;padding:10px 16px;margin:0 0 16px;display:flex;flex-wrap:wrap;gap:6px 16px;align-items:center;font-size:14.5px;line-height:1.45;box-shadow:0 6px 20px rgba(20,24,29,.13)}
.sticky-bar>*{min-width:0;overflow-wrap:anywhere}
.card-first-line{display:flex;align-items:center;gap:6px 12px;flex-wrap:wrap;min-width:0}
.card-second-line{display:flex;align-items:center;gap:6px;flex-wrap:wrap;margin-top:8px;min-width:0}
.card-second-line .badge{font-size:12.5px!important;padding:3px 10px!important}
.sym{font-size:21px;font-weight:800;letter-spacing:.01em;overflow-wrap:anywhere}
.key-num{font-size:16.5px;white-space:normal;overflow-wrap:anywhere}
.score-big{margin-left:auto;font-size:22px;font-weight:800;white-space:nowrap}
.section-head{margin:22px 0 10px}
.section-head h2{font-size:20px;margin:0}
.section-head p{margin:4px 0 0}
.app-head{display:flex;flex-wrap:wrap;justify-content:space-between;gap:14px;align-items:flex-start}
.app-actions{display:flex;flex-wrap:wrap;gap:8px;flex:1 1 300px;justify-content:flex-end}
.market-card{margin-top:16px}
.market-headline{font-size:25px;font-weight:900;line-height:1.35;overflow-wrap:anywhere}
.market-lines{margin-top:10px;display:flex;flex-direction:column;gap:5px;font-size:15px;line-height:1.6}
.market-line{overflow-wrap:anywhere}
.market-conclusion{font-size:16.5px;font-weight:800;line-height:1.6;margin:12px 0 0;background:var(--surface2);border-radius:12px;padding:12px 14px;overflow-wrap:anywhere}
.chart-wrap{margin-top:12px;min-width:0}
.chart-box{display:flex;width:100%;max-width:100%;background:var(--surface);border:1px solid var(--border);border-radius:12px;padding:6px 2px 6px 6px;overflow:hidden}
.chart-svg{flex:1 1 auto;width:100%;min-width:0;max-width:100%;display:block}
.chart-labels{position:relative;flex:0 1 118px;min-width:84px}
.chart-label{position:absolute;left:4px;right:0;transform:translateY(-50%);white-space:normal;overflow-wrap:anywhere;font-size:11.5px;font-weight:800;line-height:1.25;padding-left:5px}
figure{margin:0;max-width:100%}figure svg{width:100%;height:auto;display:block}
.bybit{display:inline-flex;cursor:pointer;color:var(--text);min-height:44px;align-items:center;justify-content:center;border:1.5px solid var(--border);background:var(--surface2);border-radius:12px;padding:8px 14px;font-size:14px;font-weight:700;text-decoration:none;white-space:normal;text-align:center;overflow-wrap:anywhere}
.filter-row{display:flex;flex-wrap:wrap;gap:10px;align-items:center;margin-top:12px}
.filter-row input{flex:1 1 180px}
.filter-row label{display:flex;gap:8px;align-items:center;flex-wrap:wrap}
.seg-row{display:flex;flex-wrap:wrap;gap:6px;margin-top:6px}
.seg-row button{flex:1 1 56px;border-radius:10px;padding:8px 4px;font-size:14px;font-weight:800}
@media(max-width:640px){
 main{padding:14px 12px 40px}
 body{font-size:15.5px}
 .card{padding:15px}
 .grid4{grid-template-columns:repeat(2,minmax(0,1fr))}
 .grid2{grid-template-columns:minmax(0,1fr)}
 .chiprow button{flex-basis:calc(50% - 8px)}
 .app-actions{justify-content:flex-start}
 .app-actions button{flex:1 1 44%}
 .market-headline{font-size:22px}
 .sym{font-size:19px}
 .score-big{font-size:20px;margin-left:0}
 .chart-labels{flex-basis:92px;min-width:72px}
 .chart-label{font-size:10.5px}
 table.stat{min-width:520px}
 .sticky-bar{top:6px;padding:9px 12px;font-size:14px}
}
</style>
</head>
<body>
<main id="app"></main>
<script>
"use strict";
const $app=document.getElementById('app');
const esc=s=>String(s).replace(/[&<>"']/g,c=>({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[c]));
const fmtPrice=p=>p>=1000?p.toLocaleString('en-US',{maximumFractionDigits:1}):p>=10?p.toFixed(2):p>=0.1?p.toFixed(4):p.toPrecision(3);
const fmtUsd=v=>v>=1e9?'$'+(v/1e9).toFixed(2)+'B':v>=1e6?'$'+(v/1e6).toFixed(0)+'M':'$'+(v/1e3).toFixed(0)+'K';
const pct=(v,d=1)=>v===null||v===undefined?'—':(v>0?'+':'')+v.toFixed(d)+'%';
const colorOf=v=>v===null||v===undefined||v===0?'var(--dim)':v>0?'var(--long)':'var(--short)';
const bybitUrl=s=>'https://www.bybit.com/trade/usdt/'+encodeURIComponent(s);
// 카드 버튼은 기본 브라우저(웨일 등) 링크가 아니라 로컬 서버를 거쳐 크롬으로 연다.
// 크롬을 못 찾으면 서버가 기본 브라우저로 열고, 그 사실을 화면 안내로 알린다.
function showOpenNotice(msg,warn,url){let el=document.getElementById('open-bybit-notice');
 if(!el){el=document.createElement('div');el.id='open-bybit-notice';
  el.style.cssText='position:fixed;left:50%;transform:translateX(-50%);bottom:18px;z-index:99;max-width:min(92vw,560px);border-radius:10px;padding:10px 14px;font-size:13px;font-weight:600;line-height:1.5;box-shadow:0 6px 24px rgba(0,0,0,.25)';
  document.body.appendChild(el)}
 el.style.background=warn?'var(--warn)':'var(--surface)';el.style.color=warn?'#14181d':'var(--text)';
 el.style.border='1px solid var(--border)';el.textContent=msg;
 if(url){const a=document.createElement('a');a.href=url;a.target='_blank';a.rel='noopener noreferrer';
  a.textContent=' 직접 열기 ↗';a.style.color='inherit';a.style.textDecoration='underline';el.appendChild(a)}
 el.style.display='block';clearTimeout(window._openNoticeT);
 window._openNoticeT=setTimeout(()=>{el.style.display='none'},7000)}
async function openBybit(symbol,btn){const old=btn?btn.textContent:'';
 if(btn){btn.disabled=true;btn.textContent='크롬으로 여는 중…'}
 try{const res=await fetch('/api/open-bybit',{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify({symbol})});
  const data=await res.json().catch(()=>({}));
  if(res.ok&&data.ok&&data.browser==='chrome')showOpenNotice(data.message||('크롬으로 '+symbol+' 페이지를 열었습니다.'),false);
  else if(res.ok&&data.ok)showOpenNotice(data.message||'크롬을 찾지 못해 기본 브라우저로 열었습니다.',true);
  else showOpenNotice(data.message||'바이비트 페이지를 열지 못했습니다.',true,bybitUrl(symbol));
 }catch(e){showOpenNotice('로컬 서버에 연결하지 못해 크롬으로 열지 못했습니다.',true,bybitUrl(symbol))}
 finally{if(btn){btn.disabled=false;btn.textContent=old}}}
const bybitButton=(symbol,style)=>`<button type="button" class="bybit"${style?` style="${style}"`:''} onclick="openBybit('${symbol}',this)">바이비트에서 열기 (크롬) ↗</button>`;
const grade=s=>s>=70?'과확장 주의':s>=60?'검증 우선 구간':s>=50?'관찰 중':'약함';
// 점수 표시: 등급 판정(60/70 경계)과 어긋나지 않게 소수 1자리까지 그대로 보여준다.
// 예: 69.5점은 60점대 구간이므로 "70"이 아니라 "69.5"로 표시한다 (정수면 정수로).
const fmtScore=v=>Number.isInteger(v)?String(v):v.toFixed(1);
// 마감봉 참고 등급: 마감 점수 60–69점·돌파 아님은 '마감봉 참고'일 뿐
// 진입 후보가 아니다 (실시간 본선). BTC 방향은 등급에 넣지 않는다.
// 백테스트 근거 (옛 방식 수치 — 재검증 필요: 60-69점 +0.109R, 70+ +0.057R, 50점대 -0.047R, 돌파 -0.020R)
function entryTier(item){if(!item)return null;const score=item.score;
 if(score>=70)return{tier:'over',label:'과확장 주의',color:'#e07b00'};
 if(score>=60){
  if(item.side&&item.side.triggerKind==='돌파')return{tier:'goldish',label:'60점대 · 돌파 주의',color:'var(--gold)'};
  return{tier:'closedRef',label:'마감봉 참고',color:'var(--gold)'}}
 if(score>=50)return{tier:'watch',label:'관찰 중',color:'var(--dim)'};
 return{tier:'weak',label:'약함',color:'var(--dim)'}}
const isClosedRef=item=>{const t=entryTier(item);return!!t&&t.tier==='closedRef'};
// --- 실시간 본선 (2026-12-31) ---
// 서버가 임시봉(지금 가격으로 마감 가정)으로 계산한 row.live를 읽는다.
// 옛 저장 스캔(live 없음)은 실시간 후보가 없는 것으로 본다.
// 진입자리 전체 카드 = 지금 실시간 후보(60–69점·돌파 아님·과열 아님,
// BTC 조건 없음)만. 마감봉만 좋으면 '마감봉 참고'로 묶음에만 둔다.
// 실시간 후보이면서 마감봉도 좋으면 보조 표시를 붙인다.
const liveSideOf=(row,dir)=>row&&row.live?row.live[dir]||null:null;
const isLiveCandidate=(row,dir)=>{const l=liveSideOf(row,dir);return!!(l&&l.candidate&&l.stop!=null&&l.riskPct!=null&&l.trend)};
const hasLiveCandidate=row=>isLiveCandidate(row,'long')||isLiveCandidate(row,'short');
function liveState(item){const{row,dir}=item;const oppDir=dir==='long'?'short':'long';
 const closedRef=isClosedRef(item);const live=liveSideOf(row,dir);const opp=liveSideOf(row,oppDir);
 const liveCand=!!(live&&live.candidate);const oppCand=!!(opp&&opp.candidate);
 const warn=livePriceWarning(row,dir);
 const both=liveCand&&closedRef&&!warn;
 return{kind:both?'both':liveCand?'live':'none',closedRef,live,opp,oppDir,liveCand,oppCand,warn}}
const effectiveSide=item=>{const st=liveState(item);return st.liveCand?st.live:item.side};
const effectiveEntry=item=>{const st=liveState(item);return st.liveCand&&isFinite(item.row.livePrice)&&item.row.livePrice>0?item.row.livePrice:item.row.price};
const isGoodItem=item=>liveState(item).kind!=='none';
function liveBadgesHtml(item){const st=liveState(item);const oppKo=st.oppDir==='long'?'롱':'숏';
 const oppBadge=st.oppCand&&!st.liveCand?`<span class="badge" style="color:#fff;background:var(--teal-strong);border:1px solid var(--teal);font-size:11px;padding:2px 7px">◆ 실시간 반대 방향 ${oppKo} ${st.opp.score.toFixed(1)}/85점</span>`:'';
 if(st.liveCand)return `<span class="badge" style="color:#fff;background:var(--teal-strong);border:1px solid var(--teal);font-size:12px;padding:3px 9px;font-weight:800">★ 실시간 진입 후보 ${st.live.score.toFixed(1)}/85점</span>${st.kind==='both'?' <span class="badge" style="color:var(--gold);background:color-mix(in srgb,var(--gold-strong) 18%,transparent);border:1px solid var(--gold-strong);font-size:11px;padding:2px 7px">마감봉도 좋음</span>':''}`;
 if(st.closedRef)return `<span class="badge" style="color:var(--gold);background:color-mix(in srgb,var(--gold-strong) 14%,transparent);border:1px dashed var(--gold-strong);font-size:12px;padding:3px 9px;font-weight:700">마감봉 참고 ${item.score.toFixed(1)}/85점</span>${oppBadge?' '+oppBadge:''}`;
 return oppBadge}
function liveCardStyle(item,padZero){const kind=liveState(item).kind;const pad=padZero?'padding:0;':'';
 if(kind==='both')return `${pad}border:2px solid var(--gold-strong);outline:2px solid var(--teal);outline-offset:2px;box-shadow:0 0 0 5px color-mix(in srgb,var(--teal) 25%,transparent);background:linear-gradient(135deg,color-mix(in srgb,var(--gold-strong) 12%,var(--surface)),color-mix(in srgb,var(--teal) 12%,var(--surface)))`;
 if(kind==='live')return `${pad}border:2px solid var(--teal);background:color-mix(in srgb,var(--teal) 9%,var(--surface))`;
 return null}
const liveEmaOverheat=(row,dir)=>{const l=liveSideOf(row,dir);return !!(l&&l.score>=60&&l.score<70&&l.ema20DistAtr!=null&&l.ema20DistAtr>=1.5)};
function liveOverheatHtml(item){const{row,dir}=item;if(!liveEmaOverheat(row,dir))return'';const l=liveSideOf(row,dir);const moved=dir==='long'?'이미 너무 올라간 롱':'이미 너무 내려간 숏';return `<p class="xs" style="margin:6px 0 0;border-radius:6px;padding:6px 8px;font-weight:800;color:#fff;background:#c2410c">⚠ 실시간 과열 보류 — EMA20에서 방향 쪽 ${l.ema20DistAtr.toFixed(2)}×ATR 벌어짐 (기준 1.5×ATR). ${moved}이라 실시간 점수 ${l.score.toFixed(1)}/85점이어도 추격 주의, 실시간 후보에서 제외했습니다.</p>`}
function liveNoteHtml(item){const st=liveState(item);const over=liveOverheatHtml(item);if(over)return over;
 const scanTime=scan&&scan.asOf?new Date(scan.asOf).toLocaleTimeString('ko-KR',{hour:'2-digit',minute:'2-digit'}):'';
 const volNote=item.row&&item.row.live?`<p class="xs dim" style="margin:4px 0 0">가격 기준: 스캔 시각 ${scanTime} 현재가 · 실시간 거래량은 진행분 환산${item.row.liveVolumeEstimated===false?' (진행 중 봉 거래량을 못 구해 직전봉 값 사용)':''}</p>`:'';
 if(st.kind==='both')return `<p class="xs" style="margin:6px 0 0;border-radius:6px;padding:6px 8px;font-weight:700;color:var(--text);background:color-mix(in srgb,var(--teal) 14%,transparent)">★ 지금 실시간 진입 후보입니다 (실시간 ${st.live.score.toFixed(1)}/85점). 마감봉 점수 ${item.score.toFixed(1)}/85점도 같은 방향으로 좋습니다.</p>`+volNote;
 if(st.kind==='live')return `<p class="xs" style="margin:6px 0 0;border-radius:6px;padding:6px 8px;font-weight:600;color:var(--text);background:color-mix(in srgb,var(--teal) 14%,transparent)">★ 지금 실시간 진입 후보입니다 — 지금 가격으로 봉이 마감하면 ${st.live.score.toFixed(1)}/85점입니다. 마감봉 점수는 ${item.score.toFixed(1)}/85점 참고입니다. 지금 가격 기준이라 시간이 지나면 사라질 수 있으니 진입 직전에 다시 스캔하세요.</p>`+volNote;
 if(st.closedRef)return `<p class="xs" style="margin:6px 0 0;border-radius:6px;padding:6px 8px;font-weight:600;color:var(--text);background:color-mix(in srgb,var(--gold-strong) 12%,transparent)">마감봉 참고 — 마감봉은 ${item.score.toFixed(1)}/85점이었지만 지금 실시간 조건이 아니어서 진입자리가 아닙니다${st.live?` (실시간 ${st.live.score.toFixed(1)}/85점)`:''}.</p>`+volNote;
 return volNote}
const hl=(color,text)=>`<span class="hl" style="color:${color};background:color-mix(in srgb,${color} 16%,transparent)">${text}</span>`;
const fmtUsdtVal=v=>v.toLocaleString('en-US',{minimumFractionDigits:v>=1000?0:2,maximumFractionDigits:v>=1000?0:2});
const fmtQty=q=>Number(q.toPrecision(6)).toLocaleString('en-US',{maximumFractionDigits:10});
const qtyCopyText=q=>{const v=Number(q.toPrecision(6));return v>0&&v<0.0001?v.toFixed(10).replace(/0+$/,'').replace(/\.$/,''):String(v)};
async function copyText(text,btn){try{await navigator.clipboard.writeText(text)}catch(e){const ta=document.createElement('textarea');ta.value=text;document.body.appendChild(ta);ta.select();document.execCommand('copy');ta.remove()}if(btn){const old=btn.dataset.lab||btn.textContent;btn.dataset.lab=old;const lab=btn.querySelector('.lab');if(lab){const o=lab.textContent;lab.textContent='복사됨 ✓';setTimeout(()=>lab.textContent=o,1500)}}}

// 저장값이 깨졌거나 형식이 바뀌었으면 기본값으로 시작한다 (화면이 죽지 않게).
function loadStored(key,fallback,valid){try{const v=JSON.parse(localStorage.getItem(key)||'null');return valid(v)?v:fallback}catch(e){return fallback}}
let scan=loadStored('pyScannerScan',null,v=>v===null||(!!v&&typeof v==='object'&&Array.isArray(v.rows)));
let watchlist=new Set(loadStored('pyScannerWatch',[],v=>Array.isArray(v)&&v.every(x=>typeof x==='string')));
let sizingText=loadStored('pyScannerSizing',{account:'',risk:'1',leverage:'5',fx:'1400'},v=>!!v&&typeof v==='object'&&['account','risk','leverage'].every(k=>typeof v[k]==='string')&&(v.fx===undefined||typeof v.fx==='string'));
if(typeof sizingText.fx!=='string'||sizingText.fx.trim()==='')sizingText.fx='1400';
let dirFilter='all',search='',minScore=40,sortBy='score',expanded=null,liveOnly=false;
let scanTab='trend';
let scanning=false,progress='',scanError=null;
let restOpen=false,restExpanded=null;
let bt={mode:'trend',days:180,topN:20,minScore:40,fee:0.055,slip:0.02,running:false,progress:'',error:null,result:null};
// 돌파 눌림(200/60/20선) 탭 기본값: 365일 · 상위 30종목 · 수수료 편도 0.055% · 슬리피지 편도 0.02%
function setBtMode(v){bt.mode=v;if(v==='arrowPullback'||v==='arrowPullback60'||v==='arrowPullback20'){bt.days=365;bt.topN=30;bt.fee=0.055;bt.slip=0.02}render()}
const arrowLineOf=result=>({base:(result&&result.basePeriod)||200,short:(result&&result.shortPeriod)||20});
const arrowPullbackTitle=result=>{const{base}=arrowLineOf(result);return base===200?'200선 돌파 눌림 (화살표 눌림 재진입)':base+'선 돌파 눌림'};
let exp={win:40,avgWin:2,avgLoss:1,cost:0.05};

function sizing(){const a=sizingText.account.trim()===''?null:Number(sizingText.account);const fx=Number(sizingText.fx);return{accountUsdt:a!==null&&isFinite(a)&&a>0?a:null,riskPct:Number(sizingText.risk),leverage:Number(sizingText.leverage),fxRate:isFinite(fx)&&fx>0?fx:null}}
function sizingError(){const s=sizing();if(sizingText.account.trim()!==''&&s.accountUsdt===null)return'계좌금액은 0보다 큰 숫자로 입력하세요.';if(!(s.riskPct>=0.01&&s.riskPct<=25))return'리스크%는 0.01~25 사이로 입력하세요.';if(!(s.leverage>=1&&s.leverage<=125))return'레버리지는 1~125 사이로 입력하세요.';if(s.fxRate===null)return'환율은 0보다 큰 숫자로 입력하세요. (예: 1400)';return null}
// 수량 공식은 기존 그대로: 계좌×리스크% ÷ |진입-손절|. 레버리지는 증거금만 바꾼다.
function calcSizing(entry,stop,target,sz){if(sz.accountUsdt===null||!(sz.accountUsdt>0)||!(sz.riskPct>0)||!(sz.leverage>=1)||!(sz.fxRate>0))return null;const riskDist=Math.abs(entry-stop);if(!(entry>0)||!(riskDist>0))return null;const maxLoss=sz.accountUsdt*sz.riskPct/100;const qty=maxLoss/riskDist;const notional=qty*entry;const margin=notional/sz.leverage;const stopPct=riskDist/entry*100;const liqDistPct=100/sz.leverage;const profit1rHalf=qty*0.5*riskDist;const profit2rHalf=qty*0.5*Math.abs(target-entry);return{qty,notional,margin,maxLoss,profit1rHalf,profit2rHalf,profitSplitTotal:profit1rHalf+profit2rHalf,profit2r:qty*Math.abs(target-entry),stopPct,liqDistPct,marginOver:margin>sz.accountUsdt,liqRisk:liqDistPct<=stopPct}}
const fmtKrw=v=>Math.round(v).toLocaleString('ko-KR')+'원';
const fmtFx=v=>Number(v).toLocaleString('ko-KR',{maximumFractionDigits:2});
function setLeverage(v){sizingText.leverage=String(v);localStorage.setItem('pyScannerSizing',JSON.stringify(sizingText));clearTimeout(window._szT);render()}
function leverageSelectorHtml(sz,compact){return `<div style="margin-top:6px"><span class="xs" style="font-weight:700">레버리지 선택</span> <span class="xs dim">(계산기와 같은 설정 · 누르면 바로 계산)</span>
 <span class="seg-row">${[3,5,7,10,20].map(v=>`<button type="button" class="num" aria-pressed="${sz.leverage===v}" style="${sz.leverage===v?'background:var(--accent);color:var(--on-accent)':'background:var(--surface2);color:var(--dim)'}" onclick="setLeverage(${v})">${v}배</button>`).join('')}</span>
 <p class="xs dim" style="margin:4px 0 0">레버리지는 증거금만 바꿔요. 손실금액은 수량으로 정해져요.</p></div>`}

const btcDirLabel=d=>d==='up'?'상승':d==='down'?'하락':'횡보·혼조';
const btcRegimeLabel=r=>r.kind==='up'?'상승 국면':r.kind==='down'?'하락 국면':'횡보 국면';
// 비트 방향은 선정에 영향 없이 모든 카드에 굵은 참고 줄로만 표시한다.
// 시간대별로 나눠 보여주고 단일 국면 단어로 뭉개지 않는다.
function btcRefLineHtml(){const r=scan&&scan.btcRegime;
 const style='margin:8px 0 0;font-size:16px;font-weight:800;line-height:1.5;color:var(--text)';
 if(!r||!r.dir4h||!r.dir1d)return `<p style="${style}">비트 방향 참고: 확인 불가 — 다시 스캔</p>`;
 const dirKo=d=>d==='up'?'상승':d==='down'?'하락':'횡보';
 const liveChg=(typeof r.liveChange24hPct==='number'&&isFinite(r.liveChange24hPct))?r.liveChange24hPct:null;
 const chgTxt=liveChg!==null?`지금 24시간 ${liveChg>0?'+':''}${liveChg.toFixed(1)}%`:(typeof r.change24h==='number'&&isFinite(r.change24h)?`24시간 ${r.change24h>0?'+':''}${r.change24h.toFixed(1)}% (마감 기준)`:'24시간 확인 불가');
 return `<p style="${style}">비트 방향 참고: ${chgTxt} · 4시간봉 ${dirKo(r.dir4h)} · 일봉 ${dirKo(r.dir1d)}</p>`}
// 추세강도 강조: 추세 점수 24/30(80%) 이상이면 보라색 배지
function trendStrengthBadge(side){if(!side||!(side.trend>=24))return'';const very=side.trend>=27;const label=very?'추세강도 매우 강함':'추세강도 강함';return `<span class="badge" style="color:${very?'#fff':'var(--ema50)'};background:${very?'var(--ema50)':'color-mix(in srgb,var(--ema50) 20%,transparent)'};border:1px solid var(--ema50);font-size:12px;padding:3px 8px;font-weight:800">${label} ${fmtScore(side.trend)}/30</span>`}
// 통과 방식 배지 (표시 전용): 추세/돌파 눌림 중 어떤 조건으로 뽑혔는지 카드 상단에 표시.
// 눌림목 재진입·구조전환은 삭제된 매매법이라 배지가 없다.
function passModeBadge(mode){const m={trend:['추세','var(--gold)','#111'],arrow_pullback:['화살표 눌림','var(--arrow)','#fff'],arrow_pullback60:['60선돌파후 눌림','var(--line60)','#fff'],arrow_pullback20:['20선돌파후 눌림','var(--line20)','#fff']}[mode];if(!m)return'';return `<span class="badge" data-pass-mode="${mode}" style="color:${m[2]};background:${m[1]};border:1px solid ${m[1]};font-size:12px;padding:3px 9px;font-weight:800">${m[0]}</span>`}
// 돌파 눌림 실전 후보 메타 (2026-12-28 검증 통과): 200선 롱만, 60/20선 롱·숏 둘 다
const BREAKOUT_META={
 arrow_pullback:{base:200,short:20,badge:'화살표 눌림',color:'var(--arrow)',dirs:['long'],sub:'화살표 눌림 재진입',plan:'화살표 눌림 · 롱만 실전 후보',live:'실전 후보 (롱만 · 숏 제외)',stats:'2026-12-28 검증: 365일 상위 30종목 전체 232건 +0.068R · 전반 +0.108R · 후반 +0.026R · 비용 2배 +0.031R, 롱 96건 +0.198R PF 1.47, 숏 136건 -0.024R로 약해 숏은 제외하고 롱만 표시합니다'},
 arrow_pullback60:{base:60,short:20,badge:'60선돌파후 눌림',color:'var(--line60)',dirs:['long','short'],sub:'60선돌파후 눌림',plan:'60선돌파후 눌림 · 실전 후보',live:'실전 후보 (롱·숏)',stats:'2026-12-28 검증: 566건 기대값 +0.099R, 롱 +0.143R · 숏 +0.073R로 롱·숏 둘 다 플러스라 둘 다 표시합니다'},
 arrow_pullback20:{base:20,short:10,badge:'20선돌파후 눌림',color:'var(--line20)',dirs:['long','short'],sub:'20선돌파후 눌림',plan:'20선돌파후 눌림 · 실전 후보',live:'실전 후보 (롱·숏)',stats:'2026-12-28 검증: 904건 기대값 +0.067R, 롱 +0.064R · 숏 +0.069R로 롱·숏 둘 다 플러스라 둘 다 표시합니다'}};
const breakoutMetaOf=row=>{if(!row)return null;const mode=row.mode||'arrow_pullback';const meta=BREAKOUT_META[mode];if(!meta)return null;if(row.basePeriod&&row.basePeriod!==meta.base)return null;if(!meta.dirs.includes(row.dir))return null;return{...meta,mode}};
// 라벨: 추세=검증됨(재검증 필요), 돌파 눌림(200선 롱만·60/20선 롱숏)=검증됨
// (2026-12-28 검증), 패턴·시장=참고용, 50점대=관찰 중
const verifiedLabel=mode=>`<span class="badge" style="color:var(--dim);background:var(--surface2);border:1px solid var(--border)">${['arrow_pullback','arrow_pullback60','arrow_pullback20'].includes(mode)?'검증됨':'검증됨(재검증 필요)'}</span>`;

// --- 캔들 패턴 배지 (마감 4시간봉 기준, 점수 무변경) ---
// 검증: 금색 추세 후보 기준 365일, 패턴 겹침 564건 +0.134R vs
// 패턴 없음 866건 +0.079R (옛 방식 수치 — 재검증 필요), 전반·후반·비용 2배 플러스. 아이콘은
// 패턴 모양을 참고해 직접 그린 작은 인라인 SVG다 (이미지 복사 아님).
const PATTERN_ICON_PATHS={
 '핀바':'<line x1="12" y1="1" x2="12" y2="15"/><rect x="9" y="1.5" width="6" height="3.5" fill="currentColor" stroke="none"/>',
 '윗꼬리핀바':'<line x1="12" y1="1" x2="12" y2="15"/><rect x="9" y="11" width="6" height="3.5" fill="currentColor" stroke="none"/>',
 '음봉장악형':'<rect x="3.5" y="5" width="5" height="5"/><rect x="12.5" y="2" width="7" height="11" fill="currentColor" stroke="none"/>',
 '흑삼병':'<line x1="4" y1="1" x2="4" y2="8"/><rect x="1.8" y="2" width="4.4" height="5" fill="currentColor" stroke="none"/><line x1="12" y1="4.5" x2="12" y2="11.5"/><rect x="9.8" y="5.5" width="4.4" height="5" fill="currentColor" stroke="none"/><line x1="20" y1="8" x2="20" y2="15"/><rect x="17.8" y="9" width="4.4" height="5" fill="currentColor" stroke="none"/>',
 '윗꼬리연발':'<line x1="4" y1="1" x2="4" y2="14"/><rect x="2" y="11" width="4" height="3" fill="currentColor" stroke="none"/><line x1="12" y1="1" x2="12" y2="14"/><rect x="10" y="11" width="4" height="3" fill="currentColor" stroke="none"/><line x1="20" y1="1" x2="20" y2="14"/><rect x="18" y="11" width="4" height="3" fill="currentColor" stroke="none"/>',
 '눌림스파이크로우':'<line x1="6" y1="5" x2="6" y2="15"/><rect x="3.8" y="5" width="4.4" height="3" fill="currentColor" stroke="none"/><line x1="17" y1="1" x2="17" y2="11"/><rect x="14.8" y="2.5" width="4.4" height="7" fill="currentColor" stroke="none"/><line x1="2" y1="5" x2="22" y2="5" stroke-dasharray="2 2"/>',
 '더블바텀':'<polyline points="2,3 6,13 10,6 14,13 18,3"/><line x1="10" y1="6" x2="22" y2="6" stroke-dasharray="2 2"/>',
 '더블탑':'<polyline points="2,13 6,3 10,10 14,3 18,13"/><line x1="10" y1="10" x2="22" y2="10" stroke-dasharray="2 2"/>',
 '상승플래그돌파':'<polyline points="2,14 8,5"/><polyline points="8,5 15,7 15,11 8,9"/><polyline points="15,9 21,3"/><polyline points="17.5,3 21,3 21,6.5"/>',
 '상승쐐기돌파':'<polyline points="2,12 16,6"/><polyline points="2,15 16,9.5"/><polyline points="16,7.5 22,2.5"/><polyline points="18.8,2.5 22,2.5 22,5.7"/>',
 '역헤드앤숄더':'<polyline points="1,4 5,10 8,5 12,14 16,5 19,10 23,4"/><line x1="1" y1="5" x2="23" y2="5" stroke-dasharray="2 2"/>',
 '역V자':'<polyline points="2,14 12,2 22,14"/>',
 '디센딩트라이앵글돌파':'<polyline points="2,2 16,9"/><line x1="2" y1="11" x2="16" y2="11"/><polyline points="16,10 21,15"/><polyline points="17.8,15 21,15 21,11.8"/>'};
const PATTERN_LEGEND=[
 ['핀바','롱','긴 아래꼬리 — 아래에서 사서 끌어올린 봉'],
 ['눌림스파이크로우','롱','핀바 다음 봉이 그 고점을 돌파 마감'],
 ['더블바텀','롱','W 모양 두 번 바닥 + 넥라인 돌파 마감'],
 ['상승플래그돌파','롱','급등 뒤 좁은 횡보, 상단 돌파 마감'],
 ['상승쐐기돌파','롱','고점·저점 오르며 폭 축소, 상단 돌파 마감'],
 ['역헤드앤숄더','롱','세 바닥(가운데가 가장 깊음) + 넥라인 돌파 마감'],
 ['윗꼬리핀바','숏','긴 윗꼬리 — 위에서 팔아 눌린 봉'],
 ['음봉장악형','숏','음봉이 앞 양봉 몸통을 감싸며 마감'],
 ['흑삼병','숏','음봉 3개가 연속으로 낮아지며 마감'],
 ['윗꼬리연발','숏','최근 3봉 중 2봉 이상 긴 윗꼬리'],
 ['역V자','숏','급등 뒤 고점에서 꺾여 음봉 마감'],
 ['더블탑','숏','M 모양 두 번 천장 + 넥라인 이탈 마감'],
 ['디센딩트라이앵글돌파','숏','저점 평평·고점 낮아짐, 지지 이탈 마감']];
function patternIcon(name){const p=PATTERN_ICON_PATHS[name]||'';
 return `<svg viewBox="0 0 24 16" width="24" height="16" aria-hidden="true" style="flex:none" fill="none" stroke="currentColor" stroke-width="1.6" stroke-linecap="round" stroke-linejoin="round">${p}</svg>`}
function patternNames(row,dir){const p=row&&row.patterns;if(!p)return{same:[],opp:[]};
 return{same:(dir==='long'?p.long:p.short)||[],opp:(dir==='long'?p.short:p.long)||[]}}
// 카드 방향과 같은 패턴이면 "패턴 겹침" 배지, 반대 패턴만 있으면
// 참고 경고 배지(진입 금지 아님). 옛 스캔(patterns 없음)은 표시 없음.
function patternBadgesHtml(row,dir){const{same,opp}=patternNames(row,dir);
 const dirColor=dir==='long'?'var(--long)':'var(--short)';
 if(same.length)return `<div style="display:flex;flex-wrap:wrap;gap:4px;margin-top:6px">${same.map(n=>`<span class="badge" data-candle-pattern="${esc(n)}" style="display:inline-flex;align-items:center;gap:5px;color:${dirColor};background:color-mix(in srgb,${dirColor} 14%,transparent);border:1px solid ${dirColor};font-size:12px;padding:3px 8px;font-weight:700">${patternIcon(n)}패턴 겹침 · ${esc(n)} · 참고용</span>`).join('')}</div>`;
 if(opp.length)return `<div style="display:flex;flex-wrap:wrap;gap:4px;margin-top:6px">${opp.map(n=>`<span class="badge" data-candle-pattern-opp="${esc(n)}" style="display:inline-flex;align-items:center;gap:5px;color:var(--warn);background:color-mix(in srgb,var(--warn) 14%,transparent);border:1px dashed var(--warn);font-size:12px;padding:3px 8px;font-weight:700">⚠ 참고 경고 · 반대 패턴 ${patternIcon(n)}${esc(n)} (진입 금지 아님 · 참고용)</span>`).join('')}</div>`;
 return''}
function patternLegendHtml(){return `<div style="display:grid;grid-template-columns:repeat(auto-fit,minmax(min(230px,100%),1fr));gap:6px 14px;margin:8px 0">${PATTERN_LEGEND.map(([n,d,desc])=>`<div style="display:flex;align-items:center;gap:8px;color:${d==='롱'?'var(--long)':'var(--short)'}">${patternIcon(n)}<span style="color:var(--text)"><b>${n}</b> <span class="dim">(${d}) ${desc}</span></span></div>`).join('')}</div>`}
function scoreReasonLine(item){
 const side=effectiveSide(item);if(!side)return'';
 const basis=liveState(item).liveCand?'실시간 점수 이유':'마감봉 점수 이유 (참고)';
 const trendPart=side.trend>=24?`<span style="color:#fff;background:var(--ema50);border-radius:4px;padding:1px 5px;font-weight:800">추세 ${fmtScore(side.trend)}/30</span>`:scorePart('추세',side.trend,30);
 return `<p class="num xs" style="margin:6px 0 0;color:var(--dim)">${basis} — ${trendPart} · ${scorePart('상대강도',side.strength,20)} · ${scorePart(esc(side.triggerKind),side.trigger,25)} · ${scorePart('VWAP',side.vwap,10)}${side.penalty>0.5?` · 감점 <b style="color:var(--warn)">−${fmtScore(side.penalty)}점 (최대 −15)</b>`:''} = <b style="color:var(--text)">${fmtScore(side.score)}점</b></p>`}
// --- 표시 전용 분석글 (점수·규칙 변경 없음) ---
// 항목 점수 만점 병기: 만점 대비 80% 이상 초록, 40% 미만 회색.
const scorePart=(label,value,max)=>{const ratio=max>0?value/max:0;const c=ratio>=0.8?'var(--long)':ratio<0.4?'var(--dim)':'var(--text)';return `${label} <b style="color:${c}">${fmtScore(value)}/${max}</b>`};
const slopeText=(v,unit)=>v===null||v===undefined?'':Math.abs(v)<0.1?', EMA20 기울기 평평':`, EMA20 기울기 ${v>0?'오르는 중':'내리는 중'} (${v>0?'+':''}${v.toFixed(1)}%/${unit})`;
function dailyOf(item){const row=item.row||{};
 if(row.daily&&row.daily.ema20)return{close:row.daily.lastClose,ema20:row.daily.ema20,ema50:row.daily.ema50,slopePct:row.daily.ema20SlopePct};
 return null}
function dailyFlowKind(d){if(!d)return null;
 if(d.ema20>d.ema50&&d.close>d.ema20)return'up';
 if(d.ema20<d.ema50&&d.close<d.ema20)return'down';
 return'sideways'}
function dailyFlowLine(item){const d=dailyOf(item);const dirKo=item.dir==='long'?'롱':'숏';
 if(!d)return `<p class="xs" style="margin:6px 0 0;color:var(--dim)">일봉: 데이터 부족 — 큰 흐름 확인 불가 (다시 스캔하면 채워집니다)</p>`;
 const kind=dailyFlowKind(d);
 const arr=d.ema20>d.ema50?'EMA20>EMA50':'EMA20<EMA50';
 const pos=d.close>d.ema20?'마감 종가 EMA20 위':'마감 종가 EMA20 아래';
 const base=`(${arr}, ${pos}${slopeText(d.slopePct,'5일')})`;
 if(kind==='sideways')return `<p class="xs" style="margin:6px 0 0;color:var(--warn);font-weight:600">일봉: 횡보·혼조 ${base} — 큰 흐름 방향이 또렷하지 않아 4시간봉 ${dirKo} 신호만으로 판단 주의</p>`;
 const flowKo=kind==='up'?'상승 흐름':'하락 흐름';
 const same=(kind==='up')===(item.dir==='long');
 if(same)return `<p class="xs" style="margin:6px 0 0;color:var(--long);font-weight:600">일봉: ${flowKo} ${base} — 4시간봉 ${dirKo}과 같은 방향이라 우호적</p>`;
 return `<p class="xs" style="margin:6px 0 0;border-radius:6px;padding:6px 8px;color:#fff;background:var(--short);font-weight:700">⚠ 일봉: ${flowKo} ${base}인데 4시간봉 ${dirKo} — 큰 흐름과 반대라 ${item.dir==='long'?'반등이거나':'되돌림이거나'} 휩쏘일 수 있어 주의</p>`}
function candidateAnalysis(item){const{row,dir}=item;
 const st=liveState(item);if(!st.liveCand)return'';
 const dirKo=dir==='long'?'롱':'숏';const lines=[];
 const dk=dailyFlowKind(dailyOf(item));
 const dailyTxt=!dk?'일봉 데이터 부족':dk==='up'?'일봉 상승 흐름':dk==='down'?'일봉 하락 흐름':'일봉 횡보·혼조';
 const dailySame=!!dk&&dk!=='sideways'&&((dk==='up')===(dir==='long'));
 const dailyAgainst=!!dk&&dk!=='sideways'&&!dailySame;
 lines.push(`큰 흐름: ${dailyTxt}${dailySame?`으로 ${dirKo}과 같은 방향`:dailyAgainst?`인데 ${dirKo}이라 큰 흐름과 반대 — 주의 필요`:''}. 비트 방향은 카드 위 굵은 줄을 참고하세요 (선정에는 넣지 않았습니다).`);
 {const sd=st.live;
  const parts=[['추세',sd.trend,30],['상대강도',sd.strength,20],[sd.triggerKind,sd.trigger,25],['VWAP',sd.vwap,10]];
  const sorted=[...parts].sort((a,b)=>b[1]/b[2]-a[1]/a[2]);
  const strong=sorted.filter(pt=>pt[1]/pt[2]>=0.6).slice(0,2);
  const weak=sorted[sorted.length-1];
  lines.push(`실시간 점수 강점: ${strong.length?strong.map(pt=>`${esc(pt[0])} ${fmtScore(pt[1])}/${pt[2]}`).join(' · '):'뚜렷한 강점 항목 없음'}${weak[1]/weak[2]<0.4?`, 약한 쪽은 ${esc(weak[0])} ${fmtScore(weak[1])}/${weak[2]}`:''} — 실시간 총 ${fmtScore(sd.score)}/85점, 마감봉은 ${item.score.toFixed(1)}/85점 참고입니다.`);
  const atrVal=row.atr>0?row.atr:(row.atrPct>0?row.price*row.atrPct/100:null);
  const distBase=dir==='long'?row.distHighAtr:row.distLowAtr;
  const dist=atrVal&&isFinite(row.livePrice)?(dir==='long'?distBase-(row.livePrice-row.price)/atrVal:distBase+(row.livePrice-row.price)/atrVal):distBase;
  const levelKo=dir==='long'?'20봉 고점':'20봉 저점';
  const seat=sd.triggerKind==='돌파 임박'?`현재가에서 ${levelKo}까지 ${dist.toFixed(2)}×ATR로 돌파 임박 자리 (아직 확정 아님)`:sd.triggerKind==='눌림 재돌파'?'EMA20 눌림 후 재돌파 자리':'진입 트리거가 아직 갖춰지지 않은 자리';
  lines.push(`자리·리스크: ${seat}, 실시간 손절폭 ${sd.riskPct.toFixed(1)}% (${esc(sd.stopKind)} 기준) — 수량은 손절 시 잃을 금액으로 역산하세요.`);}
 const cautions=[];
 const warns=st.live.warnings||[];
 if(warns.length)cautions.push(esc(warns[0]));
 if(dailyAgainst)cautions.push('일봉 큰 흐름과 반대 방향');
 {const dist=dir==='long'?row.distHighAtr:row.distLowAtr;
  if(st.live.triggerKind==='눌림 재돌파'&&dist>=0&&dist<1)cautions.push(`${dir==='long'?'20봉 고점 저항':'20봉 저점 지지'}까지 ${dist.toFixed(2)}×ATR로 가까움`);
  if(st.live.penalty>3)cautions.push(`과열 감점 −${Math.round(st.live.penalty)}점 (펀딩·OI 등)`)}
 lines.push(`주의: ${cautions.length?cautions.join(' · '):'뚜렷한 경고는 없지만'} — 후보일 뿐 추천이 아니며, 진입 직전에 다시 스캔해 현재가와 손절 계획을 확인하세요.`);
 return `<div style="border:1px solid color-mix(in srgb,var(--teal) 55%,transparent);background:color-mix(in srgb,var(--teal) 7%,transparent);border-radius:8px;padding:8px 10px;margin-top:8px">
 <p class="xs" style="margin:0;font-weight:700;color:var(--teal)">왜 후보인가 <span style="color:var(--dim);font-weight:400">(지금 실시간 조건 · 후보일 뿐 추천 아님)</span></p>
 ${lines.map(l=>`<p class="xs" style="margin:4px 0 0;line-height:1.55">• ${l}</p>`).join('')}</div>`}
// 기본 화면 정리: 지금 실시간 진입 후보(추세 실시간 60–69점 · 지금
// 유효한 선돌파눌림)만 전체 카드로 바로 보이고, 나머지(마감봉 참고·
// 관찰·약함·유효하지 않은 눌림 신호 등)는
// '나머지 후보 n개' 한 묶음으로 접어둔다. 묶음을 펼치면 종목명과
// 왜 후보인지 분석글 미리보기(한두 줄)만 보이고, 각 종목을 펼치면
// 전체 분석글 + 미니차트(일봉60일+4시간봉80봉, 접지 않고 바로 표시)가
// 나온다. 필터·검색·관심종목을
// 쓸 때는 기존처럼 해당 결과를 전체 카드로 보여준다.
// 랭킹 순서와 원래 순위는 그대로 유지한다.
const isFiltering=()=>liveOnly||!!search.trim()||dirFilter!=='all'||minScore!==40;
// 나머지 후보 분석글: 왜 후보인지(큰 흐름·점수 강점·자리)와 왜 아직
// 좋은 자리가 아닌지(주의)를 쉬운 말로 정리한다. 목록에서는 미리보기
// 한두 줄만, 펼치면 전체 분석글 + 미니차트(접지 않고 바로 표시).
function restAnalysisLines(item){const{row,side,dir}=item;const dirKo=dir==='long'?'롱':'숏';const lines=[];
 const dk=dailyFlowKind(dailyOf(item));
 const dailyTxt=!dk?'일봉 데이터 부족':dk==='up'?'일봉 상승 흐름':dk==='down'?'일봉 하락 흐름':'일봉 횡보·혼조';
 const dailySame=!!dk&&dk!=='sideways'&&((dk==='up')===(dir==='long'));
 const dailyAgainst=!!dk&&dk!=='sideways'&&!dailySame;
 lines.push(`큰 흐름: ${dailyTxt}${dailySame?`으로 ${dirKo}과 같은 방향`:dailyAgainst?`인데 ${dirKo}이라 큰 흐름과 반대 — 주의 필요`:''}. 비트 방향은 카드 굵은 줄 참고 (선정 제외).`);
 const parts=[['추세',side.trend,30],['상대강도',side.strength,20],[side.triggerKind,side.trigger,25],['VWAP',side.vwap,10]];
 const sorted=[...parts].sort((a,b)=>b[1]/b[2]-a[1]/a[2]);
 const strong=sorted.filter(pt=>pt[1]/pt[2]>=0.6).slice(0,2);
 const weak=sorted[sorted.length-1];
 const tier=entryTier(item);
 const bandTxt=item.score>=70?'70점 이상 과확장 주의 구간':tier&&tier.tier==='closedRef'?'마감봉 참고 — 지금 실시간 조건이 아니어서 진입자리 아님':tier&&tier.tier==='goldish'?`${tier.label}라 진입 후보는 아님`:item.score>=50?'50점대 관찰 중 구간':'점수가 낮은 약한 구간';
 lines.push(`점수: 마감 ${item.score.toFixed(1)}/85점 (${bandTxt}). 강점은 ${strong.length?strong.map(pt=>`${esc(pt[0])} ${fmtScore(pt[1])}/${pt[2]}`).join(' · '):'뚜렷한 항목 없음'}${weak[1]/weak[2]<0.4?`, 약한 쪽은 ${esc(weak[0])} ${fmtScore(weak[1])}/${weak[2]}`:''}입니다.`);
 const dist=dir==='long'?row.distHighAtr:row.distLowAtr;
 const levelKo=dir==='long'?'20봉 고점':'20봉 저점';
 const seat=side.triggerKind==='돌파 임박'?`${levelKo}까지 ${dist.toFixed(2)}×ATR로 돌파 임박 자리 (아직 확정 아님)`:side.triggerKind==='눌림 재돌파'?'EMA20 눌림 후 재돌파 자리':side.triggerKind==='돌파'?'이미 돌파한 자리라 추격 여부 확인 필요':'진입 트리거가 아직 갖춰지지 않은 자리';
 lines.push(`자리·리스크: ${seat}, 손절폭 ${side.riskPct.toFixed(1)}% (${esc(side.stopKind)} 기준)입니다.`);
 const cautions=[];
 if(side.warnings&&side.warnings.length)cautions.push(esc(side.warnings[0]));
 if(dailyAgainst)cautions.push('일봉 큰 흐름과 반대 방향');
 const warn=livePriceWarning(row,dir);
 if(warn)cautions.push(esc(warn.label));
 if(side.penalty>3)cautions.push(`과열 감점 −${Math.round(side.penalty)}점 (펀딩·OI 등)`);
 const live=liveSideOf(row,dir);
 if(live&&live.score>=60&&!live.candidate)cautions.push(liveEmaOverheat(row,dir)?`실시간 과열 보류 — EMA20에서 방향 쪽 ${live.ema20DistAtr.toFixed(2)}×ATR 벌어져(기준 1.5×ATR) ${dir==='long'?'이미 너무 올라간 롱':'이미 너무 내려간 숏'}이라 실시간 후보에서 제외`:`실시간 점수는 ${live.score.toFixed(1)}/85점이지만 후보 조건(돌파·과열 중 하나)에 걸림`);
 else if(live&&!live.candidate)cautions.push(`지금 실시간 ${live.score.toFixed(1)}/85점이라 실시간 진입 후보(60–69점)에 못 미침`);
 lines.push(`주의: ${cautions.length?cautions.join(' · '):'뚜렷한 경고는 없지만 지금 실시간 진입 후보 조건에는 못 미칩니다'} — 후보 설명일 뿐 추천이 아닙니다.`);
 return lines}
function compactRow(item,rank){const{row,side,dir}=item;const dirColor=dir==='long'?'var(--long)':'var(--short)';
 const live=liveSideOf(row,dir);
 const lines=restAnalysisLines(item);
 const preview=lines.slice(0,2).join(' ');
 const isExp=restExpanded===row.symbol;
 return `<li class="card" style="padding:0">
 <button style="display:block;width:100%;text-align:left;padding:14px 16px" onclick="restExpanded=restExpanded==='${row.symbol}'?null:'${row.symbol}';render()" aria-expanded="${isExp}">
 <span class="card-first-line">
 <span class="num small dim">${rank}</span><span class="sym" style="font-size:18px">${esc(row.base)}</span>
 <span class="badge" style="color:${dirColor};background:color-mix(in srgb,${dirColor} 16%,transparent)">${dir==='long'?'롱':'숏'} · ${isClosedRef(item)?'마감봉 참고':item.score>=50&&item.score<60?'관찰 중':item.score>=70?'과확장 주의':item.score>=60?'60점대 주의':'약함'}</span>
 <span class="num key-num">기준가 <b style="color:var(--entry)">${fmtPrice(row.price)}</b></span>
 <span class="num key-num">손절 <b style="color:var(--short)">${fmtPrice(side.stop)}</b></span>
 <span class="num key-num dim">손절폭 ${side.riskPct.toFixed(1)}%</span>
 <span class="num key-num" style="font-weight:800">마감 ${item.score.toFixed(1)}/85점</span>
 ${live?`<span class="num xs" style="color:var(--teal);font-weight:700">실시간 ${live.score.toFixed(1)}/85점${live.candidate?'':' (진입 후보 아님)'}</span>`:''}
 <span class="xs dim" style="margin-left:auto">${isExp?'접기 ▲':'분석·차트 펼치기 ▼'}</span>
 </span>
 <span class="xs dim" style="display:-webkit-box;-webkit-line-clamp:2;-webkit-box-orient:vertical;overflow:hidden;margin-top:3px;line-height:1.5">${esc(preview)}</span>
 ${btcRefLineHtml()}
 </button>
 ${isExp?`<div style="padding:0 16px 16px">
 <div style="border:1px solid var(--border);background:var(--surface2);border-radius:8px;padding:8px 10px">
 <p class="xs" style="margin:0;font-weight:700">왜 후보인가 <span class="dim" style="font-weight:400">(전체 분석글 · 후보일 뿐 추천 아님)</span></p>
 ${lines.map(l=>`<p class="xs" style="margin:4px 0 0;line-height:1.55">• ${l}</p>`).join('')}
 </div>
 ${scoreReasonLine(item)}${patternBadgesHtml(row,dir)}${livePriceLine(row,dir)}
 ${miniChartDetails(row.chart,row.chart1d,row.price,row.price,side.stop)}
 </div>`:''}
 </li>`}
function itemsListHtml(items){
 const arrowRows=arrowPullbackRows();
 const validArrow=arrowRows.filter(r=>r.liveValid);
 const invalidArrow=arrowRows.filter(r=>!r.liveValid);
 if(isFiltering()||items.length===0){
  // 필터 중에도 돌파 눌림 카드는 조건에 맞으면 함께 보여준다.
  // '★ 실시간 진입 후보만'에서는 지금 유효한 눌림만 보여준다.
  const q=search.trim().toUpperCase();
  const arrowShown=arrowRows.filter(r=>(!q||r.symbol.includes(q))&&(dirFilter==='all'||dirFilter==='watch'||r.dir===dirFilter)&&(dirFilter!=='watch'||watchlist.has(r.symbol))&&(!liveOnly||r.liveValid));
  return `<ul class="rows">${items.map((item,i)=>rowCard(item,i+1)).join('')}${arrowShown.map((row,i)=>arrowPullbackCard(row,items.length+i+1)).join('')}</ul>`}
 const primary=[],rest=[];
 items.forEach((item,i)=>{(isGoodItem(item)?primary:rest).push([item,i+1])});
 const goodCount=primary.length+validArrow.length;
 const restCount=rest.length+invalidArrow.length;
 const primaryHtml=goodCount
  ?`<div class="section-head"><h2>④ 지금 실시간 진입 후보 ${goodCount}종목</h2><p class="small dim">스캔 누른 순간 실시간 조건 맞는 종목만 전체 카드로 표시 (추세 실시간 60–69점 · 지금 유효한 화살표 눌림 롱만/60선돌파후 눌림/20선돌파후 눌림)${restCount?` · 나머지 후보 ${restCount}개(마감봉 참고 포함)는 접어뒀습니다`:''}</p></div><ul class="rows">${primary.map(([item,rank])=>rowCard(item,rank)).join('')}${validArrow.map((row,i)=>arrowPullbackCard(row,primary.length+i+1)).join('')}</ul>`
  :`<div class="section-head"><h2>④ 지금 실시간 진입 후보</h2></div><div class="card" style="padding:22px;text-align:center;border:1px dashed var(--dim)"><p style="margin:0;font-size:19px;font-weight:800">지금 실시간 진입 후보 없음</p><p class="small dim" style="margin:6px 0 0;line-height:1.6">지금 가격 기준 실시간 60–69점 후보도, 지금 유효한 돌파 눌림 후보도 없습니다. 마감봉 참고 종목이 있어도 지금 진입자리가 아니니 무리해서 들어가지 말고 기다리세요. 나머지 후보는 아래 묶음에서 간단히 볼 수 있습니다.</p></div>`;
 if(restCount===0)return primaryHtml;
 return `${primaryHtml}
 <div class="section-head"><h2>⑤ 나머지 후보 ${restCount}개</h2></div>
 <button class="btn-outline" style="width:100%" onclick="restOpen=!restOpen;render()">${restOpen?'나머지 후보 '+restCount+'개 접기 ▲':'나머지 후보 '+restCount+'개 펼치기 ▼'}</button>
 ${restOpen?`<p class="small dim" style="margin:10px 0">마감봉 참고·관찰 종목과 지금 유효하지 않은 눌림 신호입니다. 종목명과 왜 후보인지 분석글 미리보기(한두 줄)만 표시하고, 각 종목을 펼치면 전체 분석글과 미니차트(일봉 60일 + 4시간봉 80봉)가 바로 나옵니다.</p><ul class="rows">${rest.map(([item,rank])=>compactRow(item,rank)).join('')}${invalidArrow.map((row,i)=>arrowPullbackCard(row,rest.length+i+1)).join('')}</ul>`:''}`}

function sizingBox(row,entry,stop,target,profitLabel,compact){const sz=sizing();const levHtml=leverageSelectorHtml(sz,compact);
 if(sz.accountUsdt===null)return `<div style="border-top:1px solid var(--border);padding-top:6px;margin-top:6px">${levHtml}
 <button class="cell" style="border:1px dashed var(--entry);margin-top:6px" onclick="document.getElementById('position-calc').scrollIntoView({behavior:'smooth'});setTimeout(()=>document.getElementById('sizing-account').focus(),400)"><span class="lab" style="color:var(--entry)">추천 수량</span><span class="xs dim">계좌금액을 입력하면 수량·손실금액·증거금이 원화로 계산돼요 — 입력하러 가기 ↓</span></button></div>`;
 const c=calcSizing(entry,stop,target,sz);
 if(!c)return `<div style="border-top:1px solid var(--border);padding-top:6px;margin-top:6px">${levHtml}<p class="warnbox" style="background:color-mix(in srgb,var(--warn) 14%,transparent)">⚠ 리스크%·레버리지·환율 입력값을 확인하면 추천 수량이 계산됩니다.</p></div>`;
 const krw=usdt=>fmtKrw(usdt*sz.fxRate);
 const cells=[
  ['손절 시 손실금액','−'+krw(c.maxLoss),'−'+fmtUsdtVal(c.maxLoss)+' USDT','var(--short)'],
  ['익절 1R (절반 부분익절)','+'+krw(c.profit1rHalf),'+'+fmtUsdtVal(c.profit1rHalf)+' USDT','var(--long)'],
  ['익절 2R (나머지 절반)','+'+krw(c.profit2rHalf),'+'+fmtUsdtVal(c.profit2rHalf)+' USDT','var(--long)'],
  ['1R 절반 + 2R 절반 합계','+'+krw(c.profitSplitTotal),'+'+fmtUsdtVal(c.profitSplitTotal)+' USDT','var(--long)'],
  [`필요 증거금 (${sz.leverage}배)`,krw(c.margin),fmtUsdtVal(c.margin)+' USDT',''],
  ['명목금액',krw(c.notional),fmtUsdtVal(c.notional)+' USDT','']];
 return `<div style="border-top:1px solid var(--border);padding-top:6px;margin-top:6px">${levHtml}
 <button class="cell" style="background:color-mix(in srgb,var(--entry) 12%,transparent);margin-top:6px" onclick="copyText('${qtyCopyText(c.qty)}',this)"><span class="lab" style="color:var(--entry)">추천 수량 (탭하면 복사)</span><span class="val num" style="color:var(--entry);font-size:${compact?15:18}px">${fmtQty(c.qty)} <span class="xs">${esc(row.base)}</span></span><span class="sub num">계좌 ${fmtUsdtVal(sz.accountUsdt)} USDT · 리스크 ${sz.riskPct}% · 레버리지 ${sz.leverage}배 기준</span></button>
 <div class="plan-grid num" style="grid-template-columns:1fr 1fr">${cells.map(x=>`<div class="cell" style="background:var(--surface)"><span class="sub">${x[0]}</span><span class="val" style="font-size:${compact?12:13}px;${x[3]?'color:'+x[3]:''}">${x[1]}</span><span class="sub">${x[2]}</span></div>`).join('')}</div>
 <p class="xs dim num" style="margin:6px 0 0">환율 ${fmtFx(sz.fxRate)}원 기준 (1 USDT = ${fmtFx(sz.fxRate)}원, 계산기에서 변경) · 수수료·펀딩 제외</p>
 ${c.marginOver?`<p class="warnbox" style="color:var(--short);background:color-mix(in srgb,var(--short) 14%,transparent)">⚠ 필요 증거금 ${krw(c.margin)} (${fmtUsdtVal(c.margin)} USDT)가 계좌금액 ${krw(sz.accountUsdt)} (${fmtUsdtVal(sz.accountUsdt)} USDT)를 넘습니다 — 이 수량으로는 진입할 수 없어요. 리스크%를 낮추거나 이 종목을 제외하세요.</p>`:''}
 ${c.liqRisk?`<p class="warnbox" style="background:color-mix(in srgb,var(--warn) 14%,transparent)">⚠ 레버리지 ${sz.leverage}배면 청산 추정 거리가 약 ${c.liqDistPct.toFixed(1)}%로 손절폭 ${c.stopPct.toFixed(1)}%보다 좁습니다 — 손절 전에 청산될 수 있음, 레버리지를 낮추세요.</p>`:''}
 ${compact?'':'<p class="xs dim">수량은 바이비트 주문 단위에 맞게 내림해서 입력하세요. 증거금·청산 거리는 유지증거금·수수료를 뺀 근사값입니다.</p>'}
 </div>`}

function priceCell(label,price,sub,color,compact){return `<button class="cell" style="background:color-mix(in srgb,${color} 12%,transparent)" onclick="copyText('${fmtPrice(price).replace(/,/g,'')}',this)"><span class="lab" style="color:${color}">${label}</span><span class="val num" style="color:${color};font-size:${compact?13:15}px">${fmtPrice(price)}</span><span class="sub num">${sub}</span></button>`}
// 현재가 참고 표시 전용: 스캔 시점 티커 가격. 점수·신호·순위에는 안 들어간다.
// 구버전 저장 데이터(livePrice 없음)는 아무것도 안 그려 깨지지 않는다.
function livePriceWarning(row,dir){const v=row?row.livePrice:null;
 if(!(isFinite(v)&&v>0&&row.price>0&&dir))return null;
 const atr=row.atr>0?row.atr:(row.atrPct>0?row.price*row.atrPct/100:null);
 if(!(atr>0))return null;
 const sign=dir==='long'?1:-1;const moveAtr=sign*(v-row.price)/atr;const movePct=(v/row.price-1)*100;
 const pctTxt=`${movePct>=0?'+':''}${movePct.toFixed(2)}%`;
 if(moveAtr>=0.5)return{kind:'overheated',moveAtr,movePct,label:`현재가 과열 — 마감 종가보다 방향 쪽 ${moveAtr.toFixed(2)}×ATR (${pctTxt}) 더 감, 추격 주의`};
 if(moveAtr<=-0.5)return{kind:'away',moveAtr,movePct,label:`현재가 이탈 — 마감 종가보다 반대쪽 ${Math.abs(moveAtr).toFixed(2)}×ATR (${pctTxt}) 밀림, 신호 약해짐`};
 return null}
function livePriceLine(row,dir){const v=row?row.livePrice:null;
 if(!(isFinite(v)&&v>0))return'';
 const warn=livePriceWarning(row,dir);const movePct=row.price>0?(v/row.price-1)*100:0;
 const scanTime=scan&&scan.asOf?new Date(scan.asOf).toLocaleTimeString('ko-KR',{hour:'2-digit',minute:'2-digit'}):'';
 return `<p class="num xs" style="margin:6px 0 0;color:var(--dim)">현재가 <b style="color:var(--text)">${fmtPrice(v)}</b> (가격 기준: 스캔 시각 ${scanTime} · 마감 종가 ${fmtPrice(row.price)} 대비 ${movePct>=0?'+':''}${movePct.toFixed(2)}%)${warn?` <span class="badge" style="color:#fff;background:var(--warn);font-size:11px;padding:2px 7px">⚠ ${esc(warn.label)}</span>`:''}</p>`}


// --- 미니 차트 (표시 전용, 외부 라이브러리 없음) ---
// 일봉(최근 60일, 마감 종가 점선만) 먼저, 그 아래 4h(최근 80봉, 진입 파랑/손절 빨강
// 가로선만). 둘 다 캔들 + EMA20(주황)/EMA50(보라)/EMA200(흰선, 밝은
// 화면에서도 보이게 회색 테두리를 깔았다). EMA200은 워밍업 200봉 미만 구간이 null로 와서
// 그 구간은 선을 끊어 그린다 (옛 저장 스캔처럼 e200이 없으면 EMA200 없이 그린다).
// 데이터는 스캔 때 받은 캔들을 재사용한 row.chart1d / row.chart (추가 조회 없음).
// 라벨은 SVG 옆 HTML 칸에 그려 화면 너비와 무관하게 글자가 찌그러지지 않고, 가까운 선끼리는
// 최소 15px 간격으로 벌려 겹치지 않게 한다.
function renderMiniChart(chart,levelsIn,legend,aria,fallback){
 const ok=chart&&['o','h','l','c','e20','e50'].every(k=>Array.isArray(chart[k])&&chart[k].length>=2&&chart[k].every(v=>isFinite(v)&&v>0));
 if(!ok)return `<p class="xs dim" style="margin:8px 0 0">${fallback}</p>`;
 const n=Math.min(chart.o.length,chart.h.length,chart.l.length,chart.c.length,chart.e20.length,chart.e50.length);
 const levels=levelsIn.filter(l=>isFinite(l.value)&&l.value>0);
 const e200=Array.from({length:n},(_,i)=>{const v=Array.isArray(chart.e200)?chart.e200[chart.e200.length-n+i]:null;return isFinite(v)&&v>0?v:null});
 const e200ok=e200.filter(v=>v!==null);
 let lo=Math.min(...chart.l.slice(-n),...chart.e50.slice(-n),...e200ok,...levels.map(l=>l.value));
 let hi=Math.max(...chart.h.slice(-n),...chart.e50.slice(-n),...e200ok,...levels.map(l=>l.value));
 if(!(hi>lo)){const mid=lo||(levels[0]&&levels[0].value)||1;lo=mid*0.99;hi=mid*1.01}
 const pad=(hi-lo)*0.06;lo-=pad;hi+=pad;
 const H=160,Y=v=>((hi-v)/(hi-lo)*H).toFixed(1),step=100/n,cx=i=>((i+0.5)*step).toFixed(2);
 const candles=[];
 // 80봉이면 봉 간격이 좁아지므로 몸통 최소 너비를 보장해 좁은 화면에서도 너무 얇아지지 않게 한다.
 const bw=Math.min(step*0.85,Math.max(step*0.62,0.9));
 for(let i=0;i<n;i++){const o=chart.o[chart.o.length-n+i],h=chart.h[chart.h.length-n+i],l=chart.l[chart.l.length-n+i],c=chart.c[chart.c.length-n+i];
  const col=c>=o?'var(--long)':'var(--short)',x=(i*step+(step-bw)/2).toFixed(2),w=bw.toFixed(2);
  const yTop=Y(Math.max(o,c)),yBot=Y(Math.min(o,c));
  candles.push(`<line x1="${cx(i)}" y1="${Y(h)}" x2="${cx(i)}" y2="${Y(l)}" stroke="${col}" stroke-width="1" vector-effect="non-scaling-stroke" opacity="0.85"/><rect x="${x}" y="${yTop}" width="${w}" height="${Math.max(1,yBot-yTop).toFixed(1)}" fill="${col}" opacity="0.85"/>`)}
 const emaLine=(arr,color)=>`<polyline fill="none" stroke="${color}" stroke-width="1.6" vector-effect="non-scaling-stroke" points="${arr.slice(-n).map((v,i)=>cx(i)+','+Y(v)).join(' ')}"/>`;
 // null 구간에서 끊어 그리는 EMA 선 (EMA200 워밍업 부족 구간). 한 점만 남으면 짧은 가로 틱.
 const emaSegs=(vals,color,width,opacity)=>{const segs=[];let cur=[];
  const flush=()=>{if(cur.length>=2)segs.push(`<polyline fill="none" stroke="${color}" stroke-width="${width}" vector-effect="non-scaling-stroke" opacity="${opacity}" points="${cur.map(p=>cx(p[0])+','+Y(p[1])).join(' ')}"/>`);
   else if(cur.length===1)segs.push(`<line x1="${(Number(cx(cur[0][0]))-0.6).toFixed(2)}" y1="${Y(cur[0][1])}" x2="${(Number(cx(cur[0][0]))+0.6).toFixed(2)}" y2="${Y(cur[0][1])}" stroke="${color}" stroke-width="${width}" vector-effect="non-scaling-stroke" opacity="${opacity}"/>`);
   cur=[]};
  vals.forEach((v,i)=>{if(v===null)flush();else cur.push([i,v])});flush();return segs.join('')};
 const e200Line=emaSegs(e200,'var(--dim)',3.2,0.55)+emaSegs(e200,'#ffffff',1.6,1);
 const levelLines=levels.map(l=>`<line x1="0" y1="${Y(l.value)}" x2="100" y2="${Y(l.value)}" stroke="${l.color}" stroke-width="1.3" ${l.dash?`stroke-dasharray="${l.dash}"`:''} vector-effect="non-scaling-stroke" opacity="0.95"/>`).join('');
 const labs=levels.map(l=>({...l,y:Number(Y(l.value))})).sort((a,b)=>a.y-b.y);
 labs.forEach((l,i)=>{l.ly=Math.max(8,Math.min(H-8,l.y));if(i>0)l.ly=Math.max(l.ly,labs[i-1].ly+15)});
 if(labs.length){labs[labs.length-1].ly=Math.min(H-8,labs[labs.length-1].ly);
  for(let i=labs.length-2;i>=0;i--)labs[i].ly=Math.min(labs[i].ly,labs[i+1].ly-15)}
 const labelHtml=labs.map(l=>`<span class="num chart-label" style="top:${l.ly.toFixed(1)}px;color:${l.color};border-left:3px solid ${l.color}">${l.label} ${fmtPrice(l.value)}</span>`).join('');
 return `<div class="chart-wrap">
 <p class="xs dim" style="margin:0 0 5px;line-height:1.5">${legend(n)}</p>
 <div class="chart-box">
 <svg class="chart-svg" viewBox="0 0 100 ${H}" preserveAspectRatio="none" role="img" aria-label="${aria(n)}" style="height:${H}px">${candles.join('')}${e200Line}${emaLine(chart.e50,'#8b5cf6')}${emaLine(chart.e20,'#e07b00')}${levelLines}</svg>
 <div class="chart-labels" style="height:${H}px">${labelHtml}</div>
 </div></div>`}
const emaLegend=`<span style="color:#e07b00;font-weight:700">— EMA20</span> · <span style="color:#8b5cf6;font-weight:700">— EMA50</span> · <span style="background:#333;color:#fff;border-radius:3px;padding:0 4px;font-weight:700">— EMA200</span>`;
function dailyChartHtml(chart1d,price){
 return renderMiniChart(chart1d,[{label:'마감 종가',value:price,color:'var(--text)',dash:'2 3'}],
  n=>`일봉 최근 ${n}일 (마감봉) · ${emaLegend} · <span style="color:var(--text);font-weight:700">마감 종가 점선</span>`,
  n=>`최근 일봉 ${n}일 미니 차트, EMA20·EMA50·EMA200 선과 마감 종가 위치 점선`,
  '일봉 미니 차트 없음 — 다시 스캔하면 최근 60일 차트가 표시됩니다.')}
function miniChartHtml(chart,entry,stop){
 return renderMiniChart(chart,[{label:'진입',value:entry,color:'var(--entry)',dash:''},
   {label:'손절',value:stop,color:'var(--short)',dash:''}],
  n=>`4h 최근 ${n}봉 · ${emaLegend} · <span style="color:var(--entry);font-weight:700">진입 파랑</span> · <span style="color:var(--short);font-weight:700">손절 빨강</span>`,
  n=>`최근 4시간봉 ${n}봉 미니 차트, EMA20·EMA50·EMA200 선과 진입·손절 가로선`,
  '4h 미니 차트 없음 — 다시 스캔하면 최근 80봉 차트가 표시됩니다.')}
function btcChartHtml(chart,price){
 return renderMiniChart(chart,[{label:'마감 종가',value:price,color:'var(--text)',dash:'2 3'}],
  n=>`4h 최근 ${n}봉 · ${emaLegend} · <span style="color:var(--text);font-weight:700">마감 종가 점선</span>`,
  n=>`BTC 최근 4시간봉 ${n}봉 미니 차트, EMA20·EMA50·EMA200 선과 마감 종가 위치 점선`,
  'BTC 4h 미니 차트 없음 — 다시 스캔하면 최근 80봉 차트가 표시됩니다.')}
// ★ 고정 항목: 종목 카드 미니 차트는 접지 않고 항상 바로 표시한다 (CHECKLIST.md 2번).
function miniChartDetails(chart,chart1d,price,entry,stop){
 return `<div style="margin-top:14px;min-width:0"><p class="small" style="margin:0;font-weight:800">미니 차트 (일봉 60일 + 4h 80봉)</p>${dailyChartHtml(chart1d,price)}${miniChartHtml(chart,entry,stop)}</div>`}

function tradePlan(row,side,dir,compact,entryOverride){const entry=isFinite(entryOverride)&&entryOverride>0?entryOverride:row.price;const isLiveEntry=entry!==row.price;const sign=dir==='long'?1:-1;const risk=Math.abs(entry-side.stop);const tp1=entry+sign*risk;const tp2=isLiveEntry?entry+sign*2*risk:side.target2r;
 const pf=p=>(p-entry)/entry*100;const scanTime=new Date(scan.asOf).toLocaleTimeString('ko-KR',{hour:'2-digit',minute:'2-digit'});
 const atrVal=entry*row.atrPct/100;const vwapPrice=row.vwapPrice!==undefined?row.vwapPrice:entry-row.vwapDistAtr*atrVal;
 let cands=[{label:'VWAP',value:vwapPrice}];if(row.ema20!==undefined)cands.push({label:'EMA20',value:row.ema20});
 cands=cands.filter(c=>dir==='long'?c.value<entry&&c.value>side.stop:c.value>entry&&c.value<side.stop).filter(c=>Math.abs(c.value-entry)/entry>=0.0005).sort((a,b)=>Math.abs(a.value-entry)-Math.abs(b.value-entry));
 const pull=cands[0];
 return `<div class="plan"><p class="xs" style="margin:0"><b>매매 계획</b> <span class="num dim">손익비 1:2 · 손절폭 ${side.riskPct.toFixed(1)}%</span> <span class="dim">가격을 탭하면 복사</span></p>
 <div class="plan-grid" style="grid-template-columns:${compact?'1fr 1fr':'repeat(auto-fit,minmax(min(120px,100%),1fr))'}">
 ${priceCell(isLiveEntry?'진입가 (현재가)':'추천 진입가',entry,`스캔 ${scanTime} ${isLiveEntry?'현재가':'기준'}`,'var(--entry)',compact)}
 ${priceCell('손절가',side.stop,`${pct(pf(side.stop))} · ${esc(side.stopKind)}`,'var(--short)',compact)}
 ${priceCell('익절 1R',tp1,`${pct(pf(tp1))} · 부분익절 후보`,'var(--long)',compact)}
 ${priceCell('익절 2R',tp2,pct(pf(tp2)),'var(--long)',compact)}</div>
 ${pull?`<button class="cell num" style="border:1px dashed var(--entry);margin-top:6px;font-size:12px" onclick="copyText('${fmtPrice(pull.value).replace(/,/g,'')}',this)"><span class="lab" style="color:var(--entry);display:inline">눌림 지정가 후보</span> <b>${fmtPrice(pull.value)}</b> <span class="dim">(${pull.label} 부근, 마감 종가 대비 ${pct(pf(pull.value))} — 닿지 않을 수 있음)</span></button>`:''}
 ${side.riskPct>=15?`<p class="warnbox" style="background:color-mix(in srgb,var(--warn) 14%,transparent)">⚠ 손절폭이 ${side.riskPct.toFixed(1)}%로 과도하게 넓습니다 — 포지션 축소 또는 제외 검토</p>`:''}
 ${sizingBox(row,entry,side.stop,entry+sign*2*risk,'2R 익절 시 예상이익',compact)}
 <p class="xs dim">${isLiveEntry?'진입가·손절·1R/2R·수량은 스캔 시각 현재가 기준입니다. 시간이 지나면 다시 스캔하세요.':'마감봉 참고 계획입니다. 지금 실시간 진입 후보가 아니니 진입 근거로 쓰지 마세요.'}</p></div>`}

function scoreBar(parts,penalty,color){return `<div class="scorebar"><div class="track">${parts.map((p,i)=>`<div style="width:${p[0]/85*100}%;background:${color};opacity:${1-i*0.16}" title="${p[0]}/${p[1]}"></div>`).join('')}</div>${penalty>0.5?`<span class="num xs" style="color:var(--warn)">감점 -${penalty.toFixed(0)}</span>`:''}</div>`}
function guideHtml(){return `<details class="guide"><summary>매매법과 종목 보는 법 ${hl('var(--long)','롱')} ${hl('var(--short)','숏')} ${hl('var(--warn)','주의')} <span class="dim" style="float:right">펼치기 ▼</span></summary><div class="body">
<p class="note"><b style="color:var(--text)">라벨 읽는 법</b> — 추세는 ${hl('var(--accent)','검증됨(재검증 필요)')}, 돌파 눌림(200선 화살표 눌림 롱만·60선돌파후 눌림·20선돌파후 눌림)은 ${hl('var(--arrow)','검증됨')}(2026-12-28 검증), 패턴·시장은 ${hl('var(--dim)','참고용')}, 50점대는 ${hl('var(--dim)','관찰 중')}입니다. <b style="color:var(--text)">실시간 본선은 마감봉 백테스트와 진입시점이 달라 재검증이 필요합니다</b> — 아래 백테스트 수치는 마감봉 기준 검증이라, 스캔 순간 현재가로 들어가는 실시간 진입의 성적은 가상 기록으로 따로 확인해야 합니다. 절반익절(1R 절반 + 2R 나머지)·EMA500·펀딩 간격 연환산으로 방식이 바뀌어, 추세의 옛 백테스트 수치는 모두 <b style="color:var(--text)">옛 방식 수치 — 재검증 필요</b>입니다.</p>
<p class="note"><b style="color:var(--text)">매매법 목록</b> — ${hl('var(--teal)','추세 (실시간 60–69점)')} / ${hl('var(--arrow)','200선 화살표 눌림 (롱만)')} / ${hl('var(--line60)','60선돌파후 눌림')} / ${hl('var(--line20)','20선돌파후 눌림')} 네 가지입니다. 오늘의 1등은 지금 실시간 추세 후보 중에서만 고르고, 돌파 눌림은 지금 유효할 때만 진입자리 그룹에, 유효하지 않으면 나머지 후보 묶음 참고로 표시됩니다. <b style="color:var(--text)">비트 방향은 선정에 넣지 않고 카드에 굵은 참고 줄로만 적습니다.</b> <b style="color:var(--text)">같은 종목을 여러 모드로 중복 진입하지 마세요</b> (한 종목 한 포지션). <b style="color:var(--text)">후보가 없으면 쉬는 게 정답입니다</b> — 없는 날 억지로 찾지 마세요. 카드 위 <b style="color:var(--text)">추세·화살표 눌림·60선돌파후 눌림·20선돌파후 눌림 배지</b>는 그 종목이 어떤 조건으로 뽑혔는지 알려줍니다.</p>
<h2>0. 오늘 시장 종합 분석 (맨 위 카드)</h2>
<p>스캔하면 BTC 배너보다 먼저 <b style="color:var(--text)">오늘 시장</b> 카드가 뜹니다. BTC 방향, BTC 도미넌스(전체 시총에서 비트코인이 차지하는 비율 — 내리면서 토탈이 오르면 알트로 돈이 옮겨가는 쪽), 토탈 시총과 24시간 변화, 전체 거래량, 스캔 알트 중 24시간 상승 종목 비율, 공포·탐욕 지수(0 극단적 공포 ~ 100 극단적 탐욕), 변동성(종목 중앙 4시간봉 ATR)을 종합해 <b style="color:var(--text)">롱 우세 / 숏 우세 / 방향 혼조·쉬는 날</b> 결론을 강조 글씨로 보여줍니다. 변동성이 매우 크거나, 변동성이 크면서 심리까지 극단이면 방향보다 <b style="color:var(--text)">쉬는 날</b>을 먼저 말합니다. 외부 데이터(CoinGecko·Alternative.me)를 못 가져오면 그 항목만 빼고 표시합니다. 이 카드는 시장 분위기 <b style="color:var(--text)">참고 표시 전용</b>이라 종목 점수·진입 후보·오늘의 1등 선정에는 들어가지 않고, 공포탐욕·도미넌스는 검증된 진입 규칙이 아닙니다.</p>
<h2>1. 매매법 — 컨플루언스 채점</h2>
<p>전 코인 종목을 같은 기준으로 채점해 후보를 압축합니다. ${hl('var(--accent)','추세 30점')} ${hl('var(--accent)','상대강도 20점')} ${hl('var(--accent)','트리거 25점')} ${hl('var(--accent)','VWAP 위치 10점')}에서 ${hl('var(--warn)','펀딩·OI 과열 감점 최대 −15점')}을 뺍니다. 트리거는 ${hl('var(--long)','돌파')} 또는 추세 중 눌림 뒤 ${hl('var(--long)','재돌파')}입니다.</p>
<ul><li><b style="color:var(--text)">실시간 본선 · 스캔은 누를 때마다 새로 조회</b> — 진입 후보·오늘의 1등·가상 기록은 스캔을 누른 그 순간 "지금 진행 중인 봉이 현재가로 마감하면" 몇 점인지 계산한 <b style="color:var(--text)">실시간 점수</b>로 정합니다. 1~2시간 전 마감봉 조건만 맞는 종목은 진입 후보로 뜨지 않고 <b style="color:var(--text)">마감봉 참고</b>로 나머지 후보 묶음에만 둡니다. 마감봉 점수는 작은 참고로만 표시합니다. 현재가가 마감 종가에서 방향 쪽 0.5×ATR 이상 더 가면 과열, EMA20에서 방향 쪽 1.5×ATR 이상 벌어지면 너무 올라간 롱·너무 내려간 숏이라 실시간 후보에서 제외합니다. <b style="color:var(--text)">비트 방향은 선정에 영향 없이 카드에 굵은 참고 줄로만 표시합니다.</b> 실시간 본선은 마감봉 백테스트와 진입시점이 달라 재검증이 필요합니다.</li>
<li>목표는 승률이 아니라 ${hl('var(--accent)','기대값(R)')}입니다. 승률이 낮아도 이익:손실이 크면 남을 수 있습니다.</li>
<li>ICT/SMC·Elliott·하모닉·Wyckoff처럼 기계화 검증 근거가 약한 기법은 제외했습니다.</li>
<li>점수는 확률이 아니라 <b style="color:var(--text)">검토 우선순위</b>입니다.</li></ul>
<h2>점수 항목 읽는 법 — 만점 병기</h2>
<p>카드 점수 이유는 <span class="num">추세 26/30 · 상대강도 18/20 · 돌파 임박 9/25 · VWAP 9/10 = 62점</span>처럼 항목마다 만점을 함께 보여줍니다. 추세 점수가 ${hl('var(--ema50)','24/30 이상이면 보라색 추세강도 강함 배지')}가 카드 위에 붙고(27/30 이상은 매우 강함), 다른 항목은 만점 대비 ${hl('var(--long)','80% 이상이면 초록')}, ${hl('var(--dim)','40% 미만이면 회색')}이라 어느 항목이 강하고 약한지 바로 보입니다.</p>
<ul>
<li><b style="color:var(--text)">추세 (30)</b> — EMA 배열이 방향과 얼마나 맞는지</li>
<li><b style="color:var(--text)">상대강도 (20)</b> — 다른 코인보다 얼마나 강한지 (숏은 약한 쪽이 높음). 백분위는 <b style="color:var(--text)">거래대금 상위 30종목을 기준집합</b>으로 계산하고 전 종목은 그 분포에 끼워 순위를 매깁니다 (실시간도 동일, 백테스트는 기존 상위 N종목 집합 기준)</li>
<li><b style="color:var(--text)">트리거 (25)</b> — 진입 신호가 갖춰진 정도 (돌파·돌파 임박·눌림 재돌파 중 가장 강한 것)</li>
<li><b style="color:var(--text)">VWAP (10)</b> — 평균가격 대비 자리 (방향 쪽이면 높고, 너무 벌어지면 과확장으로 깎임)</li>
<li><b style="color:var(--text)">감점 (최대 −15)</b> — 펀딩 과열·미결제약정 급증·스프레드 등 과밀 신호. 펀딩 연환산은 종목별 정산 간격(기본 480분=8시간)으로 계산합니다. 감점은 연 10%부터 시작하지만(점수 변경 최소화), 오늘의 1등 5체크 탈락은 연 30%부터입니다 — 기본 펀딩 0.01%/8h(연 10.95%)는 정상 중립이라 탈락시키지 않습니다</li>
</ul>
<h2>2. 스캔된 종목 보는 법</h2>
<ul>
<li><b style="color:var(--text)">점수 구간과 색깔</b> — ${hl('var(--teal)','★ 실시간 진입 후보')}는 지금 실시간 점수 60–69점이면서 돌파 트리거가 아니고 과열이 아닌 종목입니다 (비트 방향 조건 없음). 마감봉만 60점대면 ${hl('var(--gold)','마감봉 참고')}로 묶음에만 두고, ${hl('#e07b00','70점 이상은 과확장 주의')}(주황), ${hl('var(--dim)','50–59점은 관찰 중')}(회색)입니다. 점수가 높다고 무조건 좋은 게 아닙니다.</li>
<li><b style="color:var(--text)">일봉 흐름 한 줄</b> — 모든 카드에 일봉 EMA20/50 배열과 마감 종가 위치, 기울기를 쉬운 말로 보여줍니다. ${hl('var(--long)','4시간봉과 같은 방향이면 우호적')}, ${hl('var(--short)','반대면 빨간 경고')}로 반등·휩쏘 가능성을 알립니다. 점수에는 반영하지 않는 표시입니다.</li>
<li><b style="color:var(--text)">실시간 자리 (청록 ★ · 본선)</b> — 실시간 거래량은 진행분 환산(진행 중 봉 거래량을 경과시간 비율로 환산, 상한 직전봉 3배; 못 구하면 직전봉 값 사용)으로 계산합니다. 지금 가격으로 봉이 마감한다고 가정해 같은 방식으로 다시 계산한 점수가 60–69점이고, 돌파 트리거가 아니고, 현재가가 마감 종가에서 방향 쪽 0.5×ATR 이상 과열되지 않고, EMA20에서도 방향 쪽 1.5×ATR 이상 벌어지지 않았으면(너무 올라간 롱·너무 내려간 숏은 실시간 과열 보류로 제외) ${hl('var(--teal)','★ 실시간 진입 후보')}입니다. 비트 방향은 조건이 아닙니다. 양방향 다 후보면 실시간 점수 높은 쪽 카드를 보여줍니다. 카드 주 점수·진입가·손절·1R/2R·수량 원화는 현재가 기준이고 마감봉 점수는 작은 참고로만 표시합니다.</li>
<li><b style="color:var(--text)">좋은 자리만 먼저 보기</b> — 기본 화면에는 지금 실시간 조건 맞는 종목(${hl('var(--teal)','★ 실시간 진입 후보')} · 지금 유효한 ${hl('var(--arrow)','화살표 눌림 롱만')} · ${hl('var(--line60)','60선돌파후 눌림')} · ${hl('var(--line20)','20선돌파후 눌림')})만 전체 카드로 바로 뜨고, 나머지(마감봉 참고·관찰·약함·유효하지 않은 눌림 신호 등)는 "나머지 후보 N개" 한 묶음으로 접혀 있습니다. 묶음을 펼치면 종목명과 왜 후보인지 분석글 미리보기(한두 줄)가 보이고, 각 종목을 펼치면 전체 분석글과 미니차트(일봉 60일 + 4시간봉 80봉)가 접히지 않고 바로 나옵니다. 지금 후보가 없으면 "지금 실시간 진입 후보 없음"이라고 표시합니다. 필터는 <b style="color:var(--text)">★ 실시간 진입 후보만</b> 하나입니다.</li>
<li><b style="color:var(--text)">왜 후보인가</b> — ★ 실시간 진입 후보 카드에는 큰 흐름·실시간 점수 강점·자리·손절폭·주의점을 3~4줄로 자동 정리해 보여줍니다. 후보 설명일 뿐 추천이 아닙니다.</li>
<li><b style="color:var(--text)">오늘의 1등 종목 판정</b> — 오늘 시장 카드 바로 아래 카드입니다. 지금 실시간 추세 후보 중에서만 아래 5체크 통과 수가 가장 많은 1개를 골라(통과 수가 같으면 패턴 겹침 있는 쪽, 그다음 실시간 점수·일봉 흐름 일치를 종합한 선정 점수, 그래도 같으면 거래대금 순), ① 일봉 흐름 일치 ② 실시간 60–69점 ③ 손절폭 0.5~2.5×ATR + 2R 공간(실시간 기준) ④ 펀딩 연환산 30% 이하 ⑤ EMA20 거리 2.5×ATR 이하, 5개 규칙 숫자로만 판정합니다. 비트 방향은 체크에 넣지 않고 카드 굵은 줄로 참고만 합니다. 전부 통과하면 진입 판정과 현재가 진입가·손절가·1R/2R·계산기 수량이 나오고, 하나라도 실패하면 보류와 실패 이유가 나옵니다. 실시간 후보가 없으면 마감봉 참고가 있어도 "지금 실시간 후보 없음, 쉬세요"가 결론입니다. 선정 점수와 판정은 확률·추천 단정이 아닙니다.</li>
<li><b style="color:var(--text)">방향</b> — ${hl('var(--long)','롱(초록)')}은 상승 쪽, ${hl('var(--short)','숏(빨강)')}은 하락 쪽 채점이 높다는 뜻입니다.</li>
<li>${hl('var(--warn)','무효화 가격')}은 손절 후보입니다. 괄호 안 %가 손절폭입니다.</li>
<li><b style="color:var(--text)">ATR</b>은 변동성 크기입니다. ATR %가 클수록 손절폭과 포지션 크기 조절이 중요해집니다.</li>
<li>${hl('var(--accent)','2R 목표')}는 손절 거리의 2배 지점입니다. 도달을 보장하지 않습니다.</li>
<li><b style="color:var(--text)">매매 계획</b> — 실시간 후보 카드는 ${hl('var(--entry)','진입가(파랑)')}가 스캔 시각 현재가 기준이고, ${hl('var(--short)','손절가(빨강)')}는 무효화 가격, ${hl('var(--long)','익절 1R·2R(초록)')}는 현재가 기준 손절폭의 1배·2배 지점이라 손익비는 1:2입니다. 손절폭 15% 이상이면 노란 경고가 뜨니 포지션을 줄이거나 제외를 검토하세요.</li>
<li>${hl('var(--warn)','⚠ 펀딩·OI 경고(노랑)')}는 한쪽으로 쏠린 과열 신호입니다.</li>
<li><b style="color:var(--text)">미니 차트</b> — 추세·화살표 눌림·60선돌파후 눌림·20선돌파후 눌림 모든 종목 카드에 접지 않고 항상 바로 표시됩니다. 위에 일봉 최근 60일 캔들(마감 종가 점선만 표시, 큰 흐름 확인용), 아래에 최근 4시간봉 80봉 캔들이 보입니다. 두 차트 모두 <span style="color:#e07b00;font-weight:700">EMA20(주황)</span>·<span style="color:#8b5cf6;font-weight:700">EMA50(보라)</span>·<span style="background:#333;color:#fff;border-radius:3px;padding:0 4px;font-weight:700">EMA200(흰선)</span> 선이 있고, 상장 초기처럼 데이터가 모자란 종목은 EMA200 선이 늦게 시작하거나 없을 수 있습니다. 4h 차트에는 ${hl('var(--entry)','진입(파랑)')}·${hl('var(--short)','손절(빨강)')} 가로선만 오른쪽 가격 라벨과 함께 한눈에 보입니다. 글보다 차트로 자리(눌림인지 과확장인지, 손절까지 거리)를 먼저 확인하세요. 점수 계산의 EMA도 차트와 같은 최근 500봉 기준으로 통일했습니다 (예전 220봉 기준보다 점수가 바뀔 수 있어 옛 수치는 재검증 필요).</li></ul>
<p class="note">${hl('var(--teal)','왜 60점대인가')} 365일·상위 30종목 마감봉 백테스트에서 60–69점은 기대값 <b style="color:var(--text)">+0.109R(PF 1.19)</b>로 전반·후반 모두 플러스였고, 70점 이상은 +0.057R로 절반 수준, 50점대는 −0.047R로 마이너스였습니다. 돌파 트리거도 −0.020R로 약해서 (옛 방식 수치 — 재검증 필요), 60점대라도 돌파면 후보에서 뺍니다. 다만 과거 백테스트 결과일 뿐 <b style="color:var(--text)">수익 보장이 아니고, 실시간 본선은 진입시점이 달라 재검증이 필요합니다</b>. 후보여도 손절·수량 규칙은 그대로 지키세요.</p>
<h2>3. 제거한 모드 — 검증 결과 기록</h2>
<ul>
<li><b style="color:var(--text)">박스 돌파: 365일 후반 마이너스로 제거</b></li>
<li><b style="color:var(--text)">EMA200 눌림: 365일 -0.157R로 제거</b></li>
<li><b style="color:var(--text)">스테이지6(단장중): 365일 전반 마이너스로 제거</b></li>
<li><b style="color:var(--text)">눌림목 재진입·구조전환(돌파 체크4): 2026-12-28 결정으로 삭제</b> — 20/60/200선 돌파 눌림이 더 강해서 실전 카드·탭·백테스트·신규 가상 기록에서 뺐습니다. 기존 가상 기록은 지우지 않고 성적표에서 원래 규칙대로 판정·집계합니다.</li>
</ul>
<h2>4. 비트 방향 참고 보는 법</h2>
<p>비트 방향은 <b style="color:var(--text)">선정에 영향 주지 않습니다.</b> 진입 후보·오늘의 1등·순위·필터 어디에도 넣지 않고, 모든 카드에 <b style="color:var(--text)">"비트 방향 참고: 지금 24시간 ±x.x% · 4시간봉 상승/하락/횡보 · 일봉 상승/하락/횡보"</b> 굵은 줄로만 적어 참고하게 합니다. 점수 안 상대강도(비트 대비 비교)는 방향 게이트가 아니라 그대로 둡니다.</p>
<ul>
<li><b style="color:var(--text)">판정 기준</b> — BTC 4시간봉과 일봉 마감봉 종가와 EMA20/50 정렬. 국면은 일봉 가중 2 + 4h 가중 1 합산이 2 이상이면 ${hl('var(--long)','상승 국면')}, −2 이하면 ${hl('var(--short)','하락 국면')}, 그 외는 ${hl('var(--warn)','횡보 국면')}입니다. 여기에 한 가지를 더 봅니다. <b style="color:var(--text)">일봉이 하락이어도 4시간봉 종가가 20선(EMA20) 위로 올라서면 하락 국면이 아니라 횡보·반등 중</b>으로 보고, 반대로 일봉이 상승이어도 4시간봉 종가가 20선 아래로 밀리면 상승 국면이 아니라 횡보·꺾이는 중으로 봅니다 (2026-12-31 수정). 이 국면 판정은 오늘 시장 카드·BTC 분석 차트·백테스트 국면 분해 통계에만 쓰이고 실전 선정에는 쓰지 않습니다. 옛 국면 기준으로 잰 수치는 <b style="color:var(--text)">재검증 필요</b>입니다.</li>
<li><b style="color:var(--text)">상단 배너 읽는 법</b> — 한 줄 결론 아래에 일봉 최근 60일과 4시간봉 최근 80봉 미니 차트(캔들 + EMA20/50/200, 마감 종가 점선)가 항상 펼쳐져 보입니다. 진입·손절선은 BTC에는 없습니다.</li>
<li><b style="color:var(--text)">카드 굵은 줄 읽는 법</b> — "지금 24시간"은 티커 기준 실시간 변화, 4시간봉·일봉은 마감봉 EMA20/50 배열 기준입니다. 단일 국면 단어로 뭉개지 않고 시간대별로 나눠 보여주니, 예를 들어 일봉 하락인데 4시간봉 상승이면 반등 중일 수 있다는 뜻으로 참고하세요. BTC 데이터를 못 가져오면 "비트 방향 참고: 확인 불가 — 다시 스캔"으로 굵게 표시합니다.</li>
<li><b style="color:var(--text)">운용 안내</b> — 비트 방향은 참고만 하고, 진입 여부는 실시간 후보 조건과 손절·수량 규칙으로 정하세요. 국면별 성적은 백테스트의 BTC 국면 분해 통계로만 확인합니다.</li></ul>
<h2>5. 돌파 눌림 — 200선 화살표 눌림(롱만) · 60선돌파후 눌림 · 20선돌파후 눌림 ${hl('var(--arrow)','실전 후보 · 검증됨')}</h2>
<p>쉽게 말해 <b style="color:var(--text)">"기준선을 뚫은 직후 바로 따라 들어가지 않고, 빠른 선 근처까지 눌렸다가(숏은 반등했다가) 다시 방향으로 마감할 때만 보는"</b> 규칙입니다. 셋 다 같은 구조이고 기준선·확인선만 다릅니다. 카드에는 <b style="color:var(--text)">화살표 눌림</b>(200선, 분홍) · <b style="color:var(--text)">60선돌파후 눌림</b>(보라) · <b style="color:var(--text)">20선돌파후 눌림</b>(청록) 배지와 <b style="color:var(--text)">검증됨</b> 라벨이 붙고, 지금 유효하면 진입자리 그룹에, 유효하지 않으면 나머지 후보 묶음 참고로 표시됩니다 (전용 탭에는 둘 다 이유와 함께 표시).</p>
<p class="note"><b style="color:var(--text)">검증 기록 (2026-12-28)</b> — 200선은 365일 상위 30종목 전체 <b style="color:var(--text)">232건 +0.068R · 전반 +0.108R · 후반 +0.026R · 비용 2배 +0.031R</b>로 판정 기준을 통과했지만 <b style="color:var(--long)">롱 96건 +0.198R PF 1.47</b>, <b style="color:var(--short)">숏 136건 -0.024R로 약해서 롱만</b> 표시합니다. 60선은 <b style="color:var(--text)">566건 +0.099R (롱 +0.143R · 숏 +0.073R)</b>, 20선은 <b style="color:var(--text)">904건 +0.067R (롱 +0.064R · 숏 +0.069R)</b>로 롱·숏 둘 다 플러스라 둘 다 표시합니다. 과거 결과일 뿐 수익 보장은 아닙니다.</p>
<ul>
<li><b style="color:var(--text)">선 종류</b> — 200선: 종가 EMA200 처음 돌파 + EMA20이 EMA200 돌파 확인 + EMA20 근처 눌림, <b style="color:var(--text)">롱만</b>. 60선: 종가 EMA60 처음 돌파 + EMA20이 EMA60 돌파 확인 + EMA20 근처 눌림, 롱·숏. 20선: 종가 EMA20 처음 돌파 + EMA10이 EMA20 돌파 확인 + EMA10 근처 눌림, 롱·숏.</li>
<li><b style="color:var(--text)">신호 규칙 (4시간 마감봉)</b> — 종가가 기준선을 처음 넘어 마감한 봉 + 다음 봉 시가도 방향 쪽 + 그 봉부터 3봉 안에 빠른 선이 기준선을 같은 방향 돌파하고 종가도 방향 쪽인 확인 봉 + 확인 봉 추세강도 15/30 이상이어야 합니다. 그 뒤 12봉 안에 빠른 선 근처 눌림 터치(롱 저가 빠른선+0.5×ATR 이하, 숏 고가 빠른선-0.5×ATR 이상)가 오고(그 사이 종가가 기준선 반대편으로 마감하면 무효), 터치 봉 다음 봉부터 18봉 안에 재개 확인 봉(롱 종가&gt;빠른선 + 직전 봉 고가 돌파 + 양봉, 숏 반대)이 나오면 신호입니다. EMA는 최근 500봉 창, ATR은 ATR14 기존 정의입니다.</li>
<li><b style="color:var(--text)">표시 시점</b> — 재개 확인 봉이 <b style="color:var(--text)">마지막 마감 4시간봉</b>인 신호만 봅니다. 그중 지금 현재가가 손절을 깨지 않았고, 확인 봉 종가에서 방향 쪽 0.5×ATR 이상 추격하지 않았고, 반대쪽 0.5×ATR 이상 이탈하지 않았을 때만 진입자리입니다. 유효하지 않으면 후보 묶음 참고로 내리고 이유를 적습니다.</li>
<li><b style="color:var(--text)">진입·손절·익절</b> — 진입가는 현재가, 손절은 눌림 구간 극값 바깥 0.5×ATR 그대로, 1R/2R은 현재가 기준으로 다시 계산해 표시합니다. 계획 진입가 기준 손절폭이 0.5~2.5×ATR 밖이면 제외합니다. 익절은 1R 절반 + 2R 나머지, 최대 42봉(7일) 시간청산, 같은 봉에서 손절과 익절에 둘 다 닿으면 손절 우선입니다. 백테스트는 다음 봉 시가 진입이라 실시간 현재가 진입은 진입시점이 달라 재검증이 필요합니다.</li>
<li><b style="color:var(--text)">점수·오늘의 1등과 무관</b> — 돌파 눌림은 추세 점수·오늘의 1등 선정에 들어가지 않습니다. 같은 종목을 추세와 중복 진입하지 마세요.</li>
<li><b style="color:var(--text)">가상 진입 기록</b> — 지금 유효한 후보만 성적표에 "화살표 눌림 (롱만)" · "60선돌파후 눌림" · "20선돌파후 눌림"으로 따로 기록합니다 (현재가 진입, 다음 4시간봉부터 판정, 열린 기록과 같은 종목·방향이거나 같은 모드·같은 신호 봉이면 중복 기록 안 함, 비용 포함).</li>
<li><b style="color:var(--text)">백테스트</b> — 백테스트 모드에 <b style="color:var(--text)">200선 돌파 눌림</b>(실전 롱만), <b style="color:var(--text)">60선 돌파 눌림</b>, <b style="color:var(--text)">20선 돌파 눌림</b>이 있고 셋 다 같은 구조·같은 판정 기준(거래 30건 이상 + 전체·전반·후반·비용 2배 모두 플러스)입니다.</li>
</ul>
<h2>6. 캔들 패턴 배지 — 패턴 겹침</h2>
<p>추세·화살표 눌림·60선돌파후 눌림·20선돌파후 눌림 <b style="color:var(--text)">모든 종목 카드</b>에, 마지막 <b style="color:var(--text)">마감 4시간봉</b> 기준으로 카드 방향과 <b style="color:var(--text)">같은 방향 패턴</b>이 보이면 모양 아이콘과 함께 <b style="color:var(--text)">"패턴 겹침 · 패턴 이름"</b> 배지가 붙습니다. 반대 방향 패턴만 있으면 노란 <b style="color:var(--text)">"참고 경고 · 반대 패턴 (진입 금지 아님)"</b> 배지가 붙습니다 — 참고만 하라는 뜻이지 진입 금지가 아닙니다.</p>
<p class="note"><b style="color:var(--text)">검증 기록</b> — 금색 추세 후보 기준 365일 백테스트에서 패턴 겹침 <b style="color:var(--text)">564건 기대값 +0.134R</b>, 패턴 없음 <b style="color:var(--text)">866건 +0.079R</b> (옛 방식 수치 — 재검증 필요)이었고 전반·후반·비용 2배 모두 플러스라 판정 기준을 통과했습니다 (옛 방식 검증 통과, 새 방식 재검증 필요). 그래서 오늘의 1등은 5체크 통과 수가 같으면 패턴 겹침 있는 쪽을 먼저 고릅니다. <b style="color:var(--text)">점수 자체는 바꾸지 않습니다</b> (60–69점 구간 그대로). 검증은 마감봉 금색 추세 후보 기준이며, 돌파 눌림 카드의 패턴 배지는 같은 탐지를 붙인 <b style="color:var(--text)">참고 표시</b>입니다.</p>
<p><b style="color:var(--text)">아이콘 범례</b> — 초록은 롱 패턴, 빨강은 숏 패턴입니다.</p>
${patternLegendHtml()}
<h2>7. 색상 규칙</h2>
<ul>
<li><span style="color:#fff;background:var(--teal-strong);border-radius:4px;padding:1px 6px;font-weight:800">★ 실시간 진입 후보</span> <b style="color:var(--text)">청록 테두리 = 지금 진입자리</b> — 스캔 순간 실시간 60–69점·돌파 아님·과열 아님입니다. 시간이 지나면 사라질 수 있으니 진입 직전에 다시 스캔하세요.</li>
<li><span style="color:var(--gold);background:color-mix(in srgb,var(--gold-strong) 14%,transparent);border:1px dashed var(--gold-strong);border-radius:4px;padding:1px 6px;font-weight:700">마감봉 참고</span> <b style="color:var(--text)">마감봉만 좋았던 종목</b> — 지금 실시간 조건이 아니어서 진입자리가 아니고 나머지 후보 묶음에만 둡니다. 실시간 후보이면서 마감봉도 좋으면 "마감봉도 좋음" 보조 배지가 붙습니다.</li>
</ul>
<p>${hl('var(--teal)','★ 청록 = 실시간 진입 후보 (지금 60점대·돌파 아님·과열 아님)')} ${hl('var(--gold)','금색 점선 = 마감봉 참고')} ${hl('var(--arrow)','분홍 = 화살표 눌림 롱만')} ${hl('var(--line60)','보라 = 60선돌파후 눌림')} ${hl('var(--line20)','청록 = 20선돌파후 눌림')} ${hl('#e07b00','주황 = 과확장 주의 (70점 이상)')} ${hl('var(--dim)','회색 = 관찰 (50점대)')} ${hl('var(--entry)','파랑 = 추천 진입가')} ${hl('var(--long)','초록 = 롱·익절')} ${hl('var(--short)','빨강 = 숏·손절')} ${hl('var(--warn)','노랑 = 주의·경고')}</p>
<p>색만이 아니라 텍스트 라벨도 함께 표시하니, 라벨을 기준으로 읽으시면 됩니다.</p>
<h2>8. 포지션 수량 계산기 사용법</h2>
<p>${hl('var(--entry)','리스크%')}는 <b style="color:var(--text)">한 번 틀려 손절했을 때 계좌에서 잃는 비율</b>입니다. 리스크 1%면 어떤 종목이든 손절 시 계좌의 1%만 잃도록 수량이 정해집니다.</p>
${sizingSteps()}${sizingExample()}
</div></details>`}
function sizingSteps(){return `<ol>
<li>계산기에 <b style="color:var(--text)">계좌금액(USDT)·리스크%·레버리지·환율</b>을 입력합니다. 환율 기본값은 1,400원이며, 입력값은 이 브라우저에 저장되어 다음에 열 때도 유지됩니다.</li>
<li>종목 카드 매매 계획 아래에서 <b style="color:var(--text)">레버리지 3·5·7·10·20배</b> 중 하나를 누르면(계산기와 같은 설정) 수량·손절 손실금액·익절 금액·필요 증거금이 <b style="color:var(--text)">원화</b>로 바로 다시 계산됩니다. 레버리지는 증거금만 바꿔요. 손실금액은 수량으로 정해져요.</li>
<li>${hl('var(--entry)','추천 수량')}을 확인하고, 탭해서 복사합니다. 익절 금액은 1R 절반 부분익절 + 2R 나머지 절반 기준으로 표시됩니다.</li>
<li><b style="color:var(--text)">바이비트에서 열기 (크롬)</b>를 누르면 기본 브라우저가 아니라 크롬으로 종목 페이지가 열립니다 (크롬을 못 찾으면 기본 브라우저로 열고 화면에 안내가 뜹니다). 이동해서 수량을 붙여넣고, 레버리지도 계산기와 같은 값으로 맞춥니다.</li>
<li>${hl('var(--short)','손절가')}와 ${hl('var(--long)','익절가 1R·2R')}를 TP/SL에 입력합니다. 가격도 탭하면 복사됩니다.</li>
<li>진입 전 현재가가 ${hl('var(--entry)','추천 진입가')}와 크게 다르면 <b style="color:var(--text)">다시 스캔</b>하세요.</li></ol>`}
function sizingExample(){return `<div class="note">
<p><b style="color:var(--text)">예시</b> — 계좌 ${hl('var(--entry)','1,000 USDT')}, 리스크 ${hl('var(--entry)','1%')}면 한 번 손절할 때 최대손실은 ${hl('var(--short)','10 USDT')}로 고정됩니다.</p>
<ul class="num">
<li>진입 <b style="color:var(--text)">100</b> · 손절 <b style="color:var(--short)">95</b>(손절폭 5%) · 익절 2R <b style="color:var(--long)">110</b>이면 수량 <b style="color:var(--entry)">2개</b>, 명목금액 200 USDT, 레버리지 5x면 필요 증거금 40 USDT. 손절하면 <b style="color:var(--short)">−10 USDT</b>, 2R 익절하면 <b style="color:var(--long)">+20 USDT</b>입니다.</li>
<li>손절폭이 20%(손절 80)로 넓으면 수량은 <b style="color:var(--entry)">0.5개</b>·명목 50 USDT로 줄지만, 최대손실은 그대로 <b style="color:var(--short)">10 USDT</b>입니다.</li>
<li>반대로 손절폭이 2%로 좁으면 수량 <b style="color:var(--entry)">5개</b>·명목 500 USDT까지 늘어나도 최대손실은 <b style="color:var(--short)">10 USDT</b>로 같습니다.</li>
<li>환율 1,400원 기준이면 최대손실 10 USDT는 <b style="color:var(--short)">−14,000원</b>입니다. 레버리지를 5배에서 10배로 올리면 필요 증거금만 40 USDT에서 20 USDT로 줄고, 수량과 손실금액 −14,000원은 그대로입니다.</li></ul>
<p>${hl('var(--warn)','주의')} 레버리지가 너무 높으면 청산 가격이 손절가보다 먼저 닿아 <b style="color:var(--text)">손절 전에 청산</b>될 수 있습니다. 카드에 경고가 뜨면 레버리지를 낮추세요.</p></div>`}

function positionCalcHtml(){const sz=sizing();const err=sizingError();const maxLoss=sz.accountUsdt!==null&&sz.riskPct>0?sz.accountUsdt*sz.riskPct/100:null;
 return `<section id="position-calc" class="card" style="margin-top:20px;scroll-margin-top:76px">
 <div style="display:flex;flex-wrap:wrap;justify-content:space-between;align-items:baseline;gap:6px 12px"><h2 style="font-size:19px;margin:0">포지션 수량 계산기</h2><span class="xs dim">입력값은 이 브라우저에 저장돼요</span></div>
 <p class="small dim">${hl('var(--entry)','리스크%')}는 <b style="color:var(--text)">한 번 틀려 손절했을 때 계좌에서 잃는 비율</b>입니다. 계좌금액을 넣으면 종목 카드마다 손절 시 그만큼만 잃는 ${hl('var(--entry)','추천 수량')}이 자동 계산됩니다.</p>
 <div style="display:grid;grid-template-columns:repeat(auto-fit,minmax(min(150px,100%),1fr));gap:12px;margin-top:12px">
 <label class="small"><b>계좌금액</b><span style="display:flex;gap:6px;align-items:center;margin-top:4px"><input id="sizing-account" inputmode="decimal" placeholder="예: 1000" value="${esc(sizingText.account)}" style="width:100%;background:var(--surface2);font-weight:600" oninput="updateSizing('account',this.value)"><span class="dim">USDT</span></span></label>
 <div class="small"><b>거래당 리스크</b><span style="display:flex;gap:6px;align-items:center;margin-top:4px"><input inputmode="decimal" value="${esc(sizingText.risk)}" style="width:100%;background:var(--surface2);font-weight:600" oninput="updateSizing('risk',this.value)"><span class="dim">%</span></span>
 <span class="seg-row">${[5,10].map(v=>`<button class="num" style="${sz.riskPct===v?'background:var(--accent);color:var(--on-accent)':'background:var(--surface2);color:var(--dim)'}" onclick="updateSizing('risk','${v}')">${v}%</button>`).join('')}</span></div>
 <div class="small"><b>레버리지</b><span style="display:flex;gap:6px;align-items:center;margin-top:4px"><input inputmode="decimal" value="${esc(sizingText.leverage)}" style="width:100%;background:var(--surface2);font-weight:600" oninput="updateSizing('leverage',this.value)"><span class="dim">배</span></span>
 <span class="seg-row">${[3,5,7,10,20].map(v=>`<button type="button" class="num" aria-pressed="${sz.leverage===v}" style="${sz.leverage===v?'background:var(--accent);color:var(--on-accent)':'background:var(--surface2);color:var(--dim)'}" onclick="setLeverage(${v})">${v}배</button>`).join('')}</span></div>
 <label class="small"><b>환율 (원화 환산)</b><span style="display:flex;gap:6px;align-items:center;margin-top:4px"><input inputmode="decimal" value="${esc(sizingText.fx)}" style="width:100%;background:var(--surface2);font-weight:600" oninput="updateSizing('fx',this.value)"><span class="dim">원/USDT</span></span><span class="xs dim" style="display:block;margin-top:4px">기본값 환율 1,400원 기준 · 카드 금액이 이 환율로 원화 표시돼요</span></label>
 </div>
 <p class="xs dim" style="margin:8px 0 0">레버리지는 증거금만 바꿔요. 손실금액은 수량으로 정해져요. 종목 카드 매매계획 아래 레버리지 버튼과 이 계산기는 같은 설정을 공유해요.</p>
 ${err?`<p class="small" style="color:var(--short);font-weight:600">${err}</p>`:''}
 ${!err&&sz.riskPct>2?`<p class="warnbox" style="background:color-mix(in srgb,var(--warn) 14%,transparent);font-size:14px">⚠ 리스크 ${sz.riskPct}%는 한 번 손절에 계좌의 ${sz.riskPct}%를 잃는 설정입니다. 연패가 오면 계좌가 빠르게 줄어드니, 보통은 0.5~1%에서 시작하는 편이 안전합니다.</p>`:''}
 ${maxLoss!==null&&!err?`<p class="num small">손절 시 손실금액 <b style="color:var(--short)">−${fmtKrw(maxLoss*sz.fxRate)}</b> <span class="dim">(−${fmtUsdtVal(maxLoss)} USDT) · 익절 1R 절반 약</span> <b style="color:var(--long)">+${fmtKrw(maxLoss*0.5*sz.fxRate)}</b> <span class="dim">· 2R 나머지 절반 약</span> <b style="color:var(--long)">+${fmtKrw(maxLoss*sz.fxRate)}</b> <span class="dim">· 합계 약</span> <b style="color:var(--long)">+${fmtKrw(maxLoss*1.5*sz.fxRate)}</b> <span class="dim">(환율 ${fmtFx(sz.fxRate)}원 기준, 수수료·펀딩 제외)</span></p>`:''}
 <details style="border-top:1px solid var(--border);margin-top:12px"><summary style="padding:10px 0;font-weight:700;font-size:14px;cursor:pointer;list-style:none">예시로 보는 사용법 <span class="dim" style="float:right">펼치기 ▼</span></summary>
 <div class="small" style="line-height:1.6">${sizingSteps()}${sizingExample()}
 <p class="xs dim">추천 수량은 바이비트 주문 단위에 맞게 내림해서 입력하세요. 필요 증거금·청산 거리는 유지증거금과 수수료를 뺀 근사값이라 실제 청산가와 다를 수 있습니다.</p></div></details>
 </section>`}
function updateSizing(key,value){sizingText[key]=value;localStorage.setItem('pyScannerSizing',JSON.stringify(sizingText));clearTimeout(window._szT);window._szT=setTimeout(()=>{const ae=document.activeElement;const id=ae&&ae.id;render();if(id){const el=document.getElementById(id);if(el){el.focus();el.setSelectionRange(el.value.length,el.value.length)}}},600)}
function fmtUsdBig(v){if(!isFinite(v)||v===null||v===undefined||v<=0)return null;if(v>=1e12)return '$'+(v/1e12).toFixed(2)+'조';if(v>=1e9)return '$'+(v/1e9).toFixed(1)+'십억';if(v>=1e8)return '$'+(v/1e8).toFixed(1)+'억';return '$'+Math.round(v).toLocaleString('en-US')}
function marketSummaryHtml(){const m=scan&&scan.marketSummary;
 if(!m)return `<section class="card market-card"><p class="small" style="margin:0"><b>① 오늘 시장 종합</b> <span class="dim">— 이전 스캔 결과라 시장 종합 분석이 없습니다. "지금 스캔"을 누르면 맨 위에 표시됩니다.</span></p></section>`;
 const color=m.verdict==='long'?'var(--long)':m.verdict==='short'?'var(--short)':'var(--warn)';
 const lines=[];
 if(m.btcKind)lines.push(`BTC <b style="color:${m.btcKind==='up'?'var(--long)':m.btcKind==='down'?'var(--short)':'var(--warn)'}">${m.btcKind==='up'?'상승 흐름':m.btcKind==='down'?'하락 흐름':'횡보'}</b>${typeof m.btcChange24h==='number'?` · 24h <b style="color:${colorOf(m.btcChange24h)}">${pct(m.btcChange24h)}</b>`:''}`);
 if(typeof m.dominancePct==='number'){const interp=m.dominanceDeltaPp!==null&&m.dominanceDeltaPp!==undefined?(m.dominanceDeltaPp<=-0.2?' → 알트로 돈 유입 쪽':m.dominanceDeltaPp>=0.2?' → BTC 쏠림·위험회피 쪽':' → 큰 변화 없음'):(m.dominancePct>=55?' (BTC 쏠림 강함)':m.dominancePct<50?' (알트 쪽에 돈이 많은 편)':' (보통 수준)');
  lines.push(`BTC 도미넌스 <b>${m.dominancePct.toFixed(1)}%</b>${m.dominanceDeltaPp!==null&&m.dominanceDeltaPp!==undefined?` (24h 추정 ${m.dominanceDeltaPp>0?'+':''}${m.dominanceDeltaPp.toFixed(2)}%p)`:''}${interp}`)}
 const cap=fmtUsdBig(m.totalMarketCapUsd);
 if(cap)lines.push(`토탈 시총 <b>${cap}</b>${typeof m.totalChange24h==='number'?` · 24h <b style="color:${colorOf(m.totalChange24h)}">${pct(m.totalChange24h)}</b>`:''}`);
 const vol=fmtUsdBig(m.totalVolumeUsd);
 if(vol)lines.push(`${m.volumeSource==='scan'?'스캔 종목 거래대금':'전체 거래량'} <b>${vol}</b> (24h)`);
 if(typeof m.altUpRatio==='number')lines.push(`알트 상승 비율 <b style="color:${m.altUpRatio>=55?'var(--long)':m.altUpRatio<=45?'var(--short)':'var(--warn)'}">${m.altUpRatio.toFixed(0)}%</b> <span class="dim">(스캔 알트 ${m.altCount}종목 중 24h 상승)</span>`);
 if(typeof m.fearGreed==='number')lines.push(`공포·탐욕 지수 <b>${m.fearGreed}/100 ${esc(m.fearGreedLabel||'')}</b>${m.fearGreed>=80?' — 과열 주의':m.fearGreed<=20?' — 공포 극단, 급반등·급락 주의':''}`);
 if(m.volatilityLabel)lines.push(`변동성 <b style="color:${m.volatilityLabel==='매우 높음'||m.volatilityLabel==='높음'?'var(--warn)':'var(--text)'}">${esc(m.volatilityLabel)}</b>${typeof m.medianAtrPct==='number'?` <span class="dim">(종목 중앙 4h ATR ${m.medianAtrPct.toFixed(1)}%)</span>`:''}`);
 return `<section class="card market-card" aria-label="오늘 시장 종합 분석" style="border:2px solid ${color}">
 <p class="xs dim" style="margin:0 0 4px;font-weight:800">① 오늘 시장</p>
 <div class="market-headline" style="color:${color}">${esc(m.headline)} <span class="badge" style="color:var(--dim);background:var(--surface2);border:1px dashed var(--dim)">시장 · 참고용</span></div>
 <div class="market-lines">${lines.map(l=>`<div class="market-line">• ${l}</div>`).join('')}</div>
 <p class="market-conclusion">${esc(m.conclusion)}</p>
 <p class="xs dim" style="margin:8px 0 0">시장 분위기 참고 표시예요. 종목 점수·오늘의 1등 선정에는 들어가지 않아요. 출처: ${esc((m.sources||[]).join(' · '))}</p></section>`}
function btcBannerHtml(){const r=scan.btcRegime;
 if(!r)return `<section class="card" style="margin-top:16px"><p class="small" style="margin:0"><b>③ BTC 분석 차트</b> <span style="color:var(--warn)">— 이번 스캔에서 BTC 데이터를 가져오지 못해 판정하지 못했습니다.</span> <span class="dim">"지금 스캔"을 누르면 차트와 카드별 비트 방향 참고 줄이 채워집니다. 비트 방향은 선정에 넣지 않습니다.</span></p>${btcRefLineHtml()}</section>`;
 const color=r.kind==='up'?'var(--long)':r.kind==='down'?'var(--short)':'var(--warn)';
 const judged=new Date(r.judgedAt).toLocaleString('ko-KR',{month:'numeric',day:'numeric',hour:'2-digit',minute:'2-digit'});
 const dirC=d=>d==='up'?'var(--long)':d==='down'?'var(--short)':'var(--warn)';
 let summary='';
 if(r.kind==='up')summary=r.dir4h==='up'?'BTC 상승 국면 · 일봉·4시간봉 모두 상승 — 참고만 하세요 (선정 제외)':'BTC 상승 국면 · 일봉 상승, 4시간봉 종가는 20선 위 — 참고만 하세요 (선정 제외)';
 else if(r.kind==='down')summary=r.dir4h==='down'?'BTC 하락 국면 · 일봉·4시간봉 모두 하락 — 참고만 하세요 (선정 제외)':'BTC 하락 국면 · 일봉 하락, 4시간봉 종가도 20선 아래 — 참고만 하세요 (선정 제외)';
 else if(r.dir1d==='down'&&(r.dir4h==='up'||r.close4hAboveEma20===true))summary='BTC 횡보 국면 · 일봉 하락, 4시간봉 반등 중 — 참고만 하세요 (선정 제외)';
 else if(r.dir1d==='up'&&(r.dir4h==='down'||r.close4hAboveEma20===false))summary='BTC 횡보 국면 · 일봉 상승, 4시간봉 꺾이는 중 — 참고만 하세요 (선정 제외)';
 else if(r.dir4h==='up')summary='BTC 횡보 국면 · 일봉 방향 약함, 4시간봉 상승 중 — 참고만 하세요 (선정 제외)';
 else if(r.dir4h==='down')summary='BTC 횡보 국면 · 일봉 방향 약함, 4시간봉 하락 중 — 참고만 하세요 (선정 제외)';
 else if(r.dir1d==='down')summary='BTC 횡보 국면 · 일봉 하락, 4시간봉 방향 약함 — 참고만 하세요 (선정 제외)';
 else if(r.dir1d==='up')summary='BTC 횡보 국면 · 일봉 상승, 4시간봉 방향 약함 — 참고만 하세요 (선정 제외)';
 else summary='BTC 횡보 국면 · 방향 약함 — 참고만 하세요 (선정 제외)';
 const hasChart=!!(r.chart||r.chart1d);
 const chartHtml=hasChart?`${dailyChartHtml(r.chart1d,r.price)}${btcChartHtml(r.chart,r.price)}
 <p class="num xs dim" style="margin:8px 0 0">마감 종가 <b style="color:var(--text)">${fmtPrice(r.price)}</b>${isFinite(r.livePrice)&&r.livePrice>0?` · 현재가 <b style="color:var(--text)">${fmtPrice(r.livePrice)}</b> (참고·선정 제외)`:''} · 24h <b style="color:${colorOf(r.change24h)}">${pct(r.change24h)}</b> · 일봉 <b style="color:${dirC(r.dir1d)}">${btcDirLabel(r.dir1d)}</b> · 4시간봉 <b style="color:${dirC(r.dir4h)}">${btcDirLabel(r.dir4h)}</b> <span class="dim">(일봉·4시간봉은 마감봉 기준, 선정에는 반영하지 않는 참고 표시)</span></p>`
  :'<p class="xs" style="color:var(--warn);margin:8px 0 0">이전 스캔 결과라 BTC 차트가 없습니다. 다시 스캔하면 일봉·4시간봉 차트가 채워집니다.</p>';
 return `<section class="card" style="margin-top:16px">
 <div style="display:flex;flex-wrap:wrap;gap:6px 12px;align-items:center">
 <span style="font-size:18px;font-weight:800">③ BTC 분석 차트</span>
 <span class="badge" style="font-size:14px;color:${color};background:color-mix(in srgb,${color} 16%,transparent)">${r.kind==='up'?'▲':r.kind==='down'?'▼':'◆'} ${btcRegimeLabel(r)}</span>
 <span class="num" style="font-size:16px;font-weight:700">${fmtPrice(r.price)}</span>
 <span class="num small" style="color:${colorOf(typeof r.liveChange24hPct==='number'?r.liveChange24hPct:r.change24h)}">24h ${pct(typeof r.liveChange24hPct==='number'?r.liveChange24hPct:r.change24h)}${typeof r.liveChange24hPct==='number'?' (지금)':' (마감 기준)'}</span>
 <span class="num small dim">4h <b style="color:${dirC(r.dir4h)}">${btcDirLabel(r.dir4h)}</b> · 일봉 <b style="color:${dirC(r.dir1d)}">${btcDirLabel(r.dir1d)}</b></span>
 <span class="num xs dim" style="margin-left:auto">${judged} 판정 · 마감봉 기준</span></div>
 <p class="small" style="line-height:1.6;margin:8px 0 0"><b>${summary}</b></p>
 ${btcRefLineHtml()}
 <div style="margin-top:6px">${chartHtml}</div></section>`}


// --- 오늘의 1등 종목 판정 카드 (오늘 시장 아래) ---
// 지금 실시간 추세 후보(실시간 60–69점·돌파 아님·과열 아님, BTC 조건
// 없음) 중에서만 5체크 통과 수가 가장 많은 1개를 골라(동률이면 패턴
// 겹침, 그다음 실시간 점수·일봉 흐름 일치 선정 점수, 그래도 동률이면
// 거래대금 순) 진입/보류를 판정한다. 기준은 파이썬
// top_pick_checks_live와 동일하다:
// ① 일봉 흐름 방향 일치(횡보·반대는 실패) ② 실시간 60 이상 70 미만
// ③ 손절폭 0.5~2.5×ATR + 2R 공간(실시간 진입가 기준)
// ④ 방향 기준 펀딩 연환산 30% 이하 (기본 0.01%/8h=연 10.95%는 정상
// 중립이라 탈락시키지 않고, 연 30%≈0.027%/8h부터 과밀로 본다)
// ⑤ EMA20 거리 2.5×ATR 이하(기존 과확장 경고 기준).
// 비트 방향은 체크·순위에 넣지 않고 카드 굵은 줄로 참고만 한다.
// 실시간 후보가 없으면 마감봉 참고가 있어도 진입 판정을 하지 않는다.
function topPickChecks(item){const{row,dir}=item;const sign=dir==='long'?1:-1;const dirKo=dir==='long'?'롱':'숏';
 const live=liveSideOf(row,dir);
 const atrVal=row.atr>0?row.atr:(row.atrPct>0?row.price*row.atrPct/100:null);
 const entry=isFinite(row.livePrice)&&row.livePrice>0?row.livePrice:row.price;
 const stop=live&&isFinite(live.stop)?live.stop:item.side.stop;
 const dk=dailyFlowKind(dailyOf(item));
 const widthAtr=atrVal?Math.abs(entry-stop)/atrVal:null;
 const distBase=dir==='long'?row.distHighAtr:row.distLowAtr;
 const distLevel=atrVal&&isFinite(distBase)?(dir==='long'?distBase-(entry-row.price)/atrVal:distBase+(entry-row.price)/atrVal):null;
 const levelKo=dir==='long'?'20봉 고점':'20봉 저점';
 const fundingAnnual=isFinite(row.fundingRate)?sign*row.fundingRate*(525600/(row.fundingIntervalMin||480))*100:null;
 const emaDist=live&&live.ema20DistAtr!==null&&live.ema20DistAtr!==undefined?live.ema20DistAtr:(atrVal&&isFinite(row.ema20)?sign*(entry-row.ema20)/atrVal:null);
 const liveScore=live?live.score:null;
 const checks=[
  {label:'① 일봉 흐름 일치',pass:!!dk&&dk!=='sideways'&&((dk==='up')===(dir==='long')),
   detail:!dk?'일봉 데이터 부족 — 흐름 확인 불가':dk==='sideways'?`일봉 횡보·혼조 — ${dirKo} 방향과 일치 아님`:`일봉 ${dk==='up'?'상승':'하락'} 흐름 — ${dirKo}과 ${((dk==='up')===(dir==='long'))?'같은 방향':'반대 방향'}`},
  {label:'② 실시간 60–69점 구간',pass:liveScore!==null&&liveScore>=60&&liveScore<70&&live.triggerKind!=='돌파',
   detail:liveScore===null?'실시간 점수 확인 불가 — 다시 스캔하세요':`실시간 ${fmtScore(liveScore)}/85점 · ${live.triggerKind} (기준 60점 이상 70점 미만·돌파 아님, 마감봉 ${item.score.toFixed(1)}/85점 참고)`},
  {label:'③ 손절폭 적정 · 2R 공간 (실시간 기준)',pass:widthAtr!==null&&widthAtr>=0.5&&widthAtr<=2.5&&distLevel!==null&&isFinite(distLevel)&&(distLevel<=0||distLevel>=2*widthAtr),
   detail:widthAtr===null||distLevel===null||!isFinite(distLevel)?'ATR·20봉 거리 확인 불가 — 다시 스캔하세요':`현재가 기준 손절폭 ${widthAtr.toFixed(2)}×ATR (기준 0.5~2.5×ATR) · ${distLevel<=0?`이미 ${levelKo} ${dir==='long'?'위':'아래'} — 2R 공간 열림`:`현재가에서 ${levelKo}까지 ${distLevel.toFixed(2)}×ATR (2R 필요 ${(2*widthAtr).toFixed(2)}×ATR)`}`},
  {label:'④ 펀딩 과열 아님',pass:fundingAnnual!==null&&fundingAnnual<=30,
   detail:fundingAnnual===null?'펀딩 확인 불가 — 다시 스캔하세요':`방향 기준 펀딩 연환산 ${fundingAnnual.toFixed(0)}% (기준 연 30% 이하 · 정산 간격 ${row.fundingIntervalMin||480}분 기준)`},
  {label:'⑤ EMA 과열 아님',pass:emaDist!==null&&emaDist<=2.5,
   detail:emaDist===null?'EMA20 거리 확인 불가 — 다시 스캔하세요':`EMA20 거리 ${emaDist.toFixed(2)}×ATR (기준 2.5×ATR 이하 · 기존 과확장 경고 기준)`}];
 return{checks,passCount:checks.filter(c=>c.pass).length,allPass:checks.every(c=>c.pass),dailyKind:dk}}
function fiveCheckFailLine(item){const res=topPickChecks(item);const failed=res.checks.filter(c=>!c.pass);
 if(!failed.length)return `<p class="xs" style="margin:6px 0 0;color:var(--long);font-weight:700">5체크 탈락 없음 — 전부 통과</p>`;
 return `<p class="xs" style="margin:6px 0 0;border-radius:6px;padding:6px 8px;font-weight:700;color:var(--text);background:color-mix(in srgb,var(--short) 12%,transparent)">5체크 탈락: ${failed.map(c=>`${esc(c.label)} — ${esc(c.detail)}`).join(' · ')}</p>`}
function todayTopPickHtml(){if(!scan)return'';
 const pool=[];
 for(const row of scan.rows)for(const dir of['long','short']){const side=row[dir];const item={row,dir,score:side.score,side};
  if(isLiveCandidate(row,dir))pool.push(item)}
 if(pool.length===0){
  const closedRefCount=scan.rows.reduce((n,row)=>n+['long','short'].filter(dir=>isClosedRef({row,dir,score:row[dir].score,side:row[dir]})).length,0);
  const why=closedRefCount>0?`마감봉 참고 ${closedRefCount}개는 있지만 지금 실시간 조건이 아니어서 진입 판정을 하지 않습니다.`:'지금 가격 기준 실시간 60–69점·돌파 아님·과열 아님 조건을 만족하는 종목이 없습니다.';
  return `<section class="card" style="margin-top:16px;border:1px dashed var(--dim)">
  <p class="small" style="margin:0;font-weight:800">② 오늘의 1등 종목 판정</p>
  <p style="margin:8px 0 0;font-size:21px;font-weight:800">지금 실시간 후보 없음, 쉬세요</p>
  <p class="small dim" style="margin:6px 0 0;line-height:1.6">${why} 규칙에 맞는 후보가 없는 순간은 진입하지 않는 것이 이 판정의 결론입니다.</p>
  ${btcRefLineHtml()}</section>`}
 // 선정 1순위 기준: 5체크 통과 수가 가장 많은 실시간 후보. 통과 수가
 // 같으면 패턴 겹침(카드 방향과 같은 캔들 패턴) 있는 쪽, 그다음 선정
 // 점수(일봉 일치 +2/횡보·확인 불가 0/반대 −2, 실시간 점수
 // (점수−60)/10)로 가르고, 그래도 같으면 거래대금 큰 쪽. BTC 가감 없음.
 const ranked=pool.map(item=>{const dk=dailyFlowKind(dailyOf(item));
  const dailyPts=dk&&dk!=='sideways'?(((dk==='up')===(item.dir==='long'))?2:-2):0;
  const live=liveSideOf(item.row,item.dir);
  const scorePts=(live.score-60)/10;
  const res=topPickChecks(item);
  const samePatterns=patternNames(item.row,item.dir).same;
  return{item,dk,dailyPts,scorePts,live,res,samePatterns,patternOverlap:samePatterns.length>0?1:0,passCount:res.passCount,rankScore:dailyPts+scorePts}})
  .sort((a,b)=>b.passCount-a.passCount||b.patternOverlap-a.patternOverlap||b.rankScore-a.rankScore||b.item.row.turnover24h-a.item.row.turnover24h||b.live.score-a.live.score);
 const top=ranked[0],{row,dir}=top.item;const live=top.live;const dirKo=dir==='long'?'롱':'숏';const dirColor=dir==='long'?'var(--long)':'var(--short)';
 const res=top.res;
 const dailyTxt=!top.dk?'일봉 확인 불가':top.dk==='sideways'?'일봉 횡보·혼조':top.dailyPts>0?'일봉 흐름 일치':'일봉 흐름 반대';
 const patternTxt=top.samePatterns.length?`패턴 겹침 있음 (${top.samePatterns.join('·')})`:'패턴 겹침 없음';
 const reason=`선정 이유 — 실시간 후보 ${pool.length}개 중 5체크 통과 ${top.passCount}개로 가장 많음 · ${patternTxt} (통과 수가 같으면 패턴 겹침 있는 쪽, 그다음 선정 점수로 가름: ${dailyTxt} ${top.dailyPts>=0?'+':''}${top.dailyPts}점 + 실시간 점수 ${fmtScore(live.score)}/85점 ${top.scorePts.toFixed(2)}점 = 선정 점수 ${top.rankScore.toFixed(2)} · 비트 방향은 순위에 넣지 않음 · 순서 정하기용 숫자이며 확률이 아닙니다)`;
 const verdict=res.allPass
  ?`<span class="badge" style="color:#fff;background:var(--accent);font-size:13px;padding:4px 10px">규칙 판정: 진입 (5체크 전부 통과)</span>`
  :`<span class="badge" style="color:#fff;background:var(--warn);font-size:13px;padding:4px 10px">규칙 판정: 보류 (5체크 중 ${res.passCount}개 통과)</span>`;
 const checksHtml=`<ul style="list-style:none;padding:0;margin:10px 0 0" class="small">${res.checks.map(c=>`<li style="display:flex;gap:8px;padding:6px 8px;border-radius:6px;margin-top:4px;background:${c.pass?'color-mix(in srgb,var(--long) 10%,transparent)':'color-mix(in srgb,var(--short) 12%,transparent)'}"><b style="color:${c.pass?'var(--long)':'var(--short)'}">${c.pass?'✓':'✗'}</b><span><b>${c.label}</b> <span class="num dim">${esc(c.detail)}</span></span></li>`).join('')}</ul>`;
 let body='';
 if(res.allPass){const entry=row.livePrice;const sign=dir==='long'?1:-1;const risk=Math.abs(entry-live.stop);const tp1=entry+sign*risk;const tp2=entry+sign*2*risk;
  const pf=p=>(p-entry)/entry*100;const scanTime=new Date(scan.asOf).toLocaleTimeString('ko-KR',{hour:'2-digit',minute:'2-digit'});
  body=`<div class="plan"><p class="xs" style="margin:0"><b>진입 계획 (규칙 판정 기준)</b> <span class="num dim">손익비 1:2 · 실시간 손절폭 ${live.riskPct.toFixed(1)}% · 수량은 아래 포지션 수량 계산기 설정값으로 계산</span> <span class="dim">가격을 탭하면 복사</span></p>
  <div class="plan-grid" style="grid-template-columns:repeat(auto-fit,minmax(min(120px,100%),1fr))">
  ${priceCell('진입가 (현재가)',entry,`스캔 ${scanTime} 현재가`,'var(--entry)',false)}
  ${priceCell('손절가',live.stop,`${pct(pf(live.stop))} · ${esc(live.stopKind)}`,'var(--short)',false)}
  ${priceCell('익절 1R',tp1,`${pct(pf(tp1))} · 부분익절 후보`,'var(--long)',false)}
  ${priceCell('익절 2R',tp2,pct(pf(tp2)),'var(--long)',false)}</div>
  ${sizingBox(row,entry,live.stop,tp2,'2R 익절 시 예상이익 (전량 기준)',false)}
  <p class="xs dim">판정은 위 5개 규칙 숫자 기준이며 수익 보장이 아닙니다. 진입가는 스캔 시각 현재가 기준이라 진입 직전에 다시 스캔하세요.</p>
  <div style="display:flex;justify-content:flex-end;margin-top:8px">${bybitButton(row.symbol)}</div></div>`}
 else{const failed=res.checks.filter(c=>!c.pass);
  body=`<p class="warnbox" style="margin-top:10px;background:color-mix(in srgb,var(--warn) 16%,transparent);color:var(--text);font-size:13px;line-height:1.6">보류 이유 — ${failed.map(c=>`${c.label} 실패 (${esc(c.detail)})`).join(' · ')}</p>
  <p class="xs dim">하나라도 실패하면 보류가 이 판정의 결론입니다. 다음 스캔에서 숫자가 바뀌면 다시 판정합니다.</p>`}
 return `<section class="card" style="margin-top:16px;${liveCardStyle(top.item,false)||'border:2px solid var(--teal);background:color-mix(in srgb,var(--teal) 7%,var(--surface))'}">
 <p class="xs" style="margin:0 0 6px;font-weight:800;color:var(--teal)">② 오늘의 1등 종목 판정</p>
 <div class="card-first-line">
 <span class="sym">${esc(row.base)}</span>
 <span class="badge" style="color:${dirColor};background:color-mix(in srgb,${dirColor} 16%,transparent)">${dirKo} · 실시간</span>
 <span class="num key-num">진입 <b style="color:var(--entry)">${fmtPrice(row.livePrice)}</b></span>
 <span class="num key-num">손절 <b style="color:var(--short)">${fmtPrice(live.stop)}</b></span>
 <span class="num key-num dim">손절폭 ${live.riskPct.toFixed(1)}%</span>
 <span class="num score-big" style="color:${dirColor}">${fmtScore(live.score)}/85점</span>
 <span class="num xs dim">마감봉 ${top.item.score.toFixed(1)}/85점 참고</span>
 ${passModeBadge('trend')}
 ${trendStrengthBadge(live)}
 ${liveBadgesHtml(top.item)}
 <span class="num small" style="margin-left:auto;color:${colorOf(row.change24h)}">24h ${pct(row.change24h)}</span></div>
 <div class="card-second-line">
 <span class="badge" style="color:${dirColor};background:color-mix(in srgb,${dirColor} 12%,transparent)">${dirKo} · ${esc(live.triggerKind)}</span>
 ${verifiedLabel('trend')}
 <span class="badge" style="color:#fff;background:var(--teal-strong);border:1px solid var(--teal);font-weight:800">★ 실시간 진입 후보 ${fmtScore(live.score)}/85점</span>
 ${patternBadgesHtml(row,dir)}
 </div>
 ${btcRefLineHtml()}
 <p class="small" style="margin:8px 0 0">${verdict}</p>
 ${fiveCheckFailLine(top.item)}
 <p class="num xs dim" style="margin:8px 0 0;line-height:1.6">${esc(reason)}</p>
 ${livePriceLine(row,dir)}${checksHtml}${body}</section>`}

// --- 돌파 눌림 카드 (200선 화살표 눌림 롱만 · 60/20선 롱숏, 검증됨) ---
// 서버가 허용 방향만 보내지만, 복원된 옛 데이터에 200선 숏 등이
// 섞여 있어도 breakoutMetaOf에서 다시 걸러 절대 표시하지 않는다.
function arrowPullbackRows(base){if(!scan||!Array.isArray(scan.arrowPullbackRows))return[];return scan.arrowPullbackRows.filter(r=>{const meta=breakoutMetaOf(r);return meta&&(!base||meta.base===base)})}
function arrowPullbackCard(row,rank){
 const meta=breakoutMetaOf(row);if(!meta)return '';
 const dir=row.dir;const dirKo=dir==='long'?'롱':'숏';
 const dirColor=dir==='long'?'var(--long)':'var(--short)';
 const valid=!!row.liveValid;
 const entryRef=isFinite(row.entryRef)?row.entryRef:row.entry;
 const entry=valid&&isFinite(row.liveEntry)?row.liveEntry:entryRef;
 const tp1=valid&&isFinite(row.liveTp1)?row.liveTp1:row.tp1;
 const tp2=valid&&isFinite(row.liveTp2)?row.liveTp2:row.tp2;
 const riskPct=valid&&isFinite(row.liveRiskPct)?row.liveRiskPct:row.riskPct;
 const pf=p=>(p-entry)/entry*100;
 const emaShort=row.emaShort!==undefined?row.emaShort:row.ema20;
 const emaBase=row.emaBase!==undefined?row.emaBase:row.ema200;
 return `<li class="card" style="border:2px solid ${valid?meta.color:'var(--border)'};background:color-mix(in srgb,${meta.color} ${valid?6:2}%,var(--surface))">
 <div class="card-first-line">
 <span class="num small dim">${rank}</span><span class="sym">${esc(row.base)}</span>
 <span class="badge" style="color:${dirColor};background:color-mix(in srgb,${dirColor} 16%,transparent)">${dirKo} · ${valid?'지금 유효':'지금 유효하지 않음'}</span>
 <span class="num key-num">${valid?'진입':'기준가'} <b style="color:var(--entry)">${fmtPrice(entry)}</b></span>
 <span class="num key-num">손절 <b style="color:var(--short)">${fmtPrice(row.stop)}</b></span>
 <span class="num key-num dim">손절폭 ${riskPct.toFixed(1)}%</span>
 <span class="num key-num">추세강도 <b>${fmtScore(row.trend)}/30</b></span>
 ${passModeBadge(meta.mode)}
 ${trendStrengthBadge({trend:row.trend})}
 <span class="num small" style="margin-left:auto;color:${colorOf(row.change24h)}">24h ${pct(row.change24h)}</span></div>
 <div class="card-second-line">
 <span class="badge" style="color:${dirColor};background:color-mix(in srgb,${dirColor} 12%,transparent)">${dirKo} · ${meta.sub}</span>
 ${verifiedLabel(meta.mode)}
 <span class="badge" style="color:#fff;background:${valid?meta.color:'var(--dim)'};font-size:12px;padding:3px 8px">${valid?'★ 지금 유효한 진입 후보':'마감봉 신호 · 참고'}</span>
 <span class="badge" style="color:${meta.color};background:color-mix(in srgb,${meta.color} 14%,transparent);border:1px solid ${meta.color}">${meta.live}</span>
 ${patternBadgesHtml(row,dir)}
 </div>
 ${btcRefLineHtml()}
 ${valid?'':`<p class="warnbox" style="margin-top:8px;background:color-mix(in srgb,var(--warn) 16%,transparent);color:var(--text);font-size:13px;line-height:1.6">지금은 진입자리가 아닙니다 — ${esc(row.liveInvalidReason||'현재가 기준 유효하지 않음')}</p>`}
 <p class="small" style="margin:8px 0 0;line-height:1.55"><b>이유</b> — ${esc(row.reason)}</p>
 <p class="num xs" style="margin:6px 0 0;color:var(--dim)">EMA${meta.short} ${fmtPrice(emaShort)} · EMA${meta.base} ${fmtPrice(emaBase)} · 확인 봉 추세강도 ${fmtScore(row.trend)}/30 · 눌림 터치 후 ${row.touchBarsAgo}봉 경과 · 확인 봉 종가 ${fmtPrice(entryRef)} · 손절폭 ${row.stopWidthAtr.toFixed(2)}×ATR</p>
 ${dailyFlowLine({row,dir})}${livePriceLine(row,dir)}
 <div class="plan"><p class="xs" style="margin:0"><b>매매 계획 (${meta.plan})</b> <span class="num dim">손익비 1:2 · ${valid?'진입가는 현재가, 손절 유지, 1R/2R은 현재가 기준 재계산':'아래 숫자는 확인 봉 종가 기준 참고 계획'}</span> <span class="dim">가격을 탭하면 복사</span></p>
 <div class="plan-grid" style="grid-template-columns:repeat(auto-fit,minmax(min(120px,100%),1fr))">
 ${priceCell(valid?'진입가 (현재가)':'기준가 (확인 봉 종가)',entry,valid?'스캔 시각 현재가':'지금 진입자리 아님','var(--entry)',false)}
 ${priceCell('손절가',row.stop,`${pct(pf(row.stop))} · ${dir==='long'?'눌림 저점 -0.5×ATR':'반등 고점 +0.5×ATR'}`,'var(--short)',false)}
 ${priceCell('익절 1R (절반)',tp1,`${pct(pf(tp1))} · 절반 익절`,'var(--long)',false)}
 ${priceCell('익절 2R (나머지)',tp2,pct(pf(tp2)),'var(--long)',false)}</div>
 ${miniChartDetails(row.chart,row.chart1d,row.price,entry,row.stop)}
 ${valid?sizingBox(row,entry,row.stop,tp2,'2R 익절 시 예상이익',false):'<p class="xs dim">지금 유효하지 않아 수량 계산은 표시하지 않습니다. 다시 스캔해 유효해지면 현재가 기준으로 계산됩니다.</p>'}
 <p class="xs dim">실전 후보입니다 (${meta.stats}). 재개 확인 봉이 마지막 마감 4시간봉인 신호 중 지금 가격에서도 유효할 때만 진입자리입니다. 오늘의 1등 선정에는 들어가지 않으니, 같은 종목을 다른 모드로 중복 진입하지 마세요. 과거 결과일 뿐 수익 보장은 아닙니다.</p></div>
 <div style="display:flex;justify-content:flex-end;margin-top:8px">${bybitButton(row.symbol)}</div>
 </li>`}
function arrowPullbackListHtml(base){
 base=base||200;const meta=Object.values(BREAKOUT_META).find(m=>m.base===base);
 const dirNote=base===200?'<b style="color:var(--text)">실전 후보 (롱만)</b>':'<b style="color:var(--text)">실전 후보 (롱·숏 둘 다)</b>';
 const head=`<p class="small dim" style="line-height:1.6;margin:8px 0 0">${base}선(EMA${base})을 뚫은 직후 바로 따라 들어가지 않고, ${meta.short}선(EMA${meta.short}) 근처까지 눌렸다가(숏은 반등했다가) 다시 방향으로 마감할 때만 보는 ${dirNote}입니다 — ${meta.stats}. 종가가 EMA${base}을 처음 넘어 마감 + 다음 봉 시가도 방향 쪽 + 3봉 안에 EMA${meta.short}이 EMA${base}을 같은 방향 돌파하고 추세강도 15/30 이상인 확인 봉 뒤, 12봉 안에 EMA${meta.short} 근처 눌림 터치가 오고(그 사이 종가가 EMA${base} 반대편으로 마감하면 무효), 18봉 안에 재개 확인 봉(롱: 종가&gt;EMA${meta.short} + 직전 봉 고가 돌파 + 양봉, 숏 반대)이 <b style="color:var(--text)">마지막 마감 4시간봉</b>일 때만 카드가 뜹니다 (오래된 신호는 숨김). 지금 현재가가 손절을 깨지 않았고 확인 봉 종가에서 방향 쪽 0.5×ATR 이상 추격하지 않았고 반대쪽 0.5×ATR 이상 이탈하지 않았을 때만 진입자리 그룹에 표시되고, 유효하지 않으면 나머지 후보 묶음 참고로 이유와 함께 내려갑니다. 오늘의 1등 선정에는 들어가지 않습니다. 같은 종목 중복 진입은 금지, 후보가 없으면 쉬세요.</p>`;
 if(!scan)return head+`<p class="card small dim" style="padding:24px;text-align:center;margin-top:12px">아직 스캔 결과가 없습니다. "지금 스캔"을 누르면 ${meta.badge} 후보가 함께 계산됩니다.</p>`;
 if(!Array.isArray(scan.arrowPullbackRows))return head+`<p class="card small dim" style="padding:24px;text-align:center;margin-top:12px">이전 버전 스캔 결과라 돌파 눌림 후보가 없습니다. 다시 스캔하면 채워집니다.</p>`;
 const rows=arrowPullbackRows(base);
 if(rows.length===0)return head+`<p class="card small dim" style="padding:24px;text-align:center;margin-top:12px">지금 ${meta.badge} 후보가 없습니다 (재개 확인 봉이 마지막 마감 4시간봉인 ${base===200?'롱만 표시, 숏은 제외':'롱·숏 신호만 표시'}). 무리해서 찾지 말고 다음 4시간봉 마감을 기다리세요.</p>`;
 const sorted=[...rows].sort((a,b)=>(b.liveValid?1:0)-(a.liveValid?1:0)||b.turnover24h-a.turnover24h);
 const longN=rows.filter(r=>r.dir==='long').length;
 const validN=rows.filter(r=>r.liveValid).length;
 return head+`<p class="xs dim" style="margin:8px 0"><b style="color:${meta.color}">${meta.badge} ${rows.length}종목</b> (지금 유효 ${validN} · 참고 ${rows.length-validN} · 롱 ${longN} · 숏 ${rows.length-longN})</p><ul class="rows">${sorted.map((row,i)=>arrowPullbackCard(row,i+1)).join('')}</ul>`}

// 카드 방향 정하기 (실시간 본선): 실시간 후보 방향이 있으면 그 방향
// (양방향 다 후보면 실시간 점수 높은 쪽), 없으면 마감 점수 높은
// 방향을 마감봉 참고로 보여준다. 정렬은 실시간 점수 우선이다.
function pickDir(row){
 if(dirFilter==='long'||dirFilter==='short')return dirFilter;
 const liveDirs=['long','short'].filter(d=>isLiveCandidate(row,d));
 if(liveDirs.length)return liveDirs.slice().sort((a,b)=>(liveSideOf(row,b).score-liveSideOf(row,a).score)||(row[b].score-row[a].score))[0];
 return row.long.score>=row.short.score?'long':'short'}
function filteredItems(){if(!scan)return[];const items=[];
 for(const row of scan.rows){
  const dir=pickDir(row);
  const side=dir==='long'?row.long:row.short;
  const live=liveSideOf(row,dir);
  const sortScore=live?live.score:side.score;
  items.push({row,dir,score:side.score,side,sortScore});
 }
 let list=items;
 if(dirFilter==='watch')list=list.filter(x=>watchlist.has(x.row.symbol));
 if(search.trim()){const q=search.trim().toUpperCase();list=list.filter(x=>x.row.symbol.includes(q))}
 if(dirFilter!=='watch')list=list.filter(x=>x.sortScore>=minScore||isLiveCandidate(x.row,x.dir));
 if(liveOnly)list=list.filter(x=>(dirFilter==='long'||dirFilter==='short')?isLiveCandidate(x.row,x.dir):hasLiveCandidate(x.row));
 list.sort((a,b)=>sortBy==='turnover'?b.row.turnover24h-a.row.turnover24h:sortBy==='change'?Math.abs(b.row.change24h)-Math.abs(a.row.change24h):(isLiveCandidate(b.row,b.dir)?1:0)-(isLiveCandidate(a.row,a.dir)?1:0)||(b.sortScore-a.sortScore)||(b.score-a.score));
 return list}

function detailHtml(item){const{row,dir}=item;const side=effectiveSide(item);const dirColor=dir==='long'?'var(--long)':'var(--short)';
 const opposite=dir==='long'?row.short.score:row.long.score;
 const det=(l,v)=>`<div style="display:flex;justify-content:space-between;gap:8px"><span class="dim">${l}</span><span style="font-weight:600">${v}</span></div>`;
 const grid=[
  det('추세 (30)',side.trend.toFixed(1)),det('상대강도 (20)',side.strength.toFixed(1)),
  det('트리거 (25)',`${side.trigger.toFixed(1)} · ${esc(side.triggerKind)}`),det('VWAP 위치 (10)',side.vwap.toFixed(1)),
  det('감점','-'+side.penalty.toFixed(1)),det('EMA 정렬',esc(row.emaAligned)),
  det('펀딩 (연환산)',`${(row.fundingRate*100).toFixed(3)}% (${pct(row.fundingAnnualPct,0)} · ${row.fundingIntervalMin||480}분 간격)`),
  det('미결제약정 24h',pct(row.oiChange24h)),det('스프레드',row.spreadPct.toFixed(2)+'%'),
  det('거래량 배수',row.volRatio.toFixed(1)+'배'),det('20봉 고점까지',row.distHighAtr.toFixed(2)+' ATR'),
  det('20봉 저점까지',row.distLowAtr.toFixed(2)+' ATR'),
  det('VWAP 거리',(row.vwapDistAtr>0?'+':'')+row.vwapDistAtr.toFixed(2)+' ATR'),
  det('반대 방향 점수',fmtScore(opposite))].join('');
 const reasons=side?side.reasons:[];
 const warnings=side?side.warnings:[];
 return `<div style="border-top:1px solid var(--border);padding:12px">
 <div class="num small" style="display:grid;margin-top:10px;grid-template-columns:repeat(auto-fit,minmax(min(210px,100%),1fr));gap:6px 16px">${grid}</div>
 ${reasons.length?`<ul style="list-style:none;padding:0;margin:12px 0 0" class="small">${reasons.map(r=>`<li style="color:${dirColor}">✓ <span style="color:var(--text)">${esc(r)}</span></li>`).join('')}</ul>`:''}
 ${warnings.length?`<ul style="list-style:none;padding:0;margin:8px 0 0" class="small">${warnings.map(w=>`<li style="border-radius:8px;padding:6px 8px;color:var(--warn);background:color-mix(in srgb,var(--warn) 14%,transparent);margin-top:4px">⚠ <span style="color:var(--text)">${esc(w)}</span></li>`).join('')}</ul>`:''}
 </div>`}

function rowCard(item,rank){const{row,dir}=item;const dirColor=dir==='long'?'var(--long)':'var(--short)';
 const st=liveState(item);const side=effectiveSide(item);const entry=effectiveEntry(item);
 const mainScore=st.liveCand?st.live.score:item.score;
 const badge=`${dir==='long'?'롱':'숏'} · ${esc(side.triggerKind)}`;
 const warnings=side.warnings||[];
 const opposite=dir==='long'?row.short.score:row.long.score;
 const chips=[];
 if(opposite>=50)chips.push(`⚠ 반대 방향 마감도 ${fmtScore(opposite)}점 — 방향 혼조`);
 if(warnings.length)chips.push(`⚠ 경고 ${warnings.length}건 — 펼쳐서 확인`);
 const watched=watchlist.has(row.symbol);const isExp=expanded===row.symbol;
 const tier=entryTier(item);
 const firstGrade=st.liveCand?'실시간 진입 후보':isClosedRef(item)?'마감봉 참고':item.score>=70?'과확장 주의':item.score>=60?'60점대 주의':item.score>=50?'관찰 중':'약함';
 const cardStyle=(liveCardStyle(item,true)||(tier&&tier.tier==='goldish'?'padding:0;border:1px solid color-mix(in srgb,var(--gold-strong) 55%,transparent);background:color-mix(in srgb,var(--gold-strong) 4%,var(--surface))':'padding:0'));
 return `<li class="card" style="${cardStyle}">
 <div style="display:flex">
 <button style="flex:1;min-width:0;text-align:left;padding:16px 18px" onclick="expanded=expanded==='${row.symbol}'?null:'${row.symbol}';render()">
 <div class="card-first-line">
 <span class="num small dim">${rank}</span><span class="sym">${esc(row.base)}</span>
 <span class="badge" style="color:${dirColor};background:color-mix(in srgb,${dirColor} 16%,transparent)">${dir==='long'?'롱':'숏'} · ${firstGrade}</span>
 <span class="num key-num">${st.liveCand?'진입':'기준가'} <b style="color:var(--entry)">${fmtPrice(entry)}</b></span>
 <span class="num key-num">손절 <b style="color:var(--short)">${fmtPrice(side.stop)}</b></span>
 <span class="num key-num dim">손절폭 ${side.riskPct.toFixed(1)}%</span>
 ${passModeBadge('trend')}
 ${trendStrengthBadge(side)}
 ${liveBadgesHtml(item)}
 <span class="num score-big" style="color:${dirColor}">${fmtScore(mainScore)}/85점</span>
 <span class="num xs dim">${st.liveCand?`실시간 · 마감봉 ${item.score.toFixed(1)}/85점 참고`:`마감봉 참고${st.live?` · 실시간 ${st.live.score.toFixed(1)}/85점`:''}`}</span></div>
 <div class="card-second-line">
 <span class="badge" style="color:${dirColor};background:color-mix(in srgb,${dirColor} 12%,transparent)">${badge}</span>
 ${verifiedLabel('trend')}
 ${tier&&!st.liveCand?`<span class="badge" style="color:${tier.color};background:color-mix(in srgb,${tier.color} 18%,transparent)">${tier.label}</span>`:''}
 ${chips.map(c=>`<span class="badge" style="color:var(--warn);background:color-mix(in srgb,var(--warn) 16%,transparent)">${c}</span>`).join('')}
 ${patternBadgesHtml(row,dir)}
 </div>
 ${btcRefLineHtml()}
 <div class="num small dim" style="display:flex;flex-wrap:wrap;gap:4px 14px;margin-top:8px;line-height:1.6">
 <span style="color:var(--text)">${fmtPrice(entry)}${st.liveCand?' (현재가)':' (마감 종가)'}</span>
 <span style="color:${colorOf(row.change24h)}">24h ${pct(row.change24h)}</span>
 <span style="color:${colorOf(row.change7d)}">7d ${pct(row.change7d)}</span>
 <span>거래대금 ${fmtUsd(row.turnover24h)}</span><span>ATR ${row.atrPct.toFixed(1)}%</span>
 </div>
 ${dailyFlowLine(item)}
 ${scoreReasonLine(item)}
 </button>
 <button style="align-self:flex-start;padding:14px 16px 14px 4px;font-size:22px;color:${watched?'var(--warn)':'var(--dim)'}" onclick="toggleWatch('${row.symbol}')" aria-label="관심종목">${watched?'★':'☆'}</button>
 </div>
 <div style="padding:0 18px">${st.liveCand?fiveCheckFailLine(item):''}${livePriceLine(row,dir)}${liveNoteHtml(item)}${miniChartDetails(row.chart,row.chart1d,row.price,entry,side.stop)}${candidateAnalysis(item)}${tradePlan(row,side,dir,false,entry)}</div>
 <div style="display:flex;align-items:center;flex-wrap:wrap;gap:10px;padding:10px 18px 16px">
 <div style="flex:1;min-width:0">${scoreBar([[side.trend,30],[side.strength,20],[side.trigger,25],[side.vwap,10]],side.penalty,dirColor)}</div>
 ${bybitButton(row.symbol)}</div>
 ${isExp?detailHtml(item):''}
 </li>`}
function toggleWatch(sym){watchlist.has(sym)?watchlist.delete(sym):watchlist.add(sym);localStorage.setItem('pyScannerWatch',JSON.stringify([...watchlist]));render()}
const fmtR=(v,d=3)=>v===null||v===undefined?'—':(v>0?'+':'')+v.toFixed(d)+'R';
const rColor=v=>v===null||v===undefined||v===0?'var(--dim)':v>0?'var(--long)':'var(--short)';
const fmtPf=v=>v===null||v===undefined?'—':v.toFixed(2);
const fmtDate=iso=>new Date(iso).toLocaleDateString('ko-KR',{year:'2-digit',month:'numeric',day:'numeric'});
const MIN_SAMPLE=30;

function statTable(title,rows,markSample){return `<div style="margin-top:16px"><h3 class="small" style="margin:0">${title}</h3>
<div class="table-wrap"><table class="stat num"><tr><th>구분</th><th>거래</th><th>승률</th><th>기대값</th><th>PF</th><th>총 R</th></tr>
${rows.map(({label,stat})=>`<tr><td style="font-weight:600">${esc(label)}</td><td>${stat.trades}${markSample&&stat.trades<MIN_SAMPLE?' <span class="xs" style="color:var(--warn);font-weight:600">표본 부족</span>':''}</td><td>${stat.winRate===null?'—':stat.winRate.toFixed(0)+'%'}</td><td style="font-weight:600;color:${rColor(stat.expectancyR)}">${fmtR(stat.expectancyR)}</td><td>${fmtPf(stat.profitFactor)}</td><td style="color:${rColor(stat.totalR)}">${fmtR(stat.totalR,1)}</td></tr>`).join('')}
</table></div></div>`}

function verdictOf(result){const v=result.validation;const stress=v.stress.overall.expectancyR;
 const f=(v.first.buckets.find(b=>b.label.startsWith('60'))||{}).stat;
 const sec=(v.second.buckets.find(b=>b.label.startsWith('60'))||{}).stat;
 if(!f||!sec||f.trades<MIN_SAMPLE||sec.trades<MIN_SAMPLE)return{text:`60점대 거래 표본이 적어(전반 ${f?f.trades:0}건 · 후반 ${sec?sec.trades:0}건) 아직 진짜인지 운인지 판정하기 어려워요. 기간이나 종목 수를 늘려 다시 돌려보세요.`,color:'var(--warn)'};
 const fPos=(f.expectancyR||0)>0,sPos=(sec.expectancyR||0)>0,stressPos=(stress||0)>0;
 if(fPos&&sPos&&stressPos)return{text:'60점대 우위가 전반·후반 모두 유지되고 비용 2배에서도 플러스예요. 운만은 아닐 가능성이 커요.',color:'var(--long)'};
 if(fPos&&sPos)return{text:'60점대 우위는 전반·후반 모두 유지되지만, 비용 2배에서 마이너스로 뒤집혀요 — 실전에서 깨질 수 있어요.',color:'var(--short)'};
 if(fPos)return{text:'후반에서는 60점대 우위가 사라졌어요 — 전반의 운이었을 수 있어요.',color:'var(--warn)'};
 if(sPos)return{text:'전반에는 60점대 우위가 없고 후반에만 나타났어요 — 아직 일관된 신호로 보기 어려워요.',color:'var(--warn)'};
 return{text:'전반·후반 모두 60점대 우위가 확인되지 않았어요. 이 규칙만 믿고 진입하기엔 근거가 약해요.',color:'var(--short)'}}

function expectCell(stat,showTrades=true){return `<span style="font-weight:600;color:${rColor(stat.expectancyR)}">${fmtR(stat.expectancyR)}</span>${showTrades?` <span class="xs dim">(${stat.trades}건)</span>`:''}${stat.trades<MIN_SAMPLE?' <span class="xs" style="color:var(--warn);font-weight:600">표본 부족</span>':''}`}

function validationHtml(result){const v=result.validation;const verdict=verdictOf(result);
 const halves=[{label:'전반',range:`${fmtDate(result.periodStart)} ~ ${fmtDate(v.splitAt)}`,data:v.first},{label:'후반',range:`${fmtDate(v.splitAt)} ~ ${fmtDate(result.periodEnd)}`,data:v.second}];
 return `<div style="margin-top:24px;border-top:1px solid var(--border);padding-top:16px">
 <h3 class="small" style="margin:0">검증 — 진짜인지 운인지</h3>
 <p class="small dim">같은 거래를 <b style="color:var(--text)">전반/후반</b>으로 나눠 우위가 두 기간 모두 유지되는지 보고, 수수료·슬리피지를 <b style="color:var(--text)">2배</b>로 올려 악조건에서도 버티는지 확인합니다.</p>
 <p class="small" style="background:var(--surface2);border-radius:8px;padding:12px;font-weight:600;line-height:1.6;color:${verdict.color}">${verdict.text}</p>
 <p class="xs dim">판정 기준: 60–69점 구간 기대값이 전반·후반 모두 플러스인지, 그리고 비용 2배 전체 기대값이 플러스인지로만 봅니다. 거래 ${MIN_SAMPLE}건 미만 구간은 <span style="color:var(--warn)">표본 부족</span>으로 표시합니다.</p>
 <h4 class="small">1. 기간 분할 — 전반 vs 후반</h4>
 <div class="grid2 num">${halves.map(h=>`<div style="background:var(--surface2);border-radius:12px;padding:10px 12px"><div class="small" style="font-weight:700">${h.label} <span class="dim" style="font-weight:400">${h.range}</span></div><div class="small">거래 ${h.data.overall.trades}건 · 기대값 <b style="color:${rColor(h.data.overall.expectancyR)}">${fmtR(h.data.overall.expectancyR)}</b> · PF ${fmtPf(h.data.overall.profitFactor)}</div></div>`).join('')}</div>
 <div class="table-wrap"><table class="stat num"><tr><th>점수 구간</th><th>전반 기대값</th><th>후반 기대값</th></tr>
 ${v.first.buckets.map((b,i)=>`<tr><td style="font-weight:600">${b.label}</td><td>${expectCell(b.stat)}</td><td>${v.second.buckets[i]?expectCell(v.second.buckets[i].stat):'—'}</td></tr>`).join('')}</table></div>
 <h4 class="small">2. 비용 2배 스트레스 — 수수료·슬리피지 2배 (펀딩은 실제값)</h4>
 <p class="num small">전체 기대값 기본 <b style="color:${rColor(result.overall.expectancyR)}">${fmtR(result.overall.expectancyR)}</b> (PF ${fmtPf(result.overall.profitFactor)}) → 비용 2배 <b style="color:${rColor(v.stress.overall.expectancyR)}">${fmtR(v.stress.overall.expectancyR)}</b> (PF ${fmtPf(v.stress.overall.profitFactor)})</p>
 <div class="table-wrap"><table class="stat num"><tr><th>점수 구간</th><th>기본 기대값</th><th>비용 2배 기대값</th></tr>
 ${result.buckets.map((b,i)=>`<tr><td style="font-weight:600">${b.label}</td><td>${expectCell(b.stat)}</td><td>${v.stress.buckets[i]?expectCell(v.stress.buckets[i].stat,false):'—'}</td></tr>`).join('')}</table></div>
 </div>`}

function equityHtml(result){const pts=result.equity;if(pts.length<=1)return'';
 const max=Math.max(result.maxCumR,0),min=Math.min(result.minCumR,0),range=(max-min)||1,W=320,H=90;
 const x=i=>i/Math.max(1,pts.length-1)*W;const y=v=>H-((v-min)/range)*(H-8)-4;
 const line=pts.map((p,i)=>x(i).toFixed(1)+','+y(p.cumR).toFixed(1)).join(' ');
 const finalR=pts[pts.length-1].cumR;
 return `<figure style="margin:16px 0 0"><figcaption class="num xs dim" style="display:flex;justify-content:space-between"><span>누적 순수익 (R, 청산 순)</span><span>최고 ${fmtR(result.maxCumR,1)} · 최저 ${fmtR(result.minCumR,1)}</span></figcaption>
 <svg viewBox="0 0 ${W} ${H}" style="width:100%;margin-top:4px"><line x1="0" x2="${W}" y1="${y(0)}" y2="${y(0)}" stroke="var(--border)"/><polyline points="${line}" fill="none" stroke-width="2" stroke="${finalR>=0?'var(--long)':'var(--short)'}"/></svg></figure>`}


// --- 돌파 눌림 백테스트 판정 (200/60/20선 공통) ---
// 판정 기준은 결과를 보기 전에 고정했다: 거래 30건 이상 + 전체/전반/
// 후반/비용 2배 기대값 모두 플러스면 통과, 아니면 실전 후보 아님.
function verdictOfArrow(result){const v=result.validation;const o=result.overall;
 const checks=[
  {label:`거래 30건 이상`,pass:o.trades>=30,detail:`${o.trades}건`},
  {label:'전체 기대값 플러스',pass:(o.expectancyR||0)>0,detail:fmtR(o.expectancyR)},
  {label:'전반 기대값 플러스',pass:(v.first.overall.expectancyR||0)>0,detail:`${fmtR(v.first.overall.expectancyR)} (${v.first.overall.trades}건)`},
  {label:'후반 기대값 플러스',pass:(v.second.overall.expectancyR||0)>0,detail:`${fmtR(v.second.overall.expectancyR)} (${v.second.overall.trades}건)`},
  {label:'비용 2배 기대값 플러스',pass:(v.stress.overall.expectancyR||0)>0,detail:fmtR(v.stress.overall.expectancyR)}];
 const pass=checks.every(c=>c.pass);
 const failed=checks.filter(c=>!c.pass).map(c=>c.label).join(', ');
 return{checks,pass,
  text:pass?'판정: 통과 — 사전에 정한 기준(거래 30건 이상 + 전체·전반·후반·비용 2배 기대값 모두 플러스)을 모두 넘었어요. 실전 후보로 올릴 수 있지만 과거 결과일 뿐 보장은 아니니 소액·기록으로 확인하세요.'
   :`판정: 실전 후보 아님 — 사전에 정한 기준을 못 넘었어요 (못 넘은 항목: ${failed}). 아직 실전에 쓰지 마세요.`,
  color:pass?'var(--long)':'var(--short)'}}

// --- 돌파 눌림(200/60/20선) 백테스트 결과 ---
// 200선은 화살표 눌림 재진입(실전 롱만), 60선(EMA60+EMA20 확인)과
// 20선(EMA20+EMA10 확인)은 같은 구조로 실전 롱·숏 둘 다다
// (2026-12-28 검증: 60선 566건 +0.099R, 20선 904건 +0.067R).
// 판정 기준은 사전 고정: 거래 30건 이상 + 전체/전반/후반/비용 2배
// 모두 플러스면 통과.
function arrowPullbackCopyText(result){
 const o=result.overall,v=result.validation;const verdict=verdictOfArrow(result);
 const{base,short}=arrowLineOf(result);
 const fee=result.feePctPerSide,slip=result.slippagePctPerSide;
 const costTxt=(fee===undefined||slip===undefined)?'비용 정보 없음':`수수료 편도 ${fee}% · 슬리피지 편도 ${slip}% (왕복 ${(fee+slip)*2}%)`;
 const row=(label,st)=>`${label} | ${st.trades}${st.trades<MIN_SAMPLE?' (표본 부족)':''} | ${st.winRate===null?'—':st.winRate.toFixed(1)+'%'} | ${fmtR(st.expectancyR)} | ${fmtPf(st.profitFactor)} | ${fmtR(st.totalR,1)} | ${st.maxDrawdownR.toFixed(1)}R | ${fmtR(st.avgWinR,2)} | ${fmtR(st.avgLossR,2)}`;
 const table=(title,rows)=>[`[${title}]`,'구분 | 거래 | 승률 | 기대값 | PF | 총R | MDD | 평균이익 | 평균손실',...rows.map(r=>row(r.label,r.stat))];
 const lines=[
  `[바이비트 ${arrowPullbackTitle(result)} 백테스트 결과]`,
  `설정 | 기간 최근 ${result.days}일 (${fmtDate(result.periodStart)} ~ ${fmtDate(result.periodEnd)}) | 상위 ${result.topN}종목 중 ${result.symbols.length}종목 | ${costTxt}`,
  `규칙 | 확인 봉 j(종가 EMA${base} 처음 돌파 마감 + 다음 봉 시가도 EMA${base} 방향 쪽 + i~i+3봉 사이 EMA${short}이 EMA${base} 같은 방향 돌파하고 종가도 EMA${base} 방향 쪽 + 확인 봉 추세강도 15/30 이상) 뒤 바로 추격하지 않습니다. 롱: j 뒤 12봉 안에 저가가 EMA${short}+0.5×ATR 이하로 내려오는 눌림 터치가 있어야 하고, 그 사이 종가가 EMA${base} 아래로 마감하면 무효/소모. 터치 봉 다음 봉부터 j 뒤 18봉 안에 종가>EMA${short} + 종가>직전 봉 고가 + 양봉인 재개 확인 봉 k가 나오면 신호. 숏 반대(고가 EMA${short}-0.5×ATR 이상 터치, 종가 EMA${base} 위 마감 무효, 종가<EMA${short} + 종가<직전 봉 저가 + 음봉). 셋업 1회 소모, 4시간 마감봉만, EMA 최근 500봉 창·워밍업 510봉 이상, ATR14 기존 정의${base===200?' · 실전 카드는 롱만(숏 제외)':' · 실전 카드는 롱·숏 둘 다'}`,
  '진입·청산 | 재개 확인 봉 다음 봉 시가 진입, 손절은 눌림 구간(터치 봉~확인 봉) 극값 바깥 0.5×ATR, 계획 진입가(확인 봉 종가) 기준 손절폭 0.5~2.5×ATR 밖 제외, 익절 1R 절반 + 2R 나머지, 최대 42봉, 같은 봉 손절 우선, 종목당 동시 1포지션, 수수료·슬리피지·펀딩 반영',
  `실행 | ${new Date(result.asOf).toLocaleString('ko-KR')} | 셋업 ${result.setupCount}개 · 화살표 확인 ${result.confirmedCount}개 · 추세강도 15/30 미만 제외 ${result.trendExcluded}개 · 눌림 터치 ${result.pullbackCount}개 · 재개 확인 ${result.resumeConfirmedCount}개 · EMA${base} 반대 마감 무효 ${result.invalidatedCount}개 · 눌림 없음 ${result.noPullbackCount}개 · 재개 확인 없음 ${result.noResumeCount}개 · 신호 ${result.signalCount}개 | 청산 목표 ${result.exitReasons.target} / 손절 ${result.exitReasons.stop} / 시간초과 ${result.exitReasons.timeout} | 1R 도달 ${result.tp1HitCount}건 (${result.tp1HitRate===null?'—':result.tp1HitRate.toFixed(1)+'%'}) | 손절폭 제외 ${result.skippedStopWidth} | 갭 진입 불가 ${result.skippedGap} | 미결 제외 ${result.unresolved}${result.failedSymbols>0?` | 데이터 조회 실패 ${result.failedSymbols}종목 제외`:''} | TradFi ${result.tradfiExcluded}종목 제외`,
  '',
  '[판정 체크리스트 (기준 사전 고정)]',
  ...verdict.checks.map(c=>`${c.pass?'✓':'✗'} ${c.label} | ${c.detail}`),
  '',
  ...table('전체/전반/후반/비용 2배',[
   {label:'전체',stat:o},
   {label:`전반 (${fmtDate(result.periodStart)} ~ ${fmtDate(v.splitAt)})`,stat:v.first.overall},
   {label:`후반 (${fmtDate(v.splitAt)} ~ ${fmtDate(result.periodEnd)})`,stat:v.second.overall},
   {label:'비용 2배 (수수료·슬리피지 2배, 펀딩 실제값)',stat:v.stress.overall}]),
  '',
  ...table('롱/숏 분해 (30건 미만 표본 부족)',[{label:'롱',stat:result.long},{label:'숏',stat:result.short}]),
  '',
  ...table('추세강도 구간 분해 (참고용, 30건 미만 표본 부족)',result.byTrend),
  '',
  `판정 | ${verdict.text}`,
  '판정 기준 | 거래 30건 이상 + 전체/전반/후반/비용 2배 기대값 모두 플러스면 통과, 아니면 실전 후보 아님. 기준은 결과를 보기 전에 고정함.',
  '생존편향 경고 | 유니버스는 현재 상장 중인 코인 중 거래대금 상위 종목 기준이라 상장폐지된 종목이 빠져 있어 실제보다 좋게 나올 수 있음.',
  `대상 종목 | ${result.symbols.join(', ')}`,
 ];
 return lines.join('\n')}

function arrowPullbackResultHtml(result){const o=result.overall;const v=result.validation;
 const{base,short}=arrowLineOf(result);
 const mini=(l,val,c)=>`<div style="background:var(--surface2);border-radius:12px;padding:10px 8px"><div style="font-size:16px;font-weight:700;${c?'color:'+c:''}">${val}</div><div class="xs dim">${l}</div></div>`;
 const verdict=verdictOfArrow(result);
 return `<div style="margin-top:16px">
 <div style="display:flex;justify-content:flex-end;margin-bottom:8px"><button class="btn-outline" onclick="copyText(backtestCopyText(bt.result),this)"><span class="lab">결과 글자 복사</span></button></div>
 <p class="small" style="background:var(--surface2);border-radius:8px;padding:12px;font-weight:600;line-height:1.6;color:${verdict.color}">${verdict.text}</p>
 <p class="small dim" style="line-height:1.6">쉬운 규칙: ${base}선(EMA${base})을 뚫은 직후 바로 따라 들어가지 않고, ${short}선(EMA${short}) 근처까지 눌렸다가 다시 방향으로 마감할 때만 신호로 봅니다. 확인 봉(종가 EMA${base} 처음 돌파 + 다음 봉 시가도 방향 쪽 + 3봉 안에 EMA${short}이 EMA${base} 돌파 + 추세강도 15/30 이상) 뒤 12봉 안에 눌림 터치가 오고, 18봉 안에 재개 확인 봉(롱: 종가&gt;EMA${short} + 직전 봉 고가 돌파 + 양봉, 숏 반대)이 나와야 해요. 그 사이 종가가 ${base}선 반대편으로 마감하면 셋업은 무효입니다.${base===200?' 실전 카드는 검증 결과 롱만 표시합니다 (숏 제외).':' 실전 카드는 검증 결과 롱·숏 둘 다 표시합니다.'}</p>
 <div style="margin-top:12px"><h3 class="small" style="margin:0">판정 체크리스트 (기준은 결과를 보기 전에 고정)</h3>
 <div class="table-wrap"><table class="stat num"><tr><th>기준</th><th>결과</th><th>숫자</th></tr>
 ${verdict.checks.map(c=>`<tr><td style="font-weight:600">${esc(c.label)}</td><td style="font-weight:700;color:${c.pass?'var(--long)':'var(--short)'}">${c.pass?'✓ 통과':'✗ 미달'}</td><td>${esc(c.detail)}</td></tr>`).join('')}</table></div>
 <p class="xs dim">거래 30건 이상 + 전체·전반·후반·비용 2배 기대값이 모두 플러스면 통과, 하나라도 아니면 실전 후보 아님입니다.</p></div>
 <div class="grid4 num">
 ${mini('거래 수',o.trades)}${mini('승률',o.winRate===null?'—':o.winRate.toFixed(1)+'%')}
 ${mini('기대값/거래',fmtR(o.expectancyR),rColor(o.expectancyR))}${mini('총 수익',fmtR(o.totalR,1),rColor(o.totalR))}
 ${mini('PF',fmtPf(o.profitFactor))}${mini('평균이익',fmtR(o.avgWinR,2),rColor(o.avgWinR))}
 ${mini('평균손실',fmtR(o.avgLossR,2),rColor(o.avgLossR))}${mini('최대낙폭',o.maxDrawdownR.toFixed(1)+'R','var(--short)')}
 </div>
 <p class="num xs dim">셋업 ${result.setupCount}개 · 화살표 확인 ${result.confirmedCount}개 · 추세강도 15/30 미만 제외 ${result.trendExcluded}개 · 눌림 터치 ${result.pullbackCount}개 · 재개 확인 ${result.resumeConfirmedCount}개 · EMA${base} 반대 마감 무효 ${result.invalidatedCount}개 · 눌림 없음 ${result.noPullbackCount}개 · 재개 확인 없음 ${result.noResumeCount}개 · 신호 ${result.signalCount}개 · 청산 사유 목표 ${result.exitReasons.target} / 손절 ${result.exitReasons.stop} / 시간초과 ${result.exitReasons.timeout} · 1R 도달 ${result.tp1HitCount}건 (${result.tp1HitRate===null?'—':result.tp1HitRate.toFixed(1)+'%'}) · 손절폭 범위 밖 제외 ${result.skippedStopWidth} · 갭으로 진입 불가 ${result.skippedGap} · 미결 제외 ${result.unresolved}${result.failedSymbols>0?` · 데이터 조회 실패 ${result.failedSymbols}종목 제외`:''} · TradFi ${result.tradfiExcluded}종목 제외한 코인만 대상</p>
 ${equityHtml(result)}
 ${statTable('전체 / 전반 / 후반 / 비용 2배',[
  {label:'전체',stat:o},
  {label:`전반 (${fmtDate(result.periodStart)} ~ ${fmtDate(v.splitAt)})`,stat:v.first.overall},
  {label:`후반 (${fmtDate(v.splitAt)} ~ ${fmtDate(result.periodEnd)})`,stat:v.second.overall},
  {label:'비용 2배 (수수료·슬리피지 2배, 펀딩 실제값)',stat:v.stress.overall}],true)}
 ${statTable('롱 / 숏 분해',[{label:'롱',stat:result.long},{label:'숏',stat:result.short}],true)}
 <p class="xs dim">롱·숏 각각 거래 30건 미만이면 표본 부족이라 방향별 판단은 보류하세요.</p>
 ${statTable('추세강도 구간 분해 (참고용)',result.byTrend,true)}
 <p class="xs dim">추세강도 구간(15~17.9 · 18~23.9 · 24+/30)은 확인 봉 기준 참고용 분해입니다. 구간 성적이 좋아 보여도 그 구간만 골라 쓰는 건 새 가설이라 따로 검증해야 합니다. 거래 30건 미만 구간은 표본 부족입니다.</p>
 <p class="small" style="color:var(--warn);line-height:1.6">⚠ 생존편향 경고: 지금 상장 중인 코인 중 거래대금 상위 종목만으로 돌린 결과라, 상장폐지된 종목이 빠져 있어 실제보다 좋게 나올 수 있습니다.</p>
 <p class="xs dim" style="margin-top:12px">대상 종목: ${result.symbols.map(esc).join(', ')}</p></div>`}

// 오늘의 1등 6체크 분해 (추세 백테스트, 마감봉 정의 보존): 기존 거래 안에서 금색 전체와
// 6체크 전부 통과/미통과를 나눠 본다. 별도 시뮬레이션이 아니다.
function sixCheckHtml(result){if(!result.bySixCheck)return'';
 return statTable('마감봉 6체크 분해 (백테스트 전용 · 금색 구간 안)',result.bySixCheck,true)
 +`<div class="table-wrap"><table class="stat num"><tr><th>구분</th><th>전반 기대값</th><th>후반 기대값</th></tr>
 ${result.bySixCheck.map(r=>`<tr><td style="font-weight:600">${esc(r.label)}</td><td>${expectCell(r.first)}</td><td>${expectCell(r.second)}</td></tr>`).join('')}</table></div>
 <p class="xs dim">이 분해는 마감봉 백테스트 정의 그대로입니다 (실전 오늘의 1등 5체크·실시간 본선과 다름, 실시간은 진입시점이 달라 재검증 필요). 6체크 기준: ① BTC 순행/횡보 ② 일봉 흐름 일치 ③ 60–69점 ④ 손절폭 0.5~2.5×ATR + 2R 공간(반대쪽 20봉 고점/저점까지) ⑤ 방향 기준 펀딩 연환산 30% 이하 ⑥ EMA20 거리 2.5×ATR 이하. 신호 시점 값으로 판정하며, 기존 추세 거래(최고점 방향·종목당 1포지션) 안에서의 분해라 본 결과 숫자는 바뀌지 않습니다. 거래 ${MIN_SAMPLE}건 미만은 표본 부족으로 표시합니다.</p>`}

// 백테스트 결과 글자 복사: 채팅에 붙여넣어 그대로 읽을 수 있는 표 형식 텍스트.
// 화면 표와 같은 숫자를 쓴다 (계산은 하지 않고 result 값만 옮긴다).
function backtestCopyText(result){
 if(result.mode&&result.mode.startsWith('arrowPullback'))return arrowPullbackCopyText(result);
 const o=result.overall,v=result.validation;
 const fee=result.feePctPerSide,slip=result.slippagePctPerSide;
 const costTxt=(fee===undefined||slip===undefined)?'비용 정보 없음':`수수료 편도 ${fee}% · 슬리피지 편도 ${slip}% (왕복 ${(fee+slip)*2}%)`;
 const row=(label,st)=>`${label} | ${st.trades} | ${st.winRate===null?'—':st.winRate.toFixed(1)+'%'} | ${fmtR(st.expectancyR)} | ${fmtPf(st.profitFactor)} | ${fmtR(st.totalR,1)} | ${st.maxDrawdownR.toFixed(1)}R | ${fmtR(st.avgWinR,2)} | ${fmtR(st.avgLossR,2)}`;
 const table=(title,rows)=>[`[${title}]`,'구분 | 거래 | 승률 | 기대값 | PF | 총R | MDD | 평균이익 | 평균손실',...rows.map(r=>row(r.label,r.stat))];
 const lines=[
  '[바이비트 추세 백테스트 결과]',
  `설정 | 기간 최근 ${result.days}일 (${fmtDate(result.periodStart)} ~ ${fmtDate(result.periodEnd)}) | 상위 ${result.topN}종목 중 ${result.symbols.length}종목 | 최소 점수 ${result.minScore}점 | ${costTxt}`,
  `실행 | ${new Date(result.asOf).toLocaleString('ko-KR')} | 신호 ${result.signalCount}개 | 청산 목표 ${result.exitReasons.target} / 손절 ${result.exitReasons.stop} / 시간초과 ${result.exitReasons.timeout} | 갭 진입 불가 ${result.skippedGap} | 미결 제외 ${result.unresolved}${result.failedSymbols>0?` | 데이터 조회 실패 ${result.failedSymbols}종목 제외`:''} | TradFi ${result.tradfiExcluded}종목 제외`,
  '',
  ...table('전체',[{label:'전체',stat:o}]),
  '',
  ...table('점수 구간별',result.buckets),
  '',
  ...table('방향별',[{label:'롱',stat:result.long},{label:'숏',stat:result.short}]),
  '',
  ...(result.byTrigger.length?table('트리거별',result.byTrigger):['[트리거별]','거래 없음']),
  '',
  ...(result.byBtcRegime?table('BTC 국면별 (신호 시점)',result.byBtcRegime):['[BTC 국면별 (신호 시점)]','BTC 과거 데이터를 가져오지 못해 계산하지 못함']),
  '',
  ...(result.bySixCheck?[...table('마감봉 6체크 분해 (백테스트 전용 · 금색 구간 안, 기존 거래 분해)',result.bySixCheck),
   '[마감봉 6체크 분해 전반/후반 기대값]',
   '구분 | 전반 거래 | 전반 기대값 | 후반 거래 | 후반 기대값',
   ...result.bySixCheck.map(r=>`${r.label} | ${r.first.trades} | ${fmtR(r.first.expectancyR)} | ${r.second.trades} | ${fmtR(r.second.expectancyR)}`),
   '마감봉 6체크 기준 (백테스트 전용, 실전 5체크와 다름) | ① BTC 순행/횡보 ② 일봉 흐름 일치 ③ 60–69점 ④ 손절폭 0.5~2.5×ATR + 2R 공간 ⑤ 방향 기준 펀딩 연환산 30% 이하 ⑥ EMA20 거리 2.5×ATR 이하 (신호 시점 값, 30건 미만 표본 부족)']:['[마감봉 6체크 분해]','이 결과에는 분해가 없습니다. 다시 실행하세요']),
  '',
  ...table('전반/후반 전체',[
   {label:`전반 (${fmtDate(result.periodStart)} ~ ${fmtDate(v.splitAt)})`,stat:v.first.overall},
   {label:`후반 (${fmtDate(v.splitAt)} ~ ${fmtDate(result.periodEnd)})`,stat:v.second.overall}]),
  '[전반/후반 점수 구간별 기대값]',
  '점수 구간 | 전반 거래 | 전반 기대값 | 후반 거래 | 후반 기대값',
  ...v.first.buckets.map((b,i)=>{const sec=v.second.buckets[i];return `${b.label} | ${b.stat.trades} | ${fmtR(b.stat.expectancyR)} | ${sec?sec.stat.trades:'—'} | ${sec?fmtR(sec.stat.expectancyR):'—'}`}),
  '',
  ...table('비용 2배 (수수료·슬리피지 2배, 펀딩 실제값)',[{label:'전체 (비용 2배)',stat:v.stress.overall}]),
  '[비용 2배 점수 구간별 기대값]',
  '점수 구간 | 기본 거래 | 기본 기대값 | 비용 2배 기대값',
  ...result.buckets.map((b,i)=>{const st=v.stress.buckets[i];return `${b.label} | ${b.stat.trades} | ${fmtR(b.stat.expectancyR)} | ${st?fmtR(st.stat.expectancyR):'—'}`}),
  '',
  `판정 | ${verdictOf(result).text}`,
  `대상 종목 | ${result.symbols.join(', ')}`,
 ];
 return lines.join('\n')}

function backtestResultHtml(result){if(result.mode&&result.mode.startsWith('arrowPullback'))return arrowPullbackResultHtml(result);const o=result.overall;
 const mini=(l,v,c)=>`<div style="background:var(--surface2);border-radius:12px;padding:10px 8px"><div style="font-size:16px;font-weight:700;${c?'color:'+c:''}">${v}</div><div class="xs dim">${l}</div></div>`;
 let btcHtml='';
 if(!result.byBtcRegime){btcHtml=`<div style="margin-top:16px"><h3 class="small" style="margin:0">BTC 시장 국면별 (신호 시점 기준)</h3><p class="small" style="color:var(--warn)">BTC 과거 데이터를 가져오지 못해 국면 분해를 계산하지 못했습니다. 다시 실행해 보세요.</p></div>`}
 else{const aligned=(result.byBtcRegime.find(r=>r.label==='시장 순행')||{}).stat;const against=(result.byBtcRegime.find(r=>r.label==='시장 역행')||{}).stat;let note,color='var(--dim)';
  if(!aligned||!against||aligned.trades<30||against.trades<30){note=`순행 ${aligned?aligned.trades:0}건 · 역행 ${against?against.trades:0}건으로 표본이 적어(각 30건 미만) 역행 제외 효과를 아직 판단하기 어렵습니다. 기간이나 종목 수를 늘려 다시 돌려보세요.`;color='var(--warn)'}
  else if((against.expectancyR||0)<(aligned.expectancyR||0)){note=`역행 기대값(${fmtR(against.expectancyR)})이 순행(${fmtR(aligned.expectancyR)})보다 낮습니다. 역행 신호를 제외하거나 수량을 줄이는 쪽에 근거가 생겼지만, 한 기간 결과이므로 다른 기간에서도 유지되는지 확인하세요.`;color='var(--long)'}
  else{note=`역행 기대값(${fmtR(against.expectancyR)})이 순행(${fmtR(aligned.expectancyR)})보다 낮지 않습니다. 이 기간에서는 역행을 무조건 제외할 근거가 약합니다.`;color='var(--warn)'}
  btcHtml=statTable('BTC 시장 국면별 (신호 시점 기준)',result.byBtcRegime)
   +`<p class="small" style="color:${color}">${note}</p><p class="xs dim">국면 판정: BTC 4h·일봉 마감봉 종가와 EMA20/50 정렬(일봉 가중 2 + 4h 가중 1). 신호 봉 마감 시점에 이미 마감된 BTC 봉만 사용하므로 미래 데이터는 쓰지 않습니다.</p>`}
 return `<div style="margin-top:16px">
 <div style="display:flex;justify-content:flex-end;margin-bottom:8px"><button class="btn-outline" onclick="copyText(backtestCopyText(bt.result),this)"><span class="lab">결과 글자 복사</span></button></div>
 <div class="grid4 num">
 ${mini('거래 수',o.trades)}${mini('승률',o.winRate===null?'—':o.winRate.toFixed(1)+'%')}
 ${mini('기대값/거래',fmtR(o.expectancyR),rColor(o.expectancyR))}${mini('총 수익',fmtR(o.totalR,1),rColor(o.totalR))}
 ${mini('PF',fmtPf(o.profitFactor))}${mini('평균이익',fmtR(o.avgWinR,2),rColor(o.avgWinR))}
 ${mini('평균손실',fmtR(o.avgLossR,2),rColor(o.avgLossR))}${mini('최대낙폭',o.maxDrawdownR.toFixed(1)+'R','var(--short)')}
 </div>
 <p class="num xs dim">신호 ${result.signalCount}개 · 청산 사유 목표 ${result.exitReasons.target} / 손절 ${result.exitReasons.stop} / 시간초과 ${result.exitReasons.timeout} · 갭으로 진입 불가 ${result.skippedGap} · 미결 제외 ${result.unresolved}${result.failedSymbols>0?` · 데이터 조회 실패 ${result.failedSymbols}종목 제외`:''} · TradFi ${result.tradfiExcluded}종목 제외한 코인만 대상</p>
 ${equityHtml(result)}
 ${statTable('점수 구간별',result.buckets)}
 ${statTable('방향별',[{label:'롱',stat:result.long},{label:'숏',stat:result.short}])}
 ${result.byTrigger.length?statTable('트리거별',result.byTrigger):''}
 ${btcHtml}${sixCheckHtml(result)}${validationHtml(result)}
 <p class="xs dim" style="margin-top:12px">대상 종목: ${result.symbols.map(esc).join(', ')}</p></div>`}

function arrowPullbackDescHtml(base,short){
 const liveNote=base===200?'백테스트는 롱·숏 모두 계산하지만, 검증 결과(롱 96건 +0.198R, 숏 136건 -0.024R) 실전 카드는 <b style="color:var(--text)">롱만</b> 표시합니다 (숏 제외). 오늘의 1등 선정에는 들어가지 않습니다.'
  :base===60?'검증 결과(566건 +0.099R, 롱 +0.143R · 숏 +0.073R) 실전 카드는 <b style="color:var(--text)">롱·숏 둘 다</b> 표시합니다 (배지: 60선돌파후 눌림). 오늘의 1등 선정에는 들어가지 않습니다.'
  :'검증 결과(904건 +0.067R, 롱 +0.064R · 숏 +0.069R) 실전 카드는 <b style="color:var(--text)">롱·숏 둘 다</b> 표시합니다 (배지: 20선돌파후 눌림). 오늘의 1등 선정에는 들어가지 않습니다.';
 return `<p class="small dim" style="line-height:1.6"><b style="color:var(--accent)">${base}선 돌파 눌림${base===200?' (화살표 눌림 재진입)':''}</b> 규칙을 과거 4h 마감봉에 그대로 적용합니다. 돌파 직후 바로 추격하지 않고, 눌렸다가 다시 방향으로 마감할 때만 들어갑니다. 먼저 확인 봉(j: 종가가 EMA${base}을 처음 넘어 마감 + 다음 봉 시가도 EMA${base} 방향 쪽 + i~i+3봉 사이 EMA${short}이 EMA${base}을 같은 방향 돌파하고 종가도 EMA${base} 방향 쪽 + 추세강도 <b style="color:var(--text)">15/30 이상</b>)이 있어야 합니다. 롱은 j 뒤 <b style="color:var(--text)">12봉 안에</b> 저가가 EMA${short}+0.5×ATR 이하로 내려오는 눌림 터치가 오고, 그 사이 종가가 EMA${base} 아래로 마감하면 무효이며, 터치 봉 다음 봉부터 j 뒤 <b style="color:var(--text)">18봉 안에</b> 종가&gt;EMA${short} + 종가&gt;직전 봉 고가 + 양봉인 재개 확인 봉이 나오면 신호입니다 (숏 반대: 고가 EMA${short}-0.5×ATR 이상 터치, 종가 EMA${base} 위 마감 무효, 종가&lt;EMA${short} + 종가&lt;직전 봉 저가 + 음봉, 셋업 1회 소모). 진입은 재개 확인 봉 다음 봉 시가, 손절은 눌림 구간(터치 봉~확인 봉) 극값 바깥 0.5×ATR, 계획 진입가(확인 봉 종가) 기준 손절폭 0.5~2.5×ATR 밖은 제외하고 제외 수를 표시합니다. 익절 1R 절반 + 2R 나머지, 최대 42봉, 같은 봉 손절 우선, 종목당 동시 1포지션, 수수료·슬리피지·펀딩 반영. EMA는 최근 500봉 창·워밍업 510봉 이상, ATR14 기존 정의입니다. <b style="color:var(--text)">판정 기준(사전 고정): 거래 30건 이상 + 전체·전반·후반·비용 2배 기대값 모두 플러스면 통과, 아니면 실전 후보 아님</b> (롱/숏·추세강도 구간 분해는 참고용, 30건 미만 표본 부족). 기본값은 365일·상위 30종목·수수료 편도 0.055%·슬리피지 편도 0.02%입니다. ${liveNote}</p>`}

function backtestHtml(){const sel=(label,val,opts,onch)=>`<label class="small dim" style="display:flex;flex-direction:column;gap:4px">${label}<select onchange="${onch}" style="background:var(--surface2)">${opts.map(o=>`<option value="${o[0]}" ${String(val)===String(o[0])?'selected':''}>${o[1]}</option>`).join('')}</select></label>`;
 return `<section id="backtest" class="card" style="margin-top:20px;scroll-margin-top:76px">
 <h2 style="font-size:19px;margin:0">백테스트 — 규칙이 실제 기대값과 연결되는지 검증</h2>
 <details class="fold-note"><summary>규칙 설명 펼치기 ▼</summary>
 ${bt.mode==='arrowPullback'?arrowPullbackDescHtml(200,20)
 :bt.mode==='arrowPullback60'?arrowPullbackDescHtml(60,20)
 :bt.mode==='arrowPullback20'?arrowPullbackDescHtml(20,10)
 :`<p class="small dim" style="line-height:1.6">현재 스캐너 점수 로직(추세 30 · 상대강도 20 · 트리거 25 · VWAP 10 − 과열 감점)을 과거 4h 마감봉에 그대로 적용합니다. 신호는 봉 마감 확정, 진입은 다음 봉 시가, 무효화와 2R 목표 중 먼저 닿은 쪽으로 청산하며 같은 봉에서 둘 다 닿으면 손절 우선입니다. 최대 보유 7일.
 실행 한 번으로 <b style="color:var(--text)">기간 분할(전반/후반)</b>, <b style="color:var(--text)">비용 2배 스트레스</b>, 신호 시점 <b style="color:var(--text)">BTC 시장 국면별(순행/역행/횡보) 분해</b>, 그리고 마감봉 금색 구간 안에서 <b style="color:var(--text)">6체크 전부 통과/미통과 분해(백테스트 전용)</b>(전반/후반 기대값 포함)까지 함께 계산합니다.</p>`}
 </details>
 <div style="display:flex;flex-wrap:wrap;gap:12px 16px;align-items:flex-end;margin-top:14px">
 ${sel('모드',bt.mode,[['trend','추세'],['arrowPullback','200선 돌파 눌림'],['arrowPullback60','60선 돌파 눌림'],['arrowPullback20','20선 돌파 눌림']],'setBtMode(this.value)')}
 ${sel('기간',bt.days,[[90,'최근 90일'],[180,'최근 180일'],[365,'최근 365일']],'bt.days=Number(this.value)')}
 ${sel('종목 수 (거래대금 상위 코인)',bt.topN,[[10,'상위 10종목'],[20,'상위 20종목'],[30,'상위 30종목']],'bt.topN=Number(this.value)')}
 ${bt.mode!=='trend'?'':sel('진입 최소 점수',bt.minScore,[[40,'40점'],[50,'50점'],[60,'60점']],'bt.minScore=Number(this.value)')}
 <label class="small dim" style="display:flex;flex-direction:column;gap:4px">수수료 (편도 %)<input class="num" type="number" min="0" max="1" step="0.005" value="${bt.fee}" style="width:80px;background:var(--surface2)" onchange="bt.fee=Math.min(1,Math.max(0,Number(this.value)||0))"></label>
 <label class="small dim" style="display:flex;flex-direction:column;gap:4px">슬리피지 (편도 %)<input class="num" type="number" min="0" max="1" step="0.01" value="${bt.slip}" style="width:80px;background:var(--surface2)" onchange="bt.slip=Math.min(1,Math.max(0,Number(this.value)||0))"></label>
 <button class="btn" ${bt.running?'disabled':''} onclick="runBacktest()">${bt.running?'실행 중…':'백테스트 실행'}</button>
 </div>
 <p class="small dim">${bt.running?(bt.progress||'실행 중…'):bt.result?`${bt.result.mode&&bt.result.mode.startsWith('arrowPullback')?arrowPullbackTitle(bt.result)+' 모드':'추세 모드'} · 최근 ${bt.result.days}일 · 코인 상위 ${bt.result.topN}종목 중 ${bt.result.symbols.length}종목 · ${new Date(bt.result.asOf).toLocaleString('ko-KR',{month:'numeric',day:'numeric',hour:'2-digit',minute:'2-digit'})} 실행 · 이 PC에서 바이비트 과거 데이터 직접 조회`:'실행하면 이 PC에서 바이비트 과거 캔들·펀딩·OI를 직접 조회해 계산합니다. 기간·종목 수에 따라 30초~2분 걸릴 수 있습니다.'}</p>
 ${bt.error?`<div style="background:var(--surface2);border-radius:12px;padding:12px"><p class="small" style="color:var(--short);font-weight:600;margin:0">백테스트 실패</p><p class="small">${esc(bt.error.message)}</p><p class="num xs dim">${esc(bt.error.detail||'')}</p></div>`:''}
 ${bt.result?backtestResultHtml(bt.result):''}
 <div class="xs dim" style="margin-top:16px;line-height:1.6">
 <p>⚠ <b>생존편향</b>: 유니버스는 현재 상장 중인 코인 중 거래대금 상위 종목 기준입니다. 상장폐지된 종목과 과거에 유동성이 컸던 종목이 빠져 있어 실제보다 좋게 나올 수 있습니다.</p>
 <p>근사 항목: 24h VWAP은 4h 봉 6개 기준(실시간은 1h 봉 24개), OI 변화는 일봉 기준, 스프레드 감점은 현재 스프레드 사용, 펀딩 감점은 마지막 정산 요율 사용. 펀딩 비용 자체는 실제 정산 히스토리로 반영합니다.</p>
 <p>거래당 1R 동일 비중, 종목당 동시 1포지션 가정입니다. 동시 보유 종목 간 상관과 증거금 제약은 반영하지 않았습니다. 과거 성과는 미래 수익을 보장하지 않습니다.</p></div>
 </section>`}

function expectancyHtml(){const w=exp.win/100;const expectancy=w*exp.avgWin-(1-w)*exp.avgLoss-exp.cost;const breakeven=(exp.avgLoss+exp.cost)/(exp.avgWin+exp.avgLoss)*100;
 const field=(label,key,min,max,step,suffix)=>`<label class="small"><span class="dim">${label}</span><span style="display:flex;gap:4px;align-items:center;margin-top:4px"><input class="num" type="number" value="${exp[key]}" min="${min}" max="${max}" step="${step}" style="width:100%;background:var(--surface2)" onchange="exp.${key}=Math.min(${max},Math.max(${min},Number(this.value)||${min}));render()"><span class="dim">${suffix}</span></span></label>`;
 return `<section class="card" style="margin-top:20px;scroll-margin-top:76px">
 <h2 style="font-size:19px;margin:0">기대값 계산기 — 승률보다 먼저 볼 숫자</h2>
 <p class="small dim" style="line-height:1.6">승률 66%인 볼린저 규칙이 평균손실이 평균이익의 약 2배라 손실이었고, 승률 57%인 RSI 규칙은 이익이었던 비교가 있습니다. 반대로 Donchian 돌파는 승률 38–47%에서도 이익:손실 약 2:1로 PF 1.19–1.79가 나왔습니다.</p>
 <div style="display:grid;grid-template-columns:repeat(auto-fit,minmax(min(130px,100%),1fr));gap:12px;margin-top:12px">
 ${field('승률','win',1,99,1,'%')}${field('평균이익','avgWin',0.1,20,0.1,'R')}${field('평균손실','avgLoss',0.1,20,0.1,'R')}${field('비용 (수수료·슬리피지·펀딩)','cost',0,2,0.01,'R')}
 </div>
 <div class="num" style="display:flex;flex-wrap:wrap;gap:4px 24px;margin-top:12px">
 <span>기대값 <b style="color:${expectancy>0?'var(--long)':'var(--short)'}">${expectancy>0?'+':''}${expectancy.toFixed(3)}R / 거래</b></span>
 <span>손익분기 승률 <b>${breakeven.toFixed(1)}%</b></span>
 <span>100거래 기대 <b style="color:${expectancy>0?'var(--long)':'var(--short)'}">${expectancy>0?'+':''}${(expectancy*100).toFixed(1)}R</b></span></div>
 </section>`}

const STRATEGIES=[
 ['추세추종 / EMA 정렬','B','핵심 — 방향 필터','횡보 휩쏘'],
 ['Donchian / Turtle 돌파','B','핵심 — 트리거','가짜 돌파'],
 ['모멘텀 / 상대강도','B−','핵심 — 전 종목 랭킹','모멘텀 크래시'],
 ['돌파 눌림 (200/60/20선)','B−','실전 후보 — 2026-12-28 검증 (200선 롱 96건 +0.198R 롱만, 60선 566건 +0.099R, 20선 904건 +0.067R 롱숏)','기준선 반대 마감 시 무효'],
 ['VWAP 위치','C','맥락 점수만','단독은 동전던지기'],
 ['펀딩 / OI 과열','C','감점·경고만','단독 방향 예측 약함']];

function methodologyHtml(){return `<details class="guide" style="margin-top:16px;padding:16px">
<summary style="padding:0;font-size:16px">왜 이 조합인가 — 전략 근거 등급 <span class="dim" style="float:right">펼치기</span></summary>
<div class="small" style="line-height:1.6">
<p class="dim">전 세계 선물 트레이더의 매매법을 검증 가능한 근거 수준으로 나눈 조사(2026-12-24) 결과입니다. 인플루언서의 "승률 80–90%"는 전체 거래내역이 비공개라 검증 자체가 불가능해 근거로 쓰지 않았습니다. 점수 가중치(추세 30 · 상대강도 20 · 트리거 25 · VWAP 10 − 감점 15)와 임계값은 관례·가설이며, 백테스트와 포워드 테스트로 검증하기 전까지 확률처럼 읽으면 안 됩니다.</p>
${STRATEGIES.map(s=>`<div style="display:flex;gap:8px;align-items:baseline;border-bottom:1px solid var(--border);padding:8px 0"><span class="num" style="width:40px;flex-shrink:0;font-weight:700">${s[1]}</span><span style="flex:1;min-width:0"><b>${s[0]}</b><span class="dim" style="display:block;font-size:13px">${s[2]} · 실패 모드: ${s[3]}</span></span></div>`).join('')}
<h3>검증 계획</h3>
<ul class="dim">
<li>신호는 봉 마감 후 확정, 체결은 다음 봉 시가 기준 — 미완성 봉 지표 금지</li>
<li>상장폐지 종목 포함 유니버스로 생존편향 제거, 수수료·슬리피지·펀딩 정산 반영</li>
<li>파라미터 사전 등록, 워크포워드 검증, 홀드아웃 1회 — 시도 횟수가 많을수록 거짓양성 급증</li>
<li>평가 지표는 승률이 아니라 기대값(R), PF, 최대낙폭, 레짐별 분해, 비용 2배 스트레스</li>
<li>BTC 시장 국면(4h·일봉 EMA 정렬) 순행/역행/횡보 분해는 백테스트 통계로만 보고, 실전 선정에는 비트 방향을 넣지 않음 (카드 굵은 줄 참고만)</li>
<li>실시간 신호를 기록하는 포워드 테스트로 점수 구간별 실제 전진 수익률 캘리브레이션</li></ul>
<h3>출처</h3>
<ul>
<li><a href="https://github.com/bybit-exchange/skills/blob/HEAD/modules/market.md" target="_blank" rel="noreferrer">Bybit 공식 시장데이터 문서 (공개 API, 인증 불필요)</a></li>
<li><a href="https://bybit-exchange.github.io/docs/v5/tradfi-integration" target="_blank" rel="noreferrer">Bybit TradFi 통합 문서 — symbolType으로 주식·ETF·원자재·외환 무기한 식별</a></li>
<li><a href="https://bybit-exchange.github.io/docs/v5/market/history-fund-rate" target="_blank" rel="noreferrer">Bybit 펀딩 히스토리 API (백테스트 펀딩 비용 반영)</a></li>
<li><a href="https://wickcheck.com/blog/donchian-breakout-strategy/" target="_blank" rel="noreferrer">Donchian 돌파 투명 백테스트 (승률 38–47%, PF 1.19–1.79)</a></li>
<li><a href="https://www.fluvex.net/blog/rsi-vs-bollinger-bands-bitcoin/" target="_blank" rel="noreferrer">RSI vs 볼린저 — 승률과 기대값의 괴리</a></li>
<li><a href="https://papers.ssrn.com/sol3/papers.cfm?abstract_id=7430998" target="_blank" rel="noreferrer">ICT/SMC 기계화 워크포워드 검증 (프리프린트)</a></li>
<li><a href="https://www.coinquant.ai/blog/building-a-mean-reversion-strategy-in-cryptocurrency-markets-evidence-from-78-backtests" target="_blank" rel="noreferrer">평균회귀 78개 백테스트 — 레짐이 수익을 결정</a></li>
<li><a href="https://profitprismx.com/learn/donchian-channel-strategy" target="_blank" rel="noreferrer">돈치안 돌파 + 일봉 필터 백테스트 (업체 자료, 4h +0.52R — 할인해서 볼 것)</a></li>
<li><a href="https://iqtrend.com/blog/break-and-retest/" target="_blank" rel="noreferrer">돌파 후 리테스트 연구 — 리테스트 지정가 −0.06R vs 돌파 진입 +0.004R</a></li>
<li><a href="https://janorium.com/articles/donchian-breakout-crypto-backtest" target="_blank" rel="noreferrer">돈치안 돌파 미지 종목 검증 — 튜닝 성과가 절반 이하로 감소</a></li></ul>
<p class="xs dim">이 스캐너는 검토 후보를 추리는 도구이며 투자 권유가 아닙니다. 어떤 승률도 보장되지 않습니다.</p>
</div></details>`}
let paper=null,paperLoading=false,paperError=null,paperAddedMsg='';
async function loadPaper(){
 if(paperLoading)return;paperLoading=true;paperError=null;render();
 try{
  const res=await fetch('/api/paper',{method:'POST'});
  const started=await res.json();
  paper=await pollJob(started.jobId,()=>{});
 }catch(e){paperError=e&&e.message?e:{message:'성적표를 불러오지 못했습니다.',detail:String(e)}}
 finally{paperLoading=false;render()}
}
async function resetPaper(){
 if(!confirm('가상 진입 기록을 전부 지울까요? 성적표가 처음부터 다시 쌓입니다.'))return;
 if(!confirm('정말 지웁니다. 되돌릴 수 없어요. 계속할까요?'))return;
 try{
  const res=await fetch('/api/paper/reset',{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify({confirm:'RESET'})});
  paper=await res.json();paperAddedMsg='기록을 초기화했습니다.';
 }catch(e){paperError={message:'초기화에 실패했습니다.',detail:String(e)}}
 render();
}
// --- 폰 Space와 기록 교환: paper_trades.json 파일 내보내기/가져오기 병합 ---
let paperExchangeBusy=false,paperExchangeMsg='';
async function exportPaper(){
 if(paperExchangeBusy)return;paperExchangeBusy=true;paperExchangeMsg='열린 기록을 판정한 뒤 내보내는 중…';render();
 try{
  const res=await fetch('/api/paper/export',{method:'POST'});
  const data=await res.json().catch(()=>null);
  if(!res.ok||!data||!Array.isArray(data.trades))throw new Error((data&&data.message)||'내보내기에 실패했습니다.');
  const blob=new Blob([JSON.stringify({version:1,trades:data.trades},null,1)],{type:'application/json'});
  const a=document.createElement('a');a.href=URL.createObjectURL(blob);a.download='paper_trades.json';
  document.body.appendChild(a);a.click();a.remove();setTimeout(()=>URL.revokeObjectURL(a.href),4000);
  paperExchangeMsg=`기록 ${data.trades.length}건을 paper_trades.json 파일로 내보냈어요 (보통 다운로드 폴더에 저장됩니다). 이 파일을 폰으로 보내 Space 성적표에서 가져오면 두 기록이 합쳐집니다.`;
 }catch(e){paperExchangeMsg='내보내기 실패: '+(e&&e.message?e.message:e)}
 finally{paperExchangeBusy=false;render()}
}
async function importPaper(input){
 const file=input.files&&input.files[0];input.value='';
 if(!file||paperExchangeBusy)return;
 if(!confirm('선택한 파일의 기록을 지금 기록에 합칠까요?\n같은 기록은 중복 제거되고, 이미 종료된 기록은 덮어쓰지 않습니다. 열린 기록에 종료본이 있으면 종료 결과만 반영됩니다.'))return;
 paperExchangeBusy=true;paperExchangeMsg='기록을 합치고 판정하는 중…';render();
 try{
  let data;try{data=JSON.parse(await file.text())}catch(e){throw new Error('JSON 파일이 아닙니다. 폰/PC 성적표에서 내보낸 paper_trades.json 파일을 선택하세요.')}
  const res=await fetch('/api/paper/import',{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify(data)});
  const result=await res.json().catch(()=>null);
  if(!res.ok||!result||!result.ok)throw new Error((result&&result.message)||'가져오기에 실패했습니다.');
  paper=result.paper;paperError=null;
  paperExchangeMsg=`가져오기 완료 — 새로 추가 ${result.added}건 · 종료 반영 ${result.updated}건 · 중복/건너뜀 ${result.skipped}건. 가져온 열린 기록은 기존 판정 규칙으로 바로 판정했어요.`;
 }catch(e){paperExchangeMsg='가져오기 실패: '+(e&&e.message?e.message:e)}
 finally{paperExchangeBusy=false;render()}
}
const fmtTime=ms=>new Date(ms).toLocaleString('ko-KR',{month:'numeric',day:'numeric',hour:'2-digit',minute:'2-digit'});
function paperHtml(){
 const head=`<section id="paper" class="card" style="margin-top:20px;scroll-margin-top:76px">
 <div style="display:flex;justify-content:space-between;align-items:baseline;gap:8px;flex-wrap:wrap">
 <h2 style="font-size:19px;margin:0">가상 진입 성적표 — 신호가 실전에서 통하는지 기록</h2>
 <span style="display:flex;gap:6px;flex-wrap:wrap"><button class="btn-outline" ${paperLoading||paperExchangeBusy?'disabled':''} onclick="loadPaper()">${paperLoading?'판정 중…':'새로 판정'}</button>
 <button class="btn-outline" ${paperExchangeBusy?'disabled':''} onclick="exportPaper()">${paperExchangeBusy?'처리 중…':'기록 내보내기'}</button>
 <button class="btn-outline" ${paperExchangeBusy?'disabled':''} onclick="document.getElementById('paper-import-file').click()">기록 가져오기</button>
 <input id="paper-import-file" type="file" accept=".json,application/json" style="display:none" onchange="importPaper(this)">
 <button class="btn-outline" style="border-color:var(--short);color:var(--short)" onclick="resetPaper()">기록 초기화</button></span></div>
 <details class="fold-note"><summary>성적표 읽는 법 펼치기 ▼</summary>
 <p class="small dim" style="line-height:1.65">스캔할 때마다 <b style="color:var(--text)">추세 50점 이상</b> 후보와 <b style="color:var(--text)">화살표 눌림 롱만</b> 후보(숏 제외)와 <b style="color:var(--text)">60선돌파후 눌림</b>·<b style="color:var(--text)">20선돌파후 눌림</b> 후보(롱·숏, 마지막 마감봉 신호만)를 카드 계획 그대로 가상 진입해 새로 기록합니다 (실전 진입 여부 무관, 추세는 종목당 최고점 방향 하나만, 열린 기존 기록과 같은 종목·방향이면 중복 없음, 돌파 눌림은 같은 모드·같은 신호 봉 재기록 없음). 삭제된 눌림목·구조전환은 신규 기록하지 않지만 <b style="color:var(--text)">기존 기록은 지우지 않고</b> 아래에서 기존 기록으로 구분 표시하며 원래 규칙으로 계속 판정합니다. 이후 4h 봉으로 손절 −1R / 1R 절반 익절 + 2R 나머지 익절(새 기록) / 7일 시간청산을 판정하고 (필드 없는 옛 기록은 전량 2R 방식으로 구분해 집계) 수수료·슬리피지(편도 0.075%)를 반영합니다. 기록은 이 폴더의 <span class="num">paper_trades.json</span>에 저장돼 프로그램을 껐다 켜도 남고, 꺼져 있던 기간도 봉 데이터로 소급 판정됩니다. <b style="color:var(--text)">폰 Space와 기록 맞추기</b> — 한쪽 성적표에서 "기록 내보내기"로 받은 <span class="num">paper_trades.json</span> 파일을 다른 쪽 "기록 가져오기"로 고르면 두 기록이 합쳐집니다 (같은 기록은 중복 제거, 이미 종료된 기록은 덮어쓰지 않음, 열린 기록은 종료 결과만 반영).</p></details>
 ${paperAddedMsg?`<p class="small" style="color:var(--accent);font-weight:600">${esc(paperAddedMsg)}</p>`:''}
 ${paperExchangeMsg?`<p class="small" style="color:var(--accent);font-weight:600">${esc(paperExchangeMsg)}</p>`:''}`;
 if(paperError)return head+`<p class="small" style="color:var(--short);font-weight:600">성적표 오류: ${esc(paperError.message)}</p><p class="num xs dim">${esc(paperError.detail||'')}</p></section>`;
 if(!paper)return head+`<p class="small dim">${paperLoading?'가상 포지션을 판정하고 있어요…':'성적표를 불러오는 중입니다.'}</p></section>`;
 const o=paper.overall;
 const mini=(l,v,c)=>`<div style="background:var(--surface2);border-radius:12px;padding:10px 8px"><div style="font-size:16px;font-weight:700;${c?'color:'+c:''}">${v}</div><div class="xs dim">${l}</div></div>`;
 const dirBadge=t=>`<span class="badge" style="color:${t.dir==='long'?'var(--long)':'var(--short)'};background:color-mix(in srgb,${t.dir==='long'?'var(--long)':'var(--short)'} 16%,transparent)">${t.mode==='box'?'박스 ':t.mode==='ema200'?'EMA200 눌림 ':t.mode==='pullback'?'눌림목 '+(t.grade?t.grade+'등급 ':''):t.mode==='stage6'?'스테이지6 '+(t.grade?t.grade+'등급 ':''):t.mode==='structure'?'구조전환 '+(t.kindLabel?t.kindLabel+' ':'')+(t.checkScore!==null&&t.checkScore!==undefined?'체크 '+t.checkScore+'점 ':''):t.mode==='arrow_pullback'?'화살표 눌림 ':t.mode==='arrow_pullback60'?'60선돌파후 눌림 ':t.mode==='arrow_pullback20'?'20선돌파후 눌림 ':''}${t.dir==='long'?'롱':'숏'}${t.mode==='ema200'||t.mode==='pullback'||t.mode==='stage6'||t.mode==='structure'||t.mode==='arrow_pullback'||t.mode==='arrow_pullback60'||t.mode==='arrow_pullback20'||t.score===null||t.score===undefined?'':' '+fmtScore(t.score)+'점'}</span>`;
 let html=head;
 if(paper.notice)html+=`<p class="warnbox" style="background:color-mix(in srgb,var(--warn) 14%,transparent)">⚠ ${esc(paper.notice)}</p>`;
 html+=`<div class="grid4 num">
 ${mini('종료 거래',o.trades)}${mini('승률',o.winRate===null?'—':o.winRate.toFixed(1)+'%')}
 ${mini('기대값/거래',fmtR(o.expectancyR),rColor(o.expectancyR))}${mini('총 수익',fmtR(o.totalR,1),rColor(o.totalR))}
 ${mini('PF',fmtPf(o.profitFactor))}${mini('최대낙폭',o.maxDrawdownR.toFixed(1)+'R','var(--short)')}
 ${mini('열린 가상 포지션',paper.openCount)}${mini('누적 기록',paper.totalRecorded)}
 </div>`;
 if(paper.closedCount>0){
  html+=equityHtml({equity:paper.equity,maxCumR:paper.maxCumR,minCumR:paper.minCumR});
  html+=`<div style="margin-top:16px"><h3 class="small" style="margin:0">백테스트 vs 가상 실전 기대값</h3>
  <div class="table-wrap"><table class="stat num"><tr><th>구분</th><th>백테스트</th><th>가상 실전</th><th>종료 거래</th></tr>
  ${paper.compare.map(c=>`<tr><td style="font-weight:600">${esc(c.label)}</td><td>${c.backtestR===null||c.backtestR===undefined?'재검증 필요':fmtR(c.backtestR)}</td><td style="font-weight:600;color:${rColor(c.paperR)}">${fmtR(c.paperR)}</td><td>${c.trades}${c.trades<30?' <span class="xs" style="color:var(--warn)">표본 부족</span>':''}</td></tr>`).join('')}
  </table></div><p class="xs dim">옛 백테스트 수치(전량 2R 방식)는 절반익절·EMA500·펀딩 간격 변경으로 무효라 백테스트 칸은 <b style="color:var(--text)">재검증 필요</b>로 표시합니다 (옛 방식 수치 — 재검증 필요: 눌림목 365일 1,621거래 +0.056R 등). 돌파 눌림은 2026-12-28 검증값(화살표 눌림 롱 96건 +0.198R · 60선돌파후 눌림 566건 +0.099R · 20선돌파후 눌림 904건 +0.067R)을 표시합니다. 가상 실전 거래가 30건은 넘어야 비교가 의미 있어요.</p></div>`;
  if(paper.byExitMode)html+=statTable('청산 방식별 (옛 전량 2R / 새 1R 절반+2R 나머지)',paper.byExitMode,true);
  html+=statTable('점수 구간별 (추세)',paper.byBand);
  html+=statTable('모드별',paper.byMode);
  if(paper.byPullbackGrade&&paper.byPullbackGrade.length)html+=statTable('눌림목 등급별 (기존 기록, 등급 없는 기록은 따로 구분)',paper.byPullbackGrade,true);
  if(paper.byStructureKind&&paper.byStructureKind.length)html+=statTable('구조전환 종류별 (기존 기록)',paper.byStructureKind,true);
  if(paper.byStructureCheck&&paper.byStructureCheck.length)html+=statTable('구조전환 객관 체크점수별 (기존 기록)',paper.byStructureCheck,true);
  html+=statTable('방향별',paper.byDir);
  if(paper.byTrigger.length)html+=statTable('트리거별',paper.byTrigger);
  if(paper.byBtcAlign.length)html+=statTable('BTC 국면별 (진입 시점)',paper.byBtcAlign);
 }else{
  html+=`<p class="small dim" style="line-height:1.6">아직 종료된 가상 거래가 없습니다. 스캔하면 후보가 자동으로 가상 진입되고, 손절·익절·시간청산에 닿으면 여기 성적이 쌓입니다. 20~30거래쯤 쌓이면 백테스트 숫자와 비교할 수 있어요.</p>`;
 }
 if(paper.open.length){
  html+=`<div style="margin-top:16px"><h3 class="small" style="margin:0">열린 가상 포지션 ${paper.open.length}건</h3>
  <div class="table-wrap"><table class="stat num"><tr><th>종목</th><th>진입</th><th>진입가</th><th>현재가</th><th>현재 R</th><th>손절까지</th><th>2R까지</th><th>1R 도달</th></tr>
  ${paper.open.map(t=>`<tr><td style="font-weight:600">${esc(t.base)} ${dirBadge(t)}<span class="xs dim" style="display:block">${esc(t.trigger)} · BTC ${esc(t.btcAlign)}</span></td>
  <td>${fmtTime(t.entryTime)}</td><td>${fmtPrice(t.entry)}</td><td>${fmtPrice(t.current)}</td>
  <td style="font-weight:700;color:${rColor(t.currentR)}">${fmtR(t.currentR,2)}</td>
  <td>${t.stopDistPct.toFixed(1)}%</td><td>${t.tp2DistPct===null?'트레일링':t.tp2DistPct.toFixed(1)+'%'}</td>
  <td>${t.tp1Hit?'<span style="color:var(--long);font-weight:700">도달 ✓</span>':'—'}</td></tr>`).join('')}
  </table></div><p class="xs dim">현재 R은 비용 반영 추정값입니다. 판정은 마감된 4h 봉 기준이라, 봉 안에서 손절·익절에 닿았어도 마감 전까지는 열려 있는 것으로 보일 수 있어요.</p></div>`;
 }
 if(paper.closedRecent.length){
  html+=`<div style="margin-top:16px"><h3 class="small" style="margin:0">종료 거래 (최근순)</h3>
  <div class="table-wrap"><table class="stat num"><tr><th>종목</th><th>진입 → 청산</th><th>청산 사유</th><th>1R 도달</th><th>순 R</th></tr>
  ${paper.closedRecent.map(t=>`<tr><td style="font-weight:600">${esc(t.base)} ${dirBadge(t)}<span class="xs dim" style="display:block">${esc(t.trigger)} · BTC ${esc(t.btcAlign)}</span></td>
  <td>${fmtTime(t.entryTime)} ${fmtPrice(t.entry)} → ${fmtTime(t.exitTime)} ${fmtPrice(t.exitPrice)}</td>
  <td>${esc(t.reason)}</td><td>${t.tp1Hit?'<span style="color:var(--long);font-weight:700">도달 ✓</span>':'—'}</td>
  <td style="font-weight:700;color:${rColor(t.netR)}">${fmtR(t.netR,2)}</td></tr>`).join('')}
  </table></div></div>`;
 }
 return html+'</section>';
}
function stickyBarHtml(){const next=Math.floor(Date.now()/14400000+1)*14400000;const remain=Math.max(0,next-Date.now());
 const h=Math.floor(remain/3600000),mn=Math.floor(remain%3600000/60000);
 const closeTime=new Date(next).toLocaleTimeString('ko-KR',{hour:'numeric',minute:'2-digit'});
 const m=scan&&scan.marketSummary;const r=scan&&scan.btcRegime;
 const marketTxt=m?esc(m.headline):'시장 결론: 스캔 전';
 const btcTxt=r?`BTC ${btcRegimeLabel(r)}`:'BTC 방향: 스캔 전';
 return `<div class="sticky-bar" role="status"><b>${marketTxt}</b><span class="badge" style="color:var(--dim);background:var(--surface2);border:1px dashed var(--dim)">시장 · 참고용</span><span>${btcTxt}</span><span class="num dim">다음 4h 마감 ${closeTime}까지 ${h}시간 ${mn}분</span></div>`}
function render(){
 const liveTrendCount=scan?scan.rows.filter(r=>hasLiveCandidate(r)).length:0;
 const liveArrowCount=scan?arrowPullbackRows().filter(r=>r.liveValid).length:0;
 const liveCount=liveTrendCount+liveArrowCount;
 const ageMin=scan?Math.max(0,Math.floor((Date.now()-new Date(scan.asOf).getTime())/60000)):0;
 const ageLabel=ageMin<1?'방금':ageMin<60?ageMin+'분 전':Math.floor(ageMin/60)+'시간 '+(ageMin%60)+'분 전';
 const stale=scan&&ageMin>=15&&!scanning;
 const barCloseLabel=scan&&scan.signalBarCloseMs?new Date(scan.signalBarCloseMs).toLocaleTimeString('ko-KR',{hour:'numeric'}):'직전 4시간';
 const items=filteredItems();
 const stat=(l,v,c)=>`<div class="card" style="padding:10px 8px"><div style="font-size:16px;font-weight:700;${c?'color:'+c:''}">${v}</div><div class="xs dim">${l}</div></div>`;

 $app.innerHTML=`
 ${stickyBarHtml()}
 <section>
 <div class="app-head">
 <div style="flex:1 1 320px;min-width:0"><h1 style="font-size:27px;margin:0">선물 종목 스캐너</h1>
 <p class="small dim" style="margin:4px 0 0;line-height:1.6">바이비트 USDT 무기한 코인 종목만 (주식·ETF·금 등 TradFi 제외) · 지금 실시간 조건 기준 (마감봉은 참고) · 비트 방향은 카드 굵은 줄 참고만 · 추세 종목 + 화살표 눌림(롱만) + 60선돌파후 눌림 + 20선돌파후 눌림 탭 · 파이썬 로컬 버전 v__VERSION__</p></div>
 <div class="app-actions">
 <button class="btn" ${scanning?'disabled':''} onclick="runScan()">${scanning?'스캔 중…':'지금 스캔'}</button>
 <button class="btn-outline" onclick="document.getElementById('paper').scrollIntoView({behavior:'smooth'})">성적표 ↓</button>
 <button class="btn-outline" onclick="document.getElementById('backtest').scrollIntoView({behavior:'smooth'})">백테스트 ↓</button>
 <button class="btn-outline" onclick="checkUpdate()">업데이트 확인</button>
 </div></div>
 <p class="small dim">${scanning?esc(progress||'스캔 중…'):scan?`마지막 스캔 ${new Date(scan.asOf).toLocaleString('ko-KR',{month:'numeric',day:'numeric',hour:'2-digit',minute:'2-digit'})} (${ageLabel}) · 가격 기준: 스캔 시각 현재가 · 진입 후보는 지금 실시간 조건 · 마감봉(${barCloseLabel}) 점수는 참고 · 스캔은 누를 때마다 새로 조회`:'아직 스캔 결과가 없습니다. "지금 스캔"을 누르면 이 PC에서 바이비트 공개 데이터로 바로 조회합니다.'}</p>
 ${stale?`<p class="card small" style="color:var(--warn);font-weight:600">⚠ 스캔 결과가 ${ageLabel} 것으로 오래됐습니다. 진입가·손절가·익절가가 현재 시장과 다를 수 있으니 "지금 스캔"으로 갱신한 뒤 판단하세요.</p>`:''}
 ${scanError?`<div class="card"><p class="small" style="color:var(--short);font-weight:600;margin:0">스캔 실패</p><p class="small">${esc(scanError.message)}</p><p class="num xs dim">${esc(scanError.detail||'')}</p>${scan?'<p class="xs dim">아래는 마지막 성공 스캔 결과입니다.</p>':''}</div>`:''}
 ${scan?marketSummaryHtml():''}
 ${scan?todayTopPickHtml():''}
 ${scan?btcBannerHtml():''}
 ${scan?`<div class="grid4 num" style="margin-top:16px">
   ${stat('BTC 24h (지금)',pct(scan.btcRegime&&typeof scan.btcRegime.liveChange24hPct==='number'?scan.btcRegime.liveChange24hPct:scan.btcChange24h),colorOf(scan.btcRegime&&typeof scan.btcRegime.liveChange24hPct==='number'?scan.btcRegime.liveChange24hPct:scan.btcChange24h))}
   ${stat('코인 종목',scan.universeTotal)}
   ${stat('필터 통과',scan.universePassed)}
   ${stat('★ 실시간 진입 후보',liveCount+'종목','var(--teal)')}</div>
  <p class="num xs dim" style="line-height:1.6">전체 USDT 무기한 ${scan.totalUsdt}종목 → TradFi ${scan.tradfiExcluded}종목·스테이블코인 ${scan.stableExcluded}종목 제외 → 코인 ${scan.universeTotal}종목 → 유동성·스프레드 통과 ${scan.universePassed}종목 전부 정밀 스캔 완료 ${scan.scanned}종목${scan.failedCount>0?` (실패/데이터 부족 ${scan.failedCount}종목 제외)`:''}</p>`:''}
 </section>

 <section style="margin-top:24px">
 <div class="chiprow" style="margin-top:0">
 <button class="${scanTab==='trend'?'on':''}" style="${scanTab==='trend'?'background:color-mix(in srgb,var(--accent) 18%,transparent);color:var(--accent)':''}" onclick="scanTab='trend';render()">추세 종목</button>
 <button class="${scanTab==='arrowPullback'?'on':''}" style="${scanTab==='arrowPullback'?'background:color-mix(in srgb,var(--arrow) 18%,transparent);color:var(--arrow)':'color:var(--arrow)'}" onclick="scanTab='arrowPullback';render()">화살표 눌림 (롱만)${scan&&Array.isArray(scan.arrowPullbackRows)?' '+arrowPullbackRows(200).length:''}</button>
 <button class="${scanTab==='arrowPullback60'?'on':''}" style="${scanTab==='arrowPullback60'?'background:color-mix(in srgb,var(--line60) 18%,transparent);color:var(--line60)':'color:var(--line60)'}" onclick="scanTab='arrowPullback60';render()">60선돌파후 눌림${scan&&Array.isArray(scan.arrowPullbackRows)?' '+arrowPullbackRows(60).length:''}</button>
 <button class="${scanTab==='arrowPullback20'?'on':''}" style="${scanTab==='arrowPullback20'?'background:color-mix(in srgb,var(--line20) 18%,transparent);color:var(--line20)':'color:var(--line20)'}" onclick="scanTab='arrowPullback20';render()">20선돌파후 눌림${scan&&Array.isArray(scan.arrowPullbackRows)?' '+arrowPullbackRows(20).length:''}</button>
 </div>
 ${scanTab==='arrowPullback'?`<h2 style="font-size:20px;margin:16px 0 0">화살표 눌림 재진입 <span class="badge" style="color:#fff;background:var(--arrow)">실전 후보 · 롱만 (숏 제외)</span> <span class="xs dim">검증됨 · 마지막 마감봉 신호만</span></h2>${arrowPullbackListHtml(200)}`:''}
 ${scanTab==='arrowPullback60'?`<h2 style="font-size:20px;margin:16px 0 0">60선돌파후 눌림 <span class="badge" style="color:#fff;background:var(--line60)">실전 후보 · 롱·숏</span> <span class="xs dim">검증됨 · 마지막 마감봉 신호만</span></h2>${arrowPullbackListHtml(60)}`:''}
 ${scanTab==='arrowPullback20'?`<h2 style="font-size:20px;margin:16px 0 0">20선돌파후 눌림 <span class="badge" style="color:#fff;background:var(--line20)">실전 후보 · 롱·숏</span> <span class="xs dim">검증됨 · 마지막 마감봉 신호만</span></h2>${arrowPullbackListHtml(20)}`:''}
 </section>
 <section style="margin-top:20px;${scanTab!=='trend'?'display:none':''}">
 <h2 style="font-size:20px;margin:0">추세 종목</h2>
 <div class="chiprow">
 ${[['all','방향 전체'],['long','롱 후보'],['short','숏 후보'],['watch','관심 '+watchlist.size]].map(t=>`<button class="${dirFilter===t[0]?'on':''}" style="${dirFilter===t[0]&&t[0]==='long'?'background:color-mix(in srgb,var(--long) 18%,transparent);color:var(--long)':dirFilter===t[0]&&t[0]==='short'?'background:color-mix(in srgb,var(--short) 18%,transparent);color:var(--short)':''}" onclick="dirFilter='${t[0]}';render()">${t[1]}</button>`).join('')}
 </div>
 <div class="chiprow"><button class="${liveOnly?'on':''}" style="${liveOnly?'background:color-mix(in srgb,var(--teal) 25%,transparent);color:var(--teal);border:1px solid var(--teal)':'color:var(--teal)'}" onclick="liveOnly=!liveOnly;render()">★ 실시간 진입 후보만 (${liveCount}종목)${liveOnly?' 보는 중':''}</button></div>
 <div class="filter-row">
 <input placeholder="종목 검색 (예: SOL)" value="${esc(search)}" oninput="search=this.value;clearTimeout(window._qT);window._qT=setTimeout(render,400)">
 <label class="small dim" style="display:flex;gap:8px;align-items:center">최소 점수
 <select onchange="minScore=Number(this.value);render()">${[0,30,40,50,60].map(v=>`<option value="${v}" ${minScore===v?'selected':''}>${v}점</option>`).join('')}</select></label>
 <label class="small dim" style="display:flex;gap:8px;align-items:center">정렬
 <select onchange="sortBy=this.value;render()">
 <option value="score" ${sortBy==='score'?'selected':''}>점수순</option>
 <option value="turnover" ${sortBy==='turnover'?'selected':''}>거래대금순</option>
 <option value="change" ${sortBy==='change'?'selected':''}>변동률순</option></select></label>
 </div>
 </section>

 <section style="margin-top:12px;${scanTab!=='trend'?'display:none':''}">
 ${!scan?`<div class="card" style="padding:24px;text-align:center"><p style="font-weight:600">아직 스캔 결과가 없습니다</p><p class="small dim" style="line-height:1.6">${scanning?'이 PC에서 바이비트 공개 데이터로 전 종목을 스캔하고 있어요. 보통 10~30초 걸립니다.':'위 "지금 스캔" 버튼을 눌러 첫 스캔을 실행하세요. 파이썬이 이 PC에서 바이비트에 직접 접속해 조회합니다. 열어둔 동안 15분마다 자동 갱신됩니다.'}</p></div>`:''}
 ${scan&&items.length===0?`<p class="card small dim" style="padding:24px;text-align:center">${liveOnly?'지금 ★ 실시간 진입 후보가 없습니다. 지금 가격 기준 실시간 60–69점·돌파 아님·과열 아님(EMA20 거리 1.5×ATR 미만 포함) 조건을 만족하는 종목이 없다는 뜻이니, 무리해서 들어가지 말고 기다리세요.':dirFilter==='watch'?'관심종목이 없습니다. 종목 행의 별을 눌러 추가하세요.':'조건에 맞는 종목이 없습니다. 최소 점수를 낮춰보세요.'}</p>`:''}
 ${itemsListHtml(items)}
 ${scan?'<p class="xs dim" style="line-height:1.6;margin-top:12px">점수는 확률이 아니라 검토 우선순위입니다 (추세 만점 85, 가중치는 검증 대상 가설). 매매 계획의 손절가는 구조 스윙 또는 2×ATR 무효화 가격입니다. 진입 전 현재가·차트·호가·펀딩 정산 시각을 직접 확인하세요.</p>':''}
 </section>

 <div class="section-head"><h2>⑥ 계산기 · 가이드 · 기록 · 백테스트</h2><p class="small dim">긴 설명은 접어뒀습니다. 필요한 것만 펼쳐 보세요.</p></div>
 ${positionCalcHtml()}
 ${guideHtml()}
 ${paperHtml()}
 ${backtestHtml()}
 ${expectancyHtml()}
 ${methodologyHtml()}`;
}

async function pollJob(id,onProgress){
 while(true){
  const res=await fetch('/api/job?id='+encodeURIComponent(id));
  const job=await res.json();
  if(job.progress)onProgress(job.progress);
  if(job.status==='done')return job.result;
  if(job.status==='error')throw job.error;
  await new Promise(r=>setTimeout(r,500));
 }
}

async function checkUpdate(){
 try{
  const r=await (await fetch('/api/update/check',{method:'POST'})).json();
  if(!r.updateAvailable){alert(r.message+' (현재 v'+r.current+')');return;}
  if(!confirm('새 버전 v'+r.latest+' 가 있습니다.\n'+(r.notes||'')+'\n\n지금 적용할까요? 기존 파일은 백업되고 성적 기록은 그대로 유지됩니다.'))return;
  const a=await (await fetch('/api/update/apply',{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify({confirm:'UPDATE'})})).json();
  alert(a.message);
 }catch(e){alert('자동 업데이트 주소가 만료됐거나 연결이 안 돼요. 새 파일은 대화에서 받아 덮어써 주세요. 성적 기록은 그대로 유지돼요.');}
}
async function runScan(){
 if(scanning)return;scanning=true;scanError=null;progress='바이비트 연결 중…';render();
 try{
  const res=await fetch('/api/scan',{method:'POST'});
  const started=await res.json();
  const result=await pollJob(started.jobId,msg=>{if(msg!==progress){progress=msg;render()}});
  if(scan&&scan.asOf!==result.asOf){
   const prev=new Map(scan.rows.map(r=>[r.symbol,Math.max(r.long.score,r.short.score)]));
   for(const r of result.rows){const p=prev.get(r.symbol);r.scoreDelta=p===undefined?null:Math.round((Math.max(r.long.score,r.short.score)-p)*10)/10}
  }
  scan=result;
  if(result.paper){paper=result.paper;paperAddedMsg=result.paperAdded>0?`이번 스캔에서 가상 진입 ${result.paperAdded}건이 새로 기록됐어요.`:'이번 스캔에서는 새로 기록된 가상 진입이 없어요 (이미 열린 포지션과 중복이거나 후보 없음).'}
  try{localStorage.setItem('pyScannerScan',JSON.stringify(scan))}catch(e){}
 }catch(e){
  scanError=e&&e.message?e:{message:'스캔 중 알 수 없는 오류가 발생했습니다. 다시 시도하세요.',detail:String(e)};
 }finally{scanning=false;progress='';render()}
}
async function runBacktest(){
 if(bt.running)return;bt.running=true;bt.error=null;bt.progress='백테스트 준비 중…';render();
 try{
  const res=await fetch('/api/backtest',{method:'POST',headers:{'Content-Type':'application/json'},
   body:JSON.stringify({mode:bt.mode,days:bt.days,topN:bt.topN,minScore:bt.minScore,feePctPerSide:bt.fee,slippagePctPerSide:bt.slip})});
  const started=await res.json();
  bt.result=await pollJob(started.jobId,msg=>{if(msg!==bt.progress){bt.progress=msg;render()}});
 }catch(e){
  bt.error=e&&e.message?e:{message:'백테스트 중 알 수 없는 오류가 발생했습니다. 다시 시도하세요.',detail:String(e)};
 }finally{bt.running=false;bt.progress='';render()}
}

// 자동 스캔: 열어둔 동안 15분마다 새로 조회한다. 저장된 스캔이 아예 없어도
// 첫 스캔부터 자동으로 돌고, 실패하면 1분 뒤 다시 시도한다(연속 재시도 방지).
let lastAutoScanAttempt=0;
function autoScanDue(){return !scan||Date.now()-new Date(scan.asOf).getTime()>15*60000}
function maybeAutoScan(){
 if(scanning||!autoScanDue())return;
 if(Date.now()-lastAutoScanAttempt<60000)return;
 lastAutoScanAttempt=Date.now();runScan();
}
render();
loadPaper();
maybeAutoScan();
setInterval(()=>{if(autoScanDue())maybeAutoScan();else render()},60000);
document.addEventListener('visibilitychange',()=>{if(!document.hidden)maybeAutoScan()});
</script>
</body>
</html>
"""


# ---------- 로컬 웹 서버 ----------

_jobs = {}
_jobs_lock = threading.Lock()
_job_seq = [0]


def start_job(fn):
    with _jobs_lock:
        _job_seq[0] += 1
        job_id = str(_job_seq[0])
        _jobs[job_id] = {"status": "running", "progress": "", "result": None, "error": None}
        # 오래된 작업 정리
        if len(_jobs) > 20:
            for old in sorted(_jobs, key=int)[:-20]:
                del _jobs[old]

    def on_progress(msg):
        with _jobs_lock:
            if job_id in _jobs:
                _jobs[job_id]["progress"] = msg

    def runner():
        try:
            result = fn(on_progress)
            with _jobs_lock:
                _jobs[job_id].update(status="done", result=result, progress="")
        except ScanError as e:
            with _jobs_lock:
                _jobs[job_id].update(
                    status="error",
                    error={"message": e.message, "detail": e.detail},
                    progress="",
                )
        except Exception as e:  # noqa: BLE001 - 화면에 한국어로 안내
            with _jobs_lock:
                _jobs[job_id].update(
                    status="error",
                    error={
                        "message": "처리 중 알 수 없는 오류가 발생했습니다. 다시 시도하세요.",
                        "detail": f"{type(e).__name__}: {e}",
                    },
                    progress="",
                )

    threading.Thread(target=runner, daemon=True).start()
    return job_id



# ---------- 자동 업데이트 ----------
# GitHub raw 고정 주소에서 매니페스트(JSON)를 받아 확인하고, 사용자가 확인한
# 경우에만 해시 검증 후 백업을 남기고 scanner.py를 교체한다.
# paper_trades.json 등 다른 파일은 건드리지 않는다.

def _update_manifest_url():
    try:
        cfg = os.path.join(os.path.dirname(os.path.abspath(__file__)), "update_url.txt")
        if os.path.exists(cfg):
            with open(cfg, encoding="utf-8") as f:
                line = f.readline().strip()
            if line:
                return line
    except OSError:
        pass
    if UPDATE_MANIFEST_URL.startswith("__UPDATE_"):
        return ""
    return UPDATE_MANIFEST_URL


def _fetch_https(url, timeout=20, max_bytes=2_000_000):
    if not url.startswith("https://"):
        raise ScanError("업데이트 주소는 https:// 만 허용합니다.", url)
    req = urllib.request.Request(url, headers={"User-Agent": "bybit-scanner-updater"})
    with urllib.request.urlopen(req, timeout=timeout) as r:
        data = r.read(max_bytes + 1)
    if len(data) > max_bytes:
        raise ScanError("업데이트 파일이 너무 큽니다.", str(len(data)))
    return data


_UPDATE_MANUAL_MSG = ("자동 업데이트 주소에 연결이 안 돼요. "
                      "새 파일은 대화에서 받아 덮어써 주세요. 성적 기록(paper_trades.json)은 그대로 유지돼요.")


def _version_tuple(v):
    parts = []
    for chunk in str(v).split("."):
        digits = "".join(c for c in chunk if c.isdigit())
        parts.append(int(digits) if digits else 0)
    return tuple(parts)


def _is_newer(latest, current):
    return bool(latest) and _version_tuple(latest) > _version_tuple(current)


def _fetch_manifest(url):
    manifest = json.loads(_fetch_https(url, max_bytes=100_000).decode("utf-8"))
    if not isinstance(manifest, dict):
        raise ScanError("매니페스트 형식이 아닙니다.")
    return manifest


def update_check():
    url = _update_manifest_url()
    if not url:
        return {"ok": False, "current": SCANNER_VERSION, "configured": False,
                "message": _UPDATE_MANUAL_MSG}
    try:
        manifest = _fetch_manifest(url)
    except Exception:
        # 네트워크 실패 시 조용히 수동 안내만 표시한다.
        return {"ok": False, "current": SCANNER_VERSION, "configured": True,
                "expiredOrUnreachable": True, "message": _UPDATE_MANUAL_MSG}
    latest = str(manifest.get("version") or "")
    available = _is_newer(latest, SCANNER_VERSION)
    return {"ok": True, "current": SCANNER_VERSION, "configured": True,
            "latest": latest, "updateAvailable": available,
            "notes": str(manifest.get("notes") or ""),
            "expiresAt": str(manifest.get("expires_at") or ""),
            "message": "새 버전이 있습니다." if available else "최신 버전입니다."}


def update_apply():
    url = _update_manifest_url()
    if not url:
        return {"ok": False, "message": _UPDATE_MANUAL_MSG}
    try:
        manifest = _fetch_manifest(url)
        latest = str(manifest.get("version") or "")
        file_url = str(manifest.get("url") or "")
        expect = str(manifest.get("sha256") or "").lower()
        if not _is_newer(latest, SCANNER_VERSION):
            return {"ok": False, "message": "적용할 새 버전이 없습니다."}
        if not file_url or len(expect) != 64:
            return {"ok": False, "message": "매니페스트에 파일 주소/해시가 없습니다."}
        data = _fetch_https(file_url)
        digest = hashlib.sha256(data).hexdigest()
        if digest != expect:
            return {"ok": False, "message": "해시 검증 실패 — 파일을 적용하지 않았습니다."}
        text = data.decode("utf-8")
        if "바이비트" not in text or f'SCANNER_VERSION = "{latest}"' not in text:
            return {"ok": False, "message": "스캐너 파일이 아닌 것 같아 적용하지 않았습니다."}
        # 배포본의 자리표시자를 지금 사용한 매니페스트 주소로 교체해 다음 확인도 이어지게 한다.
        text = text.replace("__UPDATE_" + "MANIFEST_URL__", url, 1)
        data = text.encode("utf-8")
        compile(text, "scanner.py", "exec")  # 문법 검사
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
        return {"ok": True, "version": latest, "backup": os.path.basename(backup),
                "message": f"{latest} 버전으로 교체했습니다. 검은 창에서 Ctrl+C로 끄고 run.bat을 다시 실행하세요. 성적 기록(paper_trades.json)은 그대로입니다."}
    except Exception:
        return {"ok": False, "expiredOrUnreachable": True, "message": _UPDATE_MANUAL_MSG}



# ---------- 바이비트 페이지 크롬으로 열기 ----------
# 카드 버튼이 기본 브라우저(웨일 등)로 열리는 것을 피하려고, 로컬 서버가
# 크롬 실행 파일을 직접 찾아 종목 페이지를 연다. 심볼만 받아 정규식으로
# 검증한 뒤 고정 도메인 URL을 구성하므로 임의 URL/명령 실행은 불가능하다.
_BYBIT_SYMBOL_RE = re.compile(r"^[A-Z0-9]{2,24}USDT$")


def _chrome_candidates():
    """플랫폼별 크롬 실행 파일 후보 경로 (존재 확인은 _find_chrome에서)."""
    cands = []
    if os.name == "nt" or sys.platform.startswith("win"):
        # 1) 레지스트리 App Paths: 크롬이 어디에 설치됐든 실제 경로를 가리킨다.
        #    고정 폴더만 찾으면 다른 드라이브/폴더 설치 시 못 찾아 기본
        #    브라우저(웨일 등)로 열려 버리므로 이걸 가장 먼저 본다.
        try:
            import winreg
            for hive in (winreg.HKEY_CURRENT_USER, winreg.HKEY_LOCAL_MACHINE):
                for view in (0, getattr(winreg, "KEY_WOW64_64KEY", 0),
                             getattr(winreg, "KEY_WOW64_32KEY", 0)):
                    try:
                        with winreg.OpenKey(
                                hive,
                                r"SOFTWARE\Microsoft\Windows\CurrentVersion"
                                r"\App Paths\chrome.exe",
                                0, winreg.KEY_READ | view) as key:
                            path, _ = winreg.QueryValueEx(key, None)
                        if path:
                            cands.append(os.path.expandvars(str(path).strip('"')))
                    except OSError:
                        continue
        except Exception:
            pass
        # 2) PATH에 등록된 chrome
        for name in ("chrome.exe", "chrome"):
            try:
                found = shutil.which(name)
            except Exception:
                found = None
            if found:
                cands.append(found)
        # 3) 일반적인 설치 폴더
        roots = [os.environ.get("ProgramFiles"), os.environ.get("ProgramFiles(x86)"),
                 os.environ.get("LOCALAPPDATA"),
                 r"C:\Program Files", r"C:\Program Files (x86)"]
        home = os.environ.get("USERPROFILE") or os.path.expanduser("~")
        if home:
            roots.append(os.path.join(home, "AppData", "Local"))
        for root in roots:
            if root:
                cands.append(os.path.join(root, "Google", "Chrome",
                                          "Application", "chrome.exe"))
    elif sys.platform == "darwin":
        cands.append("/Applications/Google Chrome.app/Contents/MacOS/Google Chrome")
        cands.append(os.path.expanduser(
            "~/Applications/Google Chrome.app/Contents/MacOS/Google Chrome"))
        cands.append("/Applications/Chromium.app/Contents/MacOS/Chromium")
    else:
        for name in ("google-chrome", "google-chrome-stable",
                     "chromium", "chromium-browser"):
            found = shutil.which(name)
            if found:
                cands.append(found)
        cands += ["/usr/bin/google-chrome", "/usr/bin/google-chrome-stable",
                  "/usr/bin/chromium", "/usr/bin/chromium-browser",
                  "/snap/bin/chromium"]
    seen, out = set(), []
    for c in cands:
        if c and c not in seen:
            seen.add(c)
            out.append(c)
    return out


def _find_chrome():
    for cand in _chrome_candidates():
        if os.path.isfile(cand):
            return cand
    return None


def open_scanner_page(url):
    """스캐너 시작 화면을 크롬으로 연다.

    크롬이 없거나 실행에 실패할 때만 기본 브라우저로 폴백한다.
    """
    chrome = _find_chrome()
    if chrome:
        try:
            kwargs = {}
            if os.name == "nt":
                kwargs["creationflags"] = subprocess.CREATE_NEW_PROCESS_GROUP
            # --new-window: 크롬이 이미 켜져 있어도 스캐너 창이 따로 뜬다.
            subprocess.Popen([chrome, "--new-window", url], shell=False,
                             stdin=subprocess.DEVNULL,
                             stdout=subprocess.DEVNULL,
                             stderr=subprocess.DEVNULL,
                             close_fds=True, **kwargs)
            print(f" 스캐너 화면을 크롬으로 열었습니다: {chrome}")
            return True
        except OSError as e:
            print(f" 크롬 실행 실패({e}) — 기본 브라우저로 엽니다.")
    else:
        print(" 크롬을 찾지 못해 기본 브라우저로 엽니다. "
              "크롬이 설치돼 있으면 설치 경로를 확인하세요.")
    try:
        return bool(webbrowser.open(url))
    except Exception:
        return False


def open_bybit(symbol):
    """종목 페이지를 크롬으로 연다. (응답 dict, HTTP 상태) 반환.

    크롬이 없거나 실행에 실패하면 기본 브라우저(webbrowser)로 폴백하고
    그 사실을 응답 message에 담아 화면에 안내한다.
    """
    if not isinstance(symbol, str) or not _BYBIT_SYMBOL_RE.fullmatch(symbol):
        return {"ok": False,
                "message": "종목 심볼 형식이 올바르지 않아 열지 않았습니다."}, 400
    url = "https://www.bybit.com/trade/usdt/" + symbol
    chrome = _find_chrome()
    if chrome:
        try:
            kwargs = {}
            if os.name == "nt":
                kwargs["creationflags"] = subprocess.CREATE_NEW_PROCESS_GROUP
            subprocess.Popen([chrome, url], shell=False,
                             stdin=subprocess.DEVNULL,
                             stdout=subprocess.DEVNULL,
                             stderr=subprocess.DEVNULL,
                             close_fds=True, **kwargs)
            return {"ok": True, "browser": "chrome", "symbol": symbol,
                    "message": f"크롬으로 {symbol} 바이비트 페이지를 열었습니다."}, 200
        except OSError:
            pass  # 아래 기본 브라우저 폴백으로
    try:
        opened = webbrowser.open(url)
    except Exception:
        opened = False
    if opened:
        return {"ok": True, "browser": "default", "fallback": True,
                "symbol": symbol,
                "message": "크롬을 찾지 못해 기본 브라우저로 열었습니다. "
                           "크롬이 설치돼 있는데도 이 안내가 뜨면 크롬 설치 경로를 확인하세요."}, 200
    return {"ok": False, "browser": "none", "symbol": symbol, "url": url,
            "message": "크롬도 기본 브라우저도 열지 못했습니다. 직접 열기 링크를 눌러주세요."}, 200


class Handler(BaseHTTPRequestHandler):
    def log_message(self, fmt, *args):  # 콘솔을 조용하게 유지
        pass

    def _local_origin_ok(self):
        # 다른 웹사이트가 이 로컬 서버를 찔러 브라우저를 여는 것을 막는다.
        # Host 헤더는 로컬이어야 하고, Origin/Referer가 있으면 그
        # host도 localhost/127.0.0.1(::1 포함)이어야 한다. 아니면 403.
        local = ("localhost", "127.0.0.1", "::1")
        host_header = self.headers.get("Host") or ""
        host = urllib.parse.urlparse("//" + host_header).hostname
        if host not in local:
            return False
        for name in ("Origin", "Referer"):
            value = self.headers.get(name) or ""
            if value and urllib.parse.urlparse(value).hostname not in local:
                return False
        return True

    def _json_body(self, max_length=1_000_000, allow_list=False):
        """POST 본문을 dict로 읽는다. 비정상 JSON/타입이면 None을 반환한다."""
        try:
            length = int(self.headers.get("Content-Length") or 0)
        except (TypeError, ValueError):
            return None
        if length < 0 or length > max_length:
            return None
        raw = self.rfile.read(length) if length > 0 else b""
        if not raw:
            return {}
        try:
            params = json.loads(raw)
        except (json.JSONDecodeError, UnicodeDecodeError):
            return None
        if isinstance(params, dict) or (allow_list and isinstance(params, list)):
            return params
        return None

    def _bad_request(self, message="요청 형식이 올바르지 않습니다."):
        self._send_json({"ok": False, "error": message, "message": message}, 400)

    def _open_bybit_reply(self, symbol):
        if not self._local_origin_ok():
            self._send_json({"ok": False, "message": "허용되지 않은 출처입니다."}, 403)
            return
        obj, status = open_bybit(symbol)
        self._send_json(obj, status)

    def _send_json(self, obj, status=200):
        body = json.dumps(obj, ensure_ascii=False).encode("utf-8")
        self.send_response(status)
        self.send_header("Content-Type", "application/json; charset=utf-8")
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)

    def do_GET(self):
        parsed = urllib.parse.urlparse(self.path)
        if parsed.path in ("/", "/index.html"):
            body = PAGE.replace("__VERSION__", SCANNER_VERSION).encode("utf-8")
            self.send_response(200)
            self.send_header("Content-Type", "text/html; charset=utf-8")
            self.send_header("Content-Length", str(len(body)))
            self.end_headers()
            self.wfile.write(body)
        elif parsed.path == "/api/open-bybit":
            symbol = urllib.parse.parse_qs(parsed.query).get("symbol", [""])[0]
            self._open_bybit_reply(symbol)
        elif parsed.path == "/api/job":
            job_id = urllib.parse.parse_qs(parsed.query).get("id", [""])[0]
            with _jobs_lock:
                job = dict(_jobs.get(job_id) or
                           {"status": "error", "progress": "", "result": None,
                            "error": {"message": "작업을 찾을 수 없습니다. 다시 실행하세요.", "detail": job_id}})
            self._send_json(job)
        else:
            self._send_json({"error": "not found"}, 404)

    def do_POST(self):
        # 모든 POST 엔드포인트에 출처 검사를 적용한다.
        if not self._local_origin_ok():
            self._send_json({"ok": False, "message": "허용되지 않은 출처입니다."}, 403)
            return
        parsed = urllib.parse.urlparse(self.path)
        if parsed.path == "/api/open-bybit":
            params = self._json_body()
            if params is None:
                self._bad_request()
                return
            self._open_bybit_reply(params.get("symbol"))
        elif parsed.path == "/api/scan":
            def scan_and_paper(on_progress):
                result = run_scan(on_progress)
                try:
                    on_progress("가상 진입 기록·판정 중…")
                    paper_update(on_progress)
                    added = paper_record_scan(result)
                    result["paperAdded"] = added
                    result["paper"] = paper_update(on_progress)
                except Exception as e:  # 기록 실패가 스캔을 막지 않게
                    result["paperError"] = f"{type(e).__name__}: {e}"
                return result
            job_id = start_job(scan_and_paper)
            self._send_json({"jobId": job_id})
        elif parsed.path == "/api/paper":
            job_id = start_job(lambda on_progress: paper_update(on_progress))
            self._send_json({"jobId": job_id})
        elif parsed.path == "/api/paper/reset":
            params = self._json_body()
            if params is None:
                self._bad_request()
            elif params.get("confirm") != "RESET":
                self._send_json({"error": "확인 문구가 필요합니다."}, 400)
            else:
                self._send_json(paper_reset())
        elif parsed.path == "/api/paper/export":
            if not self._local_origin_ok():
                self._send_json({"ok": False, "message": "허용되지 않은 출처입니다."}, 403)
            else:
                self._send_json(paper_export())
        elif parsed.path == "/api/paper/import":
            if not self._local_origin_ok():
                self._send_json({"ok": False, "message": "허용되지 않은 출처입니다."}, 403)
                return
            params = self._json_body(max_length=10_000_000, allow_list=True)
            if params is None:
                self._bad_request("기록 파일 형식이 아닙니다. 폰/PC 성적표에서 "
                                  "내보낸 paper_trades.json 파일을 선택하세요.")
                return
            try:
                self._send_json(paper_import(params))
            except ValueError as e:
                self._send_json({"ok": False, "message": str(e)}, 400)
        elif parsed.path == "/api/update/check":
            self._send_json(update_check())
        elif parsed.path == "/api/update/apply":
            params = self._json_body()
            if params is None:
                self._bad_request()
            elif params.get("confirm") != "UPDATE":
                self._send_json({"ok": False, "message": "확인 문구가 필요합니다."}, 400)
            else:
                self._send_json(update_apply())
        elif parsed.path == "/api/backtest":
            params = self._json_body()
            if params is None:
                self._bad_request()
                return

            def _int_param(key, default):
                v = params.get(key, default)
                if isinstance(v, bool) or not isinstance(v, (int, float)):
                    return None
                if isinstance(v, float) and not v.is_integer():
                    return None
                return int(v)

            def _float_param(key, default):
                v = params.get(key, default)
                if isinstance(v, bool) or not isinstance(v, (int, float)):
                    return None
                v = float(v)
                return v if math.isfinite(v) else None

            mode = params.get("mode", "trend")
            if mode not in ("trend", "arrowPullback",
                            "arrowPullback60", "arrowPullback20"):
                self._bad_request("백테스트 모드 형식이 올바르지 않습니다.")
                return
            clean = {
                "mode": mode,
                "days": _int_param("days", 365 if mode in ("arrowPullback", "arrowPullback60", "arrowPullback20") else 180),
                "topN": _int_param("topN", 30 if mode in ("arrowPullback", "arrowPullback60", "arrowPullback20") else 20),
                "minScore": _int_param("minScore", 40),
                "feePctPerSide": _float_param("feePctPerSide", 0.055),
                "slippagePctPerSide": _float_param("slippagePctPerSide", 0.02),
            }
            if any(v is None for k, v in clean.items() if k != "mode"):
                self._bad_request("백테스트 설정값 형식이 올바르지 않습니다.")
                return
            clean["days"] = min(365, max(7, clean["days"]))
            clean["topN"] = min(50, max(3, clean["topN"]))
            clean["minScore"] = min(85, max(0, clean["minScore"]))
            clean["feePctPerSide"] = clamp(clean["feePctPerSide"], 0, 1)
            clean["slippagePctPerSide"] = clamp(clean["slippagePctPerSide"], 0, 1)
            job_id = start_job(lambda on_progress: run_backtest(clean, on_progress))
            self._send_json({"jobId": job_id})
        else:
            self._send_json({"error": "not found"}, 404)


def main():
    import sys
    port = 8765
    if len(sys.argv) > 1 and sys.argv[1].isdigit():
        port = int(sys.argv[1])
    server = None
    for candidate in range(port, port + 10):
        try:
            server = ThreadingHTTPServer(("127.0.0.1", candidate), Handler)
            port = candidate
            break
        except OSError:
            continue
    if server is None:
        print("포트를 열 수 없습니다. 다른 프로그램이 사용 중인지 확인하세요.")
        return
    url = f"http://localhost:{port}"
    print("=" * 56)
    print(" 바이비트 선물 종목 스캐너 (파이썬 로컬 버전)")
    print(f" 크롬에서 {url} 를 여세요. (크롬으로 자동으로 열립니다)")
    print(" 종료하려면 이 창에서 Ctrl+C 를 누르세요.")
    print("=" * 56)
    threading.Timer(0.6, lambda: open_scanner_page(url)).start()
    try:
        server.serve_forever()
    except KeyboardInterrupt:
        print("\n스캐너를 종료합니다.")


if __name__ == "__main__":
    main()
