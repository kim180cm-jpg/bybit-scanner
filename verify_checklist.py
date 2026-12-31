#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""고정 체크리스트 자동 검증 (CHECKLIST.md 참고).

스캐너를 수정한 뒤 배포 전에 실행한다:
    python verify_checklist.py
고정 항목이 하나라도 빠지거나 접힌 상태면 실패(종료 코드 1)로 보고한다.
"""
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
SRC = open(os.path.join(HERE, "scanner.py"), encoding="utf-8").read()


def segment(start_marker, end_marker=None):
    """start_marker부터 end_marker(없으면 다음 function)까지의 소스 구간."""
    i = SRC.find(start_marker)
    if i < 0:
        return ""
    if end_marker:
        j = SRC.find(end_marker, i + len(start_marker))
    else:
        j = SRC.find("\nfunction ", i + len(start_marker))
    return SRC[i:j if j > i else len(SRC)]


checks = []


def check(name, ok, detail=""):
    checks.append((name, bool(ok), detail))


# 1) BTC 분석 차트: 일봉60+4h80, 접지 않고 바로 표시
btc = segment("function btcBannerHtml()")
check("1. BTC 분석 차트 펼침 (일봉60+4h80)",
      "dailyChartHtml(r.chart1d" in btc and "btcChartHtml(r.chart" in btc
      and "<details" not in btc,
      "btcBannerHtml에 일봉/4h 차트가 있고 <details> 접기가 없어야 함")

# 2) 종목 카드 미니차트: 모든 카드, 접지 않고 바로 표시
mini = segment("function miniChartDetails(")
check("2a. 미니차트 접기 없음 (일봉60+4h80, 진입/손절선)",
      "dailyChartHtml(chart1d,price)" in mini
      and "miniChartHtml(chart,entry,stop)" in mini
      and "<details" not in mini,
      "miniChartDetails가 <details> 없이 두 차트를 바로 그려야 함")
trend = segment("function rowCard(")
check("2b. 추세 카드 미니차트 항상 표시",
      "miniChartDetails(row.chart,row.chart1d" in trend,
      "rowCard 본문에 miniChartDetails 호출이 있어야 함 (상세 펼침 안만이면 실패)")
check("2c. 60/20선 돌파 눌림 배지·전용 탭 (삭제 매매법 카드 없음)",
      "arrow_pullback60:['60선돌파후 눌림','var(--line60)','#fff']" in SRC
      and "arrow_pullback20:['20선돌파후 눌림','var(--line20)','#fff']" in SRC
      and "scanTab='arrowPullback60'" in SRC
      and "scanTab='arrowPullback20'" in SRC
      and "function pullbackCard(" not in SRC
      and "function structureCard(" not in SRC,
      "60선돌파후 눌림·20선돌파후 눌림 배지와 전용 탭이 있고 "
      "삭제된 눌림목·구조전환 카드 함수가 없어야 함")
arrow_card = segment("function arrowPullbackCard(")
check("2f. 돌파 눌림(200/60/20선) 카드 미니차트",
      "miniChartDetails(row.chart,row.chart1d" in arrow_card
      and "<details" not in arrow_card)
check("2e. EMA20/50/200 + 진입/손절선만",
      "EMA20" in SRC and "EMA50" in SRC and "EMA200" in SRC
      and "{label:'진입'" in SRC and "{label:'손절'" in SRC
      and "mini_chart_data(c4h)" in SRC
      and "mini_chart_data(c1d, bars=60" in SRC,
      "차트 데이터(4h 80봉/일봉 60일)와 EMA·진입/손절선이 있어야 함")

# 3) 오늘의 1등 종목 판정 (실시간 후보 중 5체크, BTC 체크 없음)
check("3. 오늘의 1등 종목 판정 카드 (실시간 5체크)",
      "오늘의 1등 종목 판정" in SRC and "topPickChecks" in SRC
      and "5체크" in SRC and "지금 실시간 후보 없음, 쉬세요" in SRC
      and "isLiveCandidate(row,dir)" in segment(
          "function todayTopPickHtml()"))

# 4) 레버리지 선택 + 원화 금액
lev = segment("function leverageSelectorHtml(") or SRC
check("4. 레버리지 선택(3·5·7·10·20배) + 원화 금액",
      all(x in SRC for x in ("손절 시 손실금액", "익절 1R", "익절 2R",
                              "필요 증거금", "fmtKrw"))
      and bool(re.search(r"\[3,\s*5,\s*7,\s*10,\s*20\]", SRC)),
      "레버리지 선택지와 손절/익절/증거금 원화 표시가 있어야 함")

# 5) 가상 기록/성적표
check("5. 가상 기록/성적표 (paper_trades.json, 내보내기/가져오기)",
      "paper_trades.json" in SRC and "가상 진입 성적표" in SRC
      and "기록 내보내기" in SRC and "기록 가져오기" in SRC)

# 6) 백테스트 글자 복사 (추세·200/60/20선 돌파 눌림)
check("6. 백테스트 결과 글자 복사 (추세·돌파 눌림)",
      "결과 글자 복사" in segment("function arrowPullbackResultHtml(result)")
      and "결과 글자 복사" in segment("function backtestResultHtml(result)")
      and "arrowPullbackCopyText(result)" in segment(
          "function backtestCopyText(result)"),
      "추세·돌파 눌림 결과에 '결과 글자 복사' 버튼과 복사 분기가 있어야 함")

# 7) 캔들 패턴 배지 (추세·눌림·돌파 카드 + 오늘의 1등, 아이콘 범례)
pattern_names = ("핀바", "눌림스파이크로우", "더블바텀", "상승플래그돌파",
                 "상승쐐기돌파", "역헤드앤숄더", "윗꼬리핀바", "음봉장악형",
                 "흑삼병", "윗꼬리연발", "역V자", "더블탑",
                 "디센딩트라이앵글돌파")
check("7a. 패턴 배지 추세·돌파 눌림 카드 + 오늘의 1등 (아이콘 13종·반대 경고)",
      all("patternBadgesHtml(row,dir)" in segment(f"function {fn}(")
          for fn in ("rowCard", "arrowPullbackCard", "todayTopPickHtml"))
      and "PATTERN_ICON_PATHS" in SRC and "<svg viewBox=" in SRC
      and all(f"'{n}'" in SRC for n in pattern_names)
      and "패턴 겹침" in SRC and "참고 경고 · 반대 패턴" in SRC
      and "진입 금지 아님" in SRC,
      "추세·돌파 눌림 카드와 1등 카드에 patternBadgesHtml 호출, 아이콘 13종, 반대 패턴 참고 경고가 있어야 함")
check("7b. 오늘의 1등 선정 순서 (5체크 → 패턴 겹침 → 선정점수 → 거래대금)",
      "b.passCount-a.passCount||b.patternOverlap-a.patternOverlap"
      "||b.rankScore-a.rankScore||b.item.row.turnover24h" in SRC
      and "패턴 겹침 있음" in SRC,
      "1등 정렬이 5체크 통과 수 → 패턴 겹침 → 선정 점수(BTC 가감 없음) → 거래대금 순이어야 함")
guide = segment("function guideHtml()")
check("7c. 가이드 패턴 설명·검증 수치·아이콘 범례",
      "patternLegendHtml()" in guide and "564건" in guide
      and "+0.134R" in guide and "866건" in guide and "+0.079R" in guide
      and "금색 추세 후보 기준" in guide and "참고 표시" in guide,
      "가이드에 패턴 검증 수치와 아이콘 범례, 돌파 눌림 참고 표시 명시가 있어야 함")


def _synthetic(last_bars):
    """평평한 30봉 뒤에 last_bars(시가,고가,저가,종가)를 붙인 합성 캔들."""
    bars = [{"start": i, "open": 100.0, "high": 101.0, "low": 99.0,
             "close": 100.0, "volume": 1.0} for i in range(30)]
    for o, h, l, c in last_bars:
        bars.append({"start": len(bars), "open": o, "high": h, "low": l,
                     "close": c, "volume": 1.0})
    return bars


try:
    sys.path.insert(0, HERE)
    import scanner as _scanner
    _pin = _scanner.candle_patterns(_synthetic([(100.0, 100.6, 96.0, 100.4)]))
    _eng = _scanner.candle_patterns(_synthetic(
        [(99.0, 101.5, 98.5, 101.0), (101.2, 101.4, 98.6, 98.8)]))
    _crows = _scanner.candle_patterns(_synthetic(
        [(101.0, 101.2, 99.3, 99.5), (100.5, 100.7, 98.8, 99.0),
         (100.0, 100.2, 98.3, 98.5)]))
    _selftest_ok = ("핀바" in _pin["long"]
                    and "음봉장악형" in _eng["short"]
                    and "흑삼병" in _crows["short"])
    _selftest_detail = f"핀바={_pin} 장악형={_eng} 흑삼병={_crows}"
except Exception as exc:  # 탐지 코드 자체가 깨진 경우도 실패로 보고
    _selftest_ok = False
    _selftest_detail = f"패턴 탐지 자가점검 예외: {exc}"
check("7d. 패턴 탐지 자가점검 (합성 캔들 핀바/음봉장악형/흑삼병)",
      _selftest_ok, _selftest_detail)

# 8) 실시간 본선 (지금 조건 맞는 것만 진입자리, 마감봉만이면 참고)
_page = SRC[SRC.index("PAGE = "):]
check("8a. 실시간 본선 배지·필터·마감봉 참고·가이드",
      all(x in SRC for x in (
          "live_temp_candle", "live_candidate_ok",
          "const both=liveCand&&closedRef&&!warn;",
          "live_ema20_dist_atr", "실시간 과열 보류", "EMA20에서 방향 쪽",
          "★ 실시간 진입 후보", "마감봉 참고", "마감봉도 좋음",
          "outline:2px solid var(--teal)",
          "★ 실시간 진입 후보만 (", "지금 실시간 진입 후보 없음",
          "나머지 후보", "분석글 미리보기(한두 줄)",
          "실시간 본선은 마감봉 백테스트와 진입시점이 달라 재검증이 필요"))
      and "liveBadgesHtml(top.item)" in segment("function todayTopPickHtml()")
      and "liveCardStyle(top.item,false)" in segment("function todayTopPickHtml()")
      and all(x not in _page for x in (
          "좋은 자리 아직 유효", "역행 숨기기", "hideAgainst",
          "marketFilter", "goldOnly", "BTC 역행", "againstStripe",
          "marketChip", "btcAlignment")),
      "실시간 진입 후보 배지·필터 하나·마감봉 참고가 있고, 역행 숨기기·"
      "빨간 역행 배지·왼쪽 빨간 띠·금색만 필터가 라이브 화면에 없어야 함")
check("8b. 카드 방향 (실시간 후보 방향 우선, 양방향이면 실시간 점수 높은 쪽)",
      "liveDirs" in SRC and "goldDirs" not in SRC
      and "실시간 반대 방향" in SRC and "function pickDir(row)" in SRC,
      "pickDir가 실시간 후보 방향을 먼저 고르고, 양방향 다 후보면 "
      "실시간 점수 높은 쪽이어야 함")
_rest = segment("function compactRow(")
check("8c. 나머지 후보 미리보기 + 펼치면 전체 분석글·미니차트 펼침",
      "restAnalysisLines(item)" in _rest
      and "-webkit-line-clamp:2" in _rest
      and "miniChartDetails(row.chart,row.chart1d" in _rest
      and "<details" not in _rest
      and "isGoodItem(item)" in SRC and "isFiltering()" in SRC,
      "나머지 후보는 분석글 미리보기 한두 줄, 펼치면 전체 분석글과 "
      "미니차트(일봉60+4h80)가 접히지 않고 바로 보여야 함")

try:
    import math as _math
    sys.path.insert(0, HERE)
    import scanner as _sc
    _bars = []
    _price = 100.0
    for _i in range(220):
        _o = _price
        _c = 100.0 * _math.exp(0.0005 * _i)
        _bars.append({"start": _i * _sc.BAR_4H_MS, "open": _o,
                      "high": max(_o, _c) * 1.004,
                      "low": min(_o, _c) * 0.996,
                      "close": _c, "volume": 1000.0})
        _price = _c
    _o = _bars[-2]["close"]
    _c = _o * 0.998
    _bars[-1] = {"start": _bars[-1]["start"], "open": _o,
                 "high": _o * 1.001, "low": _c * 0.998,
                 "close": _c, "volume": 1000.0}
    _closed_price = _bars[-1]["close"]
    _vwap = _sc.vwap_of(_bars[-6:], _closed_price)

    def _metrics(bars, price):
        return _sc.build_metrics({
            "symbol": "TESTUSDT", "price": price,
            "change24h": price / _bars[-7]["close"] - 1,
            "change7d": price / _bars[-43]["close"] - 1,
            "turnover": 1_000_000, "spreadPct": 0.01,
            "funding": 0.0, "oiChg": 0.0, "c4h": bars,
            "c1d": _bars, "vwap": _vwap, "btcChange24h": 0.0})

    _cm = _metrics(_bars, _closed_price)
    _closed = _sc.score_side(_cm, 1, 50)
    _live_price = _closed_price + 0.4 * _cm["atrVal"]
    _temp = _sc.live_temp_candle(_bars, _live_price)
    _lm = _metrics(_bars + [_temp], _live_price)
    _live = _sc.score_side(_lm, 1, 50)
    _move = _sc.live_move_atr(1, _closed_price, _live_price, _cm["atrVal"])
    _ema_dist = _sc.live_ema20_dist_atr(1, _cm["ema20"], _live_price,
                                        _cm["atrVal"])
    _cand = _sc.live_candidate_ok(_live["score"], _live["triggerKind"],
                                  _move, _ema_dist)
    _over_move = _sc.live_move_atr(
        1, _closed_price, _closed_price + 0.6 * _cm["atrVal"], _cm["atrVal"])
    _over_cand = _sc.live_candidate_ok(_live["score"], _live["triggerKind"],
                                       _over_move, _ema_dist)
    # EMA20 거리 과열 경계: 1.49×ATR 통과, 1.50×ATR 제외 (롱·숏 양쪽)
    _ema_edge_ok = (
        _sc.live_candidate_ok(65, "눌림 재돌파", 0.0, 1.49)
        and not _sc.live_candidate_ok(65, "눌림 재돌파", 0.0, 1.50)
        and not _sc.live_candidate_ok(65, "눌림 재돌파", 0.0, None)
        and _sc.live_ema20_dist_atr(1, 100.0, 103.0, 2.0) == 1.5
        and _sc.live_ema20_dist_atr(-1, 100.0, 97.0, 2.0) == 1.5
        and _sc.live_ema20_dist_atr(-1, 100.0, 103.0, 2.0) == -1.5)
    _live_ok = (
        50 <= _closed["score"] < 60
        and 60 <= _live["score"] < 70
        and _live["triggerKind"] != "돌파" and _cand
        and _temp["open"] == _closed_price
        and _temp["close"] == _live_price
        and _temp["high"] == max(_closed_price, _live_price)
        and _temp["low"] == min(_closed_price, _live_price)
        and _temp["volume"] == _bars[-1]["volume"]
        and not _over_cand and _ema_edge_ok)
    _live_detail = (f"마감 {_closed['score']}점 → 실시간 {_live['score']}점 "
                    f"({_live['triggerKind']}) 후보={_cand} "
                    f"과열후보={_over_cand} 이동={_move:.2f}×ATR")
except Exception as exc:
    _live_ok = False
    _live_detail = f"실시간 자가점검 예외: {exc}"
check("8d. 실시간 계산 자가점검 (마감 50점대→실시간 60점대 후보, "
      "과열 제외)", _live_ok, _live_detail)
print(f"   실시간 자가점검 수치: {_live_detail}")

# 9) 시장 종합 분석 (맨 위, 표시 전용, 실패 항목만 제외)
check("9a. 시장 종합 카드 맨 위 + 항목·출처·표시 전용 문구",
      all(x in SRC for x in (
          "build_market_summary", "fetch_market_external",
          "api.coingecko.com/api/v3/global",
          "api.alternative.me/fng/?limit=1",
          "오늘 시장", "BTC 도미넌스", "토탈 시총", "공포·탐욕 지수",
          "알트 상승 비율", "변동성", "쉬는 날",
          "종목 점수·오늘의 1등 선정에는 들어가지 않아요",
          "검증된 진입 규칙이 아닙니다"))
      and 0 <= SRC.find("${scan?marketSummaryHtml():''}")
      < SRC.find("${scan?btcBannerHtml():''}")
      and "function marketSummaryHtml()" in SRC,
      "시장 종합 카드가 BTC 배너보다 먼저, 항목과 표시 전용 문구가 있어야 함")
try:
    sys.path.insert(0, HERE)
    import scanner as _ms
    _rows = [{"symbol": "BTCUSDT", "change24h": 2.0, "atrPct": 1.5,
              "turnover24h": 1e9}] + [
        {"symbol": f"ALT{i}USDT", "change24h": 1.0 if i < 7 else -1.0,
         "atrPct": 1.8, "turnover24h": 1e8} for i in range(10)]
    _ext = {"global": {"totalMarketCapUsd": 3.2e12,
                       "totalVolumeUsd": 1.5e11,
                       "dominancePct": 57.0, "totalChange24h": 2.5},
            "fearGreed": {"value": 62, "classification": "Greed"}}
    _long = _ms.build_market_summary(_rows, {"kind": "up"}, 2.0, _ext)
    _missing = _ms.build_market_summary(
        _rows, {"kind": "down"}, -2.0, {"global": None, "fearGreed": None})
    _wild_rows = [dict(r, atrPct=4.0) for r in _rows]
    _rest = _ms.build_market_summary(_wild_rows, {"kind": "up"}, 2.0, _ext)
    _ms_ok = (_long["verdict"] == "long" and _long["altUpRatio"] == 70.0
              and _long["dominanceDeltaPp"] is not None
              and _long["fearGreed"] == 62
              and _missing["dominancePct"] is None
              and _missing["fearGreed"] is None
              and _missing["volumeSource"] == "scan"
              and _rest["verdict"] == "rest")
    _ms_detail = (f"롱={_long['headline']} 점수={_long['score']} "
                  f"도미넌스변화={_long['dominanceDeltaPp']} "
                  f"누락시 도미넌스={_missing['dominancePct']} "
                  f"거래량출처={_missing['volumeSource']} "
                  f"고변동={_rest['headline']}")
except Exception as exc:
    _ms_ok = False
    _ms_detail = f"시장 종합 자가점검 예외: {exc}"
check("9b. 시장 종합 자가점검 (롱 판정·누락 항목 제외·고변동 쉬는 날)",
      _ms_ok, _ms_detail)
print(f"   시장 종합 자가점검 수치: {_ms_detail}")


# 10) v35 기준 통일 (폰과 동일)
try:
    sys.path.insert(0, HERE)
    import scanner as _v35
    _fund_ok = (
        _v35.funding_interval_min({"fundingInterval": 60}) == 60
        and _v35.funding_interval_min({"fundingInterval": 0}) == 480
        and _v35.funding_interval_min({}) == 480
        and abs(_v35.funding_annual_rate(0.0001, 480) - 0.1095) < 1e-9
        and abs(_v35.funding_annual_factor(60) - 8760) < 1e-9
        and _v35.TOP_PICK_FUNDING_ANNUAL_MAX == 0.3)
    # 6체크 펀딩: 연 10.95%(기본)는 통과, 연 30% 초과는 탈락
    _daily = {"ema20": 110, "ema50": 100, "lastClose": 115}
    _six = lambda rate, mins=480: _v35.top_pick_checks(
        1, 65, "눌림 재돌파", "aligned", _daily, 100, 98, 1.0,
        rate, 99, 10, mins)["checks"][4]
    _six_ok = _six(0.0001) and not _six(0.0003) and _six(0.0001, 60) is False
    _rs = _v35.rs_percentiles(
        [{"symbol": f"S{i}USDT", "rsRaw": float(i)} for i in range(40)],
        {f"S{i}USDT" for i in range(30)})
    _rs_ok = _rs["S0USDT"] == 0 and _rs["S29USDT"] == 100 and _rs["S39USDT"] == 100
    _bars35 = [{"start": i * _v35.BAR_4H_MS, "open": 100, "high": 101,
                "low": 99, "close": 100, "volume": 100.0} for i in range(10)]
    _temp35 = _v35.live_temp_candle(_bars35, 101, current_volume=50,
                                    elapsed_ratio=0.25)
    _temp_cap = _v35.live_temp_candle(_bars35, 101, current_volume=1000,
                                      elapsed_ratio=0.25)
    _temp_fb = _v35.live_temp_candle(_bars35, 101)
    _vol_ok = (_temp35["volume"] == 200 and _temp_cap["volume"] == 300
               and _temp_fb["volume"] == 100)
    _paper_ok = (
        _v35.PAPER_BACKTEST_REF is None
        and _v35.paper_exit_mode({}) == "full2r"
        and _v35.paper_exit_mode({"exitMode": "half1r"}) == "half1r"
        and '"exitMode": "half1r"' in SRC and "byExitMode" in SRC)
    _merged, _counts = _v35.paper_import_merge([], [{
        "symbol": "BTCUSDT", "dir": "long", "mode": "trend",
        "entryTime": 1000, "entry": 100, "stop": 95,
        "exitMode": "half1r", "status": "open"}])
    _merge_ok = _merged[0].get("exitMode") == "half1r"
    _v35_ok = _fund_ok and _six_ok and _rs_ok and _vol_ok and _paper_ok and _merge_ok
    _v35_detail = (f"펀딩={_fund_ok} 6체크={_six_ok} 상대강도={_rs_ok} "
                   f"거래량={_vol_ok} 기록={_paper_ok} 병합={_merge_ok}")
except Exception as exc:
    _v35_ok = False
    _v35_detail = f"v35 자가점검 예외: {exc}"
check("10a. v35 계산 자가점검 (펀딩 간격·연30%·상위30·거래량 환산·exitMode)",
      _v35_ok, _v35_detail)
print(f"   v35 자가점검 수치: {_v35_detail}")
check("10b. v35 화면·문구 (고정 바·카드 첫 줄·탈락 이유·라벨·재검증)",
      all(x in SRC for x in (
          "sticky-bar", "stickyBarHtml", "다음 4h 마감",
          "card-first-line", "card-second-line", "손절폭 ${side.riskPct",
          "fiveCheckFailLine", "5체크 탈락:",
          "검증됨(재검증 필요)", "참고용", "관찰 중",
          "옛 방식 수치 — 재검증 필요", "옛 방식 검증 통과, 새 방식 재검증 필요",
          "실시간 거래량은 진행분 환산", "거래대금 상위 30종목",
          "525600/(row.fundingIntervalMin||480)", "fundingAnnual<=30",
          "요청 과다(레이트리밋) 가능성", "잠시 뒤 재시도",
          "c4h[-500:]", "c4h[-499:] + [temp]", "warmup_bars = 510",
          "idx - 499"))
      and 'SCANNER_VERSION = "2026.12.24.47"' in SRC,
      "고정 바/첫 줄/탈락 이유/라벨/재검증/EMA500/펀딩 문구가 있어야 함")
check("10c. POST 출처 검사 (Host·Origin·Referer 로컬만)",
      "_local_origin_ok" in SRC and '"Origin", "Referer"' in SRC
      and SRC.count("self._local_origin_ok()") >= 2
      and "모든 POST 엔드포인트에 출처 검사" in SRC,
      "do_POST 전체에 출처 검사가 있어야 함")

# 11) 화살표 자리 (200선 돌파) 백테스트 모드 삭제 (525건 -0.081R 실패)
# 선택지·실행 분기·전용 결과/가이드 문구가 없어야 하고, 눌림 재진입
# 셋업인 돌파 확인 탐지(arrow_signals)와 공통 판정(verdictOfArrow)은
# 유지돼야 한다.
check("11a. 화살표 자리 모드 없음 (선택지·실행·전용 결과/가이드 제거, "
      "공유 탐지 유지)",
      all(x not in SRC for x in (
          "화살표 자리", "['arrow',", "'arrow'", '"arrow"',
          "function arrowCopyText(result)",
          "function arrowResultHtml(result)",
          "bt.mode==='arrow'", "result.mode==='arrow'",
          'params.get("mode") in ("arrow",',
          'mode not in ("trend", "arrow",'))
      and all(x in SRC for x in (
          "def arrow_signals(candles", "def arrow_pullback_signals(candles",
          "function verdictOfArrow(result)",
          "['trend','추세'],['arrowPullback','200선 돌파 눌림'],"
          "['arrowPullback60','60선 돌파 눌림'],"
          "['arrowPullback20','20선 돌파 눌림']",
          "if(v==='arrowPullback'||v==='arrowPullback60'"
          "||v==='arrowPullback20'){bt.days=365;bt.topN=30;"
          "bt.fee=0.055;bt.slip=0.02}",
          'mode not in ("trend", "arrowPullback",',
          '365 if mode in ("arrowPullback", "arrowPullback60", '
          '"arrowPullback20") else 180',
          '30 if mode in ("arrowPullback", "arrowPullback60", '
          '"arrowPullback20") else 20',
          "ARROW_TREND_MIN = 15", "ARROW_WARMUP_BARS = 510")),
      "삭제된 모드 흔적이 없고 추세/200·60·20선 돌파 눌림 선택지와 "
      "공유 돌파 확인 탐지가 있어야 함")

try:
    sys.path.insert(0, HERE)
    import scanner as _arrow_sc

    def _arrow_bars(closes, opens=None):
        out = []
        for i, c in enumerate(closes):
            o = opens[i] if opens else (closes[i - 1] if i else c)
            out.append({"start": i * _arrow_sc.BAR_4H_MS, "open": o,
                        "high": max(o, c) + 1.0, "low": min(o, c) - 1.0,
                        "close": c, "volume": 1000.0})
        return out

    _long_c = [100.0] * 520 + [101.0] * 10
    _long = _arrow_sc.arrow_signals(_arrow_bars(_long_c))
    _short = _arrow_sc.arrow_signals(_arrow_bars([100.0] * 520 + [99.0] * 10))
    _no_cross_c = ([100.0] * 500 + [100 - 0.5 * i for i in range(1, 21)]
                   + [100.5] * 8)
    _no_cross = _arrow_sc.arrow_signals(_arrow_bars(_no_cross_c))
    _next_open = _arrow_sc.arrow_signals(_arrow_bars(
        _long_c, [100.0] * 520 + [100.0, 99.0] + [101.0] * 8))
    _orig_trend = _arrow_sc.arrow_trend_strength
    try:
        _arrow_sc.arrow_trend_strength = lambda candles, idx, direction: 14.9
        _weak = _arrow_sc.arrow_signals(_arrow_bars(_long_c))
    finally:
        _arrow_sc.arrow_trend_strength = _orig_trend
    _roll = _arrow_sc._rolling_window_ema(_long_c, 200)
    _exact = _arrow_sc.ema_series(_long_c[21:521], 200)[-1]
    _arrow_ok = (
        len(_long["signals"]) == 1 and _long["signals"][0]["dir"] == 1
        and _long["signals"][0]["trend"] >= 15
        and len(_short["signals"]) == 1 and _short["signals"][0]["dir"] == -1
        and not _no_cross["signals"] and _no_cross["setupCount"] >= 1
        and _no_cross["confirmedCount"] == 0
        and not _next_open["signals"]
        and _next_open["nextOpenExcluded"] == 1
        and not _weak["signals"] and _weak["trendExcluded"] == 1
        and abs(_roll[520] - _exact) < 1e-9)
    _arrow_detail = (f"롱={_long['signals']} 숏={_short['signals']} "
                     f"EMA20미돌파={_no_cross} 다음봉시가실패={_next_open} "
                     f"추세강도14.9={_weak}")
except Exception as exc:
    _arrow_ok = False
    _arrow_detail = f"돌파 확인 자가점검 예외: {exc}"
check("11b. 돌파 확인(공유 셋업) 신호 자가점검 (롱·숏 대칭, EMA20 미돌파·다음 봉 시가 "
      "실패·추세강도 15/30 미만 무신호, EMA200 500봉 창 일치)",
      _arrow_ok, _arrow_detail)
print(f"   돌파 확인 자가점검 수치: {_arrow_detail}")


# 12) 화살표 눌림 재진입 백테스트 탭
check("12a. 200선 돌파 눌림 탭·기본값·판정 기준·복사 버튼·쉬운 규칙 설명",
      all(x in SRC for x in (
          "200선 돌파 눌림", "['arrowPullback','200선 돌파 눌림']",
          "돌파 직후 바로 추격하지 않고, 눌렸다가 다시 방향으로 마감할 때만 들어갑니다",
          "12봉 안에", "18봉 안에", "EMA20+0.5×ATR", "EMA${short}-0.5×ATR",
          "종가>직전 봉 고가", "종가<직전 봉 저가",
          "눌림 구간(터치 봉~확인 봉) 극값 바깥 0.5×ATR",
          "function arrowPullbackCopyText(result)",
          "function arrowPullbackResultHtml(result)",
          "def arrow_pullback_signals(candles",
          "ARROW_PULLBACK_TOUCH_BARS = 12",
          "ARROW_PULLBACK_RESUME_BARS = 18",
          '"pullbackCount"', '"resumeConfirmedCount"',
          '"invalidatedCount"', '"noPullbackCount"', '"noResumeCount"',
          'params.get("mode") in ("arrowPullback",'))
      and "결과 글자 복사" in segment("function arrowPullbackResultHtml(result)")
      and "판정 체크리스트 (기준은 결과를 보기 전에 고정)" in segment(
          "function arrowPullbackResultHtml(result)")
      and "생존편향 경고" in segment("function arrowPullbackResultHtml(result)")
      and "equityHtml(result)" in segment("function arrowPullbackResultHtml(result)")
      and "롱 / 숏 분해" in segment("function arrowPullbackResultHtml(result)")
      and all(x in segment("function arrowPullbackCopyText(result)")
              for x in ("셋업 ${result.setupCount}개",
                        "눌림 터치 ${result.pullbackCount}개",
                        "재개 확인 ${result.resumeConfirmedCount}개",
                        "추세강도 15/30 미만 제외",
                        "손절폭 제외", "생존편향 경고",
                        "[판정 체크리스트 (기준 사전 고정)]"))
      and "arrowPullbackCopyText(result)" in segment(
          "function backtestCopyText(result)")
      and "arrowPullbackResultHtml(result)" in segment(
          "function backtestResultHtml(result)"),
      "화살표 눌림 재진입 모드 선택·기본값·사전 고정 판정 기준·판정 "
      "체크리스트·셋업/눌림/확인/제외 수 포함 글자 복사·누적 그래프·"
      "롱/숏 분해·생존편향·쉬운 규칙 설명이 있어야 함")

try:
    sys.path.insert(0, HERE)
    import scanner as _pb_sc

    def _pb_bars(specs):
        out = [{"start": i * _pb_sc.BAR_4H_MS, "open": 100.0,
                "high": 100.3, "low": 99.7, "close": 100.0,
                "volume": 1000.0} for i in range(520)]
        for o, h, l, c in specs:
            out.append({"start": len(out) * _pb_sc.BAR_4H_MS, "open": o,
                        "high": h, "low": l, "close": c, "volume": 1000.0})
        return out

    _pb_long_specs = [(100, 101.3, 99.9, 101), (101, 101.3, 100.9, 101),
                      (101, 101.1, 100.2, 100.6),
                      (100.6, 101.6, 100.5, 101.5)] + \
                     [(101.5, 101.7, 101.3, 101.5)] * 5
    _pb_mirror = [(200 - o, 200 - l, 200 - h, 200 - c)
                  for o, h, l, c in _pb_long_specs]
    _pb_long = _pb_sc.arrow_pullback_signals(_pb_bars(_pb_long_specs))
    _pb_short = _pb_sc.arrow_pullback_signals(_pb_bars(_pb_mirror))
    _pb_no_pull = _pb_sc.arrow_pullback_signals(_pb_bars(
        [(100, 101.3, 99.9, 101)] +
        [(101 + 0.1 * i, 101.3 + 0.1 * i, 100.9 + 0.1 * i, 101.1 + 0.1 * i)
         for i in range(20)]))
    _pb_invalid = _pb_sc.arrow_pullback_signals(_pb_bars(
        [(100, 101.3, 99.9, 101), (101, 101.3, 100.9, 101),
         (101, 101.3, 99.6, 99.8)] + [(99.8, 100.0, 99.6, 99.8)] * 10))
    _pb_no_resume = _pb_sc.arrow_pullback_signals(_pb_bars(
        [(100, 101.3, 99.9, 101), (101, 101.3, 100.9, 101),
         (101, 101.1, 100.2, 100.6)] + [(100.6, 100.9, 100.4, 100.7)] * 20))
    _pb_ok = (
        len(_pb_long["signals"]) == 1
        and _pb_long["signals"][0]["dir"] == 1
        and _pb_long["signals"][0]["arrowIdx"] == 520
        and _pb_long["signals"][0]["touchIdx"] == 522
        and _pb_long["signals"][0]["idx"] == 523
        and _pb_long["signals"][0]["widthOk"]
        and _pb_long["pullbackCount"] == 1
        and _pb_long["resumeConfirmedCount"] == 1
        and len(_pb_short["signals"]) == 1
        and _pb_short["signals"][0]["dir"] == -1
        and _pb_short["signals"][0]["idx"] == 523
        and _pb_short["signals"][0]["widthOk"]
        and not _pb_no_pull["signals"]
        and _pb_no_pull["pullbackCount"] == 0
        and _pb_no_pull["noPullbackCount"] == 1
        and not _pb_invalid["signals"]
        and _pb_invalid["invalidatedCount"] == 1
        and not _pb_no_resume["signals"]
        and _pb_no_resume["pullbackCount"] == 1
        and _pb_no_resume["noResumeCount"] == 1)
    _pb_detail = (f"롱={_pb_long} 숏={_pb_short} 눌림없음={_pb_no_pull} "
                  f"무효={_pb_invalid} 재개없음={_pb_no_resume}")
except Exception as exc:
    _pb_ok = False
    _pb_detail = f"화살표 눌림 재진입 자가점검 예외: {exc}"
check("12b. 화살표 눌림 재진입 신호 자가점검 (롱·숏 눌림 재진입, 눌림 없이 "
      "바로 가면·EMA200 반대 마감·재개 확인 미충족 무신호)",
      _pb_ok, _pb_detail)
print(f"   화살표 눌림 재진입 자가점검 수치: {_pb_detail}")

# 13) 화살표 눌림 재진입 롱만 실전 후보 (2026-12-28 검증 통과)
check("13a. 화살표 눌림 롱만 배지·탭·좋은 종목 그룹·가이드·기록",
      all(x in SRC for x in (
          "ARROW_PULLBACK_LIVE_BARS = 560",
          "breakout_pullback_live_candidates(c4h_all, 200)",
          '"arrowPullbackRows": arrow_pullback_rows',
          "arrow_pullback:['화살표 눌림','var(--arrow)','#fff']",
          "['arrow_pullback','arrow_pullback60','arrow_pullback20'].includes(mode)?'검증됨'",
          "실전 후보 (롱만 · 숏 제외)",
          "화살표 눌림 (롱만)",
          "지금 실시간 진입 후보 ${goodCount}종목",
          "232건", "+0.068R", "96건 +0.198R", "136건 -0.024R",
          "숏은 제외하고 롱만 표시합니다",
          '"mode": "arrow_pullback"',
          '"backtestR": 0.198',
          "direction not in meta[\"dirs\"]",
          "const breakoutMetaOf=row=>",
          "arrowPullbackRows(200)"))
      and "passModeBadge(meta.mode)" in arrow_card
      and "verifiedLabel(meta.mode)" in arrow_card
      and "patternBadgesHtml(row,dir)" in arrow_card
      and "sizingBox(row,entry,row.stop,tp2" in arrow_card
      and "btcRefLineHtml()" in arrow_card
      and "liveValid" in arrow_card
      and "arrowPullbackCard(row,primary.length+i+1)" in SRC,
      "분홍 화살표 눌림 배지+검증됨 라벨, 좋은 종목 그룹 포함, "
      "가이드 검증 숫자(롱 96건 +0.198R·숏 제외), 롱 전용 가드, "
      "가상 기록 mode=arrow_pullback이 있어야 함")

try:
    sys.path.insert(0, HERE)
    import scanner as _live_sc

    def _live_bars(specs):
        out = [{"start": i * _live_sc.BAR_4H_MS, "open": 100.0,
                "high": 100.3, "low": 99.7, "close": 100.0,
                "volume": 1000.0} for i in range(520)]
        for o, h, l, c in specs:
            out.append({"start": len(out) * _live_sc.BAR_4H_MS,
                        "open": o, "high": h, "low": l, "close": c,
                        "volume": 1000.0})
        return out

    _specs = [(100, 101.3, 99.9, 101), (101, 101.3, 100.9, 101),
              (101, 101.1, 100.2, 100.6), (100.6, 101.6, 100.5, 101.5)]
    _mirror = [(200 - o, 200 - l, 200 - h, 200 - c)
               for o, h, l, c in _specs]
    _wide = [(100, 101.3, 99.9, 101), (101, 101.3, 100.9, 101),
             (101, 101.1, 98.5, 100.6), (100.6, 101.6, 100.5, 101.5)]
    def _live1(specs):
        _found = _live_sc.breakout_pullback_live_candidates(
            _live_bars(specs), 200)
        return _found[0] if _found else None
    _live_long = _live1(_specs)
    _live_short = _live1(_mirror)
    _live_old = _live1(_specs + [(101.5, 101.7, 101.3, 101.5)] * 3)
    _live_wide = _live1(_wide)
    _norm_long = _live_sc._paper_normalize_import({
        "symbol": "TESTUSDT", "dir": "long", "mode": "arrow_pullback",
        "entryTime": 1000, "entry": 100, "stop": 95,
        "exitMode": "half1r", "status": "open"})
    _norm_short = _live_sc._paper_normalize_import({
        "symbol": "TESTUSDT", "dir": "short", "mode": "arrow_pullback",
        "entryTime": 1000, "entry": 100, "stop": 105,
        "exitMode": "half1r", "status": "open"})
    _live_ok = (
        _live_long is not None and _live_long["dir"] == 1
        and _live_long["entry"] == 101.5
        and _live_long["tp1"] > _live_long["entry"]
        and _live_long["tp2"] > _live_long["tp1"]
        and _live_short is None and _live_old is None
        and _live_wide is None
        and _norm_long is not None
        and _norm_long["mode"] == "arrow_pullback"
        and _norm_short is None)
    _live_detail = (f"롱={_live_long} 숏={_live_short} "
                    f"오래된신호={_live_old} 손절폭초과={_live_wide} "
                    f"기록롱={bool(_norm_long)} 기록숏={_norm_short}")
except Exception as exc:
    _live_ok = False
    _live_detail = f"화살표 눌림 롱만 자가점검 예외: {exc}"
check("13b. 화살표 눌림 롱만 자가점검 (롱 표시, 숏·오래된 신호·"
      "손절폭 범위 밖 미표시, 숏 기록 거부)", _live_ok, _live_detail)
print(f"   화살표 눌림 롱만 자가점검 수치: {_live_detail}")

# 14) 60선·20선 돌파 눌림 실전 후보 + 백테스트 탭 (2026-12-28 검증 통과)
check("14a. 60/20선 배지·탭·좋은 종목 그룹·가이드·기록·백테스트",
      all(x in SRC for x in (
          "['arrowPullback','200선 돌파 눌림']",
          "['arrowPullback60','60선 돌파 눌림']",
          "['arrowPullback20','20선 돌파 눌림']",
          "ARROW_PULLBACK_LINES = {200: 20, 60: 20, 20: 10}",
          "def breakout_pullback_live_candidates(candles, base_period):",
          "breakout_pullback_live_candidates(c4h_all, 60)",
          "breakout_pullback_live_candidates(c4h_all, 20)",
          '"badge": "60선돌파후 눌림"',
          '"badge": "20선돌파후 눌림"',
          "arrow_pullback60:['60선돌파후 눌림','var(--line60)','#fff']",
          "arrow_pullback20:['20선돌파후 눌림','var(--line20)','#fff']",
          "566건 +0.099R", "롱 +0.143R", "숏 +0.073R",
          "904건 +0.067R", "롱 +0.064R", "숏 +0.069R",
          '"mode": "arrow_pullback60"', '"mode": "arrow_pullback20"',
          '"backtestR": 0.099', '"backtestR": 0.067',
          "function arrowPullbackDescHtml(base,short)",
          "arrowPullbackDescHtml(200,20)",
          "arrowPullbackDescHtml(60,20)",
          "arrowPullbackDescHtml(20,10)",
          "result.mode.startsWith('arrowPullback')",
          '"arrowPullback60", "arrowPullback20"',
          "base_period=base_period, short_period=short_period"))
      and "60선 돌파 눌림 (백테스트 전용)" not in SRC
      and "20선 돌파 눌림 (백테스트 전용)" not in SRC
      and "검증 통과 전에는 실전 카드에 나오지 않습니다" not in SRC
      and "결과 글자 복사" in segment(
          "function arrowPullbackResultHtml(result)")
      and "판정 체크리스트 (기준은 결과를 보기 전에 고정)" in segment(
          "function arrowPullbackResultHtml(result)")
      and "equityHtml(result)" in segment(
          "function arrowPullbackResultHtml(result)")
      and "롱 / 숏 분해" in segment(
          "function arrowPullbackResultHtml(result)"),
      "60선돌파후 눌림·20선돌파후 눌림 배지+검증됨, 전용 탭, "
      "가이드 검증 숫자(566건 +0.099R·904건 +0.067R), 가상 기록 "
      "mode=arrow_pullback60/20, 백테스트 탭 유지, 옛 백테스트 전용 "
      "문구가 없어야 함")

try:
    sys.path.insert(0, HERE)
    import scanner as _line_sc

    def _line_bars(specs):
        out = [{"start": i * _line_sc.BAR_4H_MS, "open": 100.0,
                "high": 100.3, "low": 99.7, "close": 100.0,
                "volume": 1000.0} for i in range(520)]
        for o, h, l, c in specs:
            out.append({"start": len(out) * _line_sc.BAR_4H_MS,
                        "open": o, "high": h, "low": l, "close": c,
                        "volume": 1000.0})
        return out

    _lspecs = [(100, 101.3, 99.9, 101), (101, 101.3, 100.9, 101),
               (101, 101.1, 100.2, 100.6),
               (100.6, 101.6, 100.5, 101.5)]
    _lmirror = [(200 - o, 200 - l, 200 - h, 200 - c)
                for o, h, l, c in _lspecs]
    _line_results = {}
    for _base, _short in ((200, 20), (60, 20), (20, 10)):
        _line_results[_base] = (
            _line_sc.arrow_pullback_signals(
                _line_bars(_lspecs), base_period=_base,
                short_period=_short),
            _line_sc.arrow_pullback_signals(
                _line_bars(_lmirror), base_period=_base,
                short_period=_short))
    _default200 = _line_sc.arrow_pullback_signals(_line_bars(_lspecs))
    _line_ok = all(
        len(v[0]["signals"]) == 1 and v[0]["signals"][0]["dir"] == 1
        and v[0]["signals"][0]["idx"] == 523
        and v[0]["signals"][0]["widthOk"]
        and len(v[1]["signals"]) == 1
        and v[1]["signals"][0]["dir"] == -1
        for v in _line_results.values())
    _line_ok = _line_ok and (
        _default200["signals"] == _line_results[200][0]["signals"])
    # 실전 후보: 200선 롱만, 60/20선 롱·숏 둘 다, 오래된 신호·손절폭 밖 숨김
    _wide = [(100, 101.3, 99.9, 101), (101, 101.3, 100.9, 101),
             (101, 101.1, 98.5, 100.6), (100.6, 101.6, 100.5, 101.5)]
    _wide_m = [(200 - o, 200 - l, 200 - h, 200 - c)
               for o, h, l, c in _wide]
    _old = _lspecs + [(101.5, 101.7, 101.3, 101.5)] * 3
    for _base in (200, 60, 20):
        _lo = _line_sc.breakout_pullback_live_candidates(
            _line_bars(_lspecs), _base)
        _sh = _line_sc.breakout_pullback_live_candidates(
            _line_bars(_lmirror), _base)
        _line_ok = _line_ok and len(_lo) == 1 and _lo[0]["dir"] == 1
        _line_ok = _line_ok and (
            _sh == [] if _base == 200
            else len(_sh) == 1 and _sh[0]["dir"] == -1
            and _sh[0]["tp2"] < _sh[0]["tp1"] < _sh[0]["entry"]
            < _sh[0]["stop"])
        _line_ok = _line_ok and not _line_sc.breakout_pullback_live_candidates(
            _line_bars(_old), _base)
        _line_ok = _line_ok and not _line_sc.breakout_pullback_live_candidates(
            _line_bars(_wide), _base)
        _line_ok = _line_ok and not _line_sc.breakout_pullback_live_candidates(
            _line_bars(_wide_m), _base)
    _line_ok = _line_ok and (
        _line_sc.breakout_pullback_live_candidates(
            _line_bars(_lspecs), 60)[0]["badge"] == "60선돌파후 눌림"
        and _line_sc.breakout_pullback_live_candidates(
            _line_bars(_lspecs), 20)[0]["badge"] == "20선돌파후 눌림")
    _line_detail = "; ".join(
        f"{b}선 롱={v[0]['signals']} 숏={v[1]['signals']}"
        for b, v in _line_results.items())
except Exception as exc:
    _line_ok = False
    _line_detail = f"돌파 눌림 선별 자가점검 예외: {exc}"
check("14b. 돌파 눌림 선별 자가점검 (200선 롱만·60/20선 롱숏 실전, "
      "오래된 신호·손절폭 밖 숨김, 200선 기본값 기존 규칙과 동일)",
      _line_ok, _line_detail)
print(f"   돌파 눌림 선별 자가점검 수치: {_line_detail}")


# 15) 눌림목·구조전환 삭제 + 기존 기록 보존 (2026-12-28 결정)
check("15a. 삭제 매매법 실전/백테스트 제거 + 매매법 목록 갱신",
      all(x not in SRC for x in (
          "pullbackRows", "structureRows", "scanTab==='pullback'",
          "scanTab==='structure'", "bt.mode==='pullback'",
          "bt.mode==='structure'", "['pullback','눌림목",
          "['structure','구조전환", "function pullbackCard(",
          "function structureCard(", "def pullback_scan_candidate(",
          "def structure_scan_candidate(",
          "def _pullback_backtest_result(",
          "def _structure_backtest_result("))
      and all(x in SRC for x in (
          "추세 (실시간 60–69점)", "200선 화살표 눌림 (롱만)",
          "60선돌파후 눌림", "20선돌파후 눌림",
          "눌림목 (기존 기록)", "구조전환 (기존 기록)",
          '"pullback", "structure"')),
      "눌림목·구조전환 카드/탭/필터/백테스트/신규 기록 참조가 없고, "
      "매매법 목록은 추세/200선 화살표 눌림(롱만)/60선돌파후 눌림/"
      "20선돌파후 눌림이며 기존 기록 라벨이 남아 있어야 함")

try:
    import json as _json
    import os as _os
    import tempfile as _tempfile
    sys.path.insert(0, HERE)
    import scanner as _del_sc
    _tmpdir = _tempfile.mkdtemp()
    _old_paper_file = _del_sc.PAPER_FILE
    _del_sc.PAPER_FILE = _os.path.join(_tmpdir, "paper_trades.json")
    try:
        _existing = [
            {"id": "old-pb", "mode": "pullback", "symbol": "AAAUSDT",
             "base": "AAA", "dir": "long", "score": None, "grade": "A",
             "trigger": "눌림목 재진입", "btcAlign": "순행",
             "entryTime": 1000, "entry": 100, "stop": 95, "tp1": 105,
             "tp2": 110, "risk": 5, "status": "open", "tp1Hit": False,
             "exitMode": "half1r", "signalTime": 1000,
             "entryBarStart": 2000, "exitTime": None, "exitPrice": None,
             "reason": None, "netR": None},
            {"id": "old-st", "mode": "structure", "symbol": "BBBUSDT",
             "base": "BBB", "dir": "short", "score": None,
             "kind": "continuation", "kindLabel": "추세 이어짐",
             "checkScore": 4, "trigger": "구조전환 추세 이어짐",
             "btcAlign": "순행", "entryTime": 1000, "entry": 100,
             "stop": 105, "tp1": 95, "tp2": 90, "risk": 5,
             "status": "closed", "tp1Hit": True, "exitMode": "half1r",
             "signalTime": 1000, "entryBarStart": 2000,
             "exitTime": 3000, "exitPrice": 90, "reason": "2R 익절",
             "netR": 1.4}]

        def _row(sym, mode, base, dirn, entry, stop):
            _sign = 1 if dirn == "long" else -1
            _risk = abs(entry - stop)
            return {"symbol": sym, "base": sym[:-4], "mode": mode,
                    "basePeriod": base, "dir": dirn, "entry": entry,
                    "entryRef": entry, "liveValid": True,
                    "liveEntry": entry, "livePrice": entry,
                    "stop": stop, "tp1": entry + _sign * _risk,
                    "tp2": entry + 2 * _sign * _risk, "trend": 20.0,
                    "signalTime": 5000}

        with open(_del_sc.PAPER_FILE, "w", encoding="utf-8") as _f:
            _json.dump({"version": 1, "trades": _existing}, _f)
        _scan = {"asOf": "2026-12-28T13:00:00Z",
                 "btcRegime": {"kind": "up"}, "rows": [],
                 "pullbackRows": [_row("CCCUSDT", "pullback", 0,
                                       "long", 100, 95)],
                 "structureRows": [dict(
                     _row("DDDUSDT", "structure", 0, "long", 100, 95),
                     checkScore=4)],
                 "arrowPullbackRows": [
                     _row("EEEUSDT", "arrow_pullback", 200,
                          "long", 101.5, 100.0),
                     _row("FFFUSDT", "arrow_pullback", 200,
                          "short", 98.5, 100.0),
                     _row("GGGUSDT", "arrow_pullback60", 60,
                          "short", 98.5, 100.0),
                     _row("HHHUSDT", "arrow_pullback20", 20,
                          "long", 101.5, 100.0)]}
        _added = _del_sc.paper_record_scan(_scan)
        with open(_del_sc.PAPER_FILE, encoding="utf-8") as _f:
            _trades = _json.load(_f)["trades"]
        _symbols = {t["symbol"] for t in _trades}
        _report = _del_sc._paper_report({"trades": _trades})
        _norm_pb = _del_sc._paper_normalize_import({
            "symbol": "TESTUSDT", "dir": "long", "mode": "pullback",
            "entryTime": 1000, "entry": 100, "stop": 95,
            "exitMode": "half1r", "status": "open"})
        _norm_60s = _del_sc._paper_normalize_import({
            "symbol": "TESTUSDT", "dir": "short",
            "mode": "arrow_pullback60", "entryTime": 1000,
            "entry": 100, "stop": 105, "exitMode": "half1r",
            "status": "open"})
        _del_ok = (
            _added == 3
            and "CCCUSDT" not in _symbols and "DDDUSDT" not in _symbols
            and "FFFUSDT" not in _symbols
            and {"AAAUSDT", "BBBUSDT", "EEEUSDT", "GGGUSDT",
                 "HHHUSDT"} <= _symbols
            and not any(c["label"] == "눌림목 (기존 기록)"
                        for c in _report["compare"])
            and not any(b["label"] == "눌림목 (기존 기록)"
                        for b in _report["byMode"])
            and _report["byPullbackGrade"] == []
            and any(b["label"] == "구조전환 (기존 기록)"
                    for b in _report["byMode"])
            and any(c["label"] == "구조전환 (기존 기록)"
                    and c["trades"] == 1 for c in _report["compare"])
            and any(c["label"] == "60선돌파후 눌림"
                    and c["backtestR"] == 0.099
                    for c in _report["compare"])
            and any(c["label"] == "20선돌파후 눌림"
                    and c["backtestR"] == 0.067
                    for c in _report["compare"])
            and _norm_pb is not None and _norm_60s is not None
            and _del_sc.paper_record_scan(_scan) == 0)
        _del_detail = (f"추가={_added} 종목={sorted(_symbols)} "
                       f"비교={[c['label'] for c in _report['compare']]}")
    finally:
        _del_sc.PAPER_FILE = _old_paper_file
except Exception as exc:
    _del_ok = False
    _del_detail = f"삭제/보존 자가점검 예외: {exc}"
check("15b. 삭제/보존 자가점검 (눌림·구조전환 신규 기록 없음, 기존 기록 "
      "보존·집계, 60/20선 자동 기록, 200선 숏 거부)", _del_ok, _del_detail)
print(f"   삭제/보존 자가점검 수치: {_del_detail}")



# 16) 화면 리디자인 (겹침 방지, 표시 전용)
_render = segment("function render(){")
_order_keys = ("${scan?marketSummaryHtml():''}", "${scan?todayTopPickHtml():''}",
               "${scan?btcBannerHtml():''}", "${itemsListHtml(items)}",
               "${positionCalcHtml()}", "${guideHtml()}",
               "${paperHtml()}", "${backtestHtml()}")
_order_idx = [_render.find(k) for k in _order_keys]
check("16a. 화면 순서 (시장→1등→BTC→종목→계산기/가이드/기록/백테스트)",
      all(i >= 0 for i in _order_idx)
      and _order_idx == sorted(_order_idx)
      and "① 오늘 시장" in SRC and "② 오늘의 1등" in SRC
      and "③ BTC 분석 차트" in SRC and "④ 지금 실시간 진입 후보" in SRC
      and "⑤ 나머지 후보" in SRC and "⑥ 계산기" in SRC,
      "render 순서가 시장→오늘의 1등→BTC 차트→좋은 종목/나머지→"
      "계산기/가이드/기록/백테스트여야 함")
check("16b. 밝은 카드 디자인 + 고정 바/배지/버튼 줄바꿈 (겹침 방지)",
      all(x in SRC for x in (
          "--bg:#f4f6f8", "border-radius:16px", "font-size:16px",
          ".sticky-bar{position:sticky", "flex-wrap:wrap",
          ".badge{display:inline-flex", "overflow-wrap:anywhere",
          ".chiprow{display:flex;flex-wrap:wrap",
          ".chiprow button.on{", "min-height:44px",
          "@media(max-width:640px)", "overflow-x:clip",
          "market-headline", "market-lines", "score-big",
          "${fmtScore(mainScore)}/85점", "${fmtScore(live.score)}/85점")),
      "밝은 배경/흰 카드 16px, 고정 바·배지·탭 줄바꿈, 큰 버튼, "
      "좁은 창 대응, 카드 첫 줄 점수 만점(/85점)이 있어야 함")
check("16c. 표 가로 스크롤 상자 + 차트 반응형 (넘침 금지)",
      SRC.count('<div class="table-wrap"><table') == SRC.count("<table")
      and SRC.count("<table") >= 8
      and ".table-wrap{overflow-x:auto" in SRC
      and "table.stat{width:100%;min-width:560px" in SRC
      and 'class="chart-svg"' in SRC
      and ".chart-svg{flex:1 1 auto;width:100%" in SRC
      and ".chart-box{display:flex;width:100%" in SRC
      and "chart-labels" in SRC,
      "모든 표가 .table-wrap(overflow-x:auto) 안에 있고, 미니차트/BTC "
      "차트 SVG가 너비 100% 반응형이어야 함")


# 17) 화면·코드 정리 v42 (점수·판정 규칙 무변경)
_guide17 = segment("function guideHtml()")
check("17a. 정리 항목 (죽은 함수·1위 중복 카드·역행만 보기 없음, "
      "리스크 5/10%·등급표 실전만·가이드 기록 한곳)",
      all(x not in SRC for x in (
          "def oi_change_24h(", "def live_both_valid(",
          "def arrow_pullback_live_candidate(", "const refLabel=",
          "롱·숏 1위 카드 (참고)", "const topCard=", "longTop",
          "onlyAgainst", "역행만 보기", "[0.5,1,2].map",
          "['추세 눌림목·구조전환'", "['레인지 / 경계 페이드'",
          "['ICT / SMC", "['Elliott", "['그리드", "['뉴스 / 상장 펌프'",
          "['변동성 돌파'", "['RSI·BB", "['베이시스", "['오더플로우",
          "['롱/숏 비율", "['통계적 차익", "['Wyckoff'"))
      and all(x not in _page for x in (
          "역행 숨기기", "hideAgainst", "marketFilter", "goldOnly"))
      and all(x in SRC for x in (
          "[5,10].map", "★ 실시간 진입 후보만",
          "['추세추종 / EMA 정렬'", "['돌파 눌림 (200/60/20선)'",
          "['VWAP 위치'", "['펀딩 / OI 과열'",
          "paper.byPullbackGrade.length",
          "paper.byStructureKind.length",
          "paper.byStructureCheck.length"))
      and _guide17.count("기존 가상 기록은 지우지 않고") == 1,
      "죽은 함수 4개·롱숏 1위 중복 카드·역행 필터·등급표 "
      "제외/실패 항목이 없고, 리스크 빠른 버튼 5%/10%, 실시간 후보만 "
      "필터 하나, 등급표 실전 항목, 가이드 삭제 기록 문장 한곳만 있어야 함")

try:
    sys.path.insert(0, HERE)
    import scanner as _clean_sc

    def _closed(mode, **kw):
        t = {"symbol": "AAAUSDT", "base": "AAA", "mode": mode,
             "dir": "long", "score": 65, "trigger": "테스트",
             "grade": None, "kind": None, "kindLabel": None,
             "checkScore": None, "btcAlign": "순행",
             "entryTime": 1000, "exitTime": 2000, "entry": 100,
             "exitPrice": 105, "reason": "2R 익절", "tp1Hit": True,
             "netR": 1.0, "status": "closed", "exitMode": "half1r"}
        t.update(kw)
        return t

    _empty_old = _clean_sc._paper_report(
        {"trades": [_closed("trend")]})
    _old_labels = ("박스 돌파 (기존 기록)", "EMA200 눌림 (기존 기록)",
                   "눌림목 (기존 기록)", "구조전환 (기존 기록)",
                   "스테이지6 (기존 기록)")
    _hide_ok = (
        not any(c["label"] in _old_labels for c in _empty_old["compare"])
        and not any(b["label"] in _old_labels
                    for b in _empty_old["byMode"])
        and _empty_old["byPullbackGrade"] == []
        and _empty_old["byStructureKind"] == []
        and _empty_old["byStructureCheck"] == []
        and any(b["label"] == "추세" for b in _empty_old["byMode"]))
    _with_old = _clean_sc._paper_report({"trades": [
        _closed("trend"),
        _closed("pullback", grade="A"),
        _closed("structure", kind="continuation",
                kindLabel="추세 이어짐", checkScore=4),
        _closed("box"), _closed("ema200"), _closed("stage6")]})
    _show_ok = (
        all(any(c["label"] == lab for c in _with_old["compare"])
            for lab in _old_labels)
        and all(any(b["label"] == lab for b in _with_old["byMode"])
                for lab in _old_labels)
        and [b["label"] for b in _with_old["byPullbackGrade"]]
        == ["눌림목 A등급"]
        and len(_with_old["byStructureKind"]) == 1
        and [b["label"] for b in _with_old["byStructureCheck"]]
        == ["체크 4점 (강함)"])
    _clean_ok = _hide_ok and _show_ok
    _clean_detail = (f"0건 숨김={_hide_ok} 기록있음 표시={_show_ok} "
                     f"compare={[c['label'] for c in _with_old['compare']]}")
except Exception as exc:
    _clean_ok = False
    _clean_detail = f"정리 자가점검 예외: {exc}"
check("17b. 성적표 옛 모드 자가점검 (종료 0건이면 행·표 숨김, "
      "기록 있으면 기존대로 표시)", _clean_ok, _clean_detail)
print(f"   정리 자가점검 수치: {_clean_detail}")


# 18) PC 시작 화면은 크롬으로 연다 (기본 브라우저는 폴백만)
check("18. 시작 화면 크롬 열기 (open_scanner_page, 기본 브라우저 폴백)",
      "def open_scanner_page(url):" in SRC
      and "threading.Timer(0.6, lambda: open_scanner_page(url)).start()" in SRC
      and "lambda: webbrowser.open(url)" not in SRC
      and "크롬으로 자동으로 열립니다" in SRC
      and "App Paths" in SRC and "winreg" in SRC
      and '"--new-window"' in SRC
      and "스캐너 화면을 크롬으로 열었습니다" in SRC,
      "main()이 open_scanner_page로 크롬을 열어야 함")


# 19) 자동 스캔: 저장 스캔이 없어도 첫 스캔 자동, 이후 15분마다 자동 갱신
check("19. 자동 스캔 (첫 스캔 자동 + 15분마다 자동 갱신)",
      "function autoScanDue(){return !scan||" in SRC
      and "Date.now()-new Date(scan.asOf).getTime()>15*60000" in SRC
      and "maybeAutoScan();" in SRC
      and "setInterval(()=>{if(autoScanDue())maybeAutoScan();else render()},60000)" in SRC
      and "if(scan&&Date.now()-new Date(scan.asOf).getTime()>15*60000)runScan();" not in SRC,
      "저장 스캔이 없으면 자동 스캔이 시작되지 않거나 15분 자동 갱신이 없음")



# 20) BTC 국면 반등/꺾임 판정 (2026-12-31): 일봉 하락 중 4h 종가가
# EMA20 위면 하락 국면이 아니라 횡보(반등 중), 대칭으로 일봉 상승 중
# 4h 종가가 EMA20 아래면 횡보(꺾이는 중). 실전(judge_btc_regime)과
# 백테스트(btc_regime_kind_at) 양쪽 같은 규칙, 배너·가이드 문구 포함.
try:
    sys.path.insert(0, HERE)
    import scanner as _reg_sc
    _k = _reg_sc.btc_regime_kind
    _reg_cases = (
        _k("sideways", "down", 101, 100) == "sideways"   # (a) 반등 중
        and _k("sideways", "down", 99, 100) == "down"    # (b) 하락 유지
        and _k("sideways", "up", 99, 100) == "sideways"  # (c) 꺾이는 중
        and _k("up", "down", 101, 100) == "sideways"     # (d) 기존 횡보
        and _k("down", "down", 99, 100) == "down"        # (e) 모두 하락
        and _k("up", "up", 101, 100) == "up"
        and _k("sideways", "up", 101, 100) == "up"
        and _k("sideways", "down", 100, 100) == "down")
    def _reg_bars(closes):
        return [{"start": i, "open": c, "high": c, "low": c,
                 "close": float(c), "volume": 1.0}
                for i, c in enumerate(closes)]
    _c1d = _reg_bars([160 - i for i in range(60)])
    _bounce = _reg_sc.judge_btc_regime(
        _reg_bars([160 - i for i in range(60)] + [111.5]), _c1d, 111.5, 4.0)
    _still_down = _reg_sc.judge_btc_regime(
        _reg_bars([160 - i for i in range(60)] + [102.5]), _c1d, 102.5, 1.0)
    _judge_ok = (_bounce["kind"] == "sideways"
                 and _bounce["dir1d"] == "down"
                 and _bounce["close4hAboveEma20"] is True
                 and _still_down["kind"] == "down"
                 and _still_down["close4hAboveEma20"] is False)
    _reg_detail = f"케이스={_reg_cases} 반등={_bounce} 하락유지={_still_down}"
except Exception as exc:
    _reg_cases = _judge_ok = False
    _reg_detail = f"BTC 국면 자가점검 예외: {exc}"
check("20. BTC 국면 반등/꺾임 판정 (배너·백테스트 동일, 선정 제외)",
      _reg_cases and _judge_ok
      and "btc_candles[i4][\"close\"], btc4h_e20[i4]" in SRC
      and "close4hAboveEma20" in SRC
      and "BTC 횡보 국면 · 일봉 하락, 4시간봉 반등 중" in SRC
      and "BTC 횡보 국면 · 일봉 상승, 4시간봉 꺾이는 중" in SRC
      and "일봉이 하락이어도 4시간봉 종가가 20선(EMA20) 위로 올라서면 "
          "하락 국면이 아니라 횡보·반등 중" in SRC
      and "옛 국면 기준으로 잰 수치" in SRC
      and "BTC 횡보 국면 · 일봉 방향 약함, 4시간봉 상승 중" in SRC
      and "BTC 횡보 국면 · 일봉 방향 약함, 4시간봉 하락 중" in SRC,
      _reg_detail)
print(f"   BTC 국면 자가점검 수치: {_reg_detail}")

# 21) BTC 게이트 제거 + 비트 굵은 줄 + 실시간 본선 (2026-12-31)
try:
    import inspect as _inspect
    sys.path.insert(0, HERE)
    import scanner as _v47
    _daily47 = {"ema20": 110, "ema50": 100, "lastClose": 115}
    _tp47 = _v47.top_pick_checks_live(
        1, 65, "눌림 재돌파", _daily47, 101, 97, 2.0, 0.0001, 99, 10)
    _pull_cases = (
        not _v47.pullback_live_validity(1, 100, 95, 94, 2)["valid"]
        and not _v47.pullback_live_validity(1, 100, 95, 101.2, 2)["valid"]
        and not _v47.pullback_live_validity(1, 100, 95, 98.8, 2)["valid"]
        and _v47.pullback_live_validity(1, 100, 95, 100.5, 2)["valid"]
        and abs(_v47.pullback_live_validity(
            1, 100, 95, 100.5, 2)["tp2"] - 111.5) < 1e-9)
    _live_cases = (
        _v47.live_candidate_ok(65, "눌림 재돌파", 0.1, 0.5)
        and not _v47.live_candidate_ok(55, "눌림 재돌파", 0.0, 0.0)
        and not _v47.live_candidate_ok(65, "눌림 재돌파", 0.5, 0.0)
        and not _v47.live_candidate_ok(65, "눌림 재돌파", 0.0, 1.5)
        and "alignment" not in _inspect.signature(
            _v47.live_candidate_ok).parameters
        and _tp47["pass"] and len(_tp47["checks"]) == 5)
    _v47_detail = f"실시간={_live_cases} 눌림유효={_pull_cases} 5체크={_tp47}"
    _v47_ok = _live_cases and _pull_cases
except Exception as exc:
    _v47_ok = False
    _v47_detail = f"v47 자가점검 예외: {exc}"
check("21a. BTC 게이트 없음·실시간 본선 자가점검 (역행 무관 65점 후보, "
      "실시간 55점 제외, 과열 제외, 눌림 손절/추격/이탈 제외)",
      _v47_ok, _v47_detail)
print(f"   v47 자가점검 수치: {_v47_detail}")
check("21b. 비트 굵은 줄 (모든 카드·시간대별·확인 불가·실시간 24h)",
      all("btcRefLineHtml()" in segment(f"function {fn}(")
          for fn in ("rowCard", "arrowPullbackCard", "todayTopPickHtml",
                     "compactRow", "btcBannerHtml"))
      and "비트 방향 참고:" in SRC
      and "지금 24시간" in SRC and "4시간봉" in SRC and "일봉" in SRC
      and "비트 방향 참고: 확인 불가 — 다시 스캔" in SRC
      and "font-size:16px;font-weight:800" in SRC
      and "l.stop!=null" in _page
    and "liveChange24hPct" in SRC
      and 'btc_regime["liveChange24hPct"]' in SRC
      and "current_candle[\"close\"]" in SRC
      and "가격 기준: 스캔 시각" in SRC,
      "추세·선돌파눌림·오늘의 1등·나머지 후보·BTC 배너에 비트 굵은 줄이 "
      "있고, 티커 실시간 24h와 진행봉 종가 우선·스캔 시각 표시가 있어야 함")

failed = 0
for name, ok, detail in checks:
    print(("✓ " if ok else "✗ ") + name + ("" if ok else f"  <- {detail}"))
    failed += 0 if ok else 1

if failed:
    print(f"\n빌드 실패: 고정 체크리스트 {failed}개 항목 누락. 배포하지 마세요.")
    sys.exit(1)
print("\n고정 체크리스트 전부 통과.")
