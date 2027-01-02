#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""합성 데이터 점검: 롱·숏 오더블록 탐지, 갭 조건, 미터치 제외, 진입 신호,
손익비 표시, 비트 반대 방향 경고, 계산기 숫자.
핵심: 형성된 구간은 전부 표시(메인/대기 구분), 이미 터치/진행 중만 제외."""
import scanner as s


def candle(t, o, h, l, c):
    return {"t": t, "o": o, "h": h, "l": l, "c": c, "v": 1.0}


def base_candles():
    # 횡보 15봉 (가격 100 부근, 변동 작음)
    out = []
    for i in range(20):
        out.append(candle(i * 4 * 3600_000, 100, 100.6, 99.4, 100.2))
    return out


def bullish_setup(with_gap=True):
    cs = base_candles()
    t = len(cs)
    # 마지막 반대(하락) 캔들: 몸통 100 -> 99
    cs.append(candle(t * 4 * 3600_000, 100, 100.3, 98.8, 99)); t += 1
    # 강한 상승 3봉 + 구조 돌파(직전 고점 100.6 초과 종가)
    cs.append(candle(t * 4 * 3600_000, 99, 102, 98.9, 101.8)); t += 1
    if with_gap:
        # 갭: 이 봉 저점 101.0 > 두 봉 전 고점 100.3
        cs.append(candle(t * 4 * 3600_000, 102.2, 104, 101.0, 103.8)); t += 1
    else:
        cs.append(candle(t * 4 * 3600_000, 101.8, 103, 100.1, 102.8)); t += 1
    cs.append(candle(t * 4 * 3600_000, 103.8, 105, 103.2 if with_gap else 101.5, 104.6)); t += 1
    # 이후 가격이 구간(99~100) 위에서 유지 = 미터치
    for k in range(6):
        cs.append(candle(t * 4 * 3600_000, 104.5, 105.5, 103.8, 105)); t += 1
    return cs



def bearish_setup(with_gap=True, gap_late=False, pad=0):
    # 횡보 뒤 강하게 내리기 직전 마지막 양봉(몸통 100 -> 101) + 강한 하락
    cs = []
    for i in range(20):
        cs.append(candle(i * 4 * 3600_000, 100, 100.6, 99.4, 99.8))
    t = len(cs)
    cs.append(candle(t * 4 * 3600_000, 100, 101.2, 99.7, 101)); t += 1
    cs.append(candle(t * 4 * 3600_000, 101, 101.1, 98, 98.2)); t += 1
    if with_gap and not gap_late:
        # 하락 갭: 이 봉 고점 99.0 < 두 봉 전 저점 99.7
        cs.append(candle(t * 4 * 3600_000, 97.8, 99.0, 96, 96.2)); t += 1
        cs.append(candle(t * 4 * 3600_000, 96.2, 96.8, 94.5, 95.4)); t += 1
    elif gap_late:
        # 갭이 두 번째 하락봉에서 생기는 경우: 고점 97.0 < 두 봉 전 저점 98
        cs.append(candle(t * 4 * 3600_000, 98.2, 99.9, 97.5, 97.8)); t += 1
        cs.append(candle(t * 4 * 3600_000, 97.0, 97.0, 95, 95.4)); t += 1
    else:
        cs.append(candle(t * 4 * 3600_000, 98.2, 99.9, 97, 97.2)); t += 1
        cs.append(candle(t * 4 * 3600_000, 97.2, 98.5, 95, 95.4)); t += 1
    # 이후 가격이 구간(100~101) 아래에서 유지 = 미터치
    for k in range(6 + pad):
        cs.append(candle(t * 4 * 3600_000, 95.5, 96.2, 94.5, 95)); t += 1
    return cs


def main():
    ok = []

    # 1) 오더블록 탐지
    cs = bullish_setup(with_gap=True)
    zones = s.detect_order_blocks(cs)
    longs = [z for z in zones if z["direction"] == "long"]
    assert longs, "롱 오더블록을 찾지 못함"
    z = longs[0]
    assert abs(z["ob_high"] - 100) < 1e-9 and abs(z["ob_low"] - 99) < 1e-9, z
    ok.append("오더블록 탐지: 몸통 구간 99~100 확인")

    # 2) 갭 없으면 제외
    zones2 = s.detect_order_blocks(bullish_setup(with_gap=False))
    assert not [x for x in zones2 if x["direction"] == "long"], "갭 없는데 후보가 나옴"
    ok.append("갭 조건: 갭 없으면 후보 제외 확인")

    # 3) 미터치 = waiting, 꼬리 터치 후 지난 구간 = used 제외
    assert s.classify_zone(z, cs, []) == "waiting"
    touched = list(cs)
    touched.append(candle(999 * 4 * 3600_000, 101, 101.5, 99.9, 101.2))  # 꼬리가 구간 터치
    touched.append(candle(1000 * 4 * 3600_000, 101.2, 102, 100.8, 101.8))
    assert s.classify_zone(z, touched, []) == "used"
    ok.append("미터치 판정: 미터치 waiting, 꼬리 터치한 구간 used 제외 확인")

    # 4) 손익비 3:1 미만 제외 / 이상 통과
    plan = s.plan_trade(z, cs, 105, "waiting")
    # 진입 100, 손절 약 98.9, 익절은 다음 고점 -> 손익비 확인
    if plan:
        assert plan["rr"] >= 3
        ok.append("손익비 통과 케이스: %.2f:1" % plan["rr"])
    far_zone = dict(z, ob_high=104.8, ob_low=104.0)  # 익절까지 거리 짧음
    far_plan = s.plan_trade(far_zone, cs, 105, "waiting")
    assert far_plan is not None and not far_plan["rr_ok"], far_plan
    ok.append("손익비 부족: 숨기지 않고 rr_ok=False로 대기 표시 확인")

    # 5) 계산기: 80,000원 / 환율 1,400 = 57.14 USDT
    usdt = s.calc_usdt(80000, 1400)
    assert round(usdt, 2) == 57.14, usdt
    ok.append("계산기: 80,000원 ÷ 1,400 = %.2f USDT 확인" % usdt)

    # 6) 등급 기준
    grade, score = s.grade_zone(
        {"direction": "long", "displacement_atr": 3.0, "gap_atr": 0.5, "bos_margin_atr": 0.8}, 4.5, "up", 10)
    assert grade == "S" and score == 8, (grade, score)
    ok.append("등급: 8점 만점 S등급 기준 확인")

    # 7) 청산가 근사 (롱 7배)
    liq = s.liquidation_price(100, 7, "long")
    assert 85 < liq < 87, liq
    ok.append("청산가 근사: 진입 100 롱 7배 = %.2f 확인" % liq)


    # 8) 숏 오더블록 탐지: 마지막 양봉 몸통 100~101
    cs_s = bearish_setup(with_gap=True)
    shorts = [x for x in s.detect_order_blocks(cs_s) if x["direction"] == "short"]
    assert shorts, "숏 오더블록을 찾지 못함"
    zs = shorts[0]
    assert abs(zs["ob_low"] - 100) < 1e-9 and abs(zs["ob_high"] - 101) < 1e-9, zs
    ok.append("숏 오더블록 탐지: 마지막 양봉 몸통 구간 100~101 확인")

    # 9) 숏 갭 없으면 제외 / 갭이 두 번째 하락봉에서 생겨도 탐지
    assert not [x for x in s.detect_order_blocks(bearish_setup(with_gap=False))
                if x["direction"] == "short"], "하락 갭 없는데 숏 후보가 나옴"
    assert [x for x in s.detect_order_blocks(bearish_setup(gap_late=True))
            if x["direction"] == "short"], "두 번째 하락봉 갭을 놓침"
    ok.append("숏 갭 조건: 갭 없으면 제외, 두 번째 하락봉 갭도 탐지 확인")

    # 10) 숏 미터치 = waiting, 꼬리 터치한 지난 구간 = used 제외
    assert s.classify_zone(zs, cs_s, []) == "waiting"
    touched_s = list(cs_s)
    touched_s.append(candle(999 * 4 * 3600_000, 99, 100.1, 98.5, 98.8))  # 꼬리가 구간 터치
    touched_s.append(candle(1000 * 4 * 3600_000, 98.8, 99.2, 98, 98.2))
    assert s.classify_zone(zs, touched_s, []) == "used"
    ok.append("숏 미터치 판정: 미터치 waiting, 꼬리 터치한 구간 used 제외 확인")

    # 11) 이미 되돌아온 구간은 제외: 터치 후 1시간봉 마감 확인이 끝난
    #     진행 중 종목도 후보가 아니다 (타이밍 지난 자리)
    trig_s = list(cs_s)
    trig_s.append(candle(999 * 4 * 3600_000, 99, 100.1, 98.5, 99.5))
    assert s.classify_zone(zs, trig_s, []) == "used"
    # 1시간봉 꼬리 터치만 있어도 제외 (형성 완료 이후 봉)
    complete_ms = zs["time"] + 16 * 3600_000
    h1_touch = [candle(complete_ms, 99.5, 100.1, 99.2, 99.8)]
    assert s.classify_zone(zs, cs_s, h1_touch) == "used"
    # 현재가가 이미 구간에 닿았으면 제외, 아직 안 왔으면 waiting
    assert s.classify_zone(z, cs, [], price=100.0) == "used"
    assert s.classify_zone(z, cs, [], price=105.0) == "waiting"
    assert s.classify_zone(zs, cs_s, [], price=100.0) == "used"
    assert s.classify_zone(zs, cs_s, [], price=95.0) == "waiting"
    ok.append("아직 안 온 구간만: 터치/1시간봉 터치/현재가 도달 구간 전부 제외 확인")

    # 12) 지정가 계획: 진입가는 현재가가 아니라 구간 끝(지정가 자리)
    plan_s = s.plan_trade(zs, cs_s, 95, "waiting")
    assert plan_s and plan_s["entry"] == zs["ob_low"] and plan_s["rr"] >= 3, plan_s
    plan_l = s.plan_trade(z, cs, 105, "waiting")
    assert plan_l and plan_l["entry"] == z["ob_high"], plan_l
    far_s = dict(zs, ob_low=95.2, ob_high=96.0, extreme=94.5)
    far_s_plan = s.plan_trade(far_s, cs_s, 95, "waiting")
    assert far_s_plan is not None and not far_s_plan["rr_ok"], far_s_plan
    ok.append("지정가 자리: 진입가=구간 끝, 손익비 부족은 대기 표시 확인")

    # 13) 구간까지 거리 계산 (스캔 경로): 현재가 95, 숏 구간 하단 100 -> +5.26%
    dist = (zs["ob_low"] - 95) / 95 * 100
    assert abs(dist - 5.263) < 0.01, dist
    ok.append("거리 계산: 구간까지 남은 거리 %% 표시 확인")

    # 14) 비트 상승이어도 숏은 숨기지 않고 경고 붙여 대기 후보로 표시
    daily_down = [candle(i * 86400_000, 200 - i * 2, 201 - i * 2, 198 - i * 2, 199 - i * 2)
                  for i in range(40)]
    assert s.daily_direction(daily_down) == "down"
    orig_fetch = s.fetch_klines
    def fake_fetch(symbol, interval, limit=200):
        if interval == "240":
            return bearish_setup(with_gap=True, pad=20)
        if interval == "D":
            return daily_down
        return []
    s.fetch_klines = fake_fetch
    try:
        out_up, _ = s.scan_symbol("TESTUSDT", 95, "up")
        assert out_up and out_up[0]["tier"] == "wait" and out_up[0]["btc_warn"], out_up
        assert "비트 반대 방향" in out_up[0]["wait_reasons"], out_up
        out_down, _ = s.scan_symbol("TESTUSDT", 95, "down")
        assert out_down and out_down[0]["direction"] == "short", out_down
        out_side, _ = s.scan_symbol("TESTUSDT", 95, "sideways")
        assert out_side and out_side[0]["direction"] == "short", out_side
        assert out_side[0]["state"] == "waiting" and abs(out_side[0]["dist_pct"] - 5.26) < 0.01, out_side
        # 현재가가 이미 구간(100~101)에 닿았으면 후보 없음
        out_touched, _ = s.scan_symbol("TESTUSDT", 100.5, "down")
        assert not out_touched, "이미 되돌아온 종목이 후보로 나옴"
    finally:
        s.fetch_klines = orig_fetch
    ok.append("비트 반대 방향: 숨기지 않고 빨간 경고 대기 후보로 표시 확인")

    # 15) 숏 청산가 근사 (숏 7배는 진입가 위)
    liq_s = s.liquidation_price(100, 7, "short")
    assert 113 < liq_s < 115, liq_s
    ok.append("숏 청산가 근사: 진입 100 숏 7배 = %.2f 확인" % liq_s)


    # 16) 형성 봉이 구간 안에 마감하면 가짜 오더블록으로 제외 (WLD 사례 재현)
    wld = base_candles()
    t = len(wld)
    wld.append(candle(t * 4 * 3600_000, 100, 100.3, 98.8, 99)); t += 1  # 음봉 구간 99~100
    wld.append(candle(t * 4 * 3600_000, 99, 100.2, 98.4, 99.5)); t += 1  # 구간 안 마감 + 아래 관통
    wld.append(candle(t * 4 * 3600_000, 99.5, 103, 99.4, 102.8)); t += 1
    wld.append(candle(t * 4 * 3600_000, 103, 105, 101.2, 104.6)); t += 1
    for k in range(6):
        wld.append(candle(t * 4 * 3600_000, 104.5, 105.5, 103.8, 105)); t += 1
    assert not [x for x in s.detect_order_blocks(wld)
                if x["direction"] == "long" and abs(x["ob_high"] - 100) < 1e-9], \
        "형성 중 구간을 관통했는데 후보가 나옴"
    ok.append("가짜 구간 제외: 형성 봉이 구간 안에 마감하면 오더블록 아님 확인")

    # 17) 약한 움직임(1.5ATR 미만)은 제외
    weak = base_candles()
    t = len(weak)
    weak.append(candle(t * 4 * 3600_000, 100, 100.3, 98.8, 99)); t += 1
    weak.append(candle(t * 4 * 3600_000, 99, 100.9, 98.9, 100.8)); t += 1
    weak.append(candle(t * 4 * 3600_000, 101, 101.6, 100.5, 101.4)); t += 1
    weak.append(candle(t * 4 * 3600_000, 101.4, 101.9, 101.1, 101.7)); t += 1
    for k in range(6):
        weak.append(candle(t * 4 * 3600_000, 101.7, 102.2, 101.2, 101.9)); t += 1
    assert not [x for x in s.detect_order_blocks(weak) if x["direction"] == "long"], \
        "약한 움직임인데 후보가 나옴"
    ok.append("강한 움직임 기준: 1.5ATR 미만 이동은 제외 확인")

    # 18) 복사 버튼: 종목명 복사와 분석 복사가 화면 코드에 있음
    assert "종목명 복사" in s.PAGE and "copySymbol" in s.PAGE
    assert "분석 복사" in s.PAGE and "현재 가격" in s.PAGE
    ok.append("복사 기능: 종목명 복사·분석 복사 버튼 존재 확인")

    # 19) 패턴 배지 판정: 하락 깃발 / 박스 횡보 / 유동성 쓸기 / 판정 없음
    def zone_long():
        return {"direction": "long", "formation_end": 0, "atr": 1.0}
    def adj_candles(rows):
        # rows: (고점, 저점, 종가) 목록. 앞에 형성 봉 1개를 둔다.
        out = [candle(0, 100, 100.5, 99.5, 100)]
        for k, (h, l, c) in enumerate(rows):
            out.append(candle((k + 1) * 4 * 3600_000, c, h, l, c))
        return out
    # 하락 깃발: 고점·저점이 같이 내려가는 기울어진 채널
    flag_rows = [(110, 108, 109), (109.5, 107.5, 108.5), (109, 107, 108),
                 (108.5, 106.5, 107.5), (108, 106, 107), (107.5, 105.5, 106.5),
                 (107, 105, 106), (106.5, 104.5, 105.5)]
    p = s.classify_pattern(adj_candles(flag_rows), zone_long())
    assert p and p["key"] == "flag" and p["label"] == "하락 깃발", p
    # 박스 횡보: 고점·저점 평평, 범위 2.0
    box_rows = [(110, 108, 109), (110.1, 108.1, 108.6), (109.9, 107.9, 109.4),
                (110, 108, 108.7), (110.1, 108.1, 109.3), (109.9, 107.9, 108.8),
                (110, 108, 109.2), (110.1, 108.1, 108.9)]
    p = s.classify_pattern(adj_candles(box_rows), zone_long())
    assert p and p["key"] == "box" and p["label"] == "박스 횡보", p
    # 유동성 쓸기: 스윙 저점 105를 꼬리로 찌르고 종가 회복
    sweep_rows = [(110, 107, 109), (109, 106, 107), (108, 105, 106),
                  (107, 105.8, 106.5), (107.5, 106, 107), (107, 104.5, 106.8),
                  (108, 106.5, 107.5), (108.5, 107, 108)]
    p = s.classify_pattern(adj_candles(sweep_rows), zone_long())
    assert p and p["key"] == "sweep" and p["label"] == "유동성 쓸기", p
    # 조정 봉 부족(6개 미만)이면 판정 없음
    assert s.classify_pattern(adj_candles(flag_rows[:4]), zone_long()) is None
    # 숏 상승 깃발: 고점·저점이 같이 올라감
    short_rows = [(92, 90, 91), (92.5, 90.5, 91.5), (93, 91, 92),
                  (93.5, 91.5, 92.5), (94, 92, 93), (94.5, 92.5, 93.5),
                  (95, 93, 94), (95.5, 93.5, 94.5)]
    p = s.classify_pattern(adj_candles(short_rows),
                           {"direction": "short", "formation_end": 0, "atr": 1.0})
    assert p and p["key"] == "flag" and p["label"] == "상승 깃발", p
    ok.append("패턴 배지: 하락 깃발·박스 횡보·유동성 쓸기·숏 상승 깃발 판정, 봉 부족 시 배지 없음 확인")

    # 20) 배지 그림과 복사 글 패턴 이름이 화면 코드에 있음
    assert "patternBadge" in s.PAGE and "조정 패턴" in s.PAGE
    assert "패턴 배지 (참고 표시)" in s.PAGE
    ok.append("패턴 배지 표시: 이름+그림 배지와 설명서 기준 존재 확인")

    # 21) 먼 거리 구간도 표시: 현재가 80, 숏 구간 하단 100 -> 거리 +25%
    def fake_fetch2(symbol, interval, limit=200):
        if interval == "240":
            return bearish_setup(with_gap=True, pad=20)
        if interval == "D":
            return daily_down
        return []
    s.fetch_klines = fake_fetch2
    try:
        out_far, _ = s.scan_symbol("TESTUSDT", 80, "down")
        assert out_far and out_far[0]["dist_pct"] > 10, out_far
        assert "먼 구간" in out_far[0]["wait_reasons"], out_far
        assert out_far[0]["tier"] == "wait", out_far
    finally:
        s.fetch_klines = orig_fetch
    ok.append("먼 거리 구간: 10% 넘어도 숨기지 않고 먼 구간 경고로 표시 확인")

    # 22) 낮은 등급도 B·C로 표시 (숨기지 않음)
    g, sc = s.grade_zone({"direction": "long", "displacement_atr": 1.6,
                          "gap_atr": 0.1, "bos_margin_atr": 0.1}, 2.0, "down", 50)
    assert g in ("B", "C"), (g, sc)
    ok.append("낮은 등급: B·C등급으로 대기 표시 확인 (%s등급 %d/8점)" % (g, sc))

    # 23) 조회 실패 재시도: 두 번 실패 후 성공하면 결과를 받는다
    import urllib.request as _ur
    calls = {"n": 0}
    class FakeResp:
        def __enter__(self): return self
        def __exit__(self, *a): return False
        def read(self): return b'{"ok": 1}'
    orig_urlopen = _ur.urlopen
    def flaky(req, timeout=15):
        calls["n"] += 1
        if calls["n"] < 3:
            raise OSError("일시 실패")
        return FakeResp()
    _ur.urlopen = flaky
    try:
        assert s.http_get_json("https://example.invalid/x", retries=3) == {"ok": 1}
        assert calls["n"] == 3, calls
    finally:
        _ur.urlopen = orig_urlopen
    ok.append("조회 실패 재시도: 2번 실패 후 3번째 성공 확인")

    # 24) 화면에 메인/대기 후보 구분과 경고 표시가 있음
    assert "메인 후보" in s.PAGE and "대기 후보" in s.PAGE
    assert "비트 반대 방향" in s.PAGE and "먼 구간" in s.PAGE
    ok.append("화면 구분: 메인 후보·대기 후보·경고 표시 존재 확인")

    # 25) 익절 목표 표시: 직전 고점/저점 유동성 이름 (표시 전용)
    def mkc(h, l):
        return {"t": 0, "o": (h + l) / 2, "h": h, "l": l, "c": (h + l) / 2}
    hi_candles = [mkc(h, h - 2) for h in (100, 101, 110, 101, 100, 101, 102)]
    price_l, label_l = s.opposite_liquidity_info(
        hi_candles, "long", 90, {"formation_end": 0, "extreme": 105})
    assert price_l == 110 and label_l == "직전 고점 유동성", (price_l, label_l)
    lo_candles = [mkc(l + 2, l) for l in (100, 99, 90, 99, 100, 99, 98)]
    price_s, label_s = s.opposite_liquidity_info(
        lo_candles, "short", 110, {"formation_end": 0, "extreme": 95})
    assert price_s == 90 and label_s == "직전 저점 유동성", (price_s, label_s)
    assert "익절 목표:" in s.PAGE and "target_label" in s.PAGE
    ok.append("익절 목표 표시: 직전 고점/저점 유동성 이름 확인")

    # 26) 스윙 프렉탈 손절 참고선: 3캔들 꼬리 끝, 구간 근처만 (표시 전용)
    zone_f = {"direction": "long", "ob_low": 99, "ob_high": 100, "atr": 2}
    f_candles = [mkc(100, 98), mkc(99, 97), mkc(100, 98)]
    assert s.fractal_stop_reference(f_candles, zone_f) == 97
    zone_fs = {"direction": "short", "ob_low": 100, "ob_high": 101, "atr": 2}
    fs_candles = [mkc(102, 100), mkc(103, 101), mkc(102, 100)]
    assert s.fractal_stop_reference(fs_candles, zone_fs) == 103
    far_candles = [mkc(100, 95), mkc(99, 90), mkc(100, 95)]
    assert s.fractal_stop_reference(far_candles, zone_f) is None
    assert "스윙 프렉탈 손절 참고선" in s.PAGE and "프렉탈 참고" in s.PAGE
    ok.append("프렉탈 참고선: 롱 저점·숏 고점·먼 자리 없음 확인")

    # 27) 표시 추가가 진입/손절/익절 숫자를 바꾸지 않음
    plan_new = s.plan_trade(z, cs, 105, "waiting")
    assert plan_new["entry"] == z["ob_high"], plan_new
    assert plan_new["stop"] < z["ob_low"], plan_new
    assert "target_label" in plan_new and "fractal_ref" in plan_new, plan_new
    ok.append("표시 전용 확인: 진입·손절 기준 그대로, 표시 필드만 추가")

    for line in ok:
        print("PASS", line)
    print("전체 점검 통과 (%d개)" % len(ok))


if __name__ == "__main__":
    main()
