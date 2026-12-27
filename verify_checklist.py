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
pull = segment("function pullbackCard(")
check("2c. 눌림목 카드 미니차트",
      "miniChartDetails(row.chart,row.chart1d" in pull)
struct = segment("function structureCard(")
check("2d. 구조전환 카드 미니차트",
      "miniChartDetails(row.chart,row.chart1d" in struct)
check("2e. EMA20/50/200 + 진입/손절선만",
      "EMA20" in SRC and "EMA50" in SRC and "EMA200" in SRC
      and "{label:'진입'" in SRC and "{label:'손절'" in SRC
      and "mini_chart_data(c4h)" in SRC
      and "mini_chart_data(c1d, bars=60" in SRC,
      "차트 데이터(4h 80봉/일봉 60일)와 EMA·진입/손절선이 있어야 함")

# 3) 오늘의 1등 종목 판정
check("3. 오늘의 1등 종목 판정 카드 (6체크)",
      "오늘의 1등 종목 판정" in SRC and "topPickChecks" in SRC
      and "6체크" in SRC)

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

# 6) 백테스트 글자 복사 (3개 모드 모두)
check("6. 백테스트 결과 글자 복사 (3개 모드)",
      SRC.count("결과 글자 복사") >= 3 and "backtestCopyText" in SRC,
      f"'결과 글자 복사' 버튼 {SRC.count('결과 글자 복사')}개 (3개 이상 필요)")

failed = 0
for name, ok, detail in checks:
    print(("✓ " if ok else "✗ ") + name + ("" if ok else f"  <- {detail}"))
    failed += 0 if ok else 1

if failed:
    print(f"\n빌드 실패: 고정 체크리스트 {failed}개 항목 누락. 배포하지 마세요.")
    sys.exit(1)
print("\n고정 체크리스트 전부 통과.")
