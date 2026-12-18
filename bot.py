#!/usr/bin/env python3
"""
미국 저가주 촉매 감지 텔레그램 봇

핵심 원칙
- 뉴스·SEC 공시에서 촉매가 감지되면 거래량, 가격, Alpaca 데이터 유무,
  워런트·전환사채·증자 같은 위험 요소와 관계없이 알림을 보낸다.
- 거래량과 위험 요소는 제외 조건이 아니라 참고 정보로만 표시한다.
- SEC 8-K는 제목만 보지 않고 공시 본문과 Exhibit 첨부문서까지 읽는다.

실행
  python bot.py                    # 실제 수집·발송
  python bot.py --dry-run          # 발송하지 않고 감지 결과만 로그 출력
  python bot.py --test-telegram    # 텔레그램 테스트 메시지 1건 발송
  python bot.py --self-test        # 네트워크 없이 내부 로직 점검
"""

import argparse
import gzip
import html
import json
import os
import re
import sys
import time
import urllib.error
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET
import zlib
from datetime import datetime, timedelta, timezone
from email.utils import parsedate_to_datetime

# ============================================================
# 환경변수 / 설정
# ============================================================
TELEGRAM_TOKEN = os.environ.get("TELEGRAM_TOKEN", "").strip()
TELEGRAM_CHAT_ID = os.environ.get("TELEGRAM_CHAT_ID", "").strip()
ALPACA_API_KEY = os.environ.get("ALPACA_API_KEY", "").strip()
ALPACA_SECRET_KEY = os.environ.get("ALPACA_SECRET_KEY", "").strip()
SEC_USER_AGENT = os.environ.get(
    "SEC_USER_AGENT",
    "PennyStockCatalystBot contact admin@example.com",
).strip()

# 참고 가격 범위일 뿐, 알림 차단 필터가 아니다.
MIN_PRICE = float(os.environ.get("MIN_PRICE", "0.10"))
MAX_PRICE = float(os.environ.get("MAX_PRICE", "5.00"))

# 오래된 RSS 항목이 첫 실행 때 한꺼번에 발송되는 것을 막는 운영 설정.
# 0으로 설정하면 시간 제한 없이 모두 처리한다.
LOOKBACK_HOURS = float(os.environ.get("LOOKBACK_HOURS", "24"))
# 한 번의 실행에서 보낼 최대 알림 수. 초과분은 seen 처리하지 않아 다음 실행에서 이어서 보낸다.
MAX_ALERTS_PER_RUN = int(os.environ.get("MAX_ALERTS_PER_RUN", "100"))

SEEN_FILE = os.environ.get("SEEN_FILE", "seen.json")
WATCHLIST_FILE = os.environ.get("WATCHLIST_FILE", "watchlist.json")
ALERTS_FILE = os.environ.get("ALERTS_FILE", "alerts.json")

PR_NEWSWIRE_RSS = "https://www.prnewswire.com/rss/news-releases-list.rss"
SEC_8K_ATOM = (
    "https://www.sec.gov/cgi-bin/browse-edgar?action=getcurrent"
    "&type=8-K&company=&dateb=&owner=include&count=100&output=atom"
)
SEC_TICKER_URLS = [
    "https://www.sec.gov/files/company_tickers.json",
    "https://www.sec.gov/files/company_tickers_exchange.json",
]

# ============================================================
# 촉매 규칙: (분류, 표시 문구, 정규식, 강한 촉매 여부)
# ============================================================
CATALYST_RULES = [
    # 임상 / FDA
    ("임상/FDA", "임상시험 결과 발표", r"clinical (trial )?(results|data)|topline (results|data)|trial results", True),
    ("임상/FDA", "긍정적인 임상 결과", r"positive (topline|clinical|trial|phase [1234])|statistically significant", True),
    ("임상/FDA", "주요 평가지표 달성", r"(met|achieved|reached) (its |the )?(primary|key secondary) endpoint|primary endpoint (was )?met", True),
    ("임상/FDA", "임상 1상 관련 발표", r"phase 1\b|phase i\b", False),
    ("임상/FDA", "임상 2상 관련 발표", r"phase 2\b|phase ii\b", False),
    ("임상/FDA", "임상 3상 관련 발표", r"phase 3\b|phase iii\b", True),
    ("임상/FDA", "임상 4상 관련 발표", r"phase 4\b|phase iv\b", False),
    ("임상/FDA", "FDA 승인·허가", r"fda (approval|approved|clears|clearance|grants|authoriz)|approved by the (u\.?s\.? )?fda|510\(k\) clearance", True),
    ("임상/FDA", "FDA 신청 접수·심사", r"fda (accepts|accepted|acceptance)|nda (accepted|acceptance|submitted)|bla (accepted|acceptance|submitted)|pdufa", True),
    ("임상/FDA", "Fast Track 지정", r"fast track designation|granted fast track", True),
    ("임상/FDA", "Breakthrough Therapy 지정", r"breakthrough therapy designation|granted breakthrough", True),
    ("임상/FDA", "Orphan Drug 지정", r"orphan drug designation|granted orphan", True),
    ("임상/FDA", "임상 개시·환자 등록", r"first patient (dosed|enrolled|treated)|enrollment (completed|complete)|patient enrollment|initiates? (a |the )?(phase|clinical)|commences? (a |the )?(phase|clinical)", False),
    ("임상/FDA", "임상 중단 해제", r"clinical hold (lifted|removed)|fda lifts clinical hold", True),

    # 계약 / 수주
    ("계약/수주", "정부·국방 계약", r"(u\.?s\.? )?(government|department of defense|dod|army|navy|air force|nasa) contract|defense contract|military contract", True),
    ("계약/수주", "계약 수주", r"(awarded|wins|won|secures|receives) (a |an |the )?.{0,40}contract|contract award", True),
    ("계약/수주", "대규모 공급·장기 계약", r"(multi-year|long-term|supply|definitive) (contract|agreement)|purchase order|initial order|large order", False),
    ("계약/수주", "신규 고객·프로젝트 선정", r"selected by|new customer|major customer|project award", False),

    # 인수합병 / 투자 / 매각
    ("인수합병/투자", "인수·합병", r"(to acquire|acquisition of|acquires|merger agreement|definitive merger|business combination|all-stock merger)", True),
    ("인수합병/투자", "바이아웃·매각·전략적 대안", r"take-private|buyout|strategic alternatives|sale of the company|exploring a sale|divestiture", True),
    ("인수합병/투자", "전략적 투자", r"strategic investment|major investment|investment from|funding commitment", False),
