#!/usr/bin/env python3
"""
미국 저가주 촉매 감지 텔레그램 봇

핵심 원칙
- Nasdaq·NYSE·NYSE American 상장 종목 중 강한 촉매만 알린다.
- 가격을 확인할 수 있으면 $0.10 이상 $3 미만인 종목만 통과시킨다.
  가격 조회에 실패한 상장 종목은 버리지 않고 가격 확인 불가로 표시한다.
- 거래량과 워런트·전환사채·증자 같은 위험 요소는 제외 조건이 아니라
  수량·행사가·전환가·잠재 희석 물량까지 계산해 짧게 표시한다.
- SEC 8-K/6-K는 제목만 보지 않고 공시 본문과 Exhibit 첨부문서까지 읽는다.

실행
  python bot.py                    # 실제 수집·발송
  python bot.py --watch            # 1사이클만 수집 (외부 스케줄러가 2분마다 호출)
  python bot.py --dry-run          # 발송하지 않고 감지 결과만 로그 출력
  python bot.py --test-telegram    # 텔레그램 테스트 메시지 1건 발송
  python bot.py --self-test        # 네트워크 없이 내부 로직 점검
"""

import argparse
import concurrent.futures
import gzip
import html
import io
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import threading
import time
import urllib.error
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET
import zlib
from datetime import datetime, timedelta, timezone
from email.utils import parsedate_to_datetime
from zoneinfo import ZoneInfo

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

# 가격을 확인할 수 있을 때 적용하는 필터다. 상한은 $3 '미만'이다.
MIN_PRICE = float(os.environ.get("MIN_PRICE", "0.10"))
MAX_PRICE = float(os.environ.get("MAX_PRICE", "3.00"))
STRONG_ONLY = os.environ.get("STRONG_ONLY", "true").lower() not in ("0", "false", "no")

# 오래된 RSS 항목이 첫 실행 때 한꺼번에 발송되는 것을 막는 운영 설정.
# 0으로 설정하면 시간 제한 없이 모두 처리한다.
LOOKBACK_HOURS = float(os.environ.get("LOOKBACK_HOURS", "24"))
# 한 번의 실행에서 보낼 최대 알림 수. 초과분은 seen 처리하지 않아 다음 실행에서 이어서 보낸다.
MAX_ALERTS_PER_RUN = int(os.environ.get("MAX_ALERTS_PER_RUN", "100"))

SEEN_FILE = os.environ.get("SEEN_FILE", "seen.json")
WATCHLIST_FILE = os.environ.get("WATCHLIST_FILE", "watchlist.json")
ALERTS_FILE = os.environ.get("ALERTS_FILE", "alerts.json")

PR_NEWSWIRE_RSS = "https://www.prnewswire.com/rss/news-releases-list.rss"
GLOBENEWSWIRE_RSS = (
    "https://www.globenewswire.com/RssFeed/orgclass/1/feedTitle/"
    "GlobeNewswire%20-%20News%20About%20Public%20Companies"
)
GLOBENEWSWIRE_EARNINGS_RSS = "https://www.globenewswire.com/RssFeed/subjectcode/13/feedTitle/GlobeNewswire%20-%20Earnings"
GLOBENEWSWIRE_MA_RSS = "https://www.globenewswire.com/RssFeed/subjectcode/27/feedTitle/GlobeNewswire%20-%20Mergers%20and%20Acquisitions"
BUSINESS_WIRE_RSS = "https://feed.businesswire.com/rss/home/?rss=G1QFDERJXkJcFVJYWQ=="
NEWSWIRE_RSS = "https://www.newswire.com/newsroom/rss"
NASDAQ_HALTS_RSS = "https://www.nasdaqtrader.com/rss.aspx?feed=tradehalts"
PDUFA_EVENTS_API = "https://www.pdufa.bio/api/v1/events"
SHORT_INTEREST_API = "https://api.quotelinks.com/v1/short/{ticker}"
# 원화 병기용 환율. 무료 공개 API이며 실패하면 원화 표시만 생략한다.
FX_API_URL = os.environ.get("FX_API_URL", "https://open.er-api.com/v6/latest/USD")

def _sec_atom(form_type, count=100):
    return (
        "https://www.sec.gov/cgi-bin/browse-edgar?action=getcurrent"
        f"&type={urllib.parse.quote(form_type)}&company=&dateb=&owner=include"
        f"&count={count}&output=atom"
    )

SEC_8K_ATOM = _sec_atom("8-K")
SEC_6K_ATOM = _sec_atom("6-K")
SEC_FORM4_ATOM = _sec_atom("4")
SEC_13D_ATOM = _sec_atom("SC 13D")

# (주소, 출처 표시, 한 번에 처리할 최신 항목 수)
PRESS_RELEASE_FEEDS = [
    (PR_NEWSWIRE_RSS, "PR Newswire", 200),
    # GlobeNewswire는 2026-12-25 Haram 지시로 수집하지 않는다.
    # 반복 HTTP 403 차단 때문에 피드 목록에서 제외했다.
    (BUSINESS_WIRE_RSS, "Business Wire", 300),
    (NEWSWIRE_RSS, "ACCESS Newswire", 200),
]
SEC_CATALYST_FEEDS = [
    (SEC_8K_ATOM, "SEC 공시 (8-K)", 100),
    (SEC_6K_ATOM, "SEC 공시 (6-K)", 100),
]
# GlobeNewswire는 차단 방지를 뉴스 속도보다 우선한다.
# 요청 총량은 시간당 12회로 기존(피드 3개 x 15분 간격)과 같게 유지하되,
# 상장사 전체 피드는 7.5분 간격으로 더 자주 보고 실적·M&A 부분집합 피드는
# 30분 간격으로 깊이를 메운다. 어떤 피드든 직전 요청과 최소 2분은 띄운다.
# 403/429가 나오면 최소 1시간 쉬고 반복될수록 쿨다운을 늘린다.
GNW_PUBLIC_INTERVAL_SECONDS = int(os.environ.get("GNW_PUBLIC_INTERVAL_SECONDS", "450"))
GNW_SUBSET_INTERVAL_SECONDS = int(os.environ.get("GNW_SUBSET_INTERVAL_SECONDS", "1800"))
GNW_GLOBAL_GAP_SECONDS = int(os.environ.get("GNW_GLOBAL_GAP_SECONDS", "120"))
GNW_COOLDOWN_BASE_SECONDS = int(os.environ.get("GNW_COOLDOWN_BASE_SECONDS", "3600"))
GNW_COOLDOWN_MAX_SECONDS = int(os.environ.get("GNW_COOLDOWN_MAX_SECONDS", "21600"))
# 그 외 소스도 403/429면 그 소스만 쉬고 나머지는 계속 수집한다.
SOURCE_COOLDOWN_BASE_SECONDS = int(os.environ.get("SOURCE_COOLDOWN_BASE_SECONDS", "900"))
SOURCE_COOLDOWN_MAX_SECONDS = int(os.environ.get("SOURCE_COOLDOWN_MAX_SECONDS", "7200"))
# 원문 본문 수집 서킷 브레이커: 본문이 403/429로 막히면 그 소스의
# 본문 수집만 쉬고 피드 수집과 다른 소스는 그대로 계속한다.
# 기본 30분은 원문 재시도 간격(30분)과 맞춰, 보류 항목이 다시
# 돌아올 때쯤 서킷이 풀리게 한다. 반복되면 2배씩, 최대 2시간.
BODY_COOLDOWN_BASE_SECONDS = int(os.environ.get("BODY_COOLDOWN_BASE_SECONDS", "1800"))
BODY_COOLDOWN_MAX_SECONDS = int(os.environ.get("BODY_COOLDOWN_MAX_SECONDS", "7200"))
# Yahoo Finance 티커별 헤드라인 RSS. 전체 시장 발견용이 아니라
# 강한 촉매 후보의 교차 확인용으로만, 후보당 1회·10분 캐시로 쓴다.
YAHOO_HEADLINE_RSS = ("https://feeds.finance.yahoo.com/rss/2.0/headline"
                      "?s={ticker}&region=US&lang=en-US")
YAHOO_CACHE_SECONDS = int(os.environ.get("YAHOO_CACHE_SECONDS", "600"))
INSIDER_MIN_BUY_USD = float(os.environ.get("INSIDER_MIN_BUY_USD", "25000"))
SCHEDULED_PRICE_LOOKUP_LIMIT = int(os.environ.get("SCHEDULED_PRICE_LOOKUP_LIMIT", "40"))
# 외부 스케줄러가 2분마다 호출하므로 한 실행은 1사이클만 돈다.
# 예전 기본값 240초는 2사이클+대기로 실행이 4~5분이 돼 다음 호출이
# 대기하다 취소됐고, 실제 간격이 약 6분으로 벌어졌다(2026-12-23 점검).
WATCH_SECONDS = int(os.environ.get("WATCH_SECONDS", "0"))
WATCH_INTERVAL_SECONDS = int(os.environ.get("WATCH_INTERVAL_SECONDS", "45"))
# 거래소 정보가 있는 파일을 먼저 읽어 OTC·비상장 종목을 제외한다.
SEC_TICKER_URLS = [
    "https://www.sec.gov/files/company_tickers_exchange.json",
    "https://www.sec.gov/files/company_tickers.json",
]
ALLOWED_EXCHANGES = {
    x.strip().lower()
    for x in os.environ.get("ALLOWED_EXCHANGES", "Nasdaq,NYSE,NYSE American,AMEX").split(",")
    if x.strip()
}
# 가격을 확인할 수 있을 때만 $0.10 이상 $3 미만을 적용한다. 가격 조회 실패 종목은 버리지 않는다.
PRICE_FILTER_ENABLED = os.environ.get("PRICE_FILTER_ENABLED", "true").lower() not in ("0", "false", "no")

# ============================================================
# 촉매 규칙: (분류, 표시 문구, 정규식, 강한 촉매 여부)
# ============================================================
CATALYST_RULES = [
    # 임상 / FDA
    ("임상/FDA", "임상시험 결과 발표", r"clinical (trial )?(results|data)|trial results", False),
    ("임상/FDA", "주요 임상 결과 발표", r"(positive|encouraging|promising) topline (results|data)|topline (results|data).{0,80}(positive|met|achieved|statistically significant)", True),
    ("임상/FDA", "긍정적인 임상 결과", r"positive (topline|clinical|trial|phase [1234])|statistically significant", True),
    ("임상/FDA", "주요 평가지표 달성", r"(met|achieved|reached) (its |the )?(primary|key secondary) endpoint|primary endpoint (was )?met", True),
    ("임상/FDA", "임상 1상 관련 발표", r"phase 1\b|phase i\b", False),
    ("임상/FDA", "임상 2상 관련 발표", r"phase 2\b|phase ii\b", False),
    ("임상/FDA", "임상 3상 관련 발표", r"phase 3\b|phase iii\b", False),
    ("임상/FDA", "임상 4상 관련 발표", r"phase 4\b|phase iv\b", False),
    ("임상/FDA", "FDA 승인·허가", r"fda (approval|approved|clears|clearance|grants|authoriz)|approved by the (u\.?s\.? )?fda|510\(k\) clearance", True),
    ("임상/FDA", "FDA 신청 접수·심사", r"fda (accepts|accepted|acceptance)|nda (accepted|acceptance|submitted)|bla (accepted|acceptance|submitted)|pdufa", True),
    ("임상/FDA", "Fast Track 지정", r"(granted|received|obtains?|awarded).{0,60}fast track|fast track designation (was |has been )?(granted|received|awarded)|announces? (the )?(receipt|grant) of.{0,40}fast track|fda grants? fast track", True),
    ("임상/FDA", "Breakthrough Therapy 지정", r"(granted|received|obtains?|awarded).{0,60}breakthrough therapy|breakthrough therapy designation (was |has been )?(granted|received|awarded)|fda grants? breakthrough", True),
    ("임상/FDA", "Orphan Drug 지정", r"(granted|received|obtains?|awarded).{0,60}orphan drug|orphan drug designation (was |has been )?(granted|received|awarded)|fda grants? orphan", True),
    ("임상/FDA", "임상 개시·환자 등록", r"first patient (dosed|enrolled|treated)|enrollment (completed|complete)|patient enrollment|initiates? (a |the )?(phase|clinical)|commences? (a |the )?(phase|clinical)", False),
    ("임상/FDA", "임상 중단 해제", r"clinical hold (lifted|removed)|fda lifts clinical hold", True),

    # 계약 / 수주
    ("계약/수주", "정부·국방 계약 수주", r"(awarded|receives?|secures?|wins?|selected for).{0,90}(u\.?s\.? )?(government|department of defense|dod|army|navy|air force|nasa).{0,50}contract|(u\.?s\.? )?(government|department of defense|dod|army|navy|air force|nasa).{0,50}(awards?|contract award)", True),
    ("계약/수주", "계약 수주", r"(awarded|wins|won|secures|receives) (a |an |the )?.{0,40}contract|contract award", True),
    ("계약/수주", "대규모 공급·장기 계약", r"(multi-year|long-term|supply|definitive) (contract|agreement)|purchase order|initial order|large order", False),
    ("계약/수주", "신규 고객·프로젝트 선정", r"selected by|new customer|major customer|project award", False),

    # 인수합병 / 투자 / 매각
    ("인수합병/투자", "인수·합병 확정 발표", r"(entered into|announces?|signs?|executed|completed|closed).{0,80}definitive (merger|acquisition|business combination) agreement|definitive (merger|acquisition) agreement.{0,80}(entered into|announces?|signs?|executed)|agrees? to acquire|to be acquired by|completed (the )?merger|merger (was |has been )?completed|closed (the )?acquisition", True),
    ("인수합병/투자", "바이아웃·매각 검토 발표", r"(announces?|initiates?|exploring|explore|review of).{0,60}(strategic alternatives|sale of the company|take-private|buyout)|take-private proposal|buyout proposal", True),
    ("인수합병/투자", "전략적 투자", r"strategic investment|major investment|investment from|funding commitment", False),

    # AI / 기술 / 제품
    ("AI/기술", "AI 기술·플랫폼 발표", r"(launches|announces|unveils|introduces|deploys).{0,60}(artificial intelligence|ai platform|ai technology|ai solution|generative ai)", False),
    ("AI/기술", "반도체·로봇·양자·데이터센터", r"(launches|announces|unveils|introduces|deploys|commercializes).{0,60}(semiconductor|ai chip|robot|quantum|data center)", False),
    ("AI/기술", "상업 생산·첫 상업 매출", r"(begins?|commences?|starts?).{0,40}(commercial production|mass production|commercial sales)|first commercial (sale|sales|shipment|shipments)|commercial production (begins|commences|starts)", True),
    ("AI/기술", "특허 취득", r"patent (granted|issued|allowed)|granted a patent|patent award", False),

    # 에너지 / 자원 / 우주
    ("에너지/자원/우주", "자원 발견·고품위 시추 결과", r"(gold|lithium|uranium|rare earth|copper|oil|gas|mineral) discovery|discovery of .{0,50}(gold|lithium|uranium|rare earth|copper|mineral)|high-grade (gold|lithium|uranium|copper|mineral)|drill(ing)? (results|intercepts?).{0,80}high-grade", True),
    ("에너지/자원/우주", "자원량 발표", r"resource estimate|mineral resource|indicated resource|inferred resource|reserve estimate", False),
    ("에너지/자원/우주", "우주·위성 계약", r"satellite contract|space contract|launch contract|nasa award", True),
    ("에너지/자원/우주", "리튬·우라늄·희토류 사업 발표", r"(lithium|uranium|rare earth).{0,50}(project|acquisition|agreement|production|discovery|resource)", False),

    # 파트너십 / 라이선스
    ("파트너십/라이선스", "전략적 파트너십", r"strategic partnership|strategic collaboration|joint venture|collaboration agreement", False),
    ("파트너십/라이선스", "독점 라이선스·글로벌 권리 계약", r"(?<!non-)(?<!non)exclusive (license|licensing|rights|distribution)|global (license|licensing|rights)|worldwide (license|licensing|rights)", True),
    ("파트너십/라이선스", "라이선스 계약", r"licensing agreement|license agreement|distribution agreement", False),
    ("파트너십/라이선스", "글로벌 협력·공동 사업", r"global partnership|co-development|research collaboration|commercialization agreement", False),

    # 실적 / 사업
    ("실적/사업", "역대 최고 매출·실적", r"record (revenue|sales|earnings|net income)", True),
    ("실적/사업", "매출 증가·실적 개선", r"revenue (growth|increased|increase)|sales growth|raises guidance|raised guidance|raises outlook|improved profitability", False),
    ("실적/사업", "흑자 전환", r"turned profitable|achieves profitability|positive net income|first profitable", True),
    ("실적/사업", "신규 사업·상업 생산", r"new business|enters? (the )?.{0,30}market|commercial production|begins? commercial", False),
    ("실적/사업", "정부 보조금·지원금", r"government grant|federal grant|grant award|government funding|subsidy award", False),
    ("실적/사업", "대규모 자금 조달·투자 유치", r"secures? .{0,30}(financing|funding|investment)|closes? .{0,30}(financing|funding)", False),

    # 상장폐지 전후·거래재개·재상장 (Haram 핵심 관심 구간)
    ("상장/거래재개", "상장유지 기준 회복", r"regained compliance|regains compliance|back in compliance|returned to compliance|now in compliance with (the )?(nasdaq|nyse)[^.]{0,40}listing|compliance (was )?regained", True),
    ("상장/거래재개", "상장폐지 결정 철회·상장 유지", r"delisting determination (was |has been )?(withdrawn|rescinded|reversed|overturned)|withdraw(s|n)? (the )?delisting (determination|decision|notice)|decision to delist[^.]{0,40}(withdrawn|rescinded|reversed)|will remain listed|remain(s|ed)? listed on (nasdaq|nyse)|continue(d|s)? (its )?listing|listing will continue|will not be delisted|not be delisted", True),
    ("상장/거래재개", "상장폐지 유예·연장 승인", r"extension (was )?(granted|approved)[^.]{0,80}(compliance|listing|delisting)|granted an extension[^.]{0,80}(regain compliance|listing|compliance)|additional (time|period)[^.]{0,60}regain compliance|compliance period (was )?extended|extension of time to regain compliance|extended[^.]{0,40}compliance (period|deadline)", True),
    ("상장/거래재개", "항소·심리 결과 상장 유지", r"appeal[^.]{0,80}(granted|successful|upheld)|hearing panel[^.]{0,80}(continue listing|remain listed|listing continued|continued listing)|panel (decision|determination)[^.]{0,80}(continue listing|remain listed|listing)", True),
    ("상장/거래재개", "거래 재개", r"trading in (its|the company'?s|the) (common stock|shares|ads|american depositary shares)[^.]{0,60}(will resume|resumes|resumed|has resumed)|trading (has |was )?resumed|trading resumes|resume[sd]? trading (in|on)|trading halt (was |has been )?lifted|halt (was |has been )?lifted|resumption of trading in (its|the company'?s) (common stock|shares|ads)", True),
    ("상장/거래재개", "재상장·상위 거래소 이전", r"re-?listing|uplist(ing|ed|s)?( to (nasdaq|nyse))?|approved for listing on (the )?(nasdaq|nyse)|listing approved[^.]{0,40}(nasdaq|nyse)|listed on (nasdaq|nyse)[^.]{0,40}(again|following (the )?delisting)", True),
    ("상장/거래재개", "SEC 거래정지 종료", r"(sec )?trading suspension (was |has been )?(lifted|ended|terminated|expired)|suspension of trading (was )?(lifted|ended|terminated)", True),

    # 부정적·희석 공시도 숨기지 않고 알린다.
    ("부정/희석 공시", "공모·유상증자 발표", r"public offering|registered direct offering|underwritten offering|private placement|offering of (common stock|shares)", False),
    ("부정/희석 공시", "역분할 발표", r"reverse stock split|reverse split", False),
    ("부정/희석 공시", "상장 유지 위험", r"deficiency notice|minimum bid price|delisting|nasdaq.{0,40}non-compliance|listing compliance", False),
    ("부정/희석 공시", "Going Concern·채무불이행", r"going concern|event of default|debt default|bankruptcy|chapter 11", False),
    ("부정/희석 공시", "임상 실패·임상 중단", r"failed to meet|did not meet|missed (its |the )?primary endpoint|clinical hold|trial discontinued|study terminated", False),
    ("부정/희석 공시", "합병·계약 해지", r"merger agreement terminated|terminates? (the )?(merger|acquisition) agreement|contract termination", False),
]

LISTING_LABELS = {
    "상장유지 기준 회복", "상장폐지 결정 철회·상장 유지", "상장폐지 유예·연장 승인",
    "항소·심리 결과 상장 유지", "거래 재개", "재상장·상위 거래소 이전", "SEC 거래정지 종료",
}

NEGATIVE_LABELS = {
    "공모·유상증자 발표", "역분할 발표", "상장 유지 위험",
    "Going Concern·채무불이행", "임상 실패·임상 중단", "합병·계약 해지",
}


# ============================================================
# 공통 유틸
# ============================================================
def log(prefix, *args):
    stamp = datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    print(f"{stamp} [{prefix}]", *args, flush=True)


def load_json(path, default):
    try:
        with open(path, "r", encoding="utf-8") as f:
            data = json.load(f)
        return data
    except FileNotFoundError:
        return default
    except Exception as e:
        log("상태 파일 읽기 실패", path, repr(e))
        return default


def save_json(path, data):
    tmp = path + ".tmp"
    with open(tmp, "w", encoding="utf-8") as f:
        json.dump(data, f, ensure_ascii=False, indent=2, sort_keys=True)
        f.write("\n")
    os.replace(tmp, path)


def decode_bytes(raw, content_encoding="", content_type=""):
    """gzip/deflate 응답을 해제하고 문자셋을 추정해 문자열로 바꾼다."""
    if raw[:2] == b"\x1f\x8b" or "gzip" in (content_encoding or "").lower():
        raw = gzip.decompress(raw)
    elif "deflate" in (content_encoding or "").lower():
        try:
            raw = zlib.decompress(raw)
        except zlib.error:
            raw = zlib.decompress(raw, -zlib.MAX_WBITS)
    charset = "utf-8"
    m = re.search(r"charset=([A-Za-z0-9._-]+)", content_type or "", re.I)
    if m:
        charset = m.group(1)
    try:
        return raw.decode(charset, errors="replace")
    except LookupError:
        return raw.decode("utf-8", errors="replace")


def fetch_text(url, headers=None, timeout=25, retries=3,
               retry_http_codes=(408, 429, 500, 502, 503, 504)):
    """HTTP GET. gzip 자동 해제, 일시적 오류 재시도."""
    req_headers = {
        "User-Agent": SEC_USER_AGENT,
        "Accept": "*/*",
        "Accept-Encoding": "gzip, deflate",
    }
    if headers:
        req_headers.update(headers)
    last_error = None
    for attempt in range(1, retries + 1):
        req = urllib.request.Request(url, headers=req_headers, method="GET")
        try:
            with urllib.request.urlopen(req, timeout=timeout) as resp:
                raw = resp.read()
                return decode_bytes(
                    raw,
                    resp.headers.get("Content-Encoding", ""),
                    resp.headers.get("Content-Type", ""),
                )
        except urllib.error.HTTPError as e:
            last_error = e
            if e.code not in retry_http_codes or attempt == retries:
                raise
            retry_after = e.headers.get("Retry-After", "") if e.headers else ""
            wait = min(float(retry_after), 30) if retry_after.isdigit() else attempt * 2
            log("수집 재시도", url, f"HTTP {e.code}", f"{wait:.0f}초 대기")
            time.sleep(wait)
        except Exception as e:
            last_error = e
            if attempt == retries:
                raise
            time.sleep(attempt * 2)
    raise RuntimeError(f"fetch failed: {url}: {last_error!r}")


def clean_text(value):
    value = value or ""
    value = re.sub(r"<(script|style|nav|header|footer)[^>]*>.*?</\1>", " ", value, flags=re.I | re.S)
    value = re.sub(r"<br\s*/?>", "\n", value, flags=re.I)
    value = re.sub(r"</(p|div|tr|li|h[1-6])>", "\n", value, flags=re.I)
    value = re.sub(r"<[^>]+>", " ", value)
    value = html.unescape(value)
    value = re.sub(r"[ \t]+", " ", value)
    value = re.sub(r"\n\s*\n+", "\n", value)
    return value.strip()


def parse_datetime(value):
    if not value:
        return None
    value = value.strip()
    try:
        dt = parsedate_to_datetime(value)
        if dt is not None:
            return dt if dt.tzinfo else dt.replace(tzinfo=timezone.utc)
    except Exception:
        pass
    try:
        dt = datetime.fromisoformat(value.replace("Z", "+00:00"))
        return dt if dt.tzinfo else dt.replace(tzinfo=timezone.utc)
    except Exception:
        return None

# ============================================================
# Telegram: GET 없이 POST 한 번만 보낸다.
# ============================================================
def send_telegram(message, buttons=None, reply_to_message_id=None):
    if not TELEGRAM_TOKEN or not TELEGRAM_CHAT_ID:
        raise RuntimeError("TELEGRAM_TOKEN 또는 TELEGRAM_CHAT_ID 환경변수가 없습니다.")
    url = f"https://api.telegram.org/bot{TELEGRAM_TOKEN}/sendMessage"
    body = {
        "chat_id": TELEGRAM_CHAT_ID,
        "text": message[:4096],
        "parse_mode": "HTML",
        "disable_web_page_preview": True,
    }
    if buttons:
        body["reply_markup"] = {"inline_keyboard": [buttons]}
    if reply_to_message_id:
        body["reply_to_message_id"] = reply_to_message_id
    payload = json.dumps(body).encode("utf-8")
    req = urllib.request.Request(
        url,
        data=payload,
        headers={"Content-Type": "application/json"},
        method="POST",
    )
    try:
        with urllib.request.urlopen(req, timeout=25) as resp:
            result = json.loads(decode_bytes(
                resp.read(),
                resp.headers.get("Content-Encoding", ""),
                resp.headers.get("Content-Type", ""),
            ))
    except urllib.error.HTTPError as e:
        body = decode_bytes(e.read(), e.headers.get("Content-Encoding", "") if e.headers else "")
        raise RuntimeError(f"Telegram HTTP {e.code}: {body[:500]}") from e
    if not result.get("ok"):
        raise RuntimeError(f"Telegram API error: {result}")
    return result


# ============================================================
# SEC 티커/CIK 목록
# company_tickers.json: cik_str / ticker / title
# company_tickers_exchange.json: fields + data(cik / name / ticker / exchange)
# ============================================================
def parse_sec_tickers(raw):
    by_ticker, by_cik = {}, {}

    def add(ticker, name, cik, exchange=""):
        ticker = str(ticker or "").upper().strip()
        name = str(name or "").strip()
        cik = str(cik or "").strip().lstrip("0")
        if not ticker or not re.fullmatch(r"[A-Z][A-Z0-9.\-]{0,9}", ticker):
            return
        # 같은 티커가 여러 번 나오면 이름이 있는 항목을 우선한다.
        exchange = str(exchange or "").strip()
        if ticker not in by_ticker or (exchange and not by_ticker[ticker].get("exchange")):
            by_ticker[ticker] = {"name": name, "cik": cik, "exchange": exchange}
        if cik:
            by_cik.setdefault(cik, []).append(ticker)

    if isinstance(raw, dict) and "fields" in raw and "data" in raw:
        fields = [str(f).lower() for f in raw["fields"]]
        for row in raw["data"]:
            item = dict(zip(fields, row))
            add(item.get("ticker"), item.get("name") or item.get("title"), item.get("cik") or item.get("cik_str"), item.get("exchange"))
    elif isinstance(raw, dict):
        for row in raw.values():
            if isinstance(row, dict):
                add(row.get("ticker"), row.get("title") or row.get("name"),
                    row.get("cik_str") or row.get("cik"), row.get("exchange"))
    elif isinstance(raw, list):
        for row in raw:
            if isinstance(row, dict):
                add(row.get("ticker"), row.get("title") or row.get("name"),
                    row.get("cik_str") or row.get("cik"), row.get("exchange"))
    return by_ticker, by_cik


_SEC_TICKER_CACHE = None


def load_sec_tickers():
    global _SEC_TICKER_CACHE
    if _SEC_TICKER_CACHE is not None:
        return _SEC_TICKER_CACHE
    for url in SEC_TICKER_URLS:
        try:
            raw = json.loads(fetch_text(url, headers={"Accept": "application/json"}, timeout=30))
            by_ticker, by_cik = parse_sec_tickers(raw)
            if by_ticker:
                log("SEC 티커 로드", len(by_ticker), "개")
                _SEC_TICKER_CACHE = (by_ticker, by_cik)
                return _SEC_TICKER_CACHE
        except Exception as e:
            log("수집 실패", "SEC 티커 목록", url, repr(e))
    return {}, {}


_COMPANY_SUFFIXES = {
    "INC", "INCORPORATED", "CORP", "CORPORATION", "CO", "COMPANY", "LTD",
    "LIMITED", "LLC", "PLC", "HOLDINGS", "HOLDING", "GROUP", "THE",
}


def normalize_company(name):
    words = re.findall(r"[A-Z0-9]+", (name or "").upper())
    while words and words[-1] in _COMPANY_SUFFIXES:
        words.pop()
    if words and words[0] == "THE":
        words.pop(0)
    return " ".join(words)


# ============================================================
# 한글 종목명 표기 (2026-12-28 Haram 승인)
# 표기 형식: 한글명(티커). 예: 가이아(GAIA)
# 1) 자주 나오는 종목은 수동 사전으로 고정한다.
# 2) 사전에 없으면 영문 회사명을 규칙 기반으로 음차한다.
# 3) 음차가 애매하면(숫자·약어 위주 등) 영문명(티커)로 폴백한다.
# 음차는 완벽하지 않다. 토스 등 실제 한글 종목명과 다를 수 있다.
# ============================================================
KOREAN_TICKER_NAMES = {
    "GAIA": "가이아",
    "NTZ": "나투치",
    "EDTK": "스킬풀 크래프트맨 에듀케이션 테크놀로지",
    "INTS": "인텐시티 테라퓨틱스",
    "CRWS": "크라운 크래프츠",
    "AGMH": "에이지엠에이치",
    "IPDN": "아이피디엔",
    "ELUT": "이엘유티",
    "ALT": "에이엘티",
    "SDOT": "에스디엇",
    "XRTX": "엑스알티엑스",
    "ADGM": "에이디지엠",
    "IBG": "아이비지",
    "BBLG": "비비엘지",
    "FEMY": "페미",
    "BIRD": "버드",
    "BCYC": "비씨와이씨",
    "BGMS": "비지엠에스",
    "AWX": "아발론홀딩스",
    "IPM": "아이피엠",
    "RCT": "알씨티",
    "NAAS": "나스",
    "RCAT": "레드캣",
    "GPRO": "고프로",
    "MTEK": "엠텍",
    "PLBY": "플레이보이",
    "ACIU": "에이씨이뮨",
    "ANNA": "아나",
    "LGHL": "라이온그룹홀딩",
    "AAPL": "애플",
    "MSFT": "마이크로소프트",
    "NVDA": "엔비디아",
    "TSLA": "테슬라",
    "AMZN": "아마존",
    "META": "메타",
    "GOOGL": "알파벳",
    "GOOG": "알파벳",
    "NFLX": "넷플릭스",
    "AMD": "에이엠디",
    "INTC": "인텔",
    "MU": "마이크론",
    "PLTR": "팔란티어",
    "COIN": "코인베이스",
    "MSTR": "스트래티지",
    "SMCI": "슈퍼마이크로컴퓨터",
    "ARM": "암홀딩스",
    "AVGO": "브로드컴",
    "CRM": "세일즈포스",
    "ORCL": "오라클",
    "ADBE": "어도비",
    "PYPL": "페이팔",
    "UBER": "우버",
    "ABNB": "에어비앤비",
    "SHOP": "쇼피파이",
    "SQ": "블록",
    "XYZ": "블록",
    "HOOD": "로빈후드",
    "SOFI": "소파이",
    "RIVN": "리비안",
    "LCID": "루시드",
    "NIO": "니오",
    "XPEV": "샤오펑",
    "LI": "리오토",
    "BABA": "알리바바",
    "PDD": "핀둬둬",
    "JD": "징둥닷컴",
    "BIDU": "바이두",
    "TSM": "대만반도체",
    "ASML": "에이에스엠엘",
    "MRNA": "모더나",
    "BNTX": "바이오엔테크",
    "NVAX": "노바백스",
    "SAVA": "카사바사이언스",
    "OCGN": "오큐젠",
    "SNDL": "선다이얼그로워스",
    "TLRY": "틸레이",
    "CGC": "캐노피그로스",
    "ACB": "오로라캐나비스",
    "FFIE": "패러데이퓨처",
    "MULN": "뮬런오토모티브",
    "NKLA": "니콜라",
    "GOEV": "카누",
    "WKHS": "워크호스",
    "BLNK": "블링크차징",
    "CHPT": "차지포인트",
    "PLUG": "플러그파워",
    "FCEL": "퓨얼셀에너지",
    "BE": "블룸에너지",
    "RUN": "선런",
    "ENPH": "인페이즈에너지",
    "SEDG": "솔라엣지",
    "SPWR": "선파워",
    "MAXN": "맥시온솔라",
    "CSIQ": "캐나디안솔라",
    "JKS": "징코솔라",
    "DQ": "다코뉴에너지",
    "SOL": "에머렌",
    "ARRY": "어레이테크놀로지스",
    "SHLS": "숄스테크놀로지스",
    "NOVA": "선노바에너지",
    "FLNC": "플루언스에너지",
    "STEM": "스템",
    "EOSE": "이오스에너지",
    "AMPX": "앰프리우스테크놀로지스",
    "ENVX": "엔빅스",
    "SLDP": "솔리드파워",
    "QS": "퀀텀스케이프",
    "MVST": "마이크로바스트",
    "FREY": "프레이르배터리",
    "ABAT": "아메리칸배터리테크놀로지",
    "LICY": "리사이클",
    "GEVO": "지보",
    "AMTX": "아메티스",
    "CLNE": "클린에너지퓨얼스",
    "HYZN": "하이즌모터스",
    "HYLN": "하일리온",
    "XOS": "엑소스",
    "REE": "리 오토모티브",
    "INDI": "인디세미컨덕터",
    "LAZR": "루미나",
    "VLDR": "벨로다인",
    "OUST": "오스터",
    "INVZ": "이노비즈테크놀로지스",
    "MVIS": "마이크로비전",
    "LIDR": "에이아이",
    "AEVA": "아에바테크놀로지스",
    "CPTN": "셉턴",
    "HIMS": "힘스앤허스헬스",
    "TDOC": "텔라닥헬스",
    "AMWL": "아메리칸웰",
    "GDRX": "굿알엑스",
    "DOCS": "도씨미티",
    "OSCR": "오스카헬스",
    "CLOV": "클로버헬스",
    "ALHC": "얼라인먼트헬스케어",
    "RXRX": "리커전파마슈티컬스",
    "BEAM": "빔테라퓨틱스",
    "CRSP": "크리스퍼테라퓨틱스",
    "EDIT": "에디타스메디슨",
    "NTLA": "인텔리아테라퓨틱스",
    "VERV": "버브테라퓨틱스",
    "PRME": "프라임메디슨",
    "FATE": "페이트테라퓨틱스",
    "ALLO": "알로젠테라퓨틱스",
    "CRBU": "카리부바이오사이언시스",
    "SANA": "사나바이오테크놀로지",
    "DNA": "징코바이오웍스",
    "TWST": "트위스트바이오사이언스",
    "PACB": "퍼시픽바이오사이언시스",
    "ILMN": "일루미나",
    "TXG": "텐엑스지노믹스",
    "ME": "23앤드미",
    "RGEN": "리플리전",
    "TMO": "써모피셔사이언티픽",
    "DHR": "다나허",
    "A": "애질런트테크놀로지스",
    "WAT": "워터스",
    "MTD": "메틀러톨레도",
    "BIO": "바이오래드",
    "TECH": "바이오테크네",
    "QGEN": "퀴아젠",
    "CRL": "찰스리버래버러토리즈",
    "MEDP": "메드페이스",
    "ICLR": "아이콘",
    "IQV": "아이큐비아",
    "LH": "랩코프",
    "DGX": "퀘스트다이그노스틱스",
    "EXAS": "이그잭트사이언시스",
    "GH": "가던트헬스",
    "NTRA": "나테라",
    "FLGT": "풀전트지네틱스",
    "MYGN": "미리아드지네틱스",
    "NEO": "네오지노믹스",
    "CDNA": "케어디엑스",
    "AKYA": "아코야바이오사이언시스",
    "NSTG": "나노스트링테크놀로지스",
    "SQSP": "스퀘어스페이스",
    "WIX": "윅스닷컴",
    "GDDY": "고대디",
    "NET": "클라우드플레어",
    "DDOG": "데이터독",
    "SNOW": "스노우플레이크",
    "MDB": "몽고디비",
    "CFLT": "컨플루언트",
    "ESTC": "엘라스틱",
    "SPLK": "스플렁크",
    "TEAM": "아틀라시안",
    "ZS": "지스케일러",
    "CRWD": "크라우드스트라이크",
    "PANW": "팔로알토네트웍스",
    "FTNT": "포티넷",
    "OKTA": "옥타",
    "S": "센티넬원",
    "TENB": "테너블",
    "RPD": "래피드7",
    "VRNS": "바라니스시스템즈",
    "QLYS": "퀄리스",
    "CHKP": "체크포인트소프트웨어",
    "CYBR": "사이버아크",
    "GEN": "젠디지털",
    "NLOK": "노턴라이프록",
    "AKAM": "아카마이테크놀로지스",
    "FSLY": "패스트리",
    "LLNW": "라임라이트네트웍스",
    "CDNS": "케이던스디자인시스템즈",
    "SNPS": "시놉시스",
    "ANSS": "앤시스",
    "PTC": "피티씨",
    "ADSK": "오토데스크",
    "INTU": "인튜이트",
    "WDAY": "워크데이",
    "NOW": "서비스나우",
    "HUBS": "허브스팟",
    "ZEN": "젠데스크",
    "DOCU": "도큐사인",
    "BOX": "박스",
    "DBX": "드롭박스",
    "ZM": "줌비디오커뮤니케이션즈",
    "RNG": "링센트럴",
    "FIVN": "파이브나인",
    "LPSN": "라이브퍼슨",
    "APPN": "아피언",
    "PATH": "유아이패스",
    "AI": "씨쓰리에이아이",
    "SOUN": "사운드하운드에이아이",
    "BBAI": "빅베어에이아이",
    "GFAI": "가드포스에이아이",
    "CXAI": "씨엑스앱",
    "UPST": "업스타트",
    "AFRM": "어펌홀딩스",
    "LC": "렌딩클럽",
    "OPEN": "오픈도어테크놀로지스",
    "RDFN": "레드핀",
    "Z": "질로우",
    "COMP": "컴패스",
    "EXPI": "익스피월드홀딩스",
    "UWMC": "유나이티드홀세일모기지",
    "RKT": "로켓컴퍼니즈",
    "LDI": "론디포",
    "GHLD": "길드홀딩스",
    "PFSI": "페니맥파이낸셜",
    "COOP": "미스터쿠퍼그룹",
    "ESNT": "에센트그룹",
    "NMIH": "엔엠아이홀딩스",
    "MTG": "엠지아이스포츠",
    "RDN": "라디안그룹",
    "ACT": "인액트홀딩스",
}

_KOREAN_WORD_NAMES = {
    "therapeutics": "테라퓨틱스", "pharmaceuticals": "파마슈티컬스",
    "pharmaceutical": "파마슈티컬", "pharma": "파마",
    "biosciences": "바이오사이언시스", "bioscience": "바이오사이언스",
    "biotechnology": "바이오테크놀로지", "biotechnologies": "바이오테크놀로지스",
    "biotech": "바이오테크", "technologies": "테크놀로지스",
    "technology": "테크놀로지", "energy": "에너지", "medical": "메디컬",
    "health": "헬스", "healthcare": "헬스케어", "systems": "시스템즈",
    "system": "시스템", "group": "그룹", "holdings": "홀딩스",
    "holding": "홀딩", "international": "인터내셔널", "global": "글로벌",
    "capital": "캐피탈", "financial": "파이낸셜", "industries": "인더스트리즈",
    "industry": "인더스트리", "solutions": "솔루션즈", "solution": "솔루션",
    "labs": "랩스", "laboratories": "래버러토리즈", "sciences": "사이언시스",
    "science": "사이언스", "networks": "네트웍스", "network": "네트워크",
    "communications": "커뮤니케이션즈", "communication": "커뮤니케이션",
    "semiconductor": "세미컨덕터", "semiconductors": "세미컨덕터스",
    "electronics": "일렉트로닉스", "electric": "일렉트릭",
    "motors": "모터스", "motor": "모터", "automotive": "오토모티브",
    "aviation": "에이비에이션", "aerospace": "에어로스페이스",
    "defense": "디펜스", "resources": "리소시스", "resource": "리소스",
    "materials": "머티리얼스", "material": "머티리얼", "mining": "마이닝",
    "metals": "메탈스", "metal": "메탈", "gold": "골드", "silver": "실버",
    "oil": "오일", "gas": "가스", "power": "파워", "solar": "솔라",
    "battery": "배터리", "batteries": "배터리즈", "charging": "차징",
    "software": "소프트웨어", "digital": "디지털", "data": "데이터",
    "cloud": "클라우드", "security": "시큐리티", "cyber": "사이버",
    "robotics": "로보틱스", "robot": "로봇", "drones": "드론즈",
    "drone": "드론", "space": "스페이스", "satellite": "새틀라이트",
    "cannabis": "캐나비스", "therapeutic": "테라퓨틱",
    "diagnostics": "다이그노스틱스", "genomics": "지노믹스",
    "genetics": "지네틱스", "oncology": "온콜로지", "immunology": "이뮤놀로지",
    "vaccine": "백신", "vaccines": "백신스", "clinical": "클리니컬",
    "surgical": "서지컬", "devices": "디바이시스", "device": "디바이스",
    "products": "프로덕츠", "product": "프로덕트", "services": "서비스즈",
    "service": "서비스", "partners": "파트너스", "partner": "파트너",
    "ventures": "벤처스", "venture": "벤처", "investments": "인베스트먼츠",
    "investment": "인베스트먼트", "properties": "프로퍼티즈",
    "property": "프로퍼티", "realty": "리얼티", "estate": "이스테이트",
    "foods": "푸즈", "food": "푸드", "beverages": "베버리지즈",
    "beverage": "베버리지", "brands": "브랜즈", "brand": "브랜드",
    "retail": "리테일", "stores": "스토어즈", "store": "스토어",
    "media": "미디어", "entertainment": "엔터테인먼트", "games": "게임즈",
    "game": "게임", "gaming": "게이밍", "sports": "스포츠",
    "education": "에듀케이션", "learning": "러닝", "crafts": "크래프츠",
    "craft": "크래프트", "skillful": "스킬풀", "craftsman": "크래프트맨",
    "intensity": "인텐시티", "bright": "브라이트", "quantum": "퀀텀",
    "cassava": "카사바", "leap": "리프", "nova": "노바", "crown": "크라운", "gaia": "가이아",
    "red": "레드", "cat": "캣", "blue": "블루", "green": "그린",
    "black": "블랙", "white": "화이트", "north": "노스", "south": "사우스",
    "east": "이스트", "west": "웨스트", "american": "아메리칸",
    "america": "아메리카", "united": "유나이티드", "national": "내셔널",
    "first": "퍼스트", "new": "뉴", "next": "넥스트", "prime": "프라임",
    "advanced": "어드밴스드", "applied": "어플라이드", "general": "제너럴",
    "dynamic": "다이나믹", "dynamics": "다이나믹스", "future": "퓨처",
    "futures": "퓨처스", "vision": "비전", "visions": "비전스",
    "innovation": "이노베이션", "innovations": "이노베이션즈",
    "discovery": "디스커버리", "research": "리서치", "development": "디벨롭먼트",
    "management": "매니지먼트", "consulting": "컨설팅",
    "logistics": "로지스틱스", "transport": "트랜스포트",
    "transportation": "트랜스포테이션", "airlines": "에어라인즈",
    "airline": "에어라인", "hotels": "호텔즈", "hotel": "호텔",
    "resorts": "리조츠", "resort": "리조트", "casino": "카지노",
    "casinos": "카지노스", "bank": "뱅크", "bancorp": "뱅콥",
    "bancshares": "뱅셰어스", "insurance": "인슈어런스", "insurers": "인슈어러즈",
    "mortgage": "모기지", "lending": "렌딩", "credit": "크레딧",
    "payments": "페이먼츠", "payment": "페이먼트", "commerce": "커머스",
    "marketplace": "마켓플레이스", "platforms": "플랫폼즈",
    "platform": "플랫폼", "works": "웍스", "work": "워크",
    "labs": "랩스", "studio": "스튜디오", "studios": "스튜디오스",
    "pictures": "픽처스", "films": "필름즈", "film": "필름",
    "music": "뮤직", "audio": "오디오", "video": "비디오",
    "wireless": "와이어리스", "mobile": "모바일", "internet": "인터넷",
    "online": "온라인", "interactive": "인터랙티브", "social": "소셜",
    "travel": "트래블", "tourism": "투어리즘", "cruise": "크루즈",
    "marine": "마린", "shipping": "쉬핑", "freight": "프레이트",
    "construction": "컨스트럭션", "engineering": "엔지니어링",
    "infrastructure": "인프라스트럭처", "environmental": "인바이런멘탈",
    "environment": "인바이런먼트", "water": "워터", "waste": "웨이스트",
    "recycling": "리사이클링", "agriculture": "애그리컬처",
    "farming": "파밍", "farms": "팜즈", "farm": "팜",
    "nutrition": "뉴트리션", "wellness": "웰니스", "fitness": "피트니스",
    "beauty": "뷰티", "cosmetics": "코스메틱스", "apparel": "어패럴",
    "fashion": "패션", "luxury": "럭셔리", "home": "홈",
    "house": "하우스", "living": "리빙", "life": "라이프",
    "care": "케어", "caring": "케어링", "senior": "시니어",
    "children": "칠드런", "kids": "키즈", "pet": "펫", "pets": "펫츠",
    "animal": "애니멀", "animals": "애니멀즈", "veterinary": "베테리너리",
}

# 영문 음절 -> 한글 음차용 자모 조합 표
_HANGUL_CHO = "ㄱㄲㄴㄷㄸㄹㅁㅂㅃㅅㅆㅇㅈㅉㅊㅋㅌㅍㅎ"
_HANGUL_JUNG = "ㅏㅐㅑㅒㅓㅔㅕㅖㅗㅘㅙㅚㅛㅜㅝㅞㅟㅠㅡㅢㅣ"
_HANGUL_JONG = " ㄱㄲㄳㄴㄵㄶㄷㄹㄺㄻㄼㄽㄾㄿㅀㅁㅂㅄㅅㅆㅇㅈㅊㅋㅌㅍㅎ"


def _hangul_syllable(cho, jung, jong=""):
    ci = _HANGUL_CHO.index(cho)
    ji = _HANGUL_JUNG.index(jung)
    ki = _HANGUL_JONG.index(jong) if jong else 0
    return chr(0xAC00 + (ci * 21 + ji) * 28 + ki)


def _transliterate_word(word):
    """영문 단어 하나를 한글로 음차한다. 애매하면 None을 돌려준다."""
    w = word.lower()
    if w in _KOREAN_WORD_NAMES:
        return _KOREAN_WORD_NAMES[w]
    if not w.isalpha() or len(w) < 2:
        return None
    # 모음이 거의 없는 약어형 단어는 음차하지 않는다.
    if not re.search(r"[aeiouy]", w):
        return None
    if len(w) <= 4 and w.isupper():
        return None
    # 자음이 3개 이상 뭉친 단어는 약어일 가능성이 커 음차하지 않는다.
    # (str/spr/scr/thr/chr 같은 흔한 어두 묶음은 예외)
    _cluster = re.search(r"[^aeiouy]{3,}", w)
    if _cluster and _cluster.group(0) not in (
            "str", "spr", "scr", "thr", "chr", "phr", "sch", "squ",
            "ntr", "mpl", "mbl", "ndr", "ngl", "rgl", "stl", "scl"):
        return None
    # 자주 쓰는 자음 묶음과 모음 묶음을 먼저 치환한다.
    replacements = [
        ("sch", "슈"), ("sh", "쉬"), ("ch", "치"), ("th", "스"),
        ("ph", "프"), ("ck", "크"), ("qu", "퀴"), ("x", "엑스"),
        ("tion", "션"), ("sion", "전"), ("cian", "션"),
        ("ough", "오"), ("augh", "오"), ("eigh", "에이"),
        ("igh", "아이"), ("ture", "처"), ("sure", "슈어"),
    ]
    # 단순 음절 파서: 자음(들)+모음(들) 단위로 끊는다.
    consonant_cho = {
        "b": "ㅂ", "c": "ㅋ", "d": "ㄷ", "f": "ㅍ", "g": "ㄱ",
        "h": "ㅎ", "j": "ㅈ", "k": "ㅋ", "l": "ㄹ", "m": "ㅁ",
        "n": "ㄴ", "p": "ㅍ", "q": "ㅋ", "r": "ㄹ", "s": "ㅅ",
        "t": "ㅌ", "v": "ㅂ", "w": "ㅇ", "y": "ㅇ", "z": "ㅈ",
    }
    vowel_jung = {
        "a": "ㅏ", "e": "ㅔ", "i": "ㅣ", "o": "ㅗ", "u": "ㅜ",
        "ai": "ㅐ", "ay": "ㅐ", "ea": "ㅣ", "ee": "ㅣ", "ei": "ㅔ",
        "ey": "ㅔ", "ie": "ㅣ", "oa": "ㅗ", "oo": "ㅜ", "ou": "ㅏ",
        "ow": "ㅗ", "oi": "ㅗ", "oy": "ㅗ", "au": "ㅗ", "aw": "ㅗ",
        "eu": "ㅠ", "ue": "ㅜ", "ui": "ㅟ", "ia": "ㅣ", "io": "ㅣ",
        "ya": "ㅑ", "ye": "ㅖ", "yo": "ㅛ", "yu": "ㅠ",
        "wa": "ㅘ", "we": "ㅞ", "wi": "ㅟ", "wo": "ㅝ",
    }
    # 어말 무음 e 제거 (예: life -> 라이프 계열은 사전/폴백에 맡긴다)
    core = w
    core = core.replace("igh", "ai").replace("gh", "")
    if core.startswith("kn"):
        core = core[1:]
    if core.startswith("wr"):
        core = core[1:]
    if len(core) > 3 and core.endswith("e") and core[-2] not in "aeiou":
        core = core[:-1]
    out = []
    i = 0
    n = len(core)
    while i < n:
        # 자음 묶음 처리
        two = core[i:i + 2]
        if two in ("sh", "ch", "th", "ph", "ck", "ng", "qu"):
            cho_map = {"sh": "ㅅ", "ch": "ㅊ", "th": "ㅅ", "ph": "ㅍ",
                       "ck": "ㅋ", "ng": "ㅇ", "qu": "ㅋ"}
            cho = cho_map[two]
            i += 2
            if two == "ng" and i >= n:
                out.append(_hangul_syllable("ㅇ", "ㅡ", "ㅇ"))
                break
        elif core[i] in consonant_cho:
            cho = consonant_cho[core[i]]
            # w/y 뒤 모음은 이중모음으로 합친다.
            if core[i] in "wy" and i + 1 < n and core[i:i + 2] in vowel_jung:
                out.append(_hangul_syllable("ㅇ", vowel_jung[core[i:i + 2]]))
                i += 2
                continue
            i += 1
            # 겹자음은 앞 자음을 받침/으 음절로 흘린다.
            if i < n and core[i] in consonant_cho and core[i] not in "wy":
                # 다음 자음이 모음을 만나면 현재 자음은 '으'로 발음한다.
                if i + 1 < n and core[i + 1] in "aeiouy":
                    out.append(_hangul_syllable(cho, "ㅡ"))
                    continue
                jong_map = {"b": "ㅂ", "d": "ㄷ", "g": "ㄱ", "k": "ㄱ",
                            "l": "ㄹ", "m": "ㅁ", "n": "ㄴ", "p": "ㅂ",
                            "r": "ㄹ", "s": "ㅅ", "t": "ㅅ", "x": "ㄱ"}
                # 모음 없는 자음 연속은 애매하므로 폴백한다.
                if i + 1 >= n:
                    out.append(_hangul_syllable(cho, "ㅡ"))
                    continue
        elif core[i] in "aeiou":
            cho = "ㅇ"
        else:
            return None
        # 모음 처리
        if i < n and core[i:i + 2] in vowel_jung:
            jung = vowel_jung[core[i:i + 2]]
            i += 2
        elif i < n and core[i] in "aeiou":
            jung = vowel_jung[core[i]]
            i += 1
            # y가 모음 뒤에 붙으면 이중모음처럼 처리한다.
            if i < n and core[i] == "y":
                i += 1
        elif i < n and core[i] == "y":
            jung = "ㅣ"
            i += 1
        else:
            jung = "ㅡ"
        # 받침 처리: 다음이 자음+자음/끝이면 받침으로 붙인다.
        jong = ""
        if i < n and core[i] in "bcdfgklmnprstxz":
            nxt = core[i + 1] if i + 1 < n else ""
            if not nxt or nxt not in "aeiouy":
                jong_map = {"b": "ㅂ", "c": "ㄱ", "d": "ㄷ", "f": "ㅍ",
                            "g": "ㄱ", "k": "ㄱ", "l": "ㄹ", "m": "ㅁ",
                            "n": "ㄴ", "p": "ㅂ", "r": "ㄹ", "s": "ㅅ",
                            "t": "ㅅ", "x": "ㄱ", "z": "ㅅ"}
                # 어말 자음은 받침보다 '으' 음절이 자연스러운 경우가 많다.
                if not nxt and core[i] in "bcdfgpstz":
                    jong = ""
                else:
                    jong = jong_map.get(core[i], "")
                    if jong:
                        i += 1
        out.append(_hangul_syllable(cho, jung, jong))
    result = "".join(out)
    if not result or len(result) > 24:
        return None
    return result


def _korean_company_name(company):
    """영문 회사명을 한글명으로 바꾼다. 애매하면 None."""
    if not company:
        return None
    text = str(company).strip()
    if not text:
        return None
    # 이미 한글이면 그대로 쓴다.
    if re.search(r"[가-힣]", text):
        return re.sub(r"\s+", " ", text)
    # 숫자·특수문자 위주 이름은 음차하지 않는다.
    if re.search(r"\d", text):
        return None
    words = re.findall(r"[A-Za-z][A-Za-z'\-]*", text)
    if not words:
        return None
    # 법인 접미사는 떼어낸다. Holdings/Group은 이름 일부로 남긴다.
    drop = {"inc", "incorporated", "corp", "corporation", "co", "company",
            "ltd", "limited", "llc", "plc", "lp", "sa", "nv", "ag",
            "the", "and", "&"}
    kept = [w for w in words if w.lower().strip(".'-") not in drop]
    if not kept:
        return None
    # 약어(모음 없는 대문자 단어)가 절반을 넘으면 폴백한다.
    acronym_like = sum(1 for w in kept
                       if len(w) <= 5 and w.isupper()
                       and not re.search(r"[AEIOU]", w))
    if acronym_like and acronym_like * 2 >= len(kept):
        return None
    parts = []
    for word in kept:
        clean = word.strip(".'-")
        if not clean:
            continue
        # CamelCase 분리 (예: BioLine -> Bio Line)
        subwords = re.findall(r"[A-Z]+(?=[A-Z][a-z])|[A-Z]?[a-z]+|[A-Z]+",
                              clean)
        if not subwords:
            subwords = [clean]
        converted = []
        for sub in subwords:
            piece = _transliterate_word(sub)
            if piece is None:
                return None
            converted.append(piece)
        parts.append("".join(converted))
    if not parts:
        return None
    return " ".join(parts)


def _display_name(ticker, company=""):
    """종목 표시명을 '한글명(티커)' 형식으로 돌려준다.

    사전에 있으면 사전 한글명, 없으면 영문 회사명 음차,
    음차가 애매하면 영문명(티커), 회사명도 없으면 티커만 쓴다.
    """
    symbol = str(ticker or "").strip().upper()
    if not symbol:
        return str(company or "").strip()
    korean = KOREAN_TICKER_NAMES.get(symbol)
    if not korean:
        korean = _korean_company_name(company)
    if korean:
        return f"{korean}({symbol})"
    name = str(company or "").strip()
    if name:
        # 영문명이 티커와 같으면 중복 표기하지 않는다.
        if name.upper() == symbol:
            return symbol
        return f"{name}({symbol})"
    return symbol


def _security_rank(ticker, info):
    """같은 회사의 여러 증권 중 보통주 티커를 고르기 위한 순위."""
    name = info.get("name", "")
    security_penalty = 1 if re.search(
        r"\b(warrants?|units?|rights?|preferred|depositary|notes?|debentures?)\b",
        name, re.I,
    ) else 0
    exchange = (info.get("exchange") or "").strip().lower()
    if exchange in ALLOWED_EXCHANGES:
        exchange_penalty = 0
    elif not exchange:
        exchange_penalty = 1
    else:
        exchange_penalty = 2
    return exchange_penalty, security_penalty, len(ticker), ticker


def find_tickers(text, by_ticker, by_cik, cik_hint=""):
    # SEC 공시는 CIK로만 종목을 정한다. CIK에 상장 티커가 없으면 비상장
    # 공시이므로, 본문에 우연히 나온 다른 회사 티커를 잡지 않는다.
    cik = str(cik_hint or "").strip().lstrip("0")
    if cik:
        candidates = []
        for ticker in by_cik.get(cik, []):
            ticker = ticker.upper().strip()
            if ticker in by_ticker and ticker not in candidates:
                candidates.append(ticker)
        if not candidates:
            return []
        return [min(candidates, key=lambda t: _security_rank(t, by_ticker[t]))]

    upper = (text or "").upper()
    explicit = []
    for pattern in (
        r"\((NASDAQ|NYSE(?:\s+AMERICAN)?|AMEX|OTC(?:QX|QB)?)\s*:\s*([A-Z][A-Z0-9.\-]{0,9})\)",
        r"\b(NASDAQ|NYSE(?:\s+AMERICAN)?|AMEX|OTC(?:QX|QB)?)\s*:\s*\$?([A-Z][A-Z0-9.\-]{0,9})\b",
        r"\bTICKER(?:\s+SYMBOL)?\s*[:\-]\s*\$?([A-Z][A-Z0-9.\-]{0,9})\b",
        r"\$([A-Z][A-Z0-9.\-]{0,9})\b",
    ):
        for match in re.finditer(pattern, upper):
            ticker = match.group(match.lastindex).upper().strip()
            if ticker in by_ticker:
                explicit.append((match.start(), ticker))
    if explicit:
        # 보도자료는 발행 회사의 티커가 보통 가장 먼저 나온다. 경쟁사·인수
        # 상대방 티커까지 알림을 만들지 않도록 첫 번째만 사용한다.
        return [sorted(explicit)[0][1]]

    # 회사명 일치는 제목과 첫 부분에서만 찾는다. 본문 뒤쪽의 경쟁사 언급을
    # 발행 회사로 오인하지 않기 위함이다.
    normalized_text = " " + normalize_company(upper[:4000]) + " "
    candidates = []
    for ticker, info in by_ticker.items():
        name = normalize_company(info.get("name", ""))
        if len(name) >= 6:
            pos = normalized_text.find(f" {name} ")
            if pos >= 0:
                candidates.append((pos, -len(name), ticker))
    if candidates:
        return [sorted(candidates)[0][2]]
    return []


def infer_exchange_from_text(ticker, text):
    """SEC 목록에 거래소가 비어 있을 때 기사 표기에서 거래소를 추정한다."""
    pattern = (
        r"\b(NASDAQ|NYSE\s+AMERICAN|NYSE|AMEX|OTC(?:QX|QB)?)\s*:\s*\$?"
        + re.escape(ticker.upper())
        + r"\b"
    )
    match = re.search(pattern, text or "", re.I)
    if not match:
        return ""
    exchange = re.sub(r"\s+", " ", match.group(1)).strip().lower()
    return {
        "nasdaq": "Nasdaq",
        "nyse": "NYSE",
        "nyse american": "NYSE American",
        "amex": "AMEX",
    }.get(exchange, exchange.upper())


def is_price_allowed(price):
    if not PRICE_FILTER_ENABLED or price is None:
        return True
    return MIN_PRICE <= float(price) < MAX_PRICE


# ============================================================
# 촉매 / 위험 감지
# ============================================================
def _evidence_sentence(text, start, end, limit=220):
    text = text or ""
    left_candidates = [
        text.rfind(". ", 0, start),
        text.rfind("\n", 0, start),
        text.rfind("; ", 0, start),
    ]
    left = max(left_candidates)
    if left >= 0:
        left += 2 if text[left:left + 2] == ". " else 1
    else:
        left = 0
    right_candidates = [
        pos for pos in (
            text.find(". ", end),
            text.find("\n", end),
            text.find("; ", end),
        ) if pos >= 0
    ]
    right = min(right_candidates) + 1 if right_candidates else len(text)
    evidence = re.sub(r"\s+", " ", text[left:right]).strip(" \t\r\n-•")
    if len(evidence) > limit:
        match_text = re.sub(r"\s+", " ", text[start:end]).strip()
        pos = evidence.lower().find(match_text.lower()[:40])
        if pos > 70:
            evidence = "…" + evidence[pos - 60:pos - 60 + limit - 1].strip() + "…"
        else:
            evidence = evidence[:limit - 1].strip() + "…"
    return evidence


_BOILERPLATE_HEADING = re.compile(
    r"(?im)^\s*(about\s+(the\s+company|[A-Z][\w&.'’\-]+"
    r"(?:\s+(?:[A-Z][\w&.'’\-]+|SA|Inc\.?|Ltd\.?|Corp\.?)){0,4})\b"
    r"|forward[- ]looking statements?|safe harbor|cautionary (note|statement))"
)
_COMPLETION_VERB = re.compile(
    r"\b(announced|announces|granted|received|obtained|awarded|entered into|"
    r"executed|signed|completed|closed|approved|regained|resumed|resumes|"
    r"lifted|withdrawn|rescinded|met|achieved|secured|won|agreed|effective|"
    r"has been|have been|was granted|were granted)\b", re.I)
_CONDITIONAL_PHRASE = re.compile(
    r"\b(no assurance|may|could|expected to|plans? to|intends? to|"
    r"subject to|to enable|progress on|remains? suspended|"
    r"will resume only|if and when|seeking|proposed|potential)\b", re.I)
_PREVIOUSLY_PHRASE = re.compile(
    r"\b(previously (announced|disclosed|reported)|as previously|"
    r"prior (announcement|disclosure)|background)\b", re.I)


def _in_boilerplate(text, pos):
    """회사 소개·미래전망 상용구 구간 안의 키워드인지 본다."""
    text = text or ""
    for heading in _BOILERPLATE_HEADING.finditer(text):
        if heading.start() > pos:
            continue
        # 본문 앞부분의 'About the trial' 같은 소제목은 소개 문구가 아니다.
        if heading.group(0).lower().lstrip().startswith("about") \
                and "the company" not in heading.group(0).lower() \
                and heading.start() < len(text) * 0.25:
            continue
        return True
    return False


def _explicit_old_date(evidence):
    """문장에 박힌 사건 날짜가 오늘(ET)보다 2일 이상 옛날이면 True."""
    today = datetime.now(ZoneInfo("America/New_York")).date()
    for m in re.finditer(
            r"\b(January|February|March|April|May|June|July|August|"
            r"September|October|November|December)\s+(\d{1,2}),\s+(\d{4})\b",
            evidence or ""):
        try:
            when = datetime.strptime(m.group(0), "%B %d, %Y").date()
        except ValueError:
            continue
        if (today - when).days > 2:
            return True
    return False


def _strong_context_rejected(label, evidence, context):
    """주어·완료 여부·부정/조건 표현을 보고 강한 촉매 오탐을 거른다."""
    blob = f"{context} {evidence}"
    # 다른 회사 주식의 거래 재개 계획(LGHL/Skyfame형)
    if label == "거래 재개":
        if re.search(
                r"to enable resumption|progress on resumption|"
                r"no assurance[^.]{0,80}(resume|resumption)|"
                r"trading[^.]{0,60}remains? suspended|"
                r"resumption of trading of (?!its\b|the company)",
                blob, re.I):
            return True
    if label == "독점 라이선스·글로벌 권리 계약" and re.search(
            r"non[- ]?exclusive", blob, re.I):
        return True
    # 옛 발표·배경 설명(ANNA형): 오늘 새로 완료됐다는 표현이 없으면 제외
    if _PREVIOUSLY_PHRASE.search(blob) and not re.search(
            r"\b(today|completed|closed|approved by shareholders)\b",
            evidence, re.I):
        return True
    if label in ("인수·합병 확정 발표", "계약 수주",
                 "정부·국방 계약 수주") and _explicit_old_date(evidence):
        return True
    # 조건·미래 표현만 있고 완료 동사가 없으면 강한 촉매가 아니다.
    # (확정 계약에 붙은 subject to closing 같은 경우는 완료 동사가 있어 통과)
    if _CONDITIONAL_PHRASE.search(evidence) and not _COMPLETION_VERB.search(evidence):
        return True
    if re.search(r"\bno assurance\b", blob, re.I) and label in LISTING_LABELS:
        return True
    return False


def detect_catalysts(text):
    matches, seen_labels = [], set()
    for category, label, pattern, strong in CATALYST_RULES:
        if label in seen_labels:
            continue
        for match in re.finditer(pattern, text or "", flags=re.I):
            if strong and _in_boilerplate(text, match.start()):
                continue
            evidence = _evidence_sentence(text, match.start(), match.end())
            if strong:
                context = (text or "")[max(0, match.start() - 350):
                                       match.end() + 350]
                if _strong_context_rejected(label, evidence, context):
                    continue
            # 법률 용어 정의 문장은 실제 발표가 아니므로 촉매로 세지 않는다.
            if re.search(
                r'["”]\s+means\b|\bshall mean\b|\bas defined in\b|\bdefined term\b',
                evidence, re.I,
            ):
                continue
            # 해지·철회·실패 문맥의 키워드는 긍정 촉매로 세지 않는다.
            if label in LISTING_LABELS:
                if re.search(
                    r"denied|rejected|not granted|unsuccessful|failed to regain"
                    r"|will be delisted|appeal (was )?dismissed",
                    evidence, re.I,
                ):
                    continue
            elif label not in NEGATIVE_LABELS and re.search(
                r"terminat|withdraw|rejected|failed to|did not meet|missed"
                r"|clinical hold(?! (?:lifted|removed))",
                evidence, re.I,
            ):
                continue
            matches.append({
                "category": category,
                "label": label,
                "evidence": evidence,
                "strong": strong,
                "negative": label in NEGATIVE_LABELS,
            })
            seen_labels.add(label)
            break
    return matches


def strong_matches(matches):
    return [m for m in matches if m["strong"] and not m["negative"]]


def catalyst_strength(matches):
    if matches and all(m["negative"] for m in matches):
        return "부정적 촉매"
    if strong_matches(matches):
        return "강한 촉매"
    return "일반 촉매"



# ============================================================
# 워런트·전환사채·증자 조건 추출
# ============================================================
_NUM = r"([\d,]+(?:\.\d+)?)"
_SCALE = r"\s*(million|billion|thousand)?"


def _scaled_number(value, scale=None):
    try:
        number = float(str(value).replace(",", ""))
    except (TypeError, ValueError):
        return None
    multiplier = {
        "thousand": 1_000,
        "million": 1_000_000,
        "billion": 1_000_000_000,
    }.get((scale or "").lower(), 1)
    return number * multiplier


def _fmt_shares(value):
    return f"{float(value):,.0f}주"


def _fmt_money(value):
    value = float(value)
    if abs(value) >= 1_000_000_000:
        return f"${value / 1_000_000_000:.2f}B"
    if abs(value) >= 1_000_000:
        return f"${value / 1_000_000:.2f}M"
    if abs(value) >= 1_000:
        return f"${value / 1_000:.1f}K"
    return f"${value:,.2f}"


def _fmt_price(value):
    text = f"${float(value):,.4f}"
    if "." in text:
        text = text.rstrip("0")
        decimals = len(text.rsplit(".", 1)[1]) if "." in text else 0
        if decimals < 2:
            text += "0" * (2 - decimals)
    return text


# 실행 중 환율 캐시. fetched=True면 실패했어도 다시 조회하지 않는다.
_FX_CACHE = {"rate": None, "as_of": "", "source": "", "fetched": False}
_FX_FETCH_ENABLED = True


def parse_fx_response(data):
    """환율 API 응답에서 (USD/KRW, 기준시각, 출처)를 뽑는다. 실패 시 None.

    open.er-api.com: {"result": "success", "rates": {"KRW": 1400.0},
                      "time_last_update_utc": "..."}
    frankfurter:     {"rates": {"KRW": 1400.0}, "date": "2026-12-19"}
    """
    if not isinstance(data, dict):
        return None
    if data.get("result") not in (None, "success"):
        return None
    rates = data.get("rates") or {}
    try:
        rate = float(rates.get("KRW"))
    except (TypeError, ValueError):
        return None
    if rate <= 0:
        return None
    as_of = str(data.get("time_last_update_utc") or data.get("date") or "")
    source = "open.er-api.com" if data.get("time_last_update_utc") else "frankfurter"
    return rate, as_of, source


def get_usd_krw(fetch_func=None):
    """USD/KRW 환율을 실행 중 1번만 가져와 캐시한다. 실패하면 None."""
    if _FX_CACHE["fetched"]:
        return _FX_CACHE["rate"]
    if not _FX_FETCH_ENABLED and fetch_func is None:
        return None
    _FX_CACHE["fetched"] = True
    try:
        raw = (fetch_func or (lambda url: fetch_text(url, timeout=10, retries=1)))(FX_API_URL)
        data = json.loads(raw) if isinstance(raw, (str, bytes)) else raw
        parsed = parse_fx_response(data)
    except Exception as e:
        log("수집 실패", "USD/KRW 환율", repr(e))
        return None
    if not parsed:
        log("수집 실패", "USD/KRW 환율", "응답에서 KRW 환율을 찾지 못함")
        return None
    _FX_CACHE["rate"], _FX_CACHE["as_of"], _FX_CACHE["source"] = parsed
    return _FX_CACHE["rate"]


def _fmt_won(usd_value, rate=None):
    """달러 금액을 원화로 바꾼 문자열. 환율이 없으면 빈 문자열."""
    if rate is None:
        rate = get_usd_krw()
    if not rate or usd_value is None:
        return ""
    return f"약 {float(usd_value) * float(rate):,.0f}원"


def _fmt_price_krw(value, rate=None):
    """핵심 가격 표시: $1.20 (약 1,680원). 환율 실패 시 달러만."""
    if value is None:
        return "가격 확인 불가"
    text = _fmt_price(value)
    won = _fmt_won(value, rate)
    return f"{won} ({text})" if won else text


def _fmt_money_krw(value, rate=None):
    """계산 금액 표시: $1,200 (약 1,680,000원). 환율 실패 시 달러만."""
    if value is None:
        return ""
    text = _fmt_money(value)
    won = _fmt_won(value, rate)
    return f"{won} ({text})" if won else text


def fx_note_line():
    """환율 기준/출처 한 줄. 환율이 없으면 빈 문자열."""
    rate = get_usd_krw()
    if not rate:
        return ""
    note = f"💱 환율: 1달러 = 약 {rate:,.0f}원"
    if _FX_CACHE.get("source"):
        note += f" · 출처 {_FX_CACHE['source']}"
    if _FX_CACHE.get("as_of"):
        note += f" · 기준 {_FX_CACHE['as_of']}"
    return note


def _distance_text(target, current):
    if not target or not current:
        return ""
    pct = (float(target) / float(current) - 1) * 100
    if abs(pct) < 0.05:
        return "현재가와 거의 같음"
    if pct > 0:
        return f"현재가보다 {pct:.1f}% 높음"
    return f"현재가보다 {abs(pct):.1f}% 낮음"


def _sentences(text):
    chunks = []
    for line in re.split(r"\n+", text or ""):
        line = re.sub(r"\s+", " ", line).strip()
        if not line:
            continue
        parts = re.split(r"(?<=[.!?])\s+(?=[A-Z0-9\"“(])", line)
        chunks.extend(part.strip() for part in parts if part.strip())
    return chunks


def _relevant_sentences(text, pattern, limit=30):
    return [
        sentence for sentence in _sentences(text)
        if re.search(pattern, sentence, re.I)
    ][:limit]


def _first_scaled(sentence, patterns):
    for pattern in patterns:
        match = re.search(pattern, sentence, re.I)
        if match:
            scale = match.group(2) if match.lastindex and match.lastindex >= 2 else None
            value = _scaled_number(match.group(1), scale)
            if value is not None:
                return value
    return None


def _unique_values(values):
    result = []
    for value in values:
        if value is None:
            continue
        if not any(abs(float(value) - float(old)) < 0.000001 for old in result):
            result.append(float(value))
    return result


def _warrant_resolution(text):
    """워런트가 행사·만료·취소로 해소됐는지 본문에서 확인한다."""
    patterns = [
        ("잔여 워런트 없음", r"no (longer )?(warrants? )?(remain )?(outstanding)|no warrants? outstanding|none of the warrants? remain"),
        ("행사 완료", r"all (of the )?warrants?[^.]{0,60}(exercised|exercise)|warrants? (were |have been )?exercised in full|exercised in full[^.]{0,40}warrants?"),
        ("만료됨", r"warrants? (have |has )?(expired|expire unexercised)|all (of the )?warrants?[^.]{0,40}expired"),
        ("취소됨", r"warrants? (were |have been )?(cancelled|canceled|terminated)|cancelled (all )?(of )?(the )?warrants?"),
    ]
    for label, pattern in patterns:
        if re.search(pattern, text or "", re.I):
            return True, label
    return False, ""


def _convertible_exchanged(text):
    """기존 전환사채가 새 전환사채로 교환·신규 발행됐는지 본다(LGHL형)."""
    return bool(re.search(
        r"exchang\w+[^.]{0,200}new[^.]{0,80}(convertible|debenture|note)"
        r"|new (senior )?(secured )?convertible (debenture|note)"
        r"|issued[^.]{0,80}new[^.]{0,60}convertible",
        text or "", re.I))


def _convertible_resolution(text):
    """전환사채·전환우선주가 전환·상환으로 해소됐는지 확인한다."""
    if _convertible_exchanged(text):
        return False, ""
    patterns = [
        ("잔여 없음", r"no (longer )?(convertible )?(notes?|debentures?|preferred stock) (remain )?outstanding|none of the (convertible )?notes? remain"),
        ("전환 완료", r"all (of the )?(convertible )?(notes?|debentures?|preferred stock).{0,180}?converted|converted in full|fully converted|conversion of all"),
        ("상환 완료", r"(convertible )?(notes?|debentures?).{0,180}?(repaid|redeemed) in full|(repaid|redeemed) in full[^.]{0,60}(notes?|debentures?)|repayment in full of (the )?(convertible )?notes?|all (of the )?(convertible )?notes?[^.]{0,60}(repaid|redeemed)"),
        ("종료·소멸", r"(convertible )?(notes?|debentures?)[^.]{0,60}(extinguished|satisfied and discharged|terminated)"),
    ]
    for label, pattern in patterns:
        if re.search(pattern, text or "", re.I):
            return True, label
    return False, ""


def _parse_warrants(text):
    sentences = [
        sentence for sentence in _relevant_sentences(text, r"\bwarrants?\b")
        if not re.search(
            r"represents? and warrants?|warrants? that\b|\bwarranty\b|\bwarranties\b",
            sentence, re.I,
        )
    ]
    if not sentences:
        return None
    entries = []
    prices = []
    prefunded = False
    expiration = ""
    blocker = ""
    count_patterns = (
        r"warrants?\s+to purchase\s+(?:up to\s+)?" + _NUM + _SCALE + r"\s+shares",
        r"warrants?\s+exercisable\s+for\s+(?:up to\s+)?" + _NUM + _SCALE + r"\s+shares",
        r"shares\s+issuable upon\s+(?:the\s+)?exercise of\s+(?:the\s+)?warrants?[^0-9]{0,30}" + _NUM + _SCALE,
        _NUM + _SCALE + r"\s+shares\s+issuable upon\s+(?:the\s+)?exercise of\s+(?:the\s+)?warrants?",
        _NUM + _SCALE + r"\s+(?:pre-funded\s+|prefunded\s+|common\s+)?warrants?\b",
        r"purchase\s+(?:up to\s+)?" + _NUM + _SCALE + r"\s+(?:pre-funded\s+|prefunded\s+)?warrants?\b",
    )
    price_patterns = (
        r"exercise price\s+(?:of|is|at)?\s*\$" + _NUM,
        r"exercisable\s+at\s+\$" + _NUM + r"(?:\s+per share)?",
        r"initial exercise price[^$]{0,50}\$" + _NUM,
        r"warrants?[^$]{0,120}exercise price[^$]{0,30}\$" + _NUM,
    )
    for sentence in sentences:
        low = sentence.lower()
        if "pre-funded" in low or "prefunded" in low:
            prefunded = True
        count = _first_scaled(sentence, count_patterns)
        price = _first_scaled(sentence, price_patterns)
        if price is not None:
            prices.append(price)
        series_match = re.search(r"series\s+([a-z0-9]+)\s+warrants?", sentence, re.I)
        series = series_match.group(1).lower() if series_match else ""
        if count is not None:
            key = (round(count), round(price, 6) if price is not None else None, series)
            if not any(entry["key"] == key for entry in entries):
                entries.append({"key": key, "count": count, "price": price, "series": series})
        if not expiration:
            match = re.search(
                r"(?:expire[sd]?|expiration date(?: is)?|outstanding until|exercisable until)\s+(?:on\s+)?"
                r"([A-Z][a-z]+\s+\d{1,2},\s+\d{4}|\d{4}-\d{2}-\d{2})",
                sentence, re.I,
            )
            if match:
                expiration = match.group(1)
        if not blocker:
            match = re.search(
                r"(?:beneficial ownership limitation|ownership blocker)[^0-9]{0,40}([\d.]+)\s*%",
                sentence, re.I,
            ) or re.search(
                r"([\d.]+)\s*%\s+(?:beneficial ownership limitation|ownership blocker)",
                sentence, re.I,
            )
            if match:
                blocker = match.group(1) + "%"
    # 가격까지 확인된 같은 수량의 항목이 있으면 수량만 있는 중복 항목은 뺀다.
    priced_counts = {round(entry["count"]) for entry in entries if entry["price"] is not None}
    entries = [
        entry for entry in entries
        if entry["price"] is not None or round(entry["count"]) not in priced_counts
    ]
    security_context = any(re.search(
        r"warrants? to purchase|warrants? exercisable|exercise price|pre-funded|prefunded"
        r"|issued[^.]{0,60}warrants?|outstanding warrants?|warrant agreement"
        r"|shares issuable upon[^.]{0,40}exercise",
        sentence, re.I,
    ) for sentence in sentences)
    if not entries and not prices and not security_context:
        return None
    resolved, resolution = _warrant_resolution(text)
    return {
        "resolved": resolved,
        "resolution": resolution,
        "entries": entries,
        "prices": _unique_values(prices),
        "prefunded": prefunded,
        "expiration": expiration,
        "blocker": blocker,
        "evidence": sentences[0],
    }


def _parse_convertibles(text):
    sentences = _relevant_sentences(
        text,
        r"convertible\s+(?:note|notes|debenture|debentures|preferred|security|securities)"
        r"|conversion price",
    )
    if not sentences:
        return None
    principals, prices, share_counts = [], [], []
    maturity, interest = "", ""
    principal_patterns = (
        r"aggregate principal amount\s+of\s+\$" + _NUM + _SCALE,
        r"principal amount\s+of\s+\$" + _NUM + _SCALE,
        r"\$" + _NUM + _SCALE + r"\s+(?:aggregate\s+)?(?:principal amount\s+of\s+)?convertible",
        r"convertible[^$]{0,80}\$" + _NUM + _SCALE,
    )
    price_patterns = (
        r"conversion price\s+(?:of|is|at)?\s*\$" + _NUM,
        r"convertible\s+at\s+\$" + _NUM + r"(?:\s+per share)?",
        r"initial conversion price[^$]{0,50}\$" + _NUM,
    )
    share_patterns = (
        r"convertible\s+into\s+(?:up to\s+)?" + _NUM + _SCALE + r"\s+shares",
        _NUM + _SCALE + r"\s+shares\s+issuable upon\s+(?:the\s+)?conversion",
    )
    for sentence in sentences:
        principal = _first_scaled(sentence, principal_patterns)
        price = _first_scaled(sentence, price_patterns)
        shares = _first_scaled(sentence, share_patterns)
        if principal is not None and principal >= 10_000:
            principals.append(principal)
        if price is not None:
            prices.append(price)
        if shares is not None:
            share_counts.append(shares)
        if not maturity:
            match = re.search(
                r"(?:maturity date(?: is)?|matures? on|due)\s+"
                r"([A-Z][a-z]+\s+\d{1,2},\s+\d{4}|\d{4}-\d{2}-\d{2})",
                sentence, re.I,
            )
            if match:
                maturity = match.group(1)
        if not interest:
            match = re.search(r"([\d.]+)\s*%\s+(?:convertible|senior|secured|unsecured)", sentence, re.I)
            if not match:
                match = re.search(r"interest(?: rate)?\s+(?:of|at)\s+([\d.]+)\s*%", sentence, re.I)
            if match:
                interest = match.group(1) + "%"
    principals = _unique_values(principals)
    prices = _unique_values(prices)
    share_counts = _unique_values(share_counts)
    # 같은 원금이 요약과 첨부문서에 반복되는 경우가 많아 가장 큰 확인값을 쓴다.
    principal = max(principals) if principals else None
    price = prices[0] if prices else None
    exchanged = _convertible_exchanged(text)
    floor_price = None
    floor_match = re.search(
        r"floor price[^$]{0,80}\$" + _NUM, text or "", re.I)
    if floor_match:
        floor_price = _scaled_number(floor_match.group(1))
    if exchanged:
        # 교환이면 옛 원금이 아니라 새 전환사채 원금·조건이 최신이다.
        new_match = re.search(
            r"new[^.]{0,120}convertible (?:debenture|note)[^.]{0,160}?"
            r"(?:principal amount\s+of|aggregate[^$]{0,40})\s*\$" + _NUM + _SCALE,
            text or "", re.I) or re.search(
            r"exchanged for[^.]{0,160}?\$" + _NUM + _SCALE,
            text or "", re.I)
        if new_match:
            new_principal = _scaled_number(
                new_match.group(1),
                new_match.group(2) if new_match.lastindex >= 2 else None)
            if new_principal and new_principal >= 10_000:
                principal = new_principal
        if floor_price:
            price = floor_price
    shares = max(share_counts) if share_counts else None
    if shares is None and principal and price:
        shares = principal / price
    has_note = any(re.search(
        r"convertible\s+(?:note|notes|debenture|debentures|security|securities)",
        sentence, re.I,
    ) for sentence in sentences)
    has_preferred = any(re.search(r"convertible preferred", sentence, re.I) for sentence in sentences)
    if not has_note and not (principal or price or shares):
        return None
    resolved, resolution = _convertible_resolution(text)
    return {
        "resolved": resolved,
        "resolution": resolution,
        "kind": "전환우선주" if has_preferred and not has_note else "전환사채",
        "principal": principal,
        "price": price,
        "prices": prices,
        "shares": shares,
        "maturity": maturity,
        "interest": interest,
        "exchanged": exchanged,
        "floor_price": floor_price,
        "evidence": sentences[0],
    }


def _parse_offering(text):
    sentences = _relevant_sentences(
        text,
        r"public offering|registered direct offering|underwritten offering|private placement"
        r"|offering of\s+(?:common stock|shares)|offering consisted|securities purchase agreement",
    )
    concrete = [
        sentence for sentence in sentences
        if re.search(
            r"announc|pricing|priced|closing|closed|entered into|agreement|offering of"
            r"|sale of|sell|issuance of",
            sentence, re.I,
        )
    ]
    if not concrete:
        return None
    share_counts, prices, proceeds = [], [], []
    for sentence in concrete:
        shares = _first_scaled(sentence, (
            r"offering of\s+(?:up to\s+)?" + _NUM + _SCALE + r"\s+shares",
            r"sale of\s+(?:up to\s+)?" + _NUM + _SCALE + r"\s+shares",
            _NUM + _SCALE + r"\s+shares\s+of\s+(?:the company'?s\s+)?common stock",
            _NUM + _SCALE + r"\s+shares\s+at\s+(?:a\s+)?(?:price|offering price)",
            r"consisted of\s+(?:up to\s+)?" + _NUM + _SCALE + r"\s+shares",
            _NUM + _SCALE + r"\s+shares\s+and\s+(?:pre-funded\s+)?warrants?",
        ))
        price = _first_scaled(sentence, (
            r"(?:offering price|purchase price|price)\s+(?:of|is|at)?\s*\$" + _NUM + r"\s+per share",
            r"at\s+\$" + _NUM + r"\s+per share",
        ))
        gross = _first_scaled(sentence, (
            r"gross proceeds\s+(?:of|are|expected to be)?\s*(?:approximately\s+)?\$" + _NUM + _SCALE,
            r"aggregate gross proceeds[^$]{0,40}\$" + _NUM + _SCALE,
        ))
        if shares is not None:
            share_counts.append(shares)
        if price is not None:
            prices.append(price)
        if gross is not None:
            proceeds.append(gross)
    return {
        "shares": max(_unique_values(share_counts)) if share_counts else None,
        "price": _unique_values(prices)[0] if prices else None,
        "proceeds": max(_unique_values(proceeds)) if proceeds else None,
        "evidence": concrete[0],
    }


def _parse_atm(text):
    sentences = _relevant_sentences(
        text,
        r"at-the-market|\batm\s+(?:offering|program|facility)\b|equity distribution agreement",
    )
    concrete = [
        sentence for sentence in sentences
        if re.search(r"entered|agreement|program|facility|offering|up to|remaining|available", sentence, re.I)
    ]
    if not concrete:
        return None
    amounts, remaining = [], []
    for sentence in concrete:
        amount = _first_scaled(sentence, (
            r"up to\s+\$" + _NUM + _SCALE,
            r"aggregate offering price\s+of\s+\$" + _NUM + _SCALE,
            r"maximum aggregate amount\s+of\s+\$" + _NUM + _SCALE,
            r"\$" + _NUM + _SCALE + r"\s+(?:at-the-market|atm|equity distribution)",
            r"\$" + _NUM + _SCALE + r"\s+(?:remains?\s+)?available for sale",
            r"\$" + _NUM + _SCALE,
        ))
        if amount is not None:
            amounts.append(amount)
            if re.search(r"remaining|available for sale|may sell", sentence, re.I):
                remaining.append(amount)
    amount = max(_unique_values(remaining or amounts)) if (remaining or amounts) else None
    return {"amount": amount, "evidence": concrete[0]}


def _parse_shelf_or_resale(text):
    sentences = _relevant_sentences(
        text,
        r"shelf registration|resale registration|registered for resale|selling stockholders"
        r"|equity line|standby equity",
    )
    concrete = [
        sentence for sentence in sentences
        if re.search(r"filed|registration statement|up to|registered|resale|agreement", sentence, re.I)
    ]
    if not concrete:
        return None
    amounts, share_counts = [], []
    for sentence in concrete:
        amount = _first_scaled(sentence, (r"up to\s+\$" + _NUM + _SCALE,))
        shares = _first_scaled(sentence, (
            _NUM + _SCALE + r"\s+shares\s+(?:registered\s+)?for resale",
            r"resale of\s+(?:up to\s+)?" + _NUM + _SCALE + r"\s+shares",
        ))
        if amount is not None:
            amounts.append(amount)
        if shares is not None:
            share_counts.append(shares)
    return {
        "amount": max(_unique_values(amounts)) if amounts else None,
        "shares": max(_unique_values(share_counts)) if share_counts else None,
        "evidence": concrete[0],
    }


def _shares_outstanding(text):
    values = []
    for sentence in _relevant_sentences(text, r"shares[^.]{0,80}outstanding|outstanding[^.]{0,80}shares"):
        if re.search(r"issuable|upon exercise|upon conversion|reserved", sentence, re.I):
            continue
        value = _first_scaled(sentence, (
            _NUM + _SCALE + r"\s+shares[^.]{0,60}outstanding",
            r"outstanding[^0-9]{0,40}" + _NUM + _SCALE + r"\s+shares",
            r"shares outstanding\s*[:\-]?\s*" + _NUM + _SCALE,
        ))
        if value is not None and value >= 100_000:
            values.append(value)
    return max(_unique_values(values)) if values else None


def _concrete_risk_evidence(text, pattern, required_pattern):
    for sentence in _relevant_sentences(text, pattern):
        if re.search(
            r"\bno (?:default|event of default|going concern|deficiency)\b"
            r"|\bnot in default\b|\bwithout (?:a )?default\b"
            r"|regained compliance|in compliance with",
            sentence, re.I,
        ):
            continue
        if re.search(required_pattern, sentence, re.I):
            return re.sub(r"\s+", " ", sentence).strip()[:200]
    return ""


def _fmt_date(value):
    value = str(value or "").strip()
    for fmt in ("%B %d, %Y", "%Y-%m-%d"):
        try:
            return datetime.strptime(value, fmt).strftime("%Y-%m-%d")
        except ValueError:
            pass
    return value


def build_risk_lines(text, current_price=None, supplement=None):
    """감지된 위험만, 조건과 잠재 물량까지 계산해 짧은 줄로 만든다."""
    lines = []
    immediate_shares = 0.0
    potential_shares = 0.0

    warrants = _parse_warrants(text)
    if warrants:
        total = sum(entry["count"] for entry in warrants["entries"])
        if not warrants.get("resolved"):
            potential_shares += total
        details = []
        if warrants.get("resolved"):
            details.append(f"해소됨({warrants.get('resolution') or '종료 확인'}) — 잠재 희석에서 제외")
        else:
            details.append("아직 남아 있음")
        if total:
            details.append(f"{_fmt_shares(total)} 행사 가능")
        if warrants["prices"]:
            price_texts = []
            for price in warrants["prices"][:3]:
                item = f"행사가 {_fmt_price(price)}"
                distance = _distance_text(price, current_price)
                if distance and not warrants["prefunded"]:
                    item += f"({distance})"
                price_texts.append(item)
            details.append(" · ".join(price_texts))
        if warrants.get("resolved"):
            pass
        elif warrants["prefunded"]:
            details.append("프리펀드라 현재가와 무관하게 사실상 즉시 전환 가능해 매도 물량이 나올 수 있음")
        elif warrants["prices"] and current_price:
            lowest = min(warrants["prices"])
            if lowest > float(current_price):
                details.append("행사가가 현재가보다 높아 당장 행사 유인은 낮음")
            else:
                details.append("행사가가 현재가보다 낮아 행사 후 매도 물량이 나올 수 있음")
        if warrants["blocker"]:
            details.append(f"보유 한도 {warrants['blocker']}")
        if warrants["expiration"]:
            details.append(f"만료 {_fmt_date(warrants['expiration'])}")
        if not details:
            details.append("본문에 언급됐지만 수량·행사가는 확인 안 됨")
        lines.append("워런트: " + " · ".join(details))

    convertibles = _parse_convertibles(text)
    if convertibles:
        if convertibles["shares"] and not convertibles.get("resolved"):
            potential_shares += convertibles["shares"]
        details = []
        if convertibles.get("resolved"):
            details.append(f"해소됨({convertibles.get('resolution') or '종료 확인'}) — 잠재 희석에서 제외")
        elif convertibles.get("exchanged"):
            details.append("기존 전환사채가 새 전환사채로 교환됨 — 해소 아님, 아직 남아 있음")
        else:
            details.append("아직 남아 있음")
        if convertibles["principal"]:
            details.append(f"원금 {_fmt_money(convertibles['principal'])}")
        if convertibles["interest"]:
            details.append(f"금리 {convertibles['interest']}")
        if convertibles["price"]:
            label = "전환가 하한" if convertibles.get("floor_price") else "전환가"
            item = f"{label} {_fmt_price(convertibles['price'])}"
            distance = _distance_text(convertibles["price"], current_price)
            if distance:
                item += f"({distance})"
            details.append(item)
            if current_price and not convertibles.get("resolved"):
                if convertibles["price"] > float(current_price):
                    details.append("전환가가 현재가보다 높아 당장 전환 유인은 낮음")
                else:
                    details.append("전환가가 현재가보다 낮아 전환 후 매도 물량이 나올 수 있음")
        if convertibles["shares"]:
            details.append(f"전환 시 약 {_fmt_shares(convertibles['shares'])}")
        if convertibles["maturity"]:
            details.append(f"만기 {_fmt_date(convertibles['maturity'])}")
        if not details:
            details.append("본문에 언급됐지만 원금·전환가는 확인 안 됨")
        lines.append(f"{convertibles.get('kind', '전환사채')}: " + " · ".join(details))

    offering = _parse_offering(text)
    if offering:
        if offering["shares"]:
            immediate_shares += offering["shares"]
        details = []
        if offering["shares"]:
            details.append(f"신규 {_fmt_shares(offering['shares'])}")
        if offering["price"]:
            item = f"발행가 {_fmt_price(offering['price'])}"
            distance = _distance_text(offering["price"], current_price)
            if distance:
                item += f"({distance})"
            details.append(item)
        if offering["proceeds"]:
            details.append(f"조달액 {_fmt_money(offering['proceeds'])}")
        if not details:
            details.append("본문에 언급됐지만 수량·발행가는 확인 안 됨")
        lines.append("증자: " + " · ".join(details))

    atm = _parse_atm(text)
    if atm:
        details = []
        if atm["amount"]:
            details.append(f"최대 {_fmt_money(atm['amount'])} 매도 가능")
            if current_price:
                atm_shares = atm["amount"] / float(current_price)
                potential_shares += atm_shares
                details.append(f"현재가 전량 매도 가정 시 약 {_fmt_shares(atm_shares)}")
        if not details:
            details.append("본문에 언급됐지만 한도는 확인 안 됨")
        lines.append("ATM: " + " · ".join(details))

    shelf = _parse_shelf_or_resale(text)
    if shelf and (shelf["amount"] or shelf["shares"]):
        details = []
        if shelf["amount"]:
            details.append(f"등록 한도 {_fmt_money(shelf['amount'])}")
        if shelf["shares"]:
            details.append(f"재판매 등록 {_fmt_shares(shelf['shares'])}")
        lines.append("선반등록/재판매: " + " · ".join(details))

    reverse = _concrete_risk_evidence(
        text,
        r"reverse (?:stock )?split",
        r"announc|effect|effective|approved|1-for-\d+|one-for-",
    )
    if reverse:
        ratio = re.search(r"1-for-(\d+)", reverse, re.I)
        lines.append(
            "역분할: " + (f"{ratio.group(1)}주를 1주로 합치는 역분할" if ratio else "역분할 발표 확인")
        )

    listing = _concrete_risk_evidence(
        text,
        r"deficiency notice|minimum bid price|delisting|non-compliance|listing compliance"
        r"|stockholders'? equity|shareholders'? equity|market value of publicly held"
        r"|delisting determination|appeal",
        r"received|notice|determination|non-compliance|failed to|not in compliance"
        r"|deficien|delist|below|appeal",
    )
    recovered = bool(re.search(
        r"regained compliance|back in compliance|returned to compliance"
        r"|delisting determination (was )?(withdrawn|rescinded|reversed)"
        r"|will remain listed|extension (was )?(granted|approved)",
        text or "", re.I,
    ))
    if listing:
        low = listing.lower()
        if "minimum bid" in low:
            reason = "최소호가($1) 기준 미달"
        elif "publicly held" in low:
            reason = "공개유통 주식 시가총액 기준 미달"
        elif "equity" in low:
            reason = "자기자본 기준 미달"
        elif "delisting determination" in low:
            reason = "상장폐지 결정 통지"
        elif "appeal" in low:
            reason = "상장폐지 항소 절차 진행"
        elif "deficiency" in low:
            reason = "상장 유지 미달 통지"
        elif "delisting" in low:
            reason = "상장폐지 관련 통지"
        else:
            reason = "상장 유지 기준 미달"
        appeal_by = re.search(
            r"appeal[^.]{0,60}?(?:by|before|deadline of)\s+"
            r"([A-Z][a-z]+\s+\d{1,2},\s+\d{4})",
            text or "", re.I,
        )
        if appeal_by:
            reason += f" · 항소 기한 {_fmt_date(appeal_by.group(1))}"
        if recovered:
            lines.append(f"상장 위험: {reason} — 다만 회복·유예·철회가 확인돼 해소 방향")
        else:
            lines.append(f"상장 위험: {reason}")

    going = _concrete_risk_evidence(
        text,
        r"going concern|event of default|debt default|bankruptcy|chapter 11",
        r"substantial doubt|going concern|occurred|notice of default|filed|petition",
    )
    if going:
        low = going.lower()
        if "going concern" in low:
            reason = "계속기업 불확실성"
        elif "bankruptcy" in low or "chapter 11" in low:
            reason = "파산 신청"
        else:
            reason = "채무불이행 발생"
        lines.append(f"존속/채무 위험: {reason}")

    total_new = immediate_shares + potential_shares
    if total_new:
        parts = []
        if immediate_shares:
            parts.append(f"즉시 발행 {_fmt_shares(immediate_shares)}")
        if potential_shares:
            parts.append(f"행사·전환·ATM 가능 약 {_fmt_shares(potential_shares)}")
        outstanding = _shares_outstanding(text)
        if outstanding:
            pct = total_new / outstanding * 100
            parts.append(f"발행주식 {_fmt_shares(outstanding)} 대비 약 {pct:.1f}%")
            if pct >= 50:
                parts.append("새 주식이 기존 발행주식의 절반 이상 나올 수 있어 주가 희석 부담이 매우 큼")
            elif pct >= 20:
                parts.append("주가가 많이 희석될 수 있는 규모라 부담이 적지 않음")
            elif pct >= 5:
                parts.append("희석 부담이 눈에 띄는 규모")
            else:
                parts.append("희석 규모는 상대적으로 제한적")
        else:
            parts.append("발행주식수 확인 불가라 희석률은 계산 불가")
        lines.append(f"잠재 희석: 약 {_fmt_shares(total_new)} (" + " · ".join(parts) + ")")

    if supplement:
        if supplement.get("sources"):
            src = " · ".join(
                f"SEC {form} 공시({date})" for form, date in supplement["sources"][:3])
            lines.append(f"조건 출처: {src}에서 보완했어요")
        missing = _risk_terms_missing(text)
        if missing and supplement.get("searched"):
            lines.append(
                f"과거 공시 {supplement['searched']} 찾아봤지만 "
                f"{'·'.join(missing)} 조건은 확인 안 됐어요")
    return lines[:10]



# ============================================================
# 워런트·전환사채 등 조건을 과거 SEC 공시에서 보완
# ============================================================
_RISK_SUPPLEMENT_CACHE = {}
_RISK_FORM_PRIORITY = {
    "424B5": 0, "424B4": 0, "424B3": 0, "S-1": 1, "S-3": 1,
    "F-1": 1, "F-3": 1, "8-K": 2, "6-K": 2,
    "10-Q": 3, "10-K": 3, "20-F": 3,
}


def _risk_terms_missing(text):
    """본문에서 조건이 비어 있는 위험 종류 목록(한국어)."""
    missing = []
    warrants = _parse_warrants(text or "")
    if not warrants or not warrants.get("prices") or not any(
            e.get("count") for e in warrants.get("entries", [])):
        missing.append("워런트")
    convertibles = _parse_convertibles(text or "")
    if not convertibles or not convertibles.get("price") or not (
            convertibles.get("principal") or convertibles.get("shares")):
        missing.append("전환사채")
    offering = _parse_offering(text or "")
    if not offering or not offering.get("price") or not offering.get("shares"):
        missing.append("증자")
    atm = _parse_atm(text or "")
    if not atm or not atm.get("amount"):
        missing.append("ATM")
    return missing


def _risk_terms_score(text):
    """조건이 얼마나 채워졌는지(보완 기여도 판정용)."""
    score = 0
    warrants = _parse_warrants(text or "")
    if warrants:
        score += 2 if warrants.get("prices") else 0
        score += 2 if any(e.get("count") for e in warrants.get("entries", [])) else 0
        score += 1 if warrants.get("expiration") else 0
    convertibles = _parse_convertibles(text or "")
    if convertibles:
        score += 2 if convertibles.get("price") else 0
        score += 2 if (convertibles.get("principal") or convertibles.get("shares")) else 0
        score += 1 if convertibles.get("maturity") else 0
    offering = _parse_offering(text or "")
    if offering:
        score += 2 if offering.get("price") else 0
        score += 2 if offering.get("shares") else 0
    atm = _parse_atm(text or "")
    if atm:
        score += 2 if atm.get("amount") else 0
    return score


def parse_sec_submissions(data, limit=8):
    """SEC submissions JSON에서 관련 최근 공시 목록을 뽑는다(최근·우선순위순)."""
    recent = ((data or {}).get("filings") or {}).get("recent") or {}
    forms = recent.get("form") or []
    dates = recent.get("filingDate") or []
    accessions = recent.get("accessionNumber") or []
    docs = recent.get("primaryDocument") or []
    rows = []
    for i, form in enumerate(forms):
        form = str(form or "").strip().upper()
        if form not in _RISK_FORM_PRIORITY:
            continue
        accession = str(accessions[i] if i < len(accessions) else "").strip()
        if not accession:
            continue
        rows.append({
            "form": form,
            "date": str(dates[i] if i < len(dates) else "").strip(),
            "accession": accession,
            "primary_document": str(docs[i] if i < len(docs) else "").strip(),
            "priority": _RISK_FORM_PRIORITY[form],
        })
    # 최근 3년 안의 것만, 우선순위 높은 종류를 먼저 본다.
    cutoff = (datetime.now(timezone.utc) - timedelta(days=3 * 365)).strftime("%Y-%m-%d")
    rows = [r for r in rows if not r["date"] or r["date"] >= cutoff]
    rows.sort(key=lambda r: (r["priority"], _neg_date(r["date"])))
    return rows[:limit]


def _neg_date(date_text):
    try:
        return -int(str(date_text).replace("-", ""))
    except ValueError:
        return 0


def supplement_risk_terms(cik, text, max_filings=6, deadline_seconds=25,
                          submissions_data=None, body_fetcher=None):
    """본문에 없는 워런트·전환사채·ATM·증자 조건을 과거 공시에서 찾아 보완한다.

    반환 dict: text(보완 본문 포함), extra, sources[(종류, 날짜)], searched(설명)
    실패하면 원래 본문 그대로 돌려준다(알림 차단 금지).
    """
    result = {"text": text or "", "extra": "", "sources": [], "searched": ""}
    cik_digits = re.sub(r"\D", "", str(cik or ""))
    if not cik_digits or not _risk_terms_missing(text):
        return result
    cache_key = cik_digits.lstrip("0")
    if submissions_data is None and body_fetcher is None and cache_key in _RISK_SUPPLEMENT_CACHE:
        cached = _RISK_SUPPLEMENT_CACHE[cache_key]
        merged = (text or "") + "\n\n" + cached["extra"]
        return {"text": merged, "extra": cached["extra"],
                "sources": list(cached["sources"]), "searched": cached["searched"]}
    deadline = time.monotonic() + deadline_seconds
    try:
        if submissions_data is None:
            url = f"https://data.sec.gov/submissions/CIK{int(cik_digits):010d}.json"
            raw = fetch_text(url, headers={"Accept": "application/json",
                                           "User-Agent": SEC_USER_AGENT},
                             timeout=15, retries=2)
            submissions_data = json.loads(raw)
        filings = parse_sec_submissions(submissions_data, limit=max_filings)
    except Exception as e:
        log("수집 실패", "SEC 과거 공시 목록", cik_digits, repr(e))
        result["searched"] = "SEC 과거 공시 목록 조회에 실패해"
        return result
    if not filings:
        result["searched"] = "최근 3년 관련 공시 0건을"
        return result
    extra_parts, sources, checked = [], [], 0
    best_score = _risk_terms_score(text)
    for filing in filings:
        if time.monotonic() > deadline or not _risk_terms_missing(
                (text or "") + "\n" + "\n".join(extra_parts)):
            break
        accession = filing["accession"].replace("-", "")
        link = (f"https://www.sec.gov/Archives/edgar/data/{int(cik_digits)}/"
                f"{accession}/{filing['primary_document']}")
        try:
            if body_fetcher is not None:
                body = body_fetcher(filing, link)
            else:
                time.sleep(0.12)
                body = fetch_sec_filing_body(
                    {"link": link, "description": ""}, max_docs=3, timeout=15)
        except Exception as e:
            log("수집 실패", "SEC 과거 공시 본문", filing["form"], repr(e))
            continue
        checked += 1
        if not body:
            continue
        candidate = (text or "") + "\n" + "\n".join(extra_parts + [body])
        new_score = _risk_terms_score(candidate)
        if new_score > best_score:
            extra_parts.append(body)
            sources.append((filing["form"], filing["date"]))
            best_score = new_score
    extra = "\n\n".join(extra_parts)
    oldest = filings[-1]["date"] if filings else ""
    searched = f"최근 공시 {checked}건" + (f"({oldest}까지)" if oldest else "") + "을"
    result = {"text": (text or "") + ("\n\n" + extra if extra else ""),
              "extra": extra, "sources": sources, "searched": searched}
    if body_fetcher is None:
        _RISK_SUPPLEMENT_CACHE[cache_key] = {
            "extra": extra, "sources": sources, "searched": searched}
    return result


# ============================================================
# RSS / Atom 수집
# ============================================================
def parse_feed_items(raw, source, limit=None):
    root = ET.fromstring(raw.encode("utf-8"))
    items = []
    for node in root.iter():
        if not (node.tag.endswith("item") or node.tag.endswith("entry")):
            continue
        fields = {}
        for child in list(node):
            tag = child.tag.split("}")[-1].lower()
            if tag == "link":
                href = child.attrib.get("href", "")
                rel = child.attrib.get("rel", "")
                if href and rel in ("", "alternate"):
                    fields[tag] = href
                elif child.text:
                    fields[tag] = child.text.strip()
            else:
                fields[tag] = "".join(child.itertext()).strip()
        title = clean_text(fields.get("title", ""))
        description = clean_text(
            fields.get("description", "") or fields.get("summary", "") or fields.get("content", "")
        )
        link = (fields.get("link", "") or "").strip()
        guid = (fields.get("guid", "") or fields.get("id", "") or link or title).strip()
        published = clean_text(
            fields.get("pubdate", "") or fields.get("published", "") or fields.get("updated", "")
        )
        cik = ""
        m = re.search(r"\((\d{6,10})\)\s*\((?:Filer|Subject|Reporting)\)", title, re.I)
        if m:
            cik = m.group(1).lstrip("0")
        company = ""
        m = re.match(r"(?:8-K|6-K|4|SC 13D(?:/A)?)\s*-\s*(.+?)\s*\(\d{6,10}\)", title, re.I)
        if m:
            company = m.group(1).strip()
        form_match = re.match(r"(8-K|6-K|4|SC 13D(?:/A)?)\s*-", title, re.I)
        items.append({
            "id": guid,
            "title": title,
            "description": description,
            "link": link,
            "published": published,
            "published_dt": parse_datetime(published),
            "source": source,
            "cik": cik,
            "company": company,
            "form": form_match.group(1).upper() if form_match else "",
            "body": "",
        })
        if limit and len(items) >= limit:
            break
    return items


# ============================================================
# GlobeNewswire 수집 제한 (차단 방지 우선)
# - 전체 피드 7.5분·부분집합 피드 30분 간격, 총 시간당 12회로 제한한다.
# - 같은 실행의 반복 사이클에서는 다시 요청하지 않고 캐시를 재사용한다.
# - 403/429면 짧게 재시도하지 않고 긴 쿨다운을 상태 파일에 남긴다.
# - 차단 우회·IP 교체·위장은 하지 않는다.
# ============================================================
_GNW_RUNTIME = {
    "loaded": False,
    "state": {},
    "persist": True,
    "attempted_urls": set(),
    "cache": {},
    "recovering_bundle": False,
    "skip_logged": False,
}


def _is_globenewswire(url, source=""):
    if str(source or "").strip().lower() == "globenewswire":
        return True
    try:
        host = (urllib.parse.urlparse(str(url or "")).hostname or "").lower()
    except Exception:
        return False
    return host == "globenewswire.com" or host.endswith(".globenewswire.com")


def _gnw_parse_time(value):
    if not value:
        return None
    if isinstance(value, datetime):
        dt = value
    else:
        dt = parse_datetime(str(value))
    if dt is None:
        return None
    return dt if dt.tzinfo else dt.replace(tzinfo=timezone.utc)


def _gnw_retry_after_seconds(value, now):
    """Retry-After(초 또는 HTTP 날짜)를 초로 바꾼다. 없으면 None."""
    text = str(value or "").strip()
    if not text:
        return None
    if text.isdigit():
        return max(0, int(text))
    dt = _gnw_parse_time(text)
    if dt is None:
        return None
    return max(0, int((dt - now).total_seconds()))


def _gnw_cooldown_seconds(consecutive_blocks, retry_after=None):
    """403/429 쿨다운: 최소 1시간, 반복 시 2배씩, Retry-After가 길면 존중."""
    n = max(1, int(consecutive_blocks or 1))
    seconds = min(
        GNW_COOLDOWN_BASE_SECONDS * (2 ** (n - 1)),
        GNW_COOLDOWN_MAX_SECONDS,
    )
    if retry_after is not None:
        seconds = max(seconds, min(int(retry_after), 7 * 24 * 3600))
    return seconds


def _gnw_merge_state(existing, new):
    """상태 병합 시 쿨다운/마지막 시도가 뒤로 가지 않게 단조 병합한다."""
    merged = dict(existing or {})
    new = dict(new or {})
    for key in ("last_attempt_at", "cooldown_until", "last_success_at"):
        old_dt = _gnw_parse_time(merged.get(key))
        new_dt = _gnw_parse_time(new.get(key))
        if new_dt and (old_dt is None or new_dt >= old_dt):
            merged[key] = new_dt.isoformat()
        elif old_dt:
            merged[key] = old_dt.isoformat()
    old_cool = _gnw_parse_time((existing or {}).get("cooldown_until"))
    new_cool = _gnw_parse_time(new.get("cooldown_until"))
    # 성공이 쿨다운 종료 뒤에 있으면 쿨다운을 지운다. 그 전 성공은 쿨다운을 지우지 못한다.
    latest_success = max([d for d in (_gnw_parse_time((existing or {}).get("last_success_at")), _gnw_parse_time(new.get("last_success_at"))) if d], default=None)
    latest_cool = max([d for d in (old_cool, new_cool) if d], default=None)
    if latest_cool and latest_success and latest_success > latest_cool:
        merged["cooldown_until"] = None
        merged["consecutive_blocks"] = 0
        merged["last_status"] = "ok"
        # feeds 병합은 아래에서 계속한다.
        feeds = {}
        for state in (existing or {}, new):
            for url, info in (state.get("feeds") or {}).items():
                if isinstance(info, dict):
                    attempt = _gnw_parse_time(info.get("last_attempt_at"))
                    if attempt:
                        cur = _gnw_parse_time((feeds.get(url) or {}).get("last_attempt_at"))
                        if cur is None or attempt >= cur:
                            feeds[url] = {"last_attempt_at": attempt.isoformat()}
        if feeds:
            merged["feeds"] = feeds
        return merged
    if new_cool and (old_cool is None or new_cool >= old_cool):
        merged["consecutive_blocks"] = int(new.get("consecutive_blocks") or 0)
        if new.get("last_status"):
            merged["last_status"] = new["last_status"]
    elif old_cool:
        merged["consecutive_blocks"] = int((existing or {}).get("consecutive_blocks") or 0)
        if (existing or {}).get("last_status"):
            merged["last_status"] = existing["last_status"]
    else:
        merged["consecutive_blocks"] = int(new.get("consecutive_blocks") or 0)
        if new.get("last_status"):
            merged["last_status"] = new["last_status"]
    # 피드별 마지막 시도 시각도 뒤로 가지 않게 단조 병합한다.
    feeds = {}
    for state in (existing or {}, new):
        for url, info in (state.get("feeds") or {}).items():
            if not isinstance(info, dict):
                continue
            attempt = _gnw_parse_time(info.get("last_attempt_at"))
            if attempt is None:
                continue
            current = _gnw_parse_time((feeds.get(url) or {}).get("last_attempt_at"))
            if current is None or attempt >= current:
                feeds[url] = {"last_attempt_at": attempt.isoformat()}
    if feeds:
        merged["feeds"] = feeds
    return merged


def _gnw_reset_runtime(state=None, persist=True):
    _GNW_RUNTIME["loaded"] = True
    _GNW_RUNTIME["state"] = _gnw_merge_state({}, state or {})
    _GNW_RUNTIME["persist"] = bool(persist)
    _GNW_RUNTIME["attempted_urls"] = set()
    _GNW_RUNTIME["cache"] = {}
    _GNW_RUNTIME["recovering_bundle"] = False
    _GNW_RUNTIME["skip_logged"] = False


def _gnw_state():
    if not _GNW_RUNTIME["loaded"]:
        alerts = load_json(ALERTS_FILE, {})
        state = alerts.get("globenewswire") if isinstance(alerts, dict) else {}
        _GNW_RUNTIME["state"] = _gnw_merge_state({}, state or {})
        _GNW_RUNTIME["loaded"] = True
    return _GNW_RUNTIME["state"]


def _gnw_init_from_alerts(alerts, persist=True):
    """run_once 시작 시 alerts.json의 GlobeNewswire 메타데이터를 불러온다."""
    state = (alerts or {}).get("globenewswire") or {}
    runtime_state = _gnw_state()
    merged = _gnw_merge_state(runtime_state, state)
    # dict를 교체하면 이미 state 참조를 들고 있는 호출자가 분리돼
    # 이후 쿨다운/성공 기록이 저장에서 빠진다. 같은 dict를 제자리 갱신한다.
    runtime_state.clear()
    runtime_state.update(merged)
    _GNW_RUNTIME["loaded"] = True
    _GNW_RUNTIME["persist"] = bool(persist)


def _gnw_persist_state():
    """쿨다운을 즉시 alerts.json의 별도 키에만 단조 병합해 남긴다."""
    if not _GNW_RUNTIME.get("persist", True):
        return
    try:
        alerts = load_json(ALERTS_FILE, {})
        if not isinstance(alerts, dict):
            alerts = {}
        runtime_state = _gnw_state()
        merged = _gnw_merge_state(
            alerts.get("globenewswire") or {}, runtime_state)
        alerts["globenewswire"] = merged
        # 교체가 아니라 제자리 갱신: fetch_feed_items의 로컬 state 참조가
        # 같은 dict를 계속 가리켜야 403 쿨다운과 성공 시각이 저장된다.
        runtime_state.clear()
        runtime_state.update(merged)
        save_json(ALERTS_FILE, alerts)
    except Exception as e:
        log("GlobeNewswire 상태 저장 실패", repr(e))


def _gnw_log_skip(reason, wait_seconds=None):
    if _GNW_RUNTIME.get("skip_logged"):
        return
    _GNW_RUNTIME["skip_logged"] = True
    wait_text = ""
    if wait_seconds:
        wait_text = f", 약 {max(1, round(wait_seconds / 60))}분 뒤 재시도"
    log("GlobeNewswire 수집 스킵", reason + wait_text)


# ============================================================
# 소스별 차단 쿨다운 (GlobeNewswire 외 모든 피드 공통)
# - 한 소스가 403/429로 막히면 그 소스만 쉬고 나머지는 계속 수집한다.
# - 쿨다운 뒤에만 다시 시도하고, 성공하면 자동으로 정상 복귀한다.
# ============================================================
_SOURCE_RUNTIME = {
    "loaded": False,
    "state": {},
    "persist": True,
    "skip_logged": set(),
    "lock": threading.Lock(),
}


def _source_merge_state(existing, new):
    merged = {}
    for state in (existing or {}, new or {}):
        if not isinstance(state, dict):
            continue
        for source, info in state.items():
            if not isinstance(info, dict):
                continue
            current = merged.get(source) or {}
            old_cool = _gnw_parse_time(current.get("cooldown_until"))
            new_cool = _gnw_parse_time(info.get("cooldown_until"))
            if new_cool and (old_cool is None or new_cool >= old_cool):
                merged[source] = dict(info)
            elif not current:
                merged[source] = dict(info)
    return merged


def _source_reset_runtime(state=None, persist=True):
    with _SOURCE_RUNTIME["lock"]:
        _SOURCE_RUNTIME["loaded"] = True
        _SOURCE_RUNTIME["state"] = _source_merge_state({}, state or {})
        _SOURCE_RUNTIME["persist"] = bool(persist)
        _SOURCE_RUNTIME["skip_logged"] = set()


def _source_state():
    if not _SOURCE_RUNTIME["loaded"]:
        alerts = load_json(ALERTS_FILE, {})
        state = alerts.get("source_cooldowns") if isinstance(alerts, dict) else {}
        _SOURCE_RUNTIME["state"] = _source_merge_state({}, state or {})
        _SOURCE_RUNTIME["loaded"] = True
    return _SOURCE_RUNTIME["state"]


def _source_init_from_alerts(alerts, persist=True):
    state = (alerts or {}).get("source_cooldowns") or {}
    with _SOURCE_RUNTIME["lock"]:
        _SOURCE_RUNTIME["state"] = _source_merge_state(_source_state(), state)
        _SOURCE_RUNTIME["loaded"] = True
        _SOURCE_RUNTIME["persist"] = bool(persist)


def _source_persist_state():
    if not _SOURCE_RUNTIME.get("persist", True):
        return
    try:
        alerts = load_json(ALERTS_FILE, {})
        if not isinstance(alerts, dict):
            alerts = {}
        merged = _source_merge_state(
            alerts.get("source_cooldowns") or {}, _source_state())
        alerts["source_cooldowns"] = merged
        _SOURCE_RUNTIME["state"] = merged
        save_json(ALERTS_FILE, alerts)
    except Exception as e:
        log("소스 쿨다운 상태 저장 실패", repr(e))


def _source_cooldown_seconds(consecutive_blocks, retry_after=None):
    n = max(1, int(consecutive_blocks or 1))
    seconds = min(SOURCE_COOLDOWN_BASE_SECONDS * (2 ** (n - 1)),
                  SOURCE_COOLDOWN_MAX_SECONDS)
    if retry_after is not None:
        seconds = max(seconds, min(int(retry_after), 7 * 24 * 3600))
    return seconds


def _fetch_feed_with_cooldown(url, source, limit, fetch_func, now):
    """GlobeNewswire 외 피드 수집. 403/429면 이 소스만 쿨다운한다."""
    now = _gnw_parse_time(now) or datetime.now(timezone.utc)
    with _SOURCE_RUNTIME["lock"]:
        info = dict(_source_state().get(source) or {})
        cooldown_until = _gnw_parse_time(info.get("cooldown_until"))
        if cooldown_until and cooldown_until > now:
            if source not in _SOURCE_RUNTIME["skip_logged"]:
                _SOURCE_RUNTIME["skip_logged"].add(source)
                wait = max(1, round((cooldown_until - now).total_seconds() / 60))
                log("수집 스킵", source, f"403/429 쿨다운 중, 약 {wait}분 뒤 재시도")
            return []
    try:
        raw = fetch_func(url) if fetch_func else fetch_text(
            url, timeout=30, retries=1)
    except urllib.error.HTTPError as e:
        if e.code not in (403, 429):
            raise
        retry_after = None
        try:
            retry_after = _gnw_retry_after_seconds(
                e.headers.get("Retry-After", "") if e.headers else "", now)
        except Exception:
            retry_after = None
        with _SOURCE_RUNTIME["lock"]:
            state = _source_state()
            blocks = int((state.get(source) or {}).get(
                "consecutive_blocks") or 0) + 1
            cooldown = _source_cooldown_seconds(blocks, retry_after)
            state[source] = {
                "consecutive_blocks": blocks,
                "cooldown_until": (now + timedelta(seconds=cooldown)).isoformat(),
                "last_status": f"http_{e.code}",
                "last_attempt_at": now.isoformat(),
            }
        _source_persist_state()
        log("수집 차단", source,
            f"HTTP {e.code}, 약 {max(1, round(cooldown / 60))}분 쿨다운")
        return []
    items = parse_feed_items(raw, source, limit=limit)
    with _SOURCE_RUNTIME["lock"]:
        state = _source_state()
        was_blocked = bool((state.get(source) or {}).get("consecutive_blocks"))
        if was_blocked or (state.get(source) or {}).get("cooldown_until"):
            state[source] = {
                "consecutive_blocks": 0,
                "cooldown_until": None,
                "last_status": "ok",
                "last_success_at": now.isoformat(),
            }
    if was_blocked:
        _source_persist_state()
        log("수집 회복", source, "쿨다운 뒤 정상 수집으로 복귀")
    return items


# ============================================================
# 원문 본문 수집 서킷 브레이커 (피드 쿨다운과 분리)
# - 본문 수집이 403/429로 막히면 그 소스의 본문 수집만 쉰다.
#   피드 수집(source_cooldowns)과 다른 소스는 그대로 계속한다.
# - 서킷이 열린 동안 같은 소스 항목은 네트워크를 치지 않고
#   BodyCircuitOpen으로 보류해, 기존 원문 재시도 예약으로 넘긴다.
# - 상태는 alerts.json의 body_cooldowns 키에 남겨 다음 실행에서도
#   이어진다. seen 등 다른 상태는 건드리지 않는다.
# ============================================================
class BodyCircuitOpen(Exception):
    """서킷이 열려 본문 수집을 건너뛴 경우. 실제 시도는 하지 않았다."""

    def __init__(self, source, cooldown_until):
        super().__init__(f"{source} 원문 수집 서킷 열림")
        self.source = source
        self.cooldown_until = cooldown_until


_BODY_RUNTIME = {
    "loaded": False,
    "state": {},
    "persist": True,
    "skip_logged": {},
    "lock": threading.Lock(),
}


def _body_source_key(item):
    source = str((item or {}).get("source") or "").strip()
    if source.startswith("SEC 공시"):
        return "SEC 공시"
    if source:
        return source
    host = urllib.parse.urlparse(
        str((item or {}).get("link") or "")).netloc.lower()
    return host or "뉴스 원문"


def _body_info_event_time(info):
    times = [t for t in (_gnw_parse_time((info or {}).get("last_success_at")),
                         _gnw_parse_time((info or {}).get("last_attempt_at")))
             if t is not None]
    return max(times) if times else None


def _body_merge_state(existing, new):
    """겹친 실행끼리 서킷 상태가 뒤로 가지 않게 병합한다.

    더 최근 사건(차단 시도/회복 성공)이 이기고, 시각이 같거나
    없으면 더 긴 쿨다운이 이긴다.
    """
    merged = {}
    for state in (existing or {}, new or {}):
        if not isinstance(state, dict):
            continue
        for source, info in state.items():
            if not isinstance(info, dict):
                continue
            current = merged.get(source)
            if not current:
                merged[source] = dict(info)
                continue
            cur_event = _body_info_event_time(current)
            new_event = _body_info_event_time(info)
            if new_event and (cur_event is None or new_event > cur_event):
                merged[source] = dict(info)
            elif new_event == cur_event:
                cur_cool = _gnw_parse_time(current.get("cooldown_until"))
                new_cool = _gnw_parse_time(info.get("cooldown_until"))
                if new_cool and (cur_cool is None or new_cool > cur_cool):
                    merged[source] = dict(info)
    return merged


def _body_reset_runtime(state=None, persist=True):
    with _BODY_RUNTIME["lock"]:
        _BODY_RUNTIME["loaded"] = True
        _BODY_RUNTIME["state"] = _body_merge_state({}, state or {})
        _BODY_RUNTIME["persist"] = bool(persist)
        _BODY_RUNTIME["skip_logged"] = {}


def _body_state():
    if not _BODY_RUNTIME["loaded"]:
        alerts = load_json(ALERTS_FILE, {})
        state = alerts.get("body_cooldowns") if isinstance(alerts, dict) else {}
        _BODY_RUNTIME["state"] = _body_merge_state({}, state or {})
        _BODY_RUNTIME["loaded"] = True
    return _BODY_RUNTIME["state"]


def _body_init_from_alerts(alerts, persist=True):
    state = (alerts or {}).get("body_cooldowns") or {}
    with _BODY_RUNTIME["lock"]:
        _BODY_RUNTIME["state"] = _body_merge_state(_body_state(), state)
        _BODY_RUNTIME["loaded"] = True
        _BODY_RUNTIME["persist"] = bool(persist)


def _body_persist_state():
    if not _BODY_RUNTIME.get("persist", True):
        return
    try:
        alerts = load_json(ALERTS_FILE, {})
        if not isinstance(alerts, dict):
            alerts = {}
        merged = _body_merge_state(
            alerts.get("body_cooldowns") or {}, _body_state())
        alerts["body_cooldowns"] = merged
        _BODY_RUNTIME["state"] = merged
        save_json(ALERTS_FILE, alerts)
    except Exception as e:
        log("원문 서킷 상태 저장 실패", repr(e))


def _body_cooldown_seconds(consecutive_blocks, retry_after=None):
    n = max(1, int(consecutive_blocks or 1))
    seconds = min(BODY_COOLDOWN_BASE_SECONDS * (2 ** (n - 1)),
                  BODY_COOLDOWN_MAX_SECONDS)
    if retry_after is not None:
        seconds = max(seconds, min(int(retry_after), 7 * 24 * 3600))
    return seconds


def _fetch_body_with_circuit(source, fetch_callable, now=None):
    """본문 수집을 서킷 브레이커로 감싼다.

    서킷이 열려 있으면 시도 없이 BodyCircuitOpen을 던진다.
    403/429면 서킷을 열고 원래 HTTPError를 다시 던진다(그 항목은
    실제로 시도한 실패라 기존 재시도 횟수를 소비한다).
    성공하면 차단 기록을 지운다. 다른 오류는 그대로 통과시킨다.
    """
    now = _gnw_parse_time(now) or datetime.now(timezone.utc)
    with _BODY_RUNTIME["lock"]:
        info = dict(_body_state().get(source) or {})
        cooldown_until = _gnw_parse_time(info.get("cooldown_until"))
        if cooldown_until and cooldown_until > now:
            if _BODY_RUNTIME["skip_logged"].get(source) != cooldown_until:
                _BODY_RUNTIME["skip_logged"][source] = cooldown_until
                wait = max(1, round(
                    (cooldown_until - now).total_seconds() / 60))
                log("원문 수집 스킵", source,
                    f"403/429 서킷 열림, 약 {wait}분 뒤 재시도")
            raise BodyCircuitOpen(source, cooldown_until)
    try:
        body = fetch_callable()
    except urllib.error.HTTPError as e:
        if e.code not in (403, 429):
            raise
        retry_after = None
        try:
            retry_after = _gnw_retry_after_seconds(
                e.headers.get("Retry-After", "") if e.headers else "", now)
        except Exception:
            retry_after = None
        with _BODY_RUNTIME["lock"]:
            state = _body_state()
            blocks = int((state.get(source) or {}).get(
                "consecutive_blocks") or 0) + 1
            cooldown = _body_cooldown_seconds(blocks, retry_after)
            state[source] = {
                "consecutive_blocks": blocks,
                "cooldown_until": (now + timedelta(
                    seconds=cooldown)).isoformat(),
                "last_status": f"http_{e.code}",
                "last_attempt_at": now.isoformat(),
            }
            _BODY_RUNTIME["skip_logged"].pop(source, None)
        _body_persist_state()
        log("원문 수집 차단", source,
            f"HTTP {e.code}, 본문 수집만 약 "
            f"{max(1, round(cooldown / 60))}분 쉼")
        raise
    with _BODY_RUNTIME["lock"]:
        state = _body_state()
        was_blocked = bool((state.get(source) or {}).get(
            "consecutive_blocks"))
        if was_blocked or (state.get(source) or {}).get("cooldown_until"):
            state[source] = {
                "consecutive_blocks": 0,
                "cooldown_until": None,
                "last_status": "ok",
                "last_attempt_at": now.isoformat(),
                "last_success_at": now.isoformat(),
            }
    if was_blocked:
        _body_persist_state()
        log("원문 수집 회복", source, "서킷 뒤 본문 수집 정상 복귀")
    return body


_YAHOO_CACHE = {}


def yahoo_cross_check(ticker, item, fetch_func=None, now=None):
    """Yahoo Finance 티커 헤드라인에서 같은 소식이 실렸는지 확인한다.

    강한 촉매 후보의 상세 단계에서만 후보당 1회 조회하고 10분 캐시한다.
    실패하거나 막혀 있으면 조용히 빈 목록을 돌려 상세 알림을 막지 않는다.
    """
    now = _gnw_parse_time(now) or datetime.now(timezone.utc)
    ticker = str(ticker or "").upper().strip()
    if not ticker:
        return []
    cached = _YAHOO_CACHE.get(ticker)
    if cached and (now - cached[0]).total_seconds() < YAHOO_CACHE_SECONDS:
        items = cached[1]
    else:
        url = YAHOO_HEADLINE_RSS.format(
            ticker=urllib.parse.quote(ticker.replace(".", "-")))
        try:
            items = _fetch_feed_with_cooldown(
                url, "Yahoo Finance", 30, fetch_func, now)
        except Exception as e:
            log("수집 실패", "Yahoo Finance", ticker, repr(e))
            items = []
        _YAHOO_CACHE[ticker] = (now, items)
    hkey = headline_key(item.get("title", ""))
    published = item.get("published_dt")
    title_tokens = {w for w in hkey.split() if len(w) >= 4}
    for other in items:
        other_key = headline_key(other.get("title", ""))
        if hkey and other_key == hkey:
            return ["Yahoo Finance"]
        other_published = other.get("published_dt")
        if published and other_published and abs(
                (published - other_published).total_seconds()) > 12 * 3600:
            continue
        other_tokens = {w for w in other_key.split() if len(w) >= 4}
        if title_tokens and other_tokens:
            overlap = len(title_tokens & other_tokens) / min(
                len(title_tokens), len(other_tokens))
            if overlap >= 0.6:
                return ["Yahoo Finance"]
    return []


def fetch_feed_items(url, source, limit=None, fetch_func=None, now=None):
    if not _is_globenewswire(url, source):
        return _fetch_feed_with_cooldown(url, source, limit, fetch_func, now)

    now = _gnw_parse_time(now) or datetime.now(timezone.utc)
    state = _gnw_state()
    cache = _GNW_RUNTIME["cache"]
    if url in cache:
        _gnw_log_skip("이번 실행에서 이미 수집해 캐시 재사용")
        items = cache[url]
        return list(items[:limit]) if limit else list(items)
    if url in _GNW_RUNTIME["attempted_urls"]:
        _gnw_log_skip("이번 실행에서 이미 시도함")
        return []

    cooldown_until = _gnw_parse_time(state.get("cooldown_until"))
    if cooldown_until and cooldown_until > now:
        _gnw_log_skip("403/429 쿨다운 중", (cooldown_until - now).total_seconds())
        return []

    recovering = bool(state.get("consecutive_blocks")) or bool(_GNW_RUNTIME.get("recovering_bundle"))
    # 피드별 간격: 상장사 전체 피드는 7.5분, 실적·M&A 부분집합은 30분.
    # 총 요청량은 시간당 12회로 기존과 같고, 전체 피드 신선도만 높인다.
    interval = (GNW_PUBLIC_INTERVAL_SECONDS if url == GLOBENEWSWIRE_RSS
                else GNW_SUBSET_INTERVAL_SECONDS)
    feeds_state = state.get("feeds") if isinstance(state.get("feeds"), dict) else {}
    feed_attempt = _gnw_parse_time((feeds_state.get(url) or {}).get("last_attempt_at"))
    if feed_attempt is None and not feeds_state:
        # 구버전 상태(묶음 단위 last_attempt_at)에서는 그 시각을 기준으로 삼는다.
        feed_attempt = _gnw_parse_time(state.get("last_attempt_at"))
    if feed_attempt:
        elapsed = (now - feed_attempt).total_seconds()
        if elapsed < interval:
            _gnw_log_skip(
                f"피드 최소 수집 간격 {interval / 60:g}분 대기 중",
                interval - elapsed,
            )
            return []
    # 어떤 피드든 직전 GlobeNewswire 요청과 최소 간격을 띄운다.
    # 쿨다운 회복 직후 보충 수집만 예외로 묶음 수집을 허용한다.
    last_any = _gnw_parse_time(state.get("last_attempt_at"))
    if not recovering and last_any:
        gap = (now - last_any).total_seconds()
        if gap < GNW_GLOBAL_GAP_SECONDS:
            _gnw_log_skip("직전 GlobeNewswire 요청과 간격 대기 중",
                          GNW_GLOBAL_GAP_SECONDS - gap)
            return []

    if recovering:
        _GNW_RUNTIME["recovering_bundle"] = True
    _GNW_RUNTIME["attempted_urls"].add(url)
    state["last_attempt_at"] = now.isoformat()
    feeds_state = dict(feeds_state)
    feeds_state[url] = {"last_attempt_at": now.isoformat()}
    state["feeds"] = feeds_state
    _gnw_persist_state()
    state = _gnw_state()  # 저장 뒤에도 현재 runtime 상태를 다시 잡는다.
    try:
        raw = fetch_func(url) if fetch_func else fetch_text(url, timeout=30, retries=1)
    except urllib.error.HTTPError as e:
        if e.code not in (403, 429):
            raise
        state = _gnw_state()
        retry_after = None
        try:
            retry_after = _gnw_retry_after_seconds(
                e.headers.get("Retry-After", "") if e.headers else "", now)
        except Exception:
            retry_after = None
        blocks = int(state.get("consecutive_blocks") or 0) + 1
        cooldown = _gnw_cooldown_seconds(blocks, retry_after)
        state["consecutive_blocks"] = blocks
        state["cooldown_until"] = (now + timedelta(seconds=cooldown)).isoformat()
        state["last_status"] = f"http_{e.code}"
        _gnw_persist_state()
        log("GlobeNewswire 수집 차단",
            f"HTTP {e.code}, 약 {max(1, round(cooldown / 60))}분 쿨다운")
        return []

    items = parse_feed_items(raw, source, limit=None)
    cache[url] = items
    state = _gnw_state()
    if state.get("consecutive_blocks") or state.get("cooldown_until"):
        state["consecutive_blocks"] = 0
        state["cooldown_until"] = None
    state["last_status"] = "ok"
    state["last_success_at"] = now.isoformat()
    _gnw_persist_state()
    # 쿨다운 뒤 첫 성공은 피드에 남아 있는 항목을 한 번에 보충 수집한다.
    # seen/헤드라인 중복 방지가 이미 처리한 항목의 재발송을 막는다.
    log("GlobeNewswire 수집 성공",
        f"{len(items)}건" + (" (쿨다운 후 보충 수집)" if recovering else ""))
    return list(items[:limit]) if limit else list(items)


def headline_key(title):
    """여러 와이어에 같은 제목으로 실린 보도자료를 하나로 묶는 키."""
    text = html.unescape(str(title or "")).lower()
    text = re.sub(r"^\s*(?:pr newswire|globe ?newswire|business wire|access ?newswire|accesswire|newswire\.com)\s*[-:|]\s*", "", text)
    text = re.sub(r"[^a-z0-9]+", " ", text)
    return " ".join(text.split())


def _source_label(source):
    return {
        "SEC 공시 (8-K)": "SEC 8-K 공시",
        "SEC 공시 (6-K)": "SEC 6-K 공시",
        "SEC 공시 (Form 4)": "SEC Form 4 공시",
        "SEC 공시 (SC 13D)": "SEC SC 13D 공시",
    }.get(source, source or "출처 확인 불가")


def fetch_feeds_parallel(feeds, fetch_func=None):
    """피드를 병렬 수집한다. 결과는 입력 순서대로 (feed, items, error).

    GlobeNewswire는 제한기 상태 보호를 위해 호출 스레드에서 순차 수집하고,
    나머지 피드는 스레드로 동시에 받는다. SEC 피드 2개 동시 요청은
    SEC 권장 한도(초당 10회) 안이다.
    """
    results = [None] * len(feeds)

    def work(index, feed):
        url, source, limit = feed
        try:
            return index, fetch_feed_items(url, source, limit=limit,
                                           fetch_func=fetch_func), None
        except Exception as e:  # 소스별 실패를 로그로 구분하기 위해 반환한다.
            return index, None, e

    others = [(i, f) for i, f in enumerate(feeds)
              if not _is_globenewswire(f[0], f[1])]
    gnw = [(i, f) for i, f in enumerate(feeds)
           if _is_globenewswire(f[0], f[1])]
    if others:
        with concurrent.futures.ThreadPoolExecutor(
                max_workers=min(8, len(others))) as pool:
            futures = [pool.submit(work, i, f) for i, f in others]
            # GlobeNewswire는 제한기를 지키며 이 스레드에서 수집한다.
            for i, f in gnw:
                _, items, error = work(i, f)
                results[i] = (f, items, error)
            for future in futures:
                i, items, error = future.result()
                results[i] = (feeds[i], items, error)
    else:
        for i, f in gnw:
            _, items, error = work(i, f)
            results[i] = (f, items, error)
    return results


_EXPLICIT_TICKER_RE = re.compile(
    r"\((?:NASDAQ|NYSE(?:\s+AMERICAN)?|AMEX)\s*:\s*[A-Z][A-Z0-9.\-]{0,9}\)"
    r"|\b(?:NASDAQ|NYSE(?:\s+AMERICAN)?|AMEX)\s*:\s*\$?[A-Z][A-Z0-9.\-]{0,9}\b"
    r"|\$[A-Z][A-Z0-9.\-]{0,9}\b")


def _quick_strong_item(item, by_ticker, by_cik):
    """제목·요약만으로 티커와 강한 촉매가 확정되는지 빠르게 본다."""
    base = f"{item.get('title', '')}\n{item.get('description', '')}"
    if not strong_matches(detect_catalysts(base)):
        return False
    if item.get("cik"):
        return bool(find_tickers(base, by_ticker, by_cik, item.get("cik", "")))
    if not _EXPLICIT_TICKER_RE.search(base.upper()):
        return False
    return bool(find_tickers(base, by_ticker, by_cik))


def sort_catalyst_entries(entries, by_ticker, by_cik, seen_ids=None):
    """(source, item) 목록을 처리 우선순위로 정렬한다.

    이미 본 항목은 맨 뒤로 보내 새 항목 처리를 늦추지 않는다.
    새 항목 중에서는 제목·요약만으로 강한 촉매가 확정되는 항목을 먼저,
    그다음 SEC 공시, 나머지는 뒤로 보내고 각 그룹 안에서는 최신순이다.
    """
    seen_ids = seen_ids or set()
    def key(entry):
        source, item = entry
        item_id = str(item.get("id") or item.get("link") or item.get("title"))
        if not item_id or item_id in seen_ids:
            group = 3
        elif _quick_strong_item(item, by_ticker, by_cik):
            group = 0
        elif str(source).startswith("SEC 공시"):
            group = 1
        else:
            group = 2
        published = item.get("published_dt")
        stamp = published.timestamp() if published else 0.0
        return (group, -stamp)
    return sorted(entries, key=key)


def _partition_pending_entries(entries, seen_ids, body_retry, now):
    """이미 본 항목과 재시도 대기 항목을 처리 루프 전에 한 번에 분리한다.

    (처리할 목록, 이미 본 건수, 재시도 대기 건수)를 돌려준다.
    예전에는 수백 건의 본 항목·대기 항목도 루프를 한 건씩 돌며
    명령 폴링 확인까지 거쳤고, 같은 항목이 한 피드 묶음에 중복으로
    실리면 두 번 처리될 수도 있었다. 교차 확인용 원본 목록(entries)은
    호출 쪽이 그대로 들고 있고, 여기서는 처리 대상만 거른다.
    """
    pending = []
    seen_skip = 0
    waiting = 0
    queued_ids = set()
    for source, item in entries:
        item_id = str(item.get("id") or item.get("link") or item.get("title"))
        if not item_id or item_id in seen_ids or item_id in queued_ids:
            seen_skip += 1
            continue
        action, _info = _body_retry_next(
            (body_retry or {}).get(item_id), now)
        if action == "wait":
            seen_skip += 1
            waiting += 1
            continue
        queued_ids.add(item_id)
        pending.append((source, item))
    return pending, seen_skip, waiting


def cross_sources(item, ticker, entries, by_ticker, by_cik):
    """같은 소식이 실린 다른 출처 목록. 첫 알림을 늦추지 않는 교차 확인용."""
    own = _source_label(item.get("source", ""))
    hkey = headline_key(item.get("title", ""))
    published = item.get("published_dt")
    found = []
    for source, other in entries:
        label = _source_label(source)
        if label == own or label in found:
            continue
        if hkey and headline_key(other.get("title", "")) == hkey:
            found.append(label)
            continue
        # SEC 공시 제목은 보도자료 제목과 달라 헤드라인이 안 맞는다.
        # 같은 티커이고 발표 시각이 가까우면 교차 확인으로 본다.
        other_published = other.get("published_dt")
        if not (published and other_published):
            continue
        if abs((published - other_published).total_seconds()) > 12 * 3600:
            continue
        other_text = f"{other.get('title', '')}\n{other.get('description', '')}"
        if other.get("cik"):
            tickers = find_tickers(other_text, by_ticker, by_cik,
                                   other.get("cik", ""))
            matched = ticker in tickers
        else:
            matched = bool(re.search(
                r"[:$]\s*\$?" + re.escape(ticker) + r"\b",
                other_text.upper()))
        if matched:
            found.append(label)
    # 신뢰 우선순위: SEC 공시 > 주요 보도자료 와이어 > 금융 매체
    def priority(label):
        if label.startswith("SEC"):
            return 0
        if label == "Yahoo Finance":
            return 2
        return 1
    return sorted(found, key=priority)


def send_two_stage_alert(dispatch, ticker, fast_builder, detail_builder,
                         buttons, dedupe_key, headline_dedupe, sent, title=""):
    """빠른 알림 먼저, 상세는 뒤에. 상세 실패 시 빠른 알림은 재발송하지 않는다."""
    detail_key = dedupe_key + "|detail"
    already_fast = dedupe_key in sent or (
        headline_dedupe and headline_dedupe in sent)
    if not already_fast:
        if not dispatch(ticker, fast_builder, buttons, dedupe_key, title):
            return False
        if headline_dedupe:
            sent[headline_dedupe] = sent.get(dedupe_key, "")
    if detail_key in sent:
        return True
    return dispatch(ticker, lambda number: detail_builder(), buttons,
                    detail_key, title, count_alert=False, allow_over_cap=True)



# ============================================================
# 제외 사유 퍼널 집계 (보도자료 + SEC 8-K/6-K 촉매 경로)
# ============================================================
FUNNEL_EXAMPLE_CAP = 3


def _new_funnel():
    return {
        "checked": 0, "seen_skip": 0, "old_skip": 0, "new_items": 0,
        "no_strong": 0, "general_only": 0, "no_ticker": 0,
        "exchange_excluded": 0, "security_excluded": 0,
        "price_excluded": 0, "duplicate_skip": 0, "alerts_sent": 0,
        "verify_excluded": 0,
        "body_retry_scheduled": 0, "body_circuit_held": 0,
        "body_retry_give_up": 0, "body_retry_waiting": 0,
        "age_5m": 0, "age_30m": 0, "age_old": 0, "age_unknown": 0,
        "source_latest": {},
        "strong_excluded_examples": [], "general_only_examples": [],
    }


def _funnel_example(funnel, kind, text):
    examples = funnel[kind]
    if len(examples) < FUNNEL_EXAMPLE_CAP and text not in examples:
        examples.append(text)


def _funnel_log_lines(funnel):
    """사이클당 퍼널 한 줄 + 대표 사례 최대 각 3줄을 만든다."""
    lines = [
        "확인 {checked}건 · 이미 본 항목 {seen_skip} · 오래된 항목 {old_skip} · "
        "새 항목 {new_items} · 강한 촉매 없음 {no_strong}"
        "(일반 촉매만 {general_only}) · 티커 확인 불가 {no_ticker} · "
        "거래소 제외 {exchange_excluded} · 증권종류 제외 {security_excluded} · "
        "가격 범위 제외 {price_excluded} · 원문 검증 제외 {verify_excluded} · 중복 스킵 {duplicate_skip} · "
        "원문 재시도 보류 {body_retry_scheduled}건"
        "(서킷 보류 {body_circuit_held}건) · 재시도 대기 중 {body_retry_waiting}건 · "
        "재시도 포기 {body_retry_give_up}건 · "
        "알림 발송 {alerts_sent} "
        "(보도자료·SEC 8-K/6-K만, 제외 건수는 티커 기준, "
        "Form 4·13D·거래정지 제외)".format(**funnel)
    ]
    for text in funnel["strong_excluded_examples"]:
        lines.append("강한 촉매 제외 예: " + text)
    for text in funnel["general_only_examples"]:
        lines.append("일반 촉매만 예: " + text)
    lines.append(
        "새 항목 경과: 5분 이내 {age_5m} · 30분 이내 {age_30m} · "
        "그 이상 {age_old} · 시각 미확인 {age_unknown}".format(**funnel))
    latest = funnel.get("source_latest") or {}
    if latest:
        now = datetime.now(timezone.utc)
        parts = []
        for source in sorted(latest):
            dt = latest[source]
            if dt is None:
                parts.append(f"{source} 항목 없음/스킵")
            else:
                minutes = max(0, int((now - dt).total_seconds() // 60))
                kst = dt.astimezone(ZoneInfo("Asia/Seoul")).strftime("%H:%M")
                parts.append(f"{source} 최신 {kst} KST({minutes}분 전)")
        lines.append("소스별 최신: " + " · ".join(parts))
    return lines


# ============================================================
# SEC 8-K 본문 + Exhibit 첨부문서 읽기
# ============================================================
def sec_filing_base(link, description=""):
    text = f"{link} {description}"
    m = re.search(r"/Archives/edgar/data/(\d+)/(\d{18}|\d{10}-\d{2}-\d{6})", text, re.I)
    if m:
        cik, accession = m.group(1), m.group(2).replace("-", "")
        return f"https://www.sec.gov/Archives/edgar/data/{cik}/{accession}/"
    m = re.search(r"accession(?:\s*number)?[:\s]*([0-9]{10}-[0-9]{2}-[0-9]{6})", text, re.I)
    cik_m = re.search(r"/data/(\d+)/", text)
    if m and cik_m:
        accession = m.group(1).replace("-", "")
        return f"https://www.sec.gov/Archives/edgar/data/{cik_m.group(1)}/{accession}/"
    return ""


def _doc_priority(name, doc_type):
    n, t = name.lower(), (doc_type or "").upper()
    if t.startswith("EX-99") or "ex-99" in n or "ex99" in n:
        return 0  # 보도자료 첨부자료를 가장 먼저 읽는다.
    if t == "8-K" or "8-k" in n or "8k" in n:
        return 1
    if t.startswith("EX-10"):
        return 2
    if t.startswith("EX-"):
        return 3
    return 4


def _fetch_sec_filing_body_raw(item, max_docs=6, timeout=30):
    base = sec_filing_base(item.get("link", ""), item.get("description", ""))
    if not base:
        # 인덱스를 만들 수 없으면 링크 페이지 자체라도 읽는다.
        if item.get("link"):
            return clean_text(fetch_text(
                item["link"], timeout=timeout,
                retry_http_codes=(408, 500, 502, 503, 504)))[:300_000]
        return ""

    index = json.loads(fetch_text(
        base + "index.json", headers={"Accept": "application/json"},
        timeout=timeout, retry_http_codes=(408, 500, 502, 503, 504)))
    docs = index.get("directory", {}).get("item", [])
    candidates = []
    for doc in docs:
        name = doc.get("name", "")
        low = name.lower()
        if not name or low.endswith((".jpg", ".png", ".gif", ".xlsx", ".xml", ".xsd", ".zip")):
            continue
        if "index" in low or low.startswith("r") and low.endswith(".htm") and low[1:-4].isdigit():
            continue
        if not low.endswith((".htm", ".html", ".txt")):
            continue
        candidates.append((_doc_priority(name, doc.get("type", "")), name, doc.get("type", "")))
    candidates.sort()

    chunks, total = [], 0
    for _, name, doc_type in candidates[:max_docs]:
        url = base + urllib.parse.quote(name)
        try:
            time.sleep(0.12)  # SEC 권장 요청 간격 준수
            text = clean_text(fetch_text(
                url, timeout=timeout,
                retry_http_codes=(408, 500, 502, 503, 504)))
        except urllib.error.HTTPError as e:
            if e.code in (403, 429):
                raise  # 서킷 브레이커가 받아 SEC 본문 수집을 쉰다.
            log("수집 실패", "SEC 첨부문서", url, repr(e))
            continue
        except Exception as e:
            log("수집 실패", "SEC 첨부문서", url, repr(e))
            continue
        if text:
            chunk = f"[{doc_type or name}]\n{text[:250_000]}"
            chunks.append(chunk)
            total += len(chunk)
            if total >= 700_000:
                break
    return "\n\n".join(chunks)


def fetch_sec_filing_body(item, max_docs=6, timeout=30, now=None):
    return _fetch_body_with_circuit(
        "SEC 공시",
        lambda: _fetch_sec_filing_body_raw(
            item, max_docs=max_docs, timeout=timeout),
        now=now)


def fetch_pr_body(item, now=None):
    if not item.get("link"):
        return ""
    # 429는 내부 재시도하지 않고 서킷 브레이커에 바로 넘긴다.
    return _fetch_body_with_circuit(
        _body_source_key(item),
        lambda: clean_text(fetch_text(
            item["link"], timeout=30,
            retry_http_codes=(408, 500, 502, 503, 504)))[:300_000],
        now=now)


def catalyst_text(item, full_text):
    """촉매 판정용 본문. SEC 법률 첨부문서의 상용구는 제외한다.

    Exhibit 99 보도자료와 8-K/6-K 본문만 촉매 판정에 쓰고, Exhibit 10 같은
    계약서 전문은 워런트·전환사채 조건을 읽는 위험 분석에만 쓴다.
    """
    if not item.get("source", "").startswith("SEC 공시"):
        return full_text
    base_text = f"{item.get('title', '')}\n{item.get('description', '')}"
    body = item.get("body", "")
    sections = re.split(r"\n(?=\[[^\]]+\]\n)", body)
    selected = []
    for section in sections:
        header_match = re.match(r"\[([^\]]+)\]", section)
        header = header_match.group(1).upper() if header_match else ""
        if header.startswith("EX-99") or header in ("8-K", "6-K"):
            selected.append(section)
    if not selected:
        return full_text
    return base_text + "\n" + "\n\n".join(selected)


def _body_only_text(item):
    """제목·요약을 뺀 원문 본문만 돌려준다. SEC는 EX-99/8-K/6-K 구간만."""
    body = item.get("body", "") or ""
    if not item.get("source", "").startswith("SEC 공시"):
        return body
    sections = re.split(r"\n(?=\[[^\]]+\]\n)", body)
    selected = []
    for section in sections:
        header_match = re.match(r"\[([^\]]+)\]", section)
        header = header_match.group(1).upper() if header_match else ""
        if header.startswith("EX-99") or header in ("8-K", "6-K"):
            selected.append(re.sub(r"^\[[^\]]+\]\n", "", section))
    return "\n\n".join(selected) if selected else body


_GATE_COMPLETION = re.compile(
    r"\b(announced|announces|granted|received|obtained|awarded|entered into|"
    r"executed|signed|completed|closed|approved|regained|resumed|resumes|"
    r"lifted|withdrawn|rescinded|met|achieved|secured|won|agreed|effective|"
    r"positive|record|profitable|has been|have been|was|were|is now|"
    r"will resume|resumption|relisted|uplisted)\b", re.I)


def _evidence_subject_ok(evidence, item, company="", ticker=""):
    """근거 문장의 주어가 해당 회사인지 본다. SEC 공시는 제출 회사가 주어다."""
    if item.get("source", "").startswith("SEC 공시"):
        return True
    ev = (evidence or "").lower()
    if re.search(r"\b(the company|its|we|our)\b", ev):
        return True
    if ticker and re.search(r"\b" + re.escape(ticker.lower()) + r"\b", ev):
        return True
    name = normalize_company(company or item.get("company", ""))
    words = [w.lower() for w in name.split() if len(w) >= 3]
    if words and words[0] in ev:
        return True
    # 보도자료 본문 앞부분에 발행 회사 티커·이름이 명시돼 있으면 주어로 본다.
    head = (item.get("body", "") or "")[:2500].upper()
    if ticker and re.search(
            r"(?:NASDAQ|NYSE(?:\s+AMERICAN)?|AMEX)\s*:\s*\$?"
            + re.escape(ticker.upper()) + r"\b", head):
        return True
    if name and name in normalize_company(head):
        return True
    return False


def verify_strong_catalyst(item, company="", ticker="", now=None):
    """강한 촉매 알림 전 원문 검증 게이트.

    (통과 여부, 제외 사유, 본문에서 확인된 강한 촉매 목록)을 돌려준다.
    본문을 실제로 읽었고, 발표일시가 미국 동부 기준 당일이며, 본문 안에
    주어·완료 동사가 확인되는 근거 문장이 있을 때만 통과한다.
    """
    now = now or datetime.now(timezone.utc)
    if item.get("_body_fetch_failed"):
        return False, "원문 본문 수집 실패", []
    body = _body_only_text(item)
    if len((body or "").strip()) < 120:
        return False, "원문 본문 없음(제목·요약만 있음)", []
    published_dt = item.get("published_dt") or parse_datetime(
        item.get("published", ""))
    if not published_dt:
        return False, "발표일시 파싱 실패", []
    eastern = ZoneInfo("America/New_York")
    if published_dt.astimezone(eastern).date() != now.astimezone(eastern).date():
        return False, "발표일시가 미국 동부 기준 당일이 아님", []
    if published_dt > now + timedelta(hours=1):
        return False, "발표일시가 미래 시각", []
    item["_verified_published_dt"] = published_dt
    item["_time_source"] = (
        "SEC 접수 시각" if item.get("source", "").startswith("SEC 공시")
        else "보도자료 발표 시각")
    verified = []
    for match in strong_matches(detect_catalysts(body)):
        evidence = match.get("evidence", "")
        if not evidence:
            continue
        if _CONDITIONAL_PHRASE.search(evidence) and not _COMPLETION_VERB.search(evidence):
            continue
        if re.search(r"\bno assurance\b", evidence, re.I):
            continue
        if not _GATE_COMPLETION.search(evidence):
            continue
        if not _evidence_subject_ok(evidence, item, company, ticker):
            continue
        verified.append(match)
    if not verified:
        return False, "본문에서 주어·완료 동사가 확인되는 촉매 근거 문장 없음", []
    item["_verified_labels"] = [m["label"] for m in verified]
    return True, "", verified



def _sec_body_stale(item, full_text):
    """SEC 본문 서명 날짜가 당일(ET)보다 2일 이상 옛날이면 True."""
    if not item.get("source", "").startswith("SEC 공시"):
        return False
    today = datetime.now(ZoneInfo("America/New_York")).date()
    dates = []
    for m in re.finditer(
            r"Date:\s*(January|February|March|April|May|June|July|August|"
            r"September|October|November|December)\s+(\d{1,2}),\s+(\d{4})",
            full_text or ""):
        try:
            dates.append(datetime.strptime(
                f"{m.group(1)} {m.group(2)}, {m.group(3)}",
                "%B %d, %Y").date())
        except ValueError:
            pass
    return bool(dates) and (today - max(dates)).days > 2


def enrich_item(item, by_ticker, by_cik):
    """원문 본문을 실제로 가져온다. 제목·요약만으로 강한 촉매를 확정하지 않는다.

    GlobeNewswire는 차단 방지를 위해 제목·요약에서 강한 촉매 후보가
    잡힌 항목만 원문을 읽는다. 원문 수집이 실패하면
    item["_body_fetch_failed"]를 세워 재시도를 예약할 수 있게 한다.
    서킷이 열려 시도 없이 건너뛴 경우 item["_body_circuit_open"]도
    세워, 재시도 횟수를 소비하지 않고 보류하게 한다.
    """
    base_text = f"{item['title']}\n{item['description']}"
    item["_body_fetch_failed"] = False
    item["_body_circuit_open"] = False
    item["_body_circuit_until"] = None
    if item.get("body"):
        return f"{base_text}\n{item.get('body', '')}"
    if item["source"].startswith("SEC 공시"):
        try:
            item["body"] = fetch_sec_filing_body(item)
        except BodyCircuitOpen as e:
            item["_body_fetch_failed"] = True
            item["_body_circuit_open"] = True
            item["_body_circuit_until"] = e.cooldown_until
        except Exception as e:
            item["_body_fetch_failed"] = True
            log("수집 실패", "SEC 공시 본문", item.get("link", ""), repr(e))
    elif _is_globenewswire(item.get("link", ""), item.get("source", "")) \
            and not strong_matches(detect_catalysts(base_text)):
        item["body"] = ""
    else:
        try:
            item["body"] = fetch_pr_body(item)
        except BodyCircuitOpen as e:
            item["_body_fetch_failed"] = True
            item["_body_circuit_open"] = True
            item["_body_circuit_until"] = e.cooldown_until
        except Exception as e:
            item["_body_fetch_failed"] = True
            log("수집 실패", "뉴스 원문", item.get("link", ""), repr(e))
    return f"{base_text}\n{item.get('body', '')}"

# 원문 수집 실패 항목 재시도: 제목·요약만으로 판정이 안 선 항목을
# '강한 촉매 없음'으로 확정해 seen에 넣으면 원문에만 촉매·티커가 있는
# 뉴스를 영영 놓친다. 그렇다고 2분마다 같은 원문을 다시 긁으면
# 차단만 길어지므로, 간격을 두고 제한 횟수만 다시 본다.
BODY_RETRY_MAX = 3            # 실패 후 다시 시도하는 최대 횟수
BODY_RETRY_INTERVAL_MIN = 30  # 재시도 간격(분)
# 서킷 보류는 재시도 횟수를 소비하지 않아, 상한이 없으면 같은 항목이
# 무기한 보류로 남아 대기 큐가 수백 건까지 쌓인다(2026-12-23 점검 약 300건).
BODY_RETRY_HOLD_MAX = 6       # 서킷 보류 최대 횟수
BODY_RETRY_MAX_AGE_HOURS = 12  # 첫 보류 후 이 시간이 지나면 만료(당일 뉴스만 봄)
BODY_RETRY_QUEUE_MAX = 100    # 재시도 대기 큐 상한(최신 항목 우선 유지)


def _body_retry_first_seen(state, now):
    """재시도 항목이 처음 보류된 시각. 구버전 상태는 updated로 대신한다."""
    if isinstance(state, dict):
        for key in ("first_seen", "updated"):
            parsed = _parse_bar_time(state.get(key))
            if parsed is not None:
                return parsed
    return now


def _prune_body_retry(body_retry, now):
    """만료된 재시도 기록을 버리고 큐 상한을 넘으면 오래된 것부터 버린다.

    (남은 dict, 버린 건수)를 돌려준다. 알림 기준은 바꾸지 않고
    원문을 끝내 못 읽은 오래된 항목의 대기만 정리한다.
    """
    if not isinstance(body_retry, dict):
        return {}, 0
    cutoff = now - timedelta(hours=BODY_RETRY_MAX_AGE_HOURS)
    kept = {}
    for key, state in body_retry.items():
        if not isinstance(state, dict):
            continue
        if _body_retry_first_seen(state, now) < cutoff:
            continue
        kept[key] = state
    dropped = len(body_retry) - len(kept)
    if len(kept) > BODY_RETRY_QUEUE_MAX:
        ordered = sorted(
            kept.items(),
            key=lambda kv: _parse_bar_time(kv[1].get("updated"))
            or _body_retry_first_seen(kv[1], now),
            reverse=True)
        dropped += len(kept) - BODY_RETRY_QUEUE_MAX
        kept = dict(ordered[:BODY_RETRY_QUEUE_MAX])
    return kept, dropped


def _body_retry_next(state, now):
    """재시도 상태로 다음 행동을 정한다.

    돌려주는 값: ("wait", 다음 시각) 아직 기다릴 때,
    ("retry", 지금까지 실패 횟수) 지금 다시 봐도 될 때,
    ("give_up", 실패 횟수) 재시도를 다 써서 포기할 때.
    """
    if not isinstance(state, dict):
        return "retry", 0
    attempts = int(state.get("attempts", 0) or 0)
    if _body_retry_first_seen(state, now) < now - timedelta(
            hours=BODY_RETRY_MAX_AGE_HOURS):
        return "give_up", attempts
    if attempts > BODY_RETRY_MAX:
        return "give_up", attempts
    next_at = _parse_bar_time(state.get("next_retry"))
    if next_at is not None and now < next_at:
        return "wait", next_at
    return "retry", attempts


def _body_retry_schedule(state, now, count_attempt=True, retry_at=None):
    """원문 수집이 또 실패했을 때의 새 재시도 상태를 만든다.

    (새 상태, 예약 여부)를 돌려준다. 예약 여부가 False면 재시도를
    다 쓴 것이므로 호출 쪽이 항목을 seen으로 확정하면 된다.
    서킷이 열려 시도 없이 건너뛴 보류는 count_attempt=False로
    횟수를 소비하지 않고, retry_at(서킷 종료 시각)에 다시 본다.
    """
    attempts = int((state or {}).get("attempts", 0) or 0)
    holds = int((state or {}).get("holds", 0) or 0)
    first_seen = _body_retry_first_seen(state, now)
    if first_seen < now - timedelta(hours=BODY_RETRY_MAX_AGE_HOURS):
        return None, False
    if count_attempt:
        attempts += 1
        if attempts > BODY_RETRY_MAX:
            return None, False
    else:
        holds += 1
        if holds > BODY_RETRY_HOLD_MAX:
            return None, False
    next_retry = retry_at or (now + timedelta(
        minutes=BODY_RETRY_INTERVAL_MIN))
    if next_retry <= now:
        next_retry = now + timedelta(minutes=BODY_RETRY_INTERVAL_MIN)
    return {
        "attempts": attempts,
        "holds": holds,
        "first_seen": first_seen.isoformat(),
        "next_retry": next_retry.isoformat(),
        "updated": now.isoformat(),
    }, True

# ============================================================
# Alpaca IEX 참고 정보 (없어도 알림은 발송한다)
# ============================================================
def _alpaca_get(path):
    url = "https://data.alpaca.markets" + path
    raw = fetch_text(url, headers={
        "APCA-API-KEY-ID": ALPACA_API_KEY,
        "APCA-API-SECRET-KEY": ALPACA_SECRET_KEY,
        "Accept": "application/json",
    }, timeout=15, retries=2)
    return json.loads(raw)


# IEX 조기 신호: 최근 5분 IEX 거래량을 직전 60분 IEX 거래량 기준선과 비교한다.
# 전체시장 거래량이 아니므로 강한 경우에만 매집 점수에 최대 +3점 보너스로 반영한다.
IEX_EARLY_MIN_RATIO = 2.5
IEX_EARLY_MIN_VOLUME = 10000.0
IEX_EARLY_MIN_DOLLAR_VOLUME = 5000.0
IEX_EARLY_MIN_BASELINE = 1000.0
IEX_EARLY_MAX_BONUS = 3.0


def _parse_bar_time(value):
    try:
        dt = datetime.fromisoformat(str(value).replace("Z", "+00:00"))
    except (TypeError, ValueError):
        return None
    if dt.tzinfo is None:
        dt = dt.replace(tzinfo=timezone.utc)
    return dt.astimezone(timezone.utc)


def compute_iex_early_signal(bars, now=None, price=None):
    """1분 IEX 봉으로 최근 5분 거래량 배율을 계산한다.

    최근 구간은 진행 중인 분을 제외한 마지막 완료 5분, 기준선은 그 직전
    60분을 5분 구간 12개로 나눈 거래량의 중앙값이다. 자료가 오래됐거나
    기준선이 불안정하면 빈 dict를 돌려줘 표시와 보너스를 모두 생략한다.
    """
    now = now or datetime.now(timezone.utc)
    if now.tzinfo is None:
        now = now.replace(tzinfo=timezone.utc)
    recent_end = now.replace(second=0, microsecond=0)
    recent_start = recent_end - timedelta(minutes=5)
    baseline_start = recent_start - timedelta(minutes=60)
    recent_volume = 0.0
    recent_dollar = 0.0
    recent_trades = 0.0
    recent_minutes = 0
    baseline_buckets = [0.0] * 12
    baseline_minutes = 0
    latest = None
    for bar in bars or []:
        if not isinstance(bar, dict):
            continue
        when = _parse_bar_time(bar.get("t"))
        try:
            volume = float(bar.get("v"))
        except (TypeError, ValueError):
            continue
        if when is None or volume < 0:
            continue
        if latest is None or when > latest:
            latest = when
        if recent_start <= when < recent_end:
            recent_volume += volume
            recent_minutes += 1
            try:
                recent_trades += float(bar.get("n") or 0)
            except (TypeError, ValueError):
                pass
            try:
                vwap = float(bar.get("vw"))
            except (TypeError, ValueError):
                vwap = float(price) if price else 0.0
            recent_dollar += volume * vwap
        elif baseline_start <= when < recent_start:
            idx = int((when - baseline_start).total_seconds() // 300)
            if 0 <= idx < 12:
                baseline_buckets[idx] += volume
                baseline_minutes += 1
    if latest is None or latest < recent_end - timedelta(minutes=7):
        return {}
    # 장 시작 직후나 거래가 거의 없는 종목은 기준선이 불안정하므로 생략한다.
    if recent_minutes < 3 or baseline_minutes < 24:
        return {}
    # 기준선 구간이 같은 미국 동부 날짜여야 한다(전날 마감과 섞지 않음).
    et = ZoneInfo("America/New_York")
    if baseline_start.astimezone(et).date() != recent_end.astimezone(et).date():
        return {}
    ordered = sorted(baseline_buckets)
    baseline = (ordered[5] + ordered[6]) / 2.0
    if baseline < IEX_EARLY_MIN_BASELINE or recent_volume <= 0:
        return {}
    if recent_dollar <= 0 and price:
        recent_dollar = recent_volume * float(price)
    return {
        "iex_early_ratio": recent_volume / baseline,
        "iex_early_volume": recent_volume,
        "iex_early_dollar_volume": recent_dollar,
        "iex_early_baseline": baseline,
        "iex_early_trades": recent_trades,
    }


def _iex_early_bonus(market, indicators=None):
    """강한 IEX 조기 신호의 보너스(0~3점)를 판정한다. 조건 미달이면 None."""
    market = market or {}
    ind = indicators or {}
    if ind.get("distribution"):
        return None
    try:
        ratio = float(market.get("iex_early_ratio"))
        volume = float(market.get("iex_early_volume"))
        baseline = float(market.get("iex_early_baseline"))
        change = float(market.get("change_pct"))
    except (TypeError, ValueError):
        return None
    dollar = market.get("iex_early_dollar_volume")
    try:
        dollar = float(dollar) if dollar is not None else None
    except (TypeError, ValueError):
        dollar = None
    if dollar is None and market.get("price"):
        dollar = volume * float(market["price"])
    trades = market.get("iex_early_trades")
    try:
        trades = float(trades) if trades is not None else None
    except (TypeError, ValueError):
        trades = None
    if ratio < IEX_EARLY_MIN_RATIO:
        return None
    if volume < IEX_EARLY_MIN_VOLUME:
        return None
    if dollar is None or dollar < IEX_EARLY_MIN_DOLLAR_VOLUME:
        return None
    if baseline < IEX_EARLY_MIN_BASELINE:
        return None
    if trades is not None and trades < 20:
        return None
    # 이미 과열됐거나 급락 중인 종목에는 조기 신호 보너스를 주지 않는다.
    if change >= 15 or change < -5:
        return None
    if ratio >= 5:
        bonus = 3.0
    elif ratio >= 3.5:
        bonus = 2.0
    else:
        bonus = 1.0
    return {
        "ratio": ratio, "bonus": min(bonus, IEX_EARLY_MAX_BONUS),
        "volume": volume, "dollar_volume": dollar, "baseline": baseline,
    }


def _apply_iex_early_bonus(score, bonus):
    """100점 상한을 지키며 (최종 점수, 실제 반영 점수)를 돌려준다."""
    score = max(0.0, min(100.0, float(score)))
    applied = max(0.0, min(float(bonus or 0), 100.0 - score))
    return round(score + applied, 1), round(applied, 1)


def format_iex_early_line(result):
    """매집 결과에 실제 반영된 IEX 조기 신호를 한 줄로 표시한다."""
    early = (result or {}).get("iex_early") or {}
    applied = early.get("applied_bonus")
    ratio = early.get("ratio")
    if not applied or ratio is None:
        return ""
    applied_text = f"{float(applied):g}"
    return (f"⚡ IEX 조기 신호: 최근 5분 거래량 평소의 {float(ratio):.1f}배 "
            f"(+{applied_text}점, IEX만, 전체 거래량 아님)")


def get_alpaca_info(ticker, fast=False):
    info = {
        "price": None, "volume": None, "avg_volume": None,
        "ratio": None, "note": "", "prev_close": None, "change_pct": None,
        "sip_avg_volume": None, "prev_volume": None, "prev_ratio": None,
        "recent_volumes": [], "day_high": None, "day_low": None, "day_close": None,
        "day_open": None, "vwap": None, "bars": [],
        "iex_early_ratio": None, "iex_early_volume": None,
        "iex_early_dollar_volume": None, "iex_early_baseline": None,
        "iex_early_trades": None,
    }
    if not ALPACA_API_KEY or not ALPACA_SECRET_KEY:
        info["note"] = "Alpaca 키가 설정되지 않아 확인 불가"
        return info
    symbol = urllib.parse.quote(ticker.replace(".", "-"), safe="")
    try:
        snap = _alpaca_get(f"/v2/stocks/{symbol}/snapshot?feed=iex")
        latest = snap.get("latestTrade") or {}
        # IEX 체결이 오래됐으면 전체시장(SIP, 15분 지연) 최신 체결을 쓴다.
        try:
            iex_t = parse_datetime(str(latest.get("t") or ""))
            if iex_t is None or (datetime.now(timezone.utc) - iex_t).total_seconds() > 900:
                sip_snap = _alpaca_get(f"/v2/stocks/{symbol}/snapshot?feed=sip")
                sip_latest = sip_snap.get("latestTrade") or {}
                sip_t = parse_datetime(str(sip_latest.get("t") or ""))
                if sip_latest.get("p") and (iex_t is None or (sip_t and sip_t > iex_t)):
                    snap = sip_snap
                    latest = sip_latest
        except Exception:
            pass
        daily = snap.get("dailyBar") or {}
        prev_daily = snap.get("prevDailyBar") or {}
        info["price"] = latest.get("p") or daily.get("c")
        info["volume"] = daily.get("v")
        info["iex_volume"] = daily.get("v")
        info["prev_close"] = prev_daily.get("c")
        info["prev_volume"] = prev_daily.get("v")
        info["day_high"] = daily.get("h")
        info["day_low"] = daily.get("l")
        info["day_close"] = daily.get("c")
        info["day_open"] = daily.get("o")
        info["vwap"] = daily.get("vw")
    except Exception as e:
        log("수집 실패", "Alpaca snapshot", ticker, repr(e))
        info["note"] = "Alpaca 시세 조회 실패"
    if fast and info.get("price") is not None:
        # 빠른 알림용: 스냅샷만으로 가격 필터와 등락률을 확정하고,
        # 일봉·SIP·IEX 분봉 조회는 상세 단계로 미룬다.
        if info.get("prev_close"):
            info["change_pct"] = (float(info["price"]) / float(info["prev_close"]) - 1) * 100
        return info
    try:
        # 과거 일봉 지표(OBV·CMF 등)는 전체시장 SIP로 계산한다(15분 지연 허용 범위).
        end_dt = datetime.now(timezone.utc) - timedelta(minutes=16)
        start = (end_dt - timedelta(days=95)).strftime("%Y-%m-%d")
        try:
            bars_data = _alpaca_get(
                f"/v2/stocks/{symbol}/bars?timeframe=1Day&start={start}"
                f"&end={end_dt.strftime('%Y-%m-%dT%H:%M:%SZ')}"
                f"&limit=60&feed=sip&sort=desc"
            )
            if not (bars_data.get("bars")):
                raise ValueError("SIP bars empty")
        except Exception:
            bars_data = _alpaca_get(
                f"/v2/stocks/{symbol}/bars?timeframe=1Day&start={start}"
                f"&limit=60&feed=iex&sort=desc"
            )
        bars = bars_data.get("bars") or []
        today = datetime.now(ZoneInfo("America/New_York")).strftime("%Y-%m-%d")
        # 지표 계산용 일봉은 오래된 것부터 정렬해 보관한다(오늘 봉은 스냅샷으로 대체).
        info["bars"] = [
            {"t": b.get("t", ""), "o": b.get("o"), "h": b.get("h"), "l": b.get("l"),
             "c": b.get("c"), "v": b.get("v"), "vw": b.get("vw")}
            for b in reversed(bars)
            if b.get("c") is not None and b.get("v") is not None
            and not str(b.get("t", "")).startswith(today)
        ]
        if info["bars"] and info["prev_close"] is None:
            info["prev_close"] = info["bars"][-1].get("c")
        past_volumes = [float(b["v"]) for b in reversed(info["bars"])][:20]
        if past_volumes:
            info["avg_volume"] = sum(past_volumes) / len(past_volumes)
            if info["prev_volume"] is None:
                info["prev_volume"] = past_volumes[0]
            info["recent_volumes"] = list(reversed(past_volumes[:5]))
        if info["volume"] is None and bars:
            info["volume"] = bars[0].get("v")
        if info["price"] is None and bars:
            info["price"] = bars[0].get("c")
    except Exception as e:
        log("수집 실패", "Alpaca bars", ticker, repr(e))
        if not info["note"]:
            info["note"] = "Alpaca 거래량 조회 실패"
    # 15분 지연 SIP 일봉으로 전체시장 평균거래량을 따로 계산한다.
    try:
        end = datetime.now(timezone.utc) - timedelta(minutes=16)
        start = end - timedelta(days=45)
        sip_data = _alpaca_get(
            f"/v2/stocks/{symbol}/bars?timeframe=1Day"
            f"&start={start.strftime('%Y-%m-%dT%H:%M:%SZ')}"
            f"&end={end.strftime('%Y-%m-%dT%H:%M:%SZ')}"
            f"&limit=30&feed=sip&sort=desc"
        )
        today_et = datetime.now(ZoneInfo("America/New_York")).strftime("%Y-%m-%d")
        for b in (sip_data.get("bars") or []):
            if b.get("v") is not None and str(b.get("t", "")).startswith(today_et):
                info["sip_volume"] = float(b["v"])
                break
        sip_volumes = [
            float(b["v"]) for b in (sip_data.get("bars") or [])
            if b.get("v") is not None and not str(b.get("t", "")).startswith(today_et)
        ][:20]
        if sip_volumes:
            info["sip_avg_volume"] = sum(sip_volumes) / len(sip_volumes)
    except Exception as e:
        log("수집 실패", "Alpaca SIP 평균거래량", ticker, repr(e))
    try:
        iex_data = _alpaca_get(
            f"/v2/stocks/{symbol}/bars?timeframe=1Day&start={(datetime.now(timezone.utc)-timedelta(days=45)).strftime('%Y-%m-%d')}"
            f"&limit=25&feed=iex&sort=desc"
        )
        today_et2 = datetime.now(ZoneInfo("America/New_York")).strftime("%Y-%m-%d")
        iex_vols = [float(b["v"]) for b in (iex_data.get("bars") or []) if b.get("v") is not None and not str(b.get("t","")).startswith(today_et2)][:20]
        if iex_vols and info.get("iex_volume") is not None:
            info["iex_ratio"] = float(info["iex_volume"]) / (sum(iex_vols)/len(iex_vols))
    except Exception:
        pass
    try:
        # 최근 5분 IEX 거래량 조기 신호(표시·최대 +3점 보너스용).
        # 보너스 대상이 될 수 있는 종목만 조회해 API 호출을 아낀다.
        # 실패하거나 기준선이 불안정하면 조용히 생략한다.
        _price = float(info["price"]) if info.get("price") else None
        _change = ((_price / float(info["prev_close"]) - 1) * 100
                   if _price and info.get("prev_close") else None)
        if not (_price and 0.10 <= _price < 3.00
                and _change is not None and -5 <= _change < 15
                and float(info.get("iex_volume") or 0) >= IEX_EARLY_MIN_VOLUME):
            raise ValueError("IEX 조기 신호 조회 대상 아님")
        minute_end = datetime.now(timezone.utc)
        minute_start = minute_end - timedelta(minutes=90)
        minute_data = _alpaca_get(
            f"/v2/stocks/{symbol}/bars?timeframe=1Min"
            f"&start={minute_start.strftime('%Y-%m-%dT%H:%M:%SZ')}"
            f"&end={minute_end.strftime('%Y-%m-%dT%H:%M:%SZ')}"
            f"&limit=200&feed=iex&sort=asc"
        )
        info.update(compute_iex_early_signal(
            minute_data.get("bars") or [], now=minute_end,
            price=info.get("price")))
    except Exception:
        pass
    if info.get("sip_volume") is not None and info.get("sip_avg_volume"):
        # 전체시장 거래량끼리 비교(15분 지연). IEX 오늘 거래량과 섞지 않는다.
        info["ratio"] = float(info["sip_volume"]) / float(info["sip_avg_volume"])
        info["volume"] = info["sip_volume"]
    elif info["volume"] is not None and info["avg_volume"]:
        info["ratio"] = float(info["volume"]) / float(info["avg_volume"])
    if info["volume"] is not None and info["prev_volume"]:
        info["prev_ratio"] = float(info["volume"]) / float(info["prev_volume"])
    if info["price"] is not None and info["prev_close"]:
        info["change_pct"] = (float(info["price"]) / float(info["prev_close"]) - 1) * 100
    return info


def _fmt_num(value):
    return f"{float(value):,.0f}주" if value is not None else "확인 불가"


def _rvol_text(ratio, volume=None):
    """RVOL 표시. 데이터가 비었거나 거래량이 극히 적으면 그렇게 말한다."""
    if ratio is None:
        return "RVOL 데이터 부족(확인 불가)"
    try:
        ratio = float(ratio)
    except (TypeError, ValueError):
        return "RVOL 데이터 부족(확인 불가)"
    if ratio <= 0:
        return "RVOL 데이터 부족(거래량 없음)"
    if ratio < 0.01:
        return "RVOL 0.01x 미만(거래량 극히 적어 지표 의미 없음)"
    text = f"RVOL {ratio:.2f}x"
    if volume is not None and float(volume) < 5000:
        text += "(거래량 극히 적어 신뢰도 낮음)"
    return text



# ============================================================
# 판단 재료: 공매도, 핵심 숫자
# ============================================================
_SHORT_CACHE = {}


def _find_dict_with_key(data, key):
    if isinstance(data, dict):
        if key in data:
            return data
        for value in data.values():
            found = _find_dict_with_key(value, key)
            if found is not None:
                return found
    elif isinstance(data, list):
        for value in data:
            found = _find_dict_with_key(value, key)
            if found is not None:
                return found
    return None


def _first_number(data, keys):
    if isinstance(data, dict):
        for key in keys:
            value = data.get(key)
            if isinstance(value, (int, float)) and not isinstance(value, bool):
                return float(value)
        for value in data.values():
            found = _first_number(value, keys)
            if found is not None:
                return found
    elif isinstance(data, list):
        for value in data:
            found = _first_number(value, keys)
            if found is not None:
                return found
    return None


def parse_short_interest_response(data):
    """quotelinks(FINRA 기반) 응답 형식이 조금 달라도 핵심 숫자만 뽑는다."""
    row = _find_dict_with_key(data, "short_interest") or (data if isinstance(data, dict) else {})
    short_shares = _first_number(row, ("short_interest", "shares_short", "shortInterest"))
    days = _first_number(row, ("days_to_cover", "daysToCover"))
    percent = _first_number(row, (
        "short_percent_shares_outstanding", "short_percent_of_shares_outstanding",
        "short_percentage", "short_percent", "si_float",
    ))
    if percent is not None and 0 < percent <= 1:
        percent *= 100
    float_shares = _first_number(data, (
        "float_shares", "shares_float", "free_float", "float", "total_float",
    ))
    outstanding = _first_number(data, ("shares_outstanding", "sharesOutstanding"))
    settlement = ""
    if isinstance(row, dict):
        settlement = str(row.get("settlement_date") or row.get("settlementDate") or row.get("date") or "")
    if short_shares is None and days is None and percent is None:
        return {}
    return {
        "short_shares": short_shares,
        "days_to_cover": days,
        "short_percent": percent,
        "float_shares": float_shares,
        "shares_outstanding": outstanding,
        "settlement_date": settlement[:10],
    }


def get_short_interest(ticker):
    ticker = ticker.upper()
    if ticker in _SHORT_CACHE:
        return _SHORT_CACHE[ticker]
    result = {}
    try:
        raw = fetch_text(
            SHORT_INTEREST_API.format(ticker=urllib.parse.quote(ticker)),
            headers={"Accept": "application/json"}, timeout=12, retries=1,
        )
        result = parse_short_interest_response(json.loads(raw))
    except Exception as e:
        log("수집 실패", "공매도 자료", ticker, repr(e))
    _SHORT_CACHE[ticker] = result
    return result


def extract_key_numbers(text):
    """계약금액·환자수·매출 같은 핵심 숫자를 한국어로 뽑는다."""
    found = []
    patterns = [
        ("계약·수주 규모", r"\$\s*" + _NUM + _SCALE + r"[^.]{0,60}\b(?:contract|award|order|agreement)\b"),
        ("계약·수주 규모", r"\b(?:contract|award|order|agreement)\b[^$.]{0,60}\$\s*" + _NUM + _SCALE),
        ("선급금", r"\$\s*" + _NUM + _SCALE + r"[^.]{0,40}\bupfront\b"),
        ("선급금", r"\bupfront\b[^$.]{0,40}\$\s*" + _NUM + _SCALE),
        ("마일스톤", r"\$\s*" + _NUM + _SCALE + r"[^.]{0,40}\bmilestone"),
        ("매출", r"\brevenue\b[^$.]{0,50}\$\s*" + _NUM + _SCALE),
        ("매출", r"\$\s*" + _NUM + _SCALE + r"[^.]{0,30}\brevenue\b"),
    ]
    seen_labels = set()
    for label, pattern in patterns:
        if label in seen_labels:
            continue
        for sentence in _relevant_sentences(text, pattern, limit=5):
            value = _first_scaled(sentence, (pattern,))
            if value:
                found.append(f"{label} {_fmt_money(value)}")
                seen_labels.add(label)
                break
    patient = re.search(r"\b([\d,]+)\s+(?:patients|participants|subjects)\b", text or "", re.I)
    if patient:
        found.append(f"임상 대상 {int(patient.group(1).replace(',', '')):,}명")
    return found[:4]


def _elapsed_text(item, now=None):
    published_dt = item.get("published_dt") or parse_datetime(item.get("published", ""))
    if not published_dt:
        return ""
    minutes = int(((now or datetime.now(timezone.utc)) - published_dt).total_seconds() // 60)
    if minutes < 0:
        return "발표 직후"
    if minutes < 60:
        return f"발표 후 {minutes}분"
    if minutes < 60 * 24:
        return f"발표 후 {minutes // 60}시간 {minutes % 60}분"
    return f"발표 후 {minutes // (60 * 24)}일"


def compute_trader_indicators(market, float_shares=None, shares_outstanding=None):
    """전문 트레이더 매집 지표를 일봉으로 계산한다. 실패한 항목은 빼고 반환한다.

    근거: StockCharts ChartSchool(CMF/OBV), Nasdaq(RVOL·low float),
    Schwab(VWAP·accumulation stage). FINRA 다크풀/ATS는 지연 공개라 제외한다.
    """
    ind = {}
    try:
        price = float(market["price"]) if market.get("price") else None
    except (TypeError, ValueError):
        price = None
    volume = market.get("volume")
    if market.get("ratio") is not None:
        ind["rvol20"] = float(market["ratio"])
    if market.get("iex_ratio") is not None:
        ind["iex_ratio"] = float(market["iex_ratio"])
    if market.get("prev_ratio") is not None:
        ind["rvol_prev"] = float(market["prev_ratio"])
    if price and volume:
        ind["dollar_volume"] = price * float(volume)
    base_shares = float_shares or shares_outstanding
    if volume and base_shares:
        ind["float_rotation"] = float(volume) / float(base_shares)
        ind["float_basis"] = "유통주식" if float_shares else "발행주식"
    vwap = market.get("vwap")
    if price and vwap:
        ind["vwap"] = float(vwap)
        ind["vwap_pct"] = (price / float(vwap) - 1) * 100
    if market.get("day_open") and market.get("prev_close"):
        ind["gap_pct"] = (float(market["day_open"]) / float(market["prev_close"]) - 1) * 100
    high, low = market.get("day_high"), market.get("day_low")
    close = market.get("day_close") or price
    if high and low and close and float(high) > float(low):
        ind["close_location"] = (float(close) - float(low)) / (float(high) - float(low))

    bars = []
    for b in market.get("bars") or []:
        try:
            bars.append({
                "o": float(b["o"]) if b.get("o") is not None else float(b["c"]),
                "h": float(b["h"]), "l": float(b["l"]),
                "c": float(b["c"]), "v": float(b["v"]),
                "vw": float(b["vw"]) if b.get("vw") else None,
            })
        except (KeyError, TypeError, ValueError):
            continue
    # 오늘 봉을 스냅샷 값으로 붙인다.
    if price and volume and high and low:
        bars = bars + [{
            "o": float(market.get("day_open") or price), "h": float(high),
            "l": float(low), "c": float(close or price), "v": float(volume),
            "vw": float(vwap) if vwap else None,
        }]
    if len(bars) >= 5:
        # OBV 추세와 가격과의 괴리(divergence)
        obv, obv_series = 0.0, []
        for i, b in enumerate(bars):
            if i and b["c"] > bars[i - 1]["c"]:
                obv += b["v"]
            elif i and b["c"] < bars[i - 1]["c"]:
                obv -= b["v"]
            obv_series.append(obv)
        look = min(10, len(bars) - 1)
        ind["obv_up"] = obv_series[-1] > obv_series[-1 - look]
        price_change = (bars[-1]["c"] / bars[-1 - look]["c"] - 1) * 100 if bars[-1 - look]["c"] else 0
        ind["obv_divergence"] = bool(ind["obv_up"] and price_change <= 2)
        # Up/Down Volume Ratio (최근 10일)
        up_vol = down_vol = 0.0
        for i in range(max(1, len(bars) - 10), len(bars)):
            if bars[i]["c"] > bars[i - 1]["c"]:
                up_vol += bars[i]["v"]
            elif bars[i]["c"] < bars[i - 1]["c"]:
                down_vol += bars[i]["v"]
        if down_vol > 0:
            ind["up_down_ratio"] = up_vol / down_vol
        elif up_vol > 0:
            ind["up_down_ratio"] = 10.0  # 하락일 거래량이 없으면 10x 이상으로 본다
        # Higher Lows: 최근 3일 저점이 계속 높아지는지
        lows = [b["l"] for b in bars[-3:]]
        ind["higher_lows"] = len(lows) == 3 and lows[0] < lows[1] < lows[2]
    if len(bars) >= 10:
        # CMF 20일 (Chaikin Money Flow)
        window = bars[-20:]
        mf_volume = total_volume = 0.0
        for b in window:
            if b["h"] > b["l"]:
                mfm = ((b["c"] - b["l"]) - (b["h"] - b["c"])) / (b["h"] - b["l"])
                mf_volume += mfm * b["v"]
            total_volume += b["v"]
        if total_volume > 0:
            ind["cmf"] = mf_volume / total_volume
    if len(bars) >= 21:
        prior = bars[:-1]
        ind["breakout_20d"] = bool(price and price > max(b["h"] for b in prior[-20:]))
        avg5 = sum(b["v"] for b in prior[-5:]) / 5
        avg20 = sum(b["v"] for b in prior[-20:]) / 20
        ind["dry_up_expansion"] = bool(
            avg20 > 0 and avg5 < avg20 * 0.7
            and ind.get("rvol20") is not None and ind["rvol20"] >= 3
        )
    # Distribution(분산) 경고: 거래량 폭증인데 하락/저가 마감이면 매집이 아니다.
    change = market.get("change_pct")
    ind["distribution"] = bool(
        ind.get("rvol20") is not None and ind["rvol20"] >= 3
        and ((change is not None and change <= -5)
             or (ind.get("close_location") is not None and ind["close_location"] <= 0.2))
    )
    return ind


def accumulation_signals(market, matches=None, indicators=None):
    """세력 매집을 단정하지 않고, 확인 가능한 근거만 점수로 보여준다.

    반환: (점수, 근거 목록, 경고 목록)
    """
    ind = indicators if indicators is not None else compute_trader_indicators(
        market,
        float_shares=(market.get("short") or {}).get("float_shares"),
        shares_outstanding=(market.get("short") or {}).get("shares_outstanding"),
    )
    score = 0
    reasons = []
    warnings = []
    ratio = market.get("ratio")
    prev_ratio = market.get("prev_ratio")
    change = market.get("change_pct")
    if ratio is not None and ratio >= 3 and change is not None and change > 5:
        score += 2
        reasons.append(f"RVOL {ratio:.1f}x + 주가 {change:+.1f}% 상승")
    elif ratio is not None and ratio >= 3:
        score += 1
        reasons.append(f"RVOL {ratio:.1f}x로 거래량 급증")
    if prev_ratio is not None and prev_ratio >= 2:
        score += 1
        reasons.append(f"거래량이 어제보다 {prev_ratio:.1f}배")
    volumes = [float(v) for v in (market.get("recent_volumes") or []) if v]
    if market.get("volume"):
        volumes = volumes + [float(market["volume"])]
    if len(volumes) >= 4 and all(volumes[i] < volumes[i + 1] for i in range(len(volumes) - 4, len(volumes) - 1)):
        score += 1
        reasons.append("거래량이 며칠 연속 증가")
    rotation = ind.get("float_rotation")
    if rotation is not None and rotation >= 2:
        score += 2
        reasons.append(f"Float Rotation {rotation:.1f}x ({ind.get('float_basis', '유통주식')} 전체가 2번 이상 거래)")
    elif rotation is not None and rotation >= 1:
        score += 1
        reasons.append(f"Float Rotation {rotation:.1f}x ({ind.get('float_basis', '유통주식')} 전체가 하루에 거래)")
    elif rotation is not None and rotation >= 0.5:
        score += 1
        reasons.append(f"Float Rotation {rotation:.1f}x ({ind.get('float_basis', '유통주식')} 절반 이상 거래)")
    if ind.get("vwap_pct") is not None and ind["vwap_pct"] >= 3:
        score += 1
        reasons.append(f"VWAP 위 +{ind['vwap_pct']:.1f}% (매수 우위)")
    cmf = ind.get("cmf")
    if cmf is not None and cmf >= 0.25:
        score += 2
        reasons.append(f"CMF {cmf:+.2f} (자금 유입 강함)")
    elif cmf is not None and cmf >= 0.1:
        score += 1
        reasons.append(f"CMF {cmf:+.2f} (자금 유입)")
    if ind.get("obv_divergence"):
        score += 2
        reasons.append("OBV 상승 (가격보다 먼저 거래량 유입)")
    elif ind.get("obv_up"):
        score += 1
        reasons.append("OBV 상승 추세")
    up_down = ind.get("up_down_ratio")
    if up_down is not None and up_down >= 3:
        score += 2
        reasons.append(f"Up/Down Volume {up_down:.1f}x (상승일 거래량 우세)")
    elif up_down is not None and up_down >= 2:
        score += 1
        reasons.append(f"Up/Down Volume {up_down:.1f}x")
    if ind.get("higher_lows"):
        score += 1
        reasons.append("Higher Lows (저점이 계속 높아짐)")
    if ind.get("dry_up_expansion"):
        score += 2
        reasons.append("Volume Dry-Up 후 Expansion (거래량 마름 뒤 급증)")
    if ind.get("breakout_20d"):
        score += 1
        reasons.append("20일 고가 돌파 (Breakout)")
    if ind.get("close_location") is not None and ind["close_location"] >= 0.8 \
            and change is not None and change > 0:
        score += 1
        reasons.append("Close Location 고가 근처 (종가가 당일 고가 근처)")
    short = market.get("short") or {}
    if short.get("short_percent") is not None and short["short_percent"] >= 10:
        score += 1
        reasons.append(f"공매도 비율 {short['short_percent']:.1f}%로 높아 숏커버 물량 가능")
    labels = {m.get("label", "") for m in (matches or [])}
    if any("내부자" in label or "13D" in label or "대주주" in label for label in labels):
        score += 2
        reasons.append("내부자 매수·대주주 공시 동반")
    if ind.get("distribution"):
        score -= 3
        warnings.append("Distribution 경고: 거래량은 폭증했는데 주가 하락/저가 마감이라 매집이 아니라 분산(매도 물량)일 수 있어요")
    return score, reasons, warnings

CATALYST_EXPLANATIONS = {
    "상장유지 기준 회복": "상장폐지 위험에서 벗어났다는 뜻이에요. 팔려던 물량이 줄고 다시 살 수 있는 종목이 돼서 오를 수 있어요.",
    "상장폐지 결정 철회·상장 유지": "상장폐지 결정이 철회됐거나 상장 유지가 확정됐어요.",
    "상장폐지 유예·연장 승인": "기준을 회복할 시간을 추가로 받았어요. 상장폐지가 미뤄진 상태예요.",
    "항소·심리 결과 상장 유지": "항소·심리 결과로 상장이 유지됐어요.",
    "거래 재개": "거래가 다시 시작됐다는 뜻이에요. 멈춰 있던 동안 쌓인 매수·매도가 한꺼번에 나와 크게 움직일 수 있어요.",
    "재상장·상위 거래소 이전": "나스닥·NYSE에 다시 상장되거나 상위 거래소로 이전해요.",
    "SEC 거래정지 종료": "SEC 거래정지가 끝나 거래가 가능해졌어요.",
    "주요 임상 결과 발표": "임상시험의 핵심 결과가 발표됐어요.",
    "긍정적인 임상 결과": "임상 결과가 좋게 나왔다는 발표예요. 약이 승인에 가까워졌다는 뜻이라 주가가 크게 움직일 수 있어요. 환자 수와 효과 크기를 원문 숫자로 꼭 봐야 해요.",
    "주요 평가지표 달성": "임상시험의 주요 목표를 달성했어요.",
    "FDA 승인·허가": "FDA 승인이 나왔다는 뜻이에요. 팔 수 있게 됐으니 매출이 생길 수 있어 강한 촉매예요. 이미 오른 뒤면 재료 소멸로 빠질 수도 있어요.",
    "FDA 신청 접수·심사": "FDA 신청 접수 또는 심사 일정이 확인됐어요.",
    "Fast Track 지정": "FDA 신속 심사 대상(Fast Track)으로 지정됐어요.",
    "Breakthrough Therapy 지정": "FDA 혁신 치료제(Breakthrough Therapy)로 지정됐어요.",
    "Orphan Drug 지정": "FDA 희귀의약품(Orphan Drug)으로 지정됐어요.",
    "임상 중단 해제": "임상시험 중단 조치가 해제됐어요.",
    "정부·국방 계약 수주": "정부·국방 계약을 따냈다는 발표예요. 돈이 확정적으로 들어오는 재료라 강해요. 계약 금액이 회사 규모에 비해 큰지 봐야 해요.",
    "계약 수주": "새 계약을 따냈다는 발표예요. 금액이 크면 매출이 늘어 강한 촉매예요. 금액이 작으면 잠깐 오르고 끝날 수 있어요.",
    "인수·합병 확정 발표": "인수·합병 계약이 확정됐다는 발표예요. 인수 가격이 현재가보다 높으면 그 가격까지 오를 수 있어 강한 촉매예요. 다만 계약이 깨지거나 심사에서 막히면 되돌아갈 수 있어요.",
    "바이아웃·매각 검토 발표": "회사 매각이나 바이아웃 검토가 발표됐어요.",
    "상업 생산·첫 상업 매출": "상업 생산이나 첫 상업 매출이 시작됐어요.",
    "자원 발견·고품위 시추 결과": "자원 발견 또는 고품위 시추 결과가 발표됐어요.",
    "우주·위성 계약": "우주 또는 위성 관련 계약이 확인됐어요.",
    "독점 라이선스·글로벌 권리 계약": "독점 사용권이나 글로벌 권리 계약이 확인됐어요.",
    "역대 최고 매출·실적": "실적이 역대 최고라는 발표예요. 회사가 실제로 돈을 벌고 있다는 증거라 강해요. 다음 분기에도 이어지는지가 중요해요.",
    "흑자 전환": "흑자 전환이 확인됐어요.",
}


def toss_stock_url(ticker):
    """토스증권 종목 화면 링크. 앱이 설치된 휴대폰에서는 앱으로 열릴 수 있다."""
    return "https://www.tossinvest.com/stocks/" + urllib.parse.quote(ticker.upper()) + "/order"


def _published_time_lines(item):
    published_dt = (item.get("_verified_published_dt")
                    or item.get("published_dt")
                    or parse_datetime(item.get("published", "")))
    if not published_dt:
        return ["발표 시각: 확인 불가"]
    kst = published_dt.astimezone(ZoneInfo("Asia/Seoul"))
    eastern = published_dt.astimezone(ZoneInfo("America/New_York"))
    time_source = item.get("_time_source") or (
        "SEC 접수 시각" if str(item.get("source", "")).startswith("SEC 공시")
        else "보도자료 발표 시각")
    return [
        f"발표 시각: {kst:%Y-%m-%d %H:%M} 한국시간 ({time_source} 기준)",
        f"미국 동부시간: {eastern:%Y-%m-%d %H:%M}",
    ]


def format_fast_alert(number, ticker, company, item, matches, market,
                      exchange="", full_text="", cross=None):
    """강한 촉매 확정 즉시 보내는 1단계 알림. 상세 분석은 뒤이어 보낸다."""
    esc = lambda s: html.escape(str(s or ""))
    price = market.get("price")
    price_text = _fmt_price_krw(price) if price is not None else "가격 확인 불가"
    source = item.get("source", "")
    source_text = {
        "SEC 공시 (8-K)": "SEC 8-K 공시",
        "SEC 공시 (6-K)": "SEC 6-K 공시",
    }.get(source, (source + " 보도자료") if source else "출처 확인 불가")
    lines = [
        f"🚨 <b>ALERT #{number} · {esc(_display_name(ticker, company))} · 빠른 알림</b>",
        f"{esc(exchange or '거래소 확인 불가')} · <b>{esc(price_text)}</b>",
        "",
        f"🏢 {esc(company or '회사명 확인 불가')}",
        f"📰 출처: {esc(source_text)}",
    ]
    if cross:
        lines.append(f"🔎 교차 확인: 같은 소식이 {esc(', '.join(cross))}에도 실렸어요")
    lines.extend("🕒 " + line if index == 0 else "      " + line
                 for index, line in enumerate(_published_time_lines(item)))
    elapsed = _elapsed_text(item)
    if elapsed:
        lines.append(f"      {elapsed} 지났어요")
    if item.get("title"):
        lines += ["", f"📌 {esc(str(item['title'])[:220])}"]
    shown = strong_matches(matches)[:3]
    if shown:
        lines += ["", "🔥 <b>강한 촉매</b>"]
        for match in shown:
            lines.append(f"• <b>{esc(match['label'])}</b>")
            explanation = CATALYST_EXPLANATIONS.get(match["label"])
            if explanation:
                lines.append(f"  이유: {esc(explanation)}")
        lines.append("  원문 확인: 본문 내용과 발표일시를 확인했어요.")
    if market.get("change_pct") is not None:
        sign = "+" if market["change_pct"] >= 0 else ""
        lines.append(f"• 전일 대비 {sign}{market['change_pct']:.1f}%")
        if market["change_pct"] >= 30:
            lines.append("• 이미 많이 오른 뒤예요. 추격은 조심하세요.")
    for key_number in extract_key_numbers(full_text):
        lines.append(f"• 핵심 숫자: {esc(key_number)}")
    if item.get("link"):
        lines.append(f'📰 <a href="{html.escape(item["link"], quote=True)}">기사 원문 보기</a>')
    lines += [
        "",
        "희석·공매도·거래량 상세 분석은 바로 이어서 보내요.",
        "매매 전에는 원문을 꼭 확인하세요.",
    ]
    return "\n".join(lines)[:4096]


def format_alert(number, ticker, company, item, matches, risks, market, exchange="", full_text="", cik="", detail=False, cross=None):
    """한국어로, 한눈에 읽히게 구간을 나눠 보여준다."""
    esc = lambda s: html.escape(str(s or ""))
    price = market.get("price")
    price_text = _fmt_price_krw(price) if price is not None else "가격 확인 불가"
    source = item.get("source", "")
    source_text = {
        "SEC 공시 (8-K)": "SEC 8-K 공시",
        "SEC 공시 (6-K)": "SEC 6-K 공시",
    }.get(source, (source + " 보도자료") if source else "출처 확인 불가")

    header = (f"📋 <b>{esc(_display_name(ticker, company))} 상세 분석</b>" if detail
              else f"🚨 <b>ALERT #{number} · {esc(_display_name(ticker, company))}</b>")
    lines = [
        header,
        f"{esc(exchange or '거래소 확인 불가')} · <b>{esc(price_text)}</b>",
        "",
        f"🏢 {esc(company or '회사명 확인 불가')}",
        f"📰 출처: {esc(source_text)}",
    ]
    if item.get("link"):
        lines.append(f'📰 <a href="{html.escape(item["link"], quote=True)}">기사 원문 보기</a>')
    if cross:
        lines.append(f"🔎 교차 확인: 같은 소식이 {esc(', '.join(cross))}에도 실렸어요")
    lines.extend("🕒 " + line if index == 0 else "      " + line
                 for index, line in enumerate(_published_time_lines(item)))
    elapsed = _elapsed_text(item)
    if elapsed:
        lines.append(f"      {elapsed} 지났어요")

    shown_matches = strong_matches(matches)[:3]
    if shown_matches:
        lines += ["", "🔥 <b>강한 촉매</b>"]
        for match in shown_matches:
            lines.append(f"• <b>{esc(match['label'])}</b>")
            explanation = CATALYST_EXPLANATIONS.get(match["label"])
            if explanation:
                lines.append(f"  이유: {esc(explanation)}")
        extra = len(strong_matches(matches)) - len(shown_matches)
        if extra > 0:
            lines.append(f"• 그 외 강한 촉매 {extra}개")
        if item.get("title"):
            lines.append(f"• 원문 제목: {esc(str(item['title'])[:220])}")
        for key_number in extract_key_numbers(full_text)[:4]:
            lines.append(f"• 핵심 숫자: {esc(key_number)}")
        lines.append("• 원문 확인: 본문에서 촉매 근거와 발표일시를 확인했어요.")
        lines.append("• 왜 강한가: 회사 가치를 바꿀 수 있는 확정 발표라, 거래량이 붙으면 급등할 수 있어요. 반대로 이미 오른 뒤면 추격은 위험해요.")

    volume = market.get("volume")
    ratio = market.get("ratio")
    lines += ["", "📊 <b>거래량·판단 재료</b>"]
    if volume is not None:
        lines.append(f"• 오늘 거래량 {_fmt_num(volume)}")
    else:
        lines.append("• 오늘 거래량 확인 불가")
    if market.get("prev_volume") is not None:
        prev_text = f"• 어제 거래량 {_fmt_num(market['prev_volume'])}"
        if market.get("prev_ratio") is not None:
            prev_text += f" · 오늘은 어제 대비 {market['prev_ratio']:.2f}배"
        lines.append(prev_text)
    lines.append(f"• {_rvol_text(ratio, volume)} (20일 평균 대비 거래량, 전체시장 15분 지연)")
    if volume is not None and float(volume) < 5000:
        lines.append("• 거래량이 극히 적어 VWAP·CMF·OBV 등 지표 신뢰도가 낮아요")
    lines.append("• 전체시장 거래량은 15분 지연이에요(가격은 IEX 실시간, 매집·임박 알림의 IEX 조기 신호로 보완)")
    if market.get("sip_avg_volume"):
        lines.append(f"• 전체시장 평균거래량(15분 지연) 약 {_fmt_num(market['sip_avg_volume'])}")
    if market.get("change_pct") is not None:
        sign = "+" if market["change_pct"] >= 0 else ""
        lines.append(f"• 전일 대비 {sign}{market['change_pct']:.1f}%")
    outstanding = _shares_outstanding(full_text) if full_text else None
    short = market.get("short") or {}
    if not outstanding:
        outstanding = short.get("shares_outstanding")
    if outstanding:
        lines.append(f"• 발행주식수 약 {_fmt_shares(outstanding)}")
        if price:
            lines.append(f"• 시가총액 약 {_fmt_money(float(price) * float(outstanding))}")
    if short.get("float_shares"):
        lines.append(f"• 유통주식수 약 {_fmt_shares(short['float_shares'])}")
    if short.get("short_percent") is not None or short.get("days_to_cover") is not None:
        parts = []
        if short.get("short_percent") is not None:
            parts.append(f"공매도 비율 {short['short_percent']:.1f}%")
        if short.get("days_to_cover") is not None:
            parts.append(f"상환 소요일수 {short['days_to_cover']:.1f}일")
        if short.get("settlement_date"):
            parts.append(f"{short['settlement_date']} 기준")
        lines.append("• " + " · ".join(parts) + " (FINRA 자료)")
    indicators = compute_trader_indicators(
        market, float_shares=short.get("float_shares"), shares_outstanding=outstanding)
    if indicators.get("dollar_volume"):
        lines.append(f"• Dollar Volume 약 {_fmt_money(indicators['dollar_volume'])} (오늘 거래대금)")
    if indicators.get("float_rotation") is not None:
        lines.append(
            f"• Float Rotation {indicators['float_rotation']:.2f}x "
            f"({indicators.get('float_basis', '유통주식')}의 {indicators['float_rotation']:.1f}배가 거래됨)")
    if indicators.get("vwap_pct") is not None:
        where = "위" if indicators["vwap_pct"] >= 0 else "아래"
        control = "매수 우위" if indicators["vwap_pct"] >= 0 else "매도 우위"
        lines.append(
            f"• VWAP {where} {indicators['vwap_pct']:+.1f}% "
            f"(평균 체결가 {_fmt_price(indicators['vwap'])}, {control})")
    flow_parts = []
    if indicators.get("cmf") is not None:
        flow_parts.append(f"CMF {indicators['cmf']:+.2f} (자금 유입)" if indicators["cmf"] > 0
                          else f"CMF {indicators['cmf']:+.2f} (자금 유출)")
    if indicators.get("obv_divergence"):
        flow_parts.append("OBV 상승 (가격보다 먼저 거래량 유입)")
    elif indicators.get("obv_up"):
        flow_parts.append("OBV 상승 추세")
    if indicators.get("up_down_ratio") is not None:
        flow_parts.append(f"Up/Down Volume {indicators['up_down_ratio']:.1f}x")
    if flow_parts:
        lines.append("• " + " · ".join(flow_parts))
    if indicators.get("gap_pct") is not None and abs(indicators["gap_pct"]) >= 3:
        lines.append(f"• Gap {indicators['gap_pct']:+.1f}% (전일 종가 대비 시가)")
    acc_score, acc_reasons, acc_warnings = accumulation_signals(market, matches, indicators)
    if acc_score >= 2 and acc_reasons:
        lines.append(f"• 매집 가능성 신호 {acc_score}점: " + " · ".join(acc_reasons) + " (단정은 아니에요)")
    for warning in acc_warnings:
        lines.append(f"• ⚠️ {warning}")
    for key_number in extract_key_numbers(full_text):
        lines.append(f"• 핵심 숫자: {esc(key_number)}")

    supplement = supplement_risk_terms(cik or item.get("cik", ""), full_text)
    risk_lines = build_risk_lines(supplement["text"], price, supplement)
    lines += ["", "⚠️ <b>위험 요소</b>"]
    if risk_lines:
        lines.extend(f"• {esc(line)}" for line in risk_lines)
    else:
        lines.append("• 본문과 과거 공시에서 워런트·전환사채·증자·ATM 조건이 확인되지 않았어요.")

    fx_note = fx_note_line()
    if fx_note:
        lines += ["", fx_note]
    lines += [
        "",
        "아래 버튼을 누르면 토스 종목 화면이나 원문으로 이동해요.",
        "매매 전에는 원문을 꼭 확인하세요.",
    ]
    return "\n".join(lines)[:4096]



# ============================================================
# 거래정지·재개 (Nasdaq Trader RSS)
# ============================================================
# 변동성 정지(LUDP/M)는 관심 대상이 아니라 제외한다.
# 상장폐지 전후와 연결되는 뉴스 대기·추가정보 요청·규제 정지만 본다.
HALT_REASONS = {
    "T1": "뉴스 발표 대기",
    "T2": "뉴스 발표 후 재개",
    "T12": "거래소 추가정보 요청",
    "H10": "SEC 거래정지",
    "H11": "규제 우려로 인한 정지",
}
HALT_CODE_PATTERN = r"\b(T12|T1|T2|H10|H11)\b"


def _parse_et_datetime(date_text, time_text=""):
    text = f"{date_text or ''} {time_text or ''}".strip()
    if not text:
        return None
    for fmt in (
        "%m/%d/%Y %H:%M:%S", "%m/%d/%Y %H:%M", "%Y-%m-%d %H:%M:%S",
        "%Y-%m-%d %H:%M", "%m/%d/%Y", "%Y-%m-%d",
    ):
        try:
            return datetime.strptime(text, fmt).replace(tzinfo=ZoneInfo("America/New_York"))
        except ValueError:
            continue
    parsed = parse_datetime(text)
    return parsed


def parse_trade_halts(raw):
    """RSS 형식이 조금 달라도 죽지 않게 방어적으로 읽는다."""
    events = []
    try:
        root = ET.fromstring(raw.encode("utf-8"))
    except Exception as e:
        log("수집 실패", "거래정지 RSS 파싱", repr(e))
        return events
    for node in root.iter():
        if not (node.tag.endswith("item") or node.tag.endswith("entry")):
            continue
        fields = {}
        texts = []
        for child in node.iter():
            tag = child.tag.split("}")[-1].lower().replace("_", "").replace("-", "")
            value = "".join(child.itertext()).strip() if child is not node else ""
            if value:
                texts.append(value)
                if tag not in fields:
                    fields[tag] = value
        joined = " | ".join(texts)
        symbol = (
            fields.get("symbol") or fields.get("issuesymbol") or fields.get("ticker")
            or fields.get("securitysymbol") or ""
        ).strip().upper()
        if not re.fullmatch(r"[A-Z][A-Z0-9.\-]{0,9}", symbol or ""):
            match = re.search(r"\b(?:symbol|ticker)\s*[:\-]?\s*([A-Z][A-Z0-9.\-]{0,9})\b", joined)
            symbol = match.group(1).upper() if match else ""
        reason = (
            fields.get("reasoncode") or fields.get("haltreasoncode")
            or fields.get("reason") or fields.get("haltreason") or ""
        ).strip().upper()
        reason_match = re.search(HALT_CODE_PATTERN, reason) or re.search(
            r"\b(?:reason(?: code)?)\s*[:\-]?\s*" + HALT_CODE_PATTERN, joined, re.I
        )
        reason = reason_match.group(1).upper() if reason_match else reason
        if not symbol or reason not in HALT_REASONS:
            continue
        halt_dt = _parse_et_datetime(
            fields.get("haltdate") or fields.get("date") or "",
            fields.get("halttime") or fields.get("time") or "",
        )
        resume_dt = _parse_et_datetime(
            fields.get("resumptiondate") or fields.get("resumedate") or "",
            fields.get("resumptiontradetime") or fields.get("resumptiontime")
            or fields.get("resumetime") or fields.get("resumptionquotetime") or "",
        )
        if not halt_dt:
            published = parse_datetime(fields.get("pubdate") or fields.get("published") or "")
            halt_dt = published
        if not halt_dt:
            continue
        events.append({
            "symbol": symbol,
            "reason": reason,
            "halt_dt": halt_dt,
            "resume_dt": resume_dt,
            "name": fields.get("issuename") or fields.get("name") or fields.get("company") or "",
            "link": fields.get("link") or "https://www.nasdaqtrader.com/trader.aspx?id=tradehalts",
        })
    return events


def format_halt_alert(number, event, company, market, exchange, resumed=False):
    esc = lambda s: html.escape(str(s or ""))
    price = market.get("price")
    price_text = _fmt_price(price) if price is not None else "가격 확인 불가"
    moment = event["resume_dt"] if resumed and event.get("resume_dt") else event["halt_dt"]
    kst = moment.astimezone(ZoneInfo("Asia/Seoul"))
    eastern = moment.astimezone(ZoneInfo("America/New_York"))
    halt_hours = None
    if event.get("resume_dt") and event.get("halt_dt"):
        halt_hours = (event["resume_dt"] - event["halt_dt"]).total_seconds() / 3600
    long_halt = bool(resumed and halt_hours is not None and halt_hours >= 24)
    title = "장기 정지 후 거래 재개" if long_halt else ("거래 재개" if resumed else "거래정지")
    lines = [
        f"🚨 <b>ALERT #{number} · {esc(_display_name(event['symbol'], company or event.get('name')))} · {title}</b>",
        f"{esc(exchange or '거래소 확인 불가')} · <b>{esc(price_text)}</b>",
        "",
        f"🏢 {esc(company or event.get('name') or '회사명 확인 불가')}",
        "📰 출처: Nasdaq 거래정지 공지",
        f'📰 <a href="{html.escape(event.get("link") or "https://www.nasdaqtrader.com/trader.aspx?id=tradehalts", quote=True)}">기사 원문 보기</a>',
        f"🕒 {'재개' if resumed else '정지'} 시각: {kst:%Y-%m-%d %H:%M} 한국시간",
        f"      미국 동부시간: {eastern:%Y-%m-%d %H:%M}",
        "",
        "🔥 <b>강한 촉매</b>",
        f"• <b>{title}</b>",
        f"  이유: {esc(HALT_REASONS.get(event['reason'], '거래소 조치'))} 사유로 {'거래가 재개됐어요.' if resumed else '거래가 멈췄어요.'}",
    ]
    if halt_hours is not None and halt_hours >= 1:
        if halt_hours >= 24:
            lines.append(f"  정지 기간: 약 {halt_hours / 24:.1f}일")
        else:
            lines.append(f"  정지 기간: 약 {halt_hours:.1f}시간")
    if long_halt:
        lines.append("  상장폐지 전후 재개 구간이라 급등·급락 변동성이 클 수 있어요.")
    elif event["reason"] in ("T12", "H10", "H11") and not resumed:
        lines.append("  상장 유지·규제 문제와 연결될 수 있는 정지예요. 재개 공시를 같이 보세요.")
    if market.get("change_pct") is not None:
        sign = "+" if market["change_pct"] >= 0 else ""
        lines += ["", "📊 <b>판단 재료</b>", f"• 전일 대비 {sign}{market['change_pct']:.1f}%"]
    lines += ["", "아래 버튼을 누르면 토스 종목 화면으로 이동해요.", "매매 전에는 원문을 꼭 확인하세요."]
    return "\n".join(lines)[:4096]


# ============================================================
# 예정 촉매 (pdufa.bio 무료 API)
# ============================================================
SCHEDULED_TYPE_KO = {
    "pdufa": "FDA 결정 예정",
    "fda": "FDA 일정",
    "readout": "임상 결과 발표 예정",
    "clinical": "임상 일정",
    "adcomm": "FDA 자문위원회",
    "advisory": "FDA 자문위원회",
    "conference": "학회 발표",
}


def filter_scheduled_events(data, by_ticker, today=None, days=7):
    rows = data.get("data") if isinstance(data, dict) else data
    if not isinstance(rows, list):
        return []
    today = today or datetime.now(ZoneInfo("Asia/Seoul")).date()
    end = today + timedelta(days=days)
    events = []
    for row in rows:
        if not isinstance(row, dict):
            continue
        if str(row.get("date_precision") or "").lower() != "day":
            continue
        ticker = str(row.get("ticker") or "").strip().upper()
        if not ticker or ticker not in by_ticker:
            continue
        exchange = by_ticker[ticker].get("exchange", "")
        if exchange.lower() not in ALLOWED_EXCHANGES:
            continue
        try:
            event_date = datetime.strptime(str(row.get("date") or "")[:10], "%Y-%m-%d").date()
        except ValueError:
            continue
        if not (today <= event_date <= end):
            continue
        events.append({
            "ticker": ticker,
            "company": row.get("company") or by_ticker[ticker].get("name", ""),
            "date": event_date,
            "name": row.get("name") or "",
            "type": str(row.get("type") or "").lower(),
            "url": row.get("url") or "https://www.pdufa.bio",
            "exchange": exchange,
        })
    events.sort(key=lambda event: (event["date"], event["ticker"]))
    return events


def fetch_scheduled_events(by_ticker):
    today = datetime.now(ZoneInfo("Asia/Seoul")).date()
    query = urllib.parse.urlencode({
        "from": today.isoformat(),
        "to": (today + timedelta(days=7)).isoformat(),
        "limit": 200,
    })
    raw = fetch_text(
        f"{PDUFA_EVENTS_API}?{query}",
        headers={"Accept": "application/json"}, timeout=20, retries=2,
    )
    return filter_scheduled_events(json.loads(raw), by_ticker, today=today)


def format_scheduled_summary(number, events):
    esc = lambda s: html.escape(str(s or ""))
    lines = [
        f"🚨 <b>ALERT #{number} · 예정 촉매 아침 요약</b>",
        "앞으로 7일 안에 예정된 FDA·임상 일정이에요.",
        "",
    ]
    for event in events:
        type_ko = next(
            (label for key, label in SCHEDULED_TYPE_KO.items() if key in event["type"]),
            "예정 일정",
        )
        price_text = _fmt_price(event["price"]) if event.get("price") is not None else "가격 확인 불가"
        toss = toss_stock_url(event["ticker"])
        lines.append(
            f"• {event['date']:%m/%d} · <a href=\"{html.escape(toss, quote=True)}\">"
            f"<b>{esc(_display_name(event['ticker'], event.get('company')))}</b></a> · {esc(price_text)} · {esc(type_ko)}"
        )
        detail = " · ".join(part for part in [event.get("company"), event.get("name")] if part)
        if detail:
            lines.append(f"  {esc(detail[:140])}")
        if event.get("url"):
            lines.append(f'  📰 <a href="{html.escape(event["url"], quote=True)}">일정 원문 보기</a>')
    lines += [
        "",
        "종목을 누르면 토스 종목 화면으로 이동해요.",
        "일정 출처: <a href=\"https://www.pdufa.bio\">pdufa.bio</a>",
        "일정은 바뀔 수 있으니 매매 전 원문을 확인하세요.",
    ]
    return "\n".join(lines)[:4096]


# ============================================================
# 내부자 매수(Form 4)와 신규 대주주(SC 13D)
# ============================================================
def _xml_text(root, path):
    node = root.find(path)
    return node.text.strip() if node is not None and node.text else ""


def parse_form4_xml(raw):
    """공개시장 매수(transactionCode=P)만 합산한다."""
    try:
        root = ET.fromstring(raw.encode("utf-8"))
    except Exception as e:
        log("수집 실패", "Form 4 XML 파싱", repr(e))
        return None
    ticker = _xml_text(root, ".//issuerTradingSymbol").upper()
    company = _xml_text(root, ".//issuerName")
    owner = _xml_text(root, ".//rptOwnerName")
    title = _xml_text(root, ".//officerTitle")
    if not title:
        if _xml_text(root, ".//isDirector").lower() in ("1", "true"):
            title = "이사"
        elif _xml_text(root, ".//isOfficer").lower() in ("1", "true"):
            title = "임원"
        elif _xml_text(root, ".//isTenPercentOwner").lower() in ("1", "true"):
            title = "10% 이상 주주"
        else:
            title = "내부자"
    shares = total = 0.0
    weighted_price = 0.0
    trade_date = ""
    for transaction in root.findall(".//nonDerivativeTransaction"):
        code = _xml_text(transaction, ".//transactionCode").upper()
        acquired = _xml_text(transaction, ".//transactionAcquiredDisposedCode/value").upper()
        if code != "P" or acquired not in ("A", ""):
            continue
        try:
            amount = float(_xml_text(transaction, ".//transactionShares/value").replace(",", ""))
            price = float(_xml_text(transaction, ".//transactionPricePerShare/value").replace(",", ""))
        except ValueError:
            continue
        shares += amount
        total += amount * price
        weighted_price += amount * price
        trade_date = _xml_text(transaction, ".//transactionDate/value") or trade_date
    if not ticker or shares <= 0 or total < INSIDER_MIN_BUY_USD:
        return None
    return {
        "ticker": ticker, "company": company, "owner": owner, "title": title,
        "shares": shares, "price": weighted_price / shares if shares else None,
        "total": total, "trade_date": trade_date,
    }


def fetch_form4(item):
    base = sec_filing_base(item.get("link", ""), item.get("description", ""))
    if not base:
        return None
    index = json.loads(fetch_text(base + "index.json", headers={"Accept": "application/json"}, timeout=30))
    docs = index.get("directory", {}).get("item", [])
    for doc in docs:
        name = doc.get("name", "")
        if name.lower().endswith(".xml") and "index" not in name.lower():
            time.sleep(0.12)
            return parse_form4_xml(fetch_text(base + urllib.parse.quote(name), timeout=30))
    return None


def parse_13d_percent(text):
    patterns = (
        r"percent of class[^0-9]{0,40}([\d.]+)\s*%",
        r"beneficially owns?[^%]{0,120}?([\d.]+)\s*%",
        r"aggregate amount beneficially owned[^%]{0,160}?([\d.]+)\s*%",
        r"([\d.]+)\s*%\s+of the (?:outstanding|common stock|shares)",
    )
    for pattern in patterns:
        match = re.search(pattern, text or "", re.I | re.S)
        if match:
            try:
                value = float(match.group(1))
            except ValueError:
                continue
            if 0 < value <= 100:
                return value
    return None


def format_insider_alert(number, buy, item, market, exchange):
    esc = lambda s: html.escape(str(s or ""))
    price = market.get("price")
    price_text = _fmt_price(price) if price is not None else "가격 확인 불가"
    lines = [
        f"🚨 <b>ALERT #{number} · {esc(_display_name(buy['ticker'], buy.get('company')))}</b>",
        f"{esc(exchange or '거래소 확인 불가')} · <b>{esc(price_text)}</b>",
        "",
        f"🏢 {esc(buy.get('company') or '회사명 확인 불가')}",
        "📰 출처: SEC Form 4 공시",
    ]
    if item.get("link"):
        lines.append(f'📰 <a href="{html.escape(item["link"], quote=True)}">기사 원문 보기</a>')
    lines.extend("🕒 " + line if index == 0 else "      " + line
                 for index, line in enumerate(_published_time_lines(item)))
    lines += [
        "",
        "🔥 <b>강한 촉매</b>",
        "• <b>내부자 공개시장 매수</b>",
        f"  {esc(buy['title'])} {esc(buy['owner'])} 님이 {_fmt_shares(buy['shares'])}를 "
        f"주당 {_fmt_price(buy['price'])}에 샀어요.",
        f"  총 매수금액은 약 {_fmt_money(buy['total'])}예요.",
    ]
    if buy.get("trade_date"):
        lines.append(f"  거래일: {esc(buy['trade_date'])}")
    if market.get("change_pct") is not None:
        sign = "+" if market["change_pct"] >= 0 else ""
        lines += ["", "📊 <b>판단 재료</b>", f"• 전일 대비 {sign}{market['change_pct']:.1f}%"]
    lines += ["", "아래 버튼을 누르면 토스 종목 화면이나 원문으로 이동해요.", "매매 전에는 원문을 꼭 확인하세요."]
    return "\n".join(lines)[:4096]


def format_13d_alert(number, ticker, company, percent, item, market, exchange):
    esc = lambda s: html.escape(str(s or ""))
    price = market.get("price")
    price_text = _fmt_price(price) if price is not None else "가격 확인 불가"
    lines = [
        f"🚨 <b>ALERT #{number} · {esc(_display_name(ticker, company))}</b>",
        f"{esc(exchange or '거래소 확인 불가')} · <b>{esc(price_text)}</b>",
        "",
        f"🏢 {esc(company or '회사명 확인 불가')}",
        "📰 출처: SEC SC 13D 공시",
    ]
    if item.get("link"):
        lines.append(f'📰 <a href="{html.escape(item["link"], quote=True)}">기사 원문 보기</a>')
    lines.extend("🕒 " + line if index == 0 else "      " + line
                 for index, line in enumerate(_published_time_lines(item)))
    percent_text = f"지분율 약 {percent:.1f}%로 " if percent is not None else ""
    lines += [
        "",
        "🔥 <b>강한 촉매</b>",
        "• <b>신규 대주주 지분 공시</b>",
        f"  {percent_text}새 대주주가 등장했어요.",
    ]
    if market.get("change_pct") is not None:
        sign = "+" if market["change_pct"] >= 0 else ""
        lines += ["", "📊 <b>판단 재료</b>", f"• 전일 대비 {sign}{market['change_pct']:.1f}%"]
    lines += ["", "아래 버튼을 누르면 토스 종목 화면이나 원문으로 이동해요.", "매매 전에는 원문을 꼭 확인하세요."]
    return "\n".join(lines)[:4096]


# ============================================================
# 메인
# ============================================================
# ============================================================
# 텔레그램 명령 답변 (설명/계산/진짜/진입/수량/가격알림)
# GitHub Actions 실행 때마다 getUpdates로 새 메시지를 확인한다.
# offset을 alerts.json에 저장해 같은 메시지에 두 번 답하지 않는다.
# ============================================================
def telegram_api(method, payload=None):
    if not TELEGRAM_TOKEN:
        raise RuntimeError("TELEGRAM_TOKEN 환경변수가 없습니다.")
    url = f"https://api.telegram.org/bot{TELEGRAM_TOKEN}/{method}"
    data = json.dumps(payload or {}).encode("utf-8")
    req = urllib.request.Request(
        url, data=data, headers={"Content-Type": "application/json"}, method="POST",
    )
    try:
        with urllib.request.urlopen(req, timeout=25) as resp:
            result = json.loads(decode_bytes(
                resp.read(),
                resp.headers.get("Content-Encoding", ""),
                resp.headers.get("Content-Type", ""),
            ))
    except urllib.error.HTTPError as e:
        body = decode_bytes(e.read(), e.headers.get("Content-Encoding", "") if e.headers else "")
        raise RuntimeError(f"Telegram HTTP {e.code}: {body[:500]}") from e
    if not result.get("ok"):
        raise RuntimeError(f"Telegram API error: {result}")
    return result.get("result")


def _parse_number(token):
    token = str(token or "").strip().replace(",", "").replace("$", "").replace("%", "")
    if not token:
        return None
    try:
        return float(token)
    except ValueError:
        return None


def _valid_ticker(token):
    ticker = str(token or "").strip().upper().lstrip("$")
    return ticker if re.fullmatch(r"[A-Z][A-Z0-9.\-]{0,9}", ticker) else ""


COMMAND_HELP = (
    "🤖 <b>명령은 이것만 기억하세요</b>\n\n"
    "• <b>0827 ABCD</b> — 이 종목 전부 다: 설명·뉴스/공시·급등 점수·"
    "가짜 상승·진입·계산·수량까지 한 번에\n"
    "• <b>0827 매집</b> — 급등 전 매집·차트 신호 종목 순위 (핵심)\n"
    "• <b>0827 급등</b> — 이미 오른 종목 확인용 거래량 순위\n"
    "• <b>알림 ABCD 1.50</b> — 1.50달러 도달 시 알림\n"
    "• <b>거래내역 사진</b>을 보내면 보유 종목과 목표 1억 진행 상황을 정리해요\n"
    "• <b>0827 목표</b> — 목표 금액까지 얼마나 남았는지 확인\n\n"
    "설명·진짜·진입·계산·수량은 따로 외울 필요 없어요. "
    "<b>0827 티커</b>에 다 들어있어요.\n"
    "매집·급등 전 임박 신호만 자동으로 알려드려요.\n\n"
    "답장은 봇 실행 주기(최대 몇 분)에 맞춰 와요."
)


def _parse_goal_amount(token):
    """'1억', '5000만원', '100000000' 같은 목표 금액을 원 단위로 바꾼다."""
    text = str(token or "").replace(",", "").replace(" ", "").strip()
    if not text:
        return None
    mult = 1
    if text.endswith("억"):
        mult, text = 100_000_000, text[:-1]
    elif text.endswith("만원"):
        mult, text = 10_000, text[:-2]
    elif text.endswith("원"):
        text = text[:-1]
    try:
        value = float(text) * mult
    except ValueError:
        return None
    return value if value > 0 else None


def parse_command(text):
    """텔레그램 메시지를 명령 dict로 바꾼다. 모르는 명령이면 None."""
    raw = re.sub(r"\s+", " ", str(text or "")).strip()
    if not raw:
        return None
    if re.fullmatch(r"(?:0827(?:\s+|/)?)?급등", raw) or raw == "/급등":
        return {"name": "급등"}
    if re.fullmatch(r"(?:0827(?:\s+|/)?)?매집", raw) or raw == "/매집":
        return {"name": "매집"}
    goal_match = re.fullmatch(
        r"(?:0827(?:\s+|/)?)?목표(?:\s+([\d,]+(?:\.\d+)?\s*(?:억|만원|원)?))?", raw)
    if goal_match:
        amount = _parse_goal_amount(goal_match.group(1))
        return {"name": "목표", "amount": amount}
    report_match = re.fullmatch(
        r"0827(?:\s+|/)?(\$?[A-Za-z][A-Za-z0-9.\-]{0,9})?", raw)
    if report_match:
        if not report_match.group(1):
            return {"name": "도움말"}
        ticker = _valid_ticker(report_match.group(1))
        return {"name": "종합", "ticker": ticker} if ticker else None
    parts = raw.split(" ")
    head = parts[0].lstrip("/").lower()
    args = parts[1:]
    if head in ("도움말", "help", "start", "명령어"):
        return {"name": "도움말"}
    if head in ("알림목록", "알림리스트"):
        return {"name": "알림목록"}
    if head in ("설명", "진짜", "진입") and args:
        ticker = _valid_ticker(args[0])
        return {"name": head, "ticker": ticker} if ticker else None
    if head == "계산" and len(args) in (3, 5):
        ticker = _valid_ticker(args[0])
        numbers = [_parse_number(a) for a in args[1:]]
        if ticker and all(n is not None and n > 0 for n in numbers):
            return {"name": "계산", "ticker": ticker, "numbers": numbers}
        return None
    if head == "수량" and len(args) == 4:
        numbers = [_parse_number(a) for a in args]
        if all(n is not None and n > 0 for n in numbers):
            return {"name": "수량", "numbers": numbers}
        return None
    if head == "알림" and len(args) == 2:
        ticker = _valid_ticker(args[0])
        target = _parse_number(args[1])
        if ticker and target and target > 0:
            return {"name": "알림", "ticker": ticker, "target": target}
        return None
    if head == "알림삭제" and args:
        ticker = _valid_ticker(args[0])
        return {"name": "알림삭제", "ticker": ticker} if ticker else None
    return None


def calc_position(avg_price, quantity, current_price):
    cost = avg_price * quantity
    value = current_price * quantity
    return {
        "cost": cost, "value": value, "profit": value - cost,
        "pct": (current_price / avg_price - 1) * 100 if avg_price else 0.0,
    }


def calc_additional(avg_price, quantity, add_price, add_quantity):
    total_qty = quantity + add_quantity
    new_avg = (avg_price * quantity + add_price * add_quantity) / total_qty
    return {"new_avg": new_avg, "total_qty": total_qty,
            "total_cost": new_avg * total_qty}


def calc_position_size(account, risk_pct, entry_price, stop_price):
    risk_amount = account * risk_pct / 100.0
    per_share_risk = abs(entry_price - stop_price)
    if per_share_risk <= 0 or entry_price <= 0:
        return None
    shares = int(risk_amount // per_share_risk)
    return {
        "shares": shares, "risk_amount": risk_amount,
        "max_loss": shares * per_share_risk,
        "position_value": shares * entry_price,
        "per_share_risk": per_share_risk,
    }


def compute_atr(bars, period=14):
    """일봉 True Range 평균(ATR). 봉이 부족하면 있는 만큼만 쓴다."""
    clean = []
    for b in bars or []:
        try:
            clean.append((float(b["h"]), float(b["l"]), float(b["c"])))
        except (KeyError, TypeError, ValueError):
            continue
    if len(clean) < 2:
        return None
    ranges = []
    for i in range(1, len(clean)):
        high, low, _ = clean[i]
        prev_close = clean[i - 1][2]
        ranges.append(max(high - low, abs(high - prev_close), abs(low - prev_close)))
    window = ranges[-period:]
    return sum(window) / len(window) if window else None


def support_resistance(market):
    bars = []
    for b in market.get("bars") or []:
        try:
            bars.append({"h": float(b["h"]), "l": float(b["l"]), "c": float(b["c"])})
        except (KeyError, TypeError, ValueError):
            continue
    result = {}
    if bars:
        result["support_5d"] = min(b["l"] for b in bars[-5:])
        result["resistance_5d"] = max(b["h"] for b in bars[-5:])
        result["support_20d"] = min(b["l"] for b in bars[-20:])
        result["resistance_20d"] = max(b["h"] for b in bars[-20:])
    if market.get("vwap"):
        result["vwap"] = float(market["vwap"])
    if market.get("prev_close"):
        result["prev_close"] = float(market["prev_close"])
    if market.get("day_low"):
        result["day_low"] = float(market["day_low"])
    if market.get("day_high"):
        result["day_high"] = float(market["day_high"])
    return result


def fake_rise_assessment(market, indicators=None):
    """가짜 상승(분산·설거지) 가능성 점수 0~100과 근거를 돌려준다."""
    ind = indicators if indicators is not None else compute_trader_indicators(
        market,
        float_shares=(market.get("short") or {}).get("float_shares"),
        shares_outstanding=(market.get("short") or {}).get("shares_outstanding"),
    )
    score = 0
    reasons = []
    change = market.get("change_pct")
    # OBV/CMF가 없거나 약해도 평가를 중단하지 않는다. 분산 등 나머지
    # 신호로 판정하고, OBV 상승·CMF 유입 같은 긍정 문구는 가짜 상승
    # 근거에 섞지 않는다.
    rvol = ind.get("rvol20")
    if ind.get("distribution"):
        score += 35
        reasons.append("Distribution 신호: 거래량 폭증인데 하락/저가 마감이라 분산(매도 물량) 의심")
    if rvol is not None and rvol >= 3 and change is not None and change <= 0:
        score += 20
        reasons.append(f"RVOL {rvol:.1f}x인데 주가는 {change:+.1f}%로 못 오름")
    if ind.get("close_location") is not None and ind["close_location"] <= 0.2:
        score += 15
        reasons.append("종가가 당일 저가 근처라 고가에서 밀린 모양")
    if ind.get("vwap_pct") is not None and ind["vwap_pct"] <= -3:
        score += 15
        reasons.append(f"VWAP 아래 {ind['vwap_pct']:+.1f}%로 매도 우위")
    if ind.get("cmf") is not None and ind["cmf"] < 0:
        score += 10
        reasons.append(f"CMF {ind['cmf']:+.2f}로 자금 유출")
    if ind.get("obv_up") is False:
        score += 10
        reasons.append("OBV가 오르지 않아 거래량이 가격을 못 받쳐줌")
    if ind.get("up_down_ratio") is not None and ind["up_down_ratio"] < 1:
        score += 10
        reasons.append(f"Up/Down Volume {ind['up_down_ratio']:.1f}x로 하락일 거래량이 더 큼")
    if (ind.get("gap_pct") is not None and ind["gap_pct"] >= 10
            and ind.get("close_location") is not None and ind["close_location"] < 0.5):
        score += 10
        reasons.append(f"Gap {ind['gap_pct']:+.1f}%로 띄운 뒤 절반 이상 되밀림")
    rotation = ind.get("float_rotation")
    if rotation is not None and rotation >= 2 and change is not None and change < 5:
        score += 10
        reasons.append(f"Float Rotation {rotation:.1f}x로 손바뀜은 큰데 상승은 약함")
    # 건강한 신호는 점수를 깎는다.
    if ind.get("vwap_pct") is not None and ind["vwap_pct"] >= 3:
        score -= 10
        reasons.append(f"VWAP 위 {ind['vwap_pct']:+.1f}%로 매수 우위라 가짜 가능성 낮춤")
    if ind.get("cmf") is not None and ind["cmf"] >= 0.1:
        score -= 10
        reasons.append(f"CMF {ind['cmf']:+.2f}로 자금 유입이라 가짜 가능성 낮춤")
    if ind.get("close_location") is not None and ind["close_location"] >= 0.8 \
            and change is not None and change > 0:
        score -= 10
        reasons.append("종가가 고가 근처라 매수세가 마감까지 유지됨")
    score = max(0, min(100, score))
    if score >= 60:
        label = "매우 높음"
    elif score >= 40:
        label = "높음"
    elif score >= 20:
        label = "보통"
    else:
        label = "낮음"
    return score, label, reasons


def entry_checklist(market, indicators=None, risk_lines=None, matches=None):
    """진입 체크리스트 점수와 등급(진입 가능/주의/회피)을 돌려준다."""
    ind = indicators if indicators is not None else compute_trader_indicators(
        market,
        float_shares=(market.get("short") or {}).get("float_shares"),
        shares_outstanding=(market.get("short") or {}).get("shares_outstanding"),
    )
    score = 0
    checks = []
    strong = strong_matches(matches or [])
    if strong:
        score += 2
        checks.append(("✅", f"강한 촉매 확인: {strong[0]['label']}"))
    else:
        checks.append(("➖", "최근 피드에서 강한 촉매 미확인"))
    rvol = ind.get("rvol20")
    if rvol is not None and rvol >= 3:
        score += 2
        checks.append(("✅", f"RVOL {rvol:.1f}x 거래량 동반"))
    elif rvol is not None and rvol >= 1.5:
        score += 1
        checks.append(("✅", f"RVOL {rvol:.1f}x 거래량 증가"))
    else:
        checks.append(("❌", "거래량이 아직 안 붙음"))
    if ind.get("vwap_pct") is not None and ind["vwap_pct"] >= 0:
        score += 1
        checks.append(("✅", f"VWAP 위 {ind['vwap_pct']:+.1f}% 매수 우위"))
    elif ind.get("vwap_pct") is not None:
        score -= 1
        checks.append(("❌", f"VWAP 아래 {ind['vwap_pct']:+.1f}% 매도 우위"))
    if ind.get("cmf") is not None and ind["cmf"] >= 0.1:
        score += 1
        checks.append(("✅", f"CMF {ind['cmf']:+.2f} 자금 유입"))
    elif ind.get("cmf") is not None and ind["cmf"] < 0:
        score -= 1
        checks.append(("❌", f"CMF {ind['cmf']:+.2f} 자금 유출"))
    if ind.get("obv_up"):
        score += 1
        checks.append(("✅", "OBV 상승 추세"))
    if ind.get("breakout_20d"):
        score += 1
        checks.append(("✅", "20일 고가 돌파"))
    if ind.get("higher_lows"):
        score += 1
        checks.append(("✅", "Higher Lows 저점 상승"))
    short = market.get("short") or {}
    if short.get("short_percent") is not None and short["short_percent"] >= 10:
        score += 1
        checks.append(("✅", f"공매도 {short['short_percent']:.1f}% 숏커버 재료"))
    if ind.get("distribution"):
        score -= 3
        checks.append(("⚠️", "Distribution 경고: 분산 의심"))
    if ind.get("gap_pct") is not None and ind["gap_pct"] >= 20:
        score -= 1
        checks.append(("⚠️", f"Gap {ind['gap_pct']:+.1f}% 과열 구간이라 추격 주의"))
    dilution = [line for line in (risk_lines or [])
                if any(k in line for k in ("워런트", "전환", "증자", "ATM", "잠재 희석"))]
    if dilution:
        score -= 2
        checks.append(("⚠️", "희석 오버행 있음(아래 가격대 확인)"))
    if score >= 6:
        grade = "진입 가능"
    elif score >= 3:
        grade = "주의"
    else:
        grade = "회피"
    return score, grade, checks


def overhang_lines(text, current_price=None):
    """워런트 행사가·전환가·공모가를 현재가와 비교한 오버행 줄."""
    lines = []
    warrants = _parse_warrants(text)
    if warrants and warrants.get("prices") and not warrants.get("resolved"):
        for price in warrants["prices"][:3]:
            where = _distance_text(price, current_price)
            note = ("이 가격 위로 오르면 행사 후 매도 물량이 나올 수 있어요"
                    if current_price and price > float(current_price)
                    else "이미 현재가 아래라 행사 후 매도 물량이 나올 수 있어요")
            lines.append(f"워런트 행사가 {_fmt_price(price)}"
                         + (f"({where})" if where else "") + f" — {note}")
    convertibles = _parse_convertibles(text)
    if convertibles and convertibles.get("price") and not convertibles.get("resolved"):
        price = convertibles["price"]
        where = _distance_text(price, current_price)
        note = ("이 가격 위로 오르면 전환 후 매도 물량이 나올 수 있어요"
                if current_price and price > float(current_price)
                else "이미 현재가 아래라 전환 후 매도 물량이 나올 수 있어요")
        lines.append(f"{convertibles.get('kind', '전환사채')} 전환가 {_fmt_price(price)}"
                     + (f"({where})" if where else "") + f" — {note}")
    offering = _parse_offering(text)
    if offering and offering.get("price"):
        price = offering["price"]
        where = _distance_text(price, current_price)
        note = ("공모 참여자가 본전 구간이라 매도 물량이 나올 수 있어요"
                if current_price and price <= float(current_price)
                else "공모가가 현재가보다 높아 공모 물량의 본전 매도 압력은 낮아요")
        lines.append(f"공모·발행가 {_fmt_price(price)}"
                     + (f"({where})" if where else "") + f" — {note}")
    return lines


def _item_matches_ticker(item, ticker, info):
    cik = str(info.get("cik") or "").strip().lstrip("0")
    if item.get("cik") and cik and str(item["cik"]).lstrip("0") == cik:
        return True
    text = f"{item.get('title', '')}\n{item.get('description', '')}"
    upper = text.upper()
    if re.search(r"\((?:NASDAQ|NYSE(?:\s+AMERICAN)?|AMEX)\s*:\s*"
                 + re.escape(ticker) + r"\)", upper):
        return True
    if re.search(r"\$" + re.escape(ticker) + r"\b", upper):
        return True
    name = normalize_company(info.get("name", ""))
    if len(name) >= 6 and name in normalize_company(upper[:2000]):
        return True
    return False


def find_recent_items(ticker, by_ticker, by_cik, limit=3):
    """최근 SEC 공시·보도자료 피드에서 해당 티커 항목을 찾는다."""
    info = by_ticker.get(ticker, {})
    found = []
    for feed_url, source, feed_limit in SEC_CATALYST_FEEDS + PRESS_RELEASE_FEEDS:
        try:
            items = fetch_feed_items(feed_url, source, limit=feed_limit)
        except Exception as e:
            log("수집 실패", "명령용 피드", source, repr(e))
            continue
        for item in items:
            if _item_matches_ticker(item, ticker, info):
                found.append(item)
                if len(found) >= limit:
                    return found
    return found


def _command_context(by_ticker, by_cik, watchlist=None):
    return {"by_ticker": by_ticker, "by_cik": by_cik,
            "market": {}, "items": {}, "text": {},
            "watchlist": watchlist or {}}


def _ctx_market(ctx, ticker):
    if ticker not in ctx["market"]:
        market = get_alpaca_info(ticker)
        market["short"] = get_short_interest(ticker)
        ctx["market"][ticker] = market
    return ctx["market"][ticker]


def _ctx_items_text(ctx, ticker):
    if ticker not in ctx["items"]:
        items = find_recent_items(ticker, ctx["by_ticker"], ctx["by_cik"])
        texts = []
        for item in items:
            try:
                texts.append(enrich_item(item, ctx["by_ticker"], ctx["by_cik"]))
            except Exception as e:
                log("수집 실패", "명령용 본문", ticker, repr(e))
                texts.append(f"{item.get('title', '')}\n{item.get('description', '')}")
        ctx["items"][ticker] = items
        ctx["text"][ticker] = "\n\n".join(texts)
    return ctx["items"][ticker], ctx["text"][ticker]


def _ctx_supplement(ctx, ticker, text):
    if "supplement" not in ctx:
        ctx["supplement"] = {}
    if ticker not in ctx["supplement"]:
        info = ctx["by_ticker"].get(ticker, {})
        ctx["supplement"][ticker] = supplement_risk_terms(info.get("cik", ""), text)
    return ctx["supplement"][ticker]


def _ticker_header(ticker, ctx, market, title):
    esc = lambda s: html.escape(str(s or ""))
    info = ctx["by_ticker"].get(ticker, {})
    price = market.get("price")
    price_text = _fmt_price_krw(price) if price is not None else "가격 확인 불가"
    change = market.get("change_pct")
    change_text = f" · 전일 대비 {change:+.1f}%" if change is not None else ""
    return [
        f"{title} <b>{esc(_display_name(ticker, info.get('name')))}</b>",
        f"{esc(info.get('exchange') or '거래소 확인 불가')} · <b>{esc(price_text)}</b>{esc(change_text)}",
        f"🏢 {esc(info.get('name') or '회사명 확인 불가')}",
    ]


def _toss_buttons(ticker, link=""):
    buttons = [{"text": "📱 토스에서 종목 보기", "url": toss_stock_url(ticker)}]
    if link:
        buttons.append({"text": "📰 원문 보기", "url": link})
    return buttons


def overhang_price_points(text):
    """희석 오버행 가격대를 (종류, 가격) 목록으로 돌려준다."""
    points = []
    warrants = _parse_warrants(text)
    if warrants and warrants.get("prices") and not warrants.get("resolved"):
        points.extend(("워런트 행사가", float(price))
                      for price in warrants["prices"][:3])
    convertibles = _parse_convertibles(text)
    if convertibles and convertibles.get("price") and not convertibles.get("resolved"):
        points.append((f"{convertibles.get('kind', '전환사채')} 전환가",
                       float(convertibles["price"])))
    offering = _parse_offering(text)
    if offering and offering.get("price"):
        points.append(("공모·발행가", float(offering["price"])))
    return points


def _tier_score(value, tiers):
    """tiers=[(하한, 점수), ...] 오름차순에서 해당 구간 점수를 돌려준다."""
    score = 0.0
    for threshold, points in tiers:
        if value >= threshold:
            score = float(points)
    return score


def surge_score(market, indicators=None, matches=None, overhang_points=None):
    """급등 포착 종합 점수(0~100). 데이터 없는 항목은 만점에서 제외해 정규화한다.

    반환 dict: score, grade, components[(항목, 획득, 만점, 근거)],
    penalties[(항목, 감점, 근거)], excluded[항목], raw, available_max
    """
    ind = indicators if indicators is not None else compute_trader_indicators(
        market,
        float_shares=(market.get("short") or {}).get("float_shares"),
        shares_outstanding=(market.get("short") or {}).get("shares_outstanding"),
    )
    price = float(market["price"]) if market.get("price") else None
    change = market.get("change_pct")
    components = []
    excluded = []

    def add(label, earned, maximum, detail):
        components.append((label, round(float(earned), 1), float(maximum), detail))

    rvol = ind.get("rvol20")
    if rvol is None:
        excluded.append("RVOL")
    else:
        earned = _tier_score(rvol, [(1, 3), (1.5, 5), (2, 8), (3, 11),
                                    (5, 13), (10, 14)])
        if change is not None and change <= 0:
            earned *= 0.5
        add("RVOL(20일 평균 대비 거래량)", earned, 14,
            f"{rvol:.2f}x" + (f", 주가 {change:+.1f}%" if change is not None else ""))

    rotation = ind.get("float_rotation")
    if rotation is None:
        excluded.append("Float Rotation")
    else:
        add("Float Rotation(유통주식 회전)", _tier_score(
            rotation, [(0.1, 2), (0.25, 4), (0.5, 7), (1, 9), (2, 10)]), 10,
            f"{rotation:.2f}x ({ind.get('float_basis', '유통주식')} 기준)")

    dollar = ind.get("dollar_volume")
    if dollar is None:
        excluded.append("Dollar Volume")
    else:
        add("Dollar Volume(거래대금)", _tier_score(
            dollar, [(100_000, 2), (300_000, 4), (1_000_000, 6),
                     (3_000_000, 7), (10_000_000, 8)]), 8,
            _fmt_money(dollar))

    day_open = market.get("day_open")
    if not (price and day_open and market.get("prev_close")):
        excluded.append("갭 유지")
    else:
        gap = ind.get("gap_pct")
        if gap is None:
            gap = (float(day_open) / float(market["prev_close"]) - 1) * 100
        above_open = (price / float(day_open) - 1) * 100
        if gap >= 3 and above_open >= 0:
            earned = 8 if above_open >= 2 else 7
        elif gap >= 3 and above_open >= -3:
            earned = 4
        elif above_open >= 2:
            earned = 6
        elif above_open >= 0:
            earned = 4
        elif above_open >= -3:
            earned = 2
        else:
            earned = 0
        add("갭 유지(시가 대비 현재가)", earned, 8,
            f"갭 {gap:+.1f}%, 시가 대비 {above_open:+.1f}%")

    vwap_pct = ind.get("vwap_pct")
    if vwap_pct is None:
        excluded.append("VWAP 위치")
    else:
        if vwap_pct < -3:
            earned = 0
        elif vwap_pct < 0:
            earned = 2
        elif vwap_pct < 2:
            earned = 5
        elif vwap_pct < 5:
            earned = 7
        elif vwap_pct <= 15:
            earned = 8
        else:
            earned = 6  # 과열 구간은 추격 위험을 반영해 만점을 주지 않는다.
        add("VWAP 위치·거리", earned, 8, f"VWAP 대비 {vwap_pct:+.1f}%")

    bars = []
    for bar in market.get("bars") or []:
        try:
            bars.append(float(bar["h"]))
        except (KeyError, TypeError, ValueError):
            continue
    if not price or len(bars) < 5:
        excluded.append("20일 고점 돌파·근접")
    else:
        prior_high = max(bars[-20:])
        distance = (price / prior_high - 1) * 100 if prior_high else 0
        if distance >= 0:
            earned = 8
        elif distance >= -3:
            earned = 6
        elif distance >= -10:
            earned = 3
        elif distance >= -20:
            earned = 1
        else:
            earned = 0
        add("20일 고점 돌파·근접", earned, 8,
            "돌파" if distance >= 0 else f"고점까지 {-distance:.1f}% 남음")

    if ind.get("higher_lows") is None:
        excluded.append("Higher Lows")
    else:
        add("Higher Lows(저점 상승)", 4 if ind["higher_lows"] else 0, 4,
            "최근 3일 저점 상승" if ind["higher_lows"] else "저점 상승 미확인")

    if ind.get("dry_up_expansion") is None:
        excluded.append("Volume Dry-Up→Expansion")
    else:
        add("Volume Dry-Up→Expansion", 6 if ind["dry_up_expansion"] else 0, 6,
            "거래량 마름 뒤 급증" if ind["dry_up_expansion"] else "패턴 미확인")

    cmf = ind.get("cmf")
    if cmf is None:
        excluded.append("CMF")
    else:
        earned = _tier_score(cmf, [(-0.1, 1), (0, 3), (0.1, 6), (0.25, 8)])
        add("CMF(자금 흐름)", earned, 8, f"{cmf:+.2f}")

    if ind.get("obv_up") is None:
        excluded.append("OBV")
    else:
        if ind.get("obv_divergence"):
            earned, detail = 6, "가격보다 먼저 상승(다이버전스)"
        elif ind["obv_up"]:
            earned, detail = 4, "상승 추세"
        else:
            earned, detail = 0, "하락/정체"
        add("OBV(누적 거래량)", earned, 6, detail)

    up_down = ind.get("up_down_ratio")
    if up_down is None:
        excluded.append("Up/Down Volume")
    else:
        add("Up/Down Volume Ratio", _tier_score(
            up_down, [(0.5, 1), (1, 3), (2, 5), (3, 6)]), 6,
            f"{up_down:.1f}x")

    close_location = ind.get("close_location")
    if close_location is None:
        excluded.append("Close Location")
    else:
        earned = close_location * (5 if change is not None and change > 0 else 2)
        add("Close Location(종가 위치)", earned, 5,
            f"당일 범위 중 {close_location * 100:.0f}% 지점")

    short = market.get("short") or {}
    short_percent = short.get("short_percent")
    days_to_cover = short.get("days_to_cover")
    if short_percent is None and days_to_cover is None:
        excluded.append("숏스퀴즈 재료")
    else:
        earned = 0.0
        details = []
        if short_percent is not None:
            earned += _tier_score(short_percent, [(5, 1), (10, 2), (20, 3)])
            details.append(f"공매도 {short_percent:.1f}%")
        if days_to_cover is not None:
            earned += _tier_score(days_to_cover, [(1, 0.5), (3, 1.5), (5, 2)])
            details.append(f"Days to Cover {days_to_cover:.1f}일")
        add("숏스퀴즈 재료", min(earned, 5), 5, " · ".join(details))

    if matches is None:
        excluded.append("촉매 강도")
    else:
        strong = strong_matches(matches)
        general = [m for m in matches if not m.get("negative")]
        if len(strong) >= 2:
            earned = 4
        elif strong:
            earned = 3
        elif general:
            earned = 1
        else:
            earned = 0
        detail = ("강한 촉매: " + " · ".join(m["label"] for m in strong[:2])
                  if strong else "최근 항목에서 강한 촉매 미확인")
        add("촉매 강도", earned, 4, detail)

    penalties = []
    if ind.get("distribution"):
        penalties.append(("Distribution(분산 의심)", 15,
                          "거래량 폭증인데 하락/저가 마감"))
    if price and overhang_points:
        worst = None
        for kind, point in overhang_points:
            distance = (float(point) / price - 1) * 100
            if 0 <= distance <= 15:
                penalty = 12
                detail = f"{kind} {_fmt_price(point)}가 현재가 바로 위({distance:+.1f}%)"
            elif distance < 0:
                penalty = 8
                detail = f"{kind} {_fmt_price(point)}가 현재가 아래({distance:+.1f}%)라 행사·전환 매도 가능"
            elif distance <= 50:
                penalty = 5
                detail = f"{kind} {_fmt_price(point)}가 현재가 위({distance:+.1f}%)"
            else:
                penalty = 2
                detail = f"{kind} {_fmt_price(point)}가 현재가보다 많이 위({distance:+.1f}%)"
            if worst is None or penalty > worst[1]:
                worst = ("희석 오버행", penalty, detail)
        if worst:
            penalties.append(worst)

    earned_total = sum(item[1] for item in components)
    available_max = sum(item[2] for item in components)
    normalized = (earned_total / available_max * 100) if available_max else 0.0
    score = max(0.0, min(100.0, normalized - sum(p[1] for p in penalties)))
    if score >= 75:
        grade = "강함"
    elif score >= 60:
        grade = "주목"
    elif score >= 45:
        grade = "보통"
    elif score >= 30:
        grade = "약함"
    else:
        grade = "낮음"
    return {
        "score": round(score, 1), "grade": grade,
        "components": components, "penalties": penalties,
        "excluded": excluded, "raw": round(earned_total, 1),
        "available_max": available_max, "normalized": round(normalized, 1),
    }


def build_report_messages(ticker, ctx):
    """0827 ABCD 종합 리포트. 길면 여러 메시지로 나눠 돌려준다."""
    esc = lambda s: html.escape(str(s or ""))
    market = _ctx_market(ctx, ticker)
    items, full_text = _ctx_items_text(ctx, ticker)
    short = market.get("short") or {}
    outstanding = (_shares_outstanding(full_text) if full_text else None) \
        or short.get("shares_outstanding")
    ind = compute_trader_indicators(
        market, float_shares=short.get("float_shares"),
        shares_outstanding=outstanding)
    price = float(market["price"]) if market.get("price") else None
    matches = []
    for item in items:
        matches.extend(detect_catalysts(catalyst_text(
            item, f"{item.get('title', '')}\n{item.get('description', '')}\n{item.get('body', '')}")))
    supplement = _ctx_supplement(ctx, ticker, full_text)
    risk_text = supplement["text"]
    risk_lines = build_risk_lines(risk_text, price, supplement)
    points = overhang_price_points(risk_text)
    surge = surge_score(market, ind, matches if items else None, points)
    fake_score, fake_label, fake_reasons = fake_rise_assessment(market, ind)
    entry_score, entry_grade, checks = entry_checklist(
        market, ind, risk_lines, matches)

    # 1부: 종목·현재 상태·뉴스/공시·위험
    first = _ticker_header(ticker, ctx, market, "📋 0827 종합 리포트")
    fx_note = fx_note_line()
    if fx_note:
        first.append(fx_note)
    first += ["", "📊 <b>현재 상태</b>"]
    if market.get("volume") is not None:
        line = f"• 오늘 거래량 {_fmt_num(market['volume'])}"
        if market.get("prev_ratio") is not None:
            line += f" · 어제 대비 {market['prev_ratio']:.2f}배"
        first.append(line)
    if ind.get("rvol20") is not None:
        first.append(f"• {_rvol_text(ind['rvol20'])} (20일 평균 대비, 전체시장 15분 지연)")
    if outstanding:
        first.append(f"• 발행주식수 약 {_fmt_shares(outstanding)}")
        if price:
            first.append(f"• 시가총액 약 {_fmt_money(price * float(outstanding))}")
    if short.get("float_shares"):
        first.append(f"• 유통주식수 약 {_fmt_shares(short['float_shares'])}")
    if short.get("short_percent") is not None or short.get("days_to_cover") is not None:
        parts = []
        if short.get("short_percent") is not None:
            parts.append(f"공매도 비율 {short['short_percent']:.1f}%")
        if short.get("days_to_cover") is not None:
            parts.append(f"Days to Cover {short['days_to_cover']:.1f}일")
        if short.get("settlement_date"):
            parts.append(f"{short['settlement_date']} 기준")
        first.append("• " + " · ".join(parts) + " (FINRA, 실시간 아님)")
    first += ["", "📰 <b>최근 뉴스·공시 촉매</b>"]
    if not items:
        first.append("• 최근 피드에서 이 종목의 뉴스·공시를 찾지 못했어요.")
    for item in items:
        source_text = {
            "SEC 공시 (8-K)": "SEC 8-K 공시",
            "SEC 공시 (6-K)": "SEC 6-K 공시",
        }.get(item.get("source", ""), (item.get("source", "") + " 보도자료"))
        when = ""
        if item.get("published_dt"):
            when = item["published_dt"].astimezone(
                ZoneInfo("Asia/Seoul")).strftime("%m/%d %H:%M")
        item_matches = detect_catalysts(catalyst_text(
            item, f"{item.get('title', '')}\n{item.get('description', '')}\n{item.get('body', '')}"))
        labels = [m["label"] for m in item_matches[:3]]
        first.append(f"• {esc(source_text)}" + (f" · {when} 한국시간" if when else ""))
        first.append("  감지: " + esc(" · ".join(labels)) if labels
                     else "  감지된 촉매 없음")
        for match in strong_matches(item_matches)[:2]:
            explanation = CATALYST_EXPLANATIONS.get(match["label"])
            if explanation:
                first.append(f"  이유: {esc(explanation)}")
        for key_number in extract_key_numbers(item.get("body", ""))[:2]:
            first.append(f"  핵심 숫자: {esc(key_number)}")
    first += ["", "⚠️ <b>위험 요소</b>"]
    if risk_lines:
        first.extend(f"• {esc(line)}" for line in risk_lines)
    else:
        first.append("• 최근 본문과 과거 공시에서 워런트·전환사채·증자·ATM 조건이 확인되지 않았어요.")

    # 2부: 급등 점수표 + 가짜 상승
    second = [f"🚀 <b>{esc(_display_name(ticker, ctx['by_ticker'].get(ticker, {}).get('name')))} 급등 포착 종합 점수</b>", "",
              f"<b>{surge['score']:.1f}점 / 100 · {esc(surge['grade'])}</b>",
              f"획득 {surge['raw']:.1f} / 확인 가능 만점 {surge['available_max']:.0f}"
              f" → 정규화 {surge['normalized']:.1f}점"
              + (f" · 패널티 -{sum(p[1] for p in surge['penalties']):.0f}점"
                 if surge["penalties"] else ""),
              "", "🧮 <b>항목별 점수</b>"]
    for label, earned, maximum, detail in surge["components"]:
        second.append(f"• {esc(label)} <b>{earned:.1f}/{maximum:.0f}</b> — {esc(detail)}")
    if surge["excluded"]:
        second.append("• 데이터 부족으로 제외: " + esc(" · ".join(surge["excluded"])))
    if surge["penalties"]:
        second += ["", "➖ <b>패널티</b>"]
        for label, penalty, detail in surge["penalties"]:
            second.append(f"• {esc(label)} <b>-{penalty:.0f}점</b> — {esc(detail)}")
    second += ["", "🕵️ <b>가짜 상승 가능성</b>",
               f"<b>{fake_score}점 / 100 · {esc(fake_label)}</b>"]
    if fake_reasons:
        second.extend(f"• {esc(reason)}" for reason in fake_reasons)
    else:
        second.append("• 뚜렷한 분산 신호는 확인되지 않았어요.")
    accum = accumulation_score(market, ind, matches if items else None, points)
    chart = accum.get("chart") or chart_analysis(market)
    second += ["", "🕵️ <b>급등 전 매집 점수</b>",
               f"<b>{accum['score']:.1f}점 / 100 · {esc(accum['grade'])}</b>"]
    iex_line = format_iex_early_line(accum)
    if iex_line:
        second.append(f"• {esc(iex_line)}")
    accum_reasons = _accumulation_reasons(accum, limit=4)
    if accum_reasons:
        second.extend(f"• {esc(reason)}" for reason in accum_reasons)
    second += ["", "📈 <b>차트 분석</b>"]
    second.extend(f"• {esc(line)}" for line in chart_summary_lines(chart))
    second += ["", "점수는 확정 예측이 아니라 가능성 지표예요. 원문과 함께 보세요."]

    # 3부: 지지·저항·ATR·오버행·체크리스트·결론
    third = [f"🎯 <b>{esc(_display_name(ticker, ctx['by_ticker'].get(ticker, {}).get('name')))} 진입 판단</b>", "",
             f"진입 체크리스트: <b>{entry_score}점 · {esc(entry_grade)}</b>"]
    third.extend(f"{mark} {esc(text)}" for mark, text in checks)
    levels = support_resistance(market)
    third += ["", "🧱 <b>지지·저항</b>"]
    shown = False
    for key, label in [
            ("support_5d", "최근 5일 저점(지지)"),
            ("resistance_5d", "최근 5일 고점(저항)"),
            ("support_20d", "최근 20일 저점(지지)"),
            ("resistance_20d", "최근 20일 고점(저항)"),
            ("vwap", "VWAP(평균 체결가)"), ("prev_close", "전일 종가"),
            ("day_low", "오늘 저가"), ("day_high", "오늘 고가")]:
        if levels.get(key):
            distance = _distance_text(levels[key], price)
            third.append(f"• {label} {_fmt_price(levels[key])}"
                         + (f"({distance})" if distance else ""))
            shown = True
    if not shown:
        third.append("• 일봉 자료가 부족해 지지·저항을 계산할 수 없어요.")
    atr = compute_atr(market.get("bars"))
    third += ["", "🛡️ <b>ATR 손절·목표</b>"]
    if atr and price:
        stop = price - 1.5 * atr
        target1, target2 = price + 2 * atr, price + 3 * atr
        risk = price - stop
        third.append(f"• ATR(14일) {_fmt_price(atr)} · 현재가의 {atr / price * 100:.1f}%")
        third.append(f"• 손절 후보 {_fmt_price_krw(stop)} (현재가 -1.5 ATR, {stop / price * 100 - 100:+.1f}%)")
        third.append(f"• 목표1 {_fmt_price_krw(target1)} (+2 ATR, 손익비 {(target1 - price) / risk:.1f}:1)")
        third.append(f"• 목표2 {_fmt_price_krw(target2)} (+3 ATR, 손익비 {(target2 - price) / risk:.1f}:1)")
    else:
        third.append("• 일봉 자료가 부족해 ATR을 계산할 수 없어요.")
    third += ["", "🧨 <b>희석 오버행 가격대</b>"]
    overhang = overhang_lines(risk_text, price)
    if overhang:
        third.extend(f"• {esc(line)}" for line in overhang)
    else:
        third.append("• 최근 본문과 과거 공시에서 워런트 행사가·전환가·공모가가 확인되지 않았어요.")

    if ind.get("distribution") or fake_score >= 60 or entry_grade == "회피":
        conclusion = "회피"
    elif surge["score"] >= 65 and fake_score < 35 and entry_grade == "진입 가능":
        conclusion = "진입 가능"
    else:
        conclusion = "주의"
    third += ["", "📌 <b>결론</b>",
              f"<b>{esc(conclusion)}</b> · 급등 점수 {surge['score']:.1f}점"
              f" · 가짜 상승 {fake_score}점 · 체크리스트 {esc(entry_grade)}",
              "", "확인할 조건:"]
    if levels.get("vwap"):
        third.append(f"• VWAP {_fmt_price(levels['vwap'])} 위를 유지하는지")
    if levels.get("resistance_20d"):
        third.append(f"• 20일 고점 {_fmt_price(levels['resistance_20d'])} 돌파 시 거래량이 붙는지")
    if atr and price:
        third.append(f"• 손절 후보 {_fmt_price(price - 1.5 * atr)} 이탈 시 바로 정리할지")
    for kind, point in points[:2]:
        third.append(f"• {esc(kind)} {_fmt_price(point)} 근처에서 매도 물량이 나오는지")
    third.append("• 촉매 원문이 실제 발표인지, 조건이 바뀌지 않았는지")
    third += ["", "등급은 참고용이에요. 매매 결정은 원문 확인 후 직접 하세요."]

    # 4부: 계산·수량 (기존 계산/수량 명령 내용)
    fourth = [f"🧮 <b>{esc(_display_name(ticker, ctx['by_ticker'].get(ticker, {}).get('name')))} 계산 · 수량</b>", ""]
    if price:
        fourth.append(f"• 현재가 {_fmt_price_krw(price)} 기준 상승 가격")
        for pct in (10, 20, 50, 100):
            fourth.append(
                f"  +{pct}% → {_fmt_price_krw(price * (1 + pct / 100))}"
                f" (1,000주면 +{_fmt_money_krw(price * pct / 100 * 1000)})")
        fourth.append(
            "• 평단 계산식: (평단 × 수량 + 추가가 × 추가수량) ÷ 전체 수량")
        fourth.append(
            f"  예: 현재가에 1,000주 사면 {_fmt_money_krw(price * 1000)}, "
            f"10% 내리면 -{_fmt_money_krw(price * 100)}")
    else:
        fourth.append("• 현재가를 확인하지 못해 계산할 수 없어요.")
    fourth += ["", "📐 <b>적정 수량 예시</b>"]
    if atr and price and price - 1.5 * atr > 0:
        stop = price - 1.5 * atr
        for account in (10000, 50000):
            size = calc_position_size(account, 2, price, stop)
            if size:
                fourth.append(
                    f"• 계좌 {_fmt_money(account)} · 리스크 2% · "
                    f"손절 {_fmt_price_krw(stop)} 기준 약 {size['shares']:,}주 "
                    f"(포지션 {_fmt_money_krw(size['position_value'])}, "
                    f"최대 손실 {_fmt_money_krw(size['max_loss'])})")
        fourth.append(
            "• 수량 계산식: (계좌금액 × 리스크%) ÷ (진입가 - 손절가)")
    else:
        fourth.append(
            "• ATR 손절가를 계산할 수 없어 수량 예시를 만들 수 없어요. "
            "수량 계산식: (계좌금액 × 리스크%) ÷ (진입가 - 손절가)")

    # 읽기 편한 중간 길이: 핵심 + 근거 + 내 생각
    concise = []
    concise.extend(first[:12])
    verdict = {"회피": "지금은 사지 않는 게 좋겠어요", "주의": "조심해서 지켜보는 게 좋겠어요", "진입 가능": "조건이 갖춰져 볼 만해요"}.get(conclusion, conclusion)
    concise += ["", "📌 <b>한눈에</b>",
                f"• 판단: <b>{esc(verdict)}</b>",
                f"• 매집 점수: {accum['score']:.0f}점 (높을수록 급등 전 모이는 모습)",
                f"• 급등 점수: {surge['score']:.0f}점 (지금 오르는 힘)",
                f"• 가짜 상승 가능성: {fake_score}점 (낮을수록 좋음)"]
    if accum_reasons:
        concise += ["", "🕵️ <b>좋게 보이는 점</b>"]
        concise.extend(f"• {esc(r)}" for r in accum_reasons[:5])
    chart_lines = chart_summary_lines(chart)
    if chart_lines:
        concise += ["", "📈 <b>차트</b>"]
        concise.extend(f"• {esc(line)}" for line in chart_lines[:5])
    cat_labels = []
    for item in items:
        for m in strong_matches(detect_catalysts(catalyst_text(item, f"{item.get('title','')}\n{item.get('description','')}\n{item.get('body','')}")))[:2]:
            if m["label"] not in cat_labels:
                cat_labels.append(m["label"])
    concise += ["", "📰 <b>뉴스·공시 촉매</b>", "• " + (esc(" · ".join(cat_labels[:3])) if cat_labels else "최근 강한 촉매 없음")]
    concise += ["", "⚠️ <b>위험</b>"]
    concise.extend(f"• {esc(line)}" for line in (risk_lines[:4] if risk_lines else ["확인된 희석 조건 없음"]))
    if atr and price:
        concise += ["", "🎯 <b>가격대</b>",
                    f"• 손절 후보: {_fmt_price_krw(price - 1.5 * atr)}",
                    f"• 목표 후보: {_fmt_price_krw(price + 2 * atr)}"]
        if levels.get("support_20d"):
            concise.append(f"• 지지: {_fmt_price_krw(levels['support_20d'])}")
        if levels.get("resistance_20d"):
            concise.append(f"• 저항: {_fmt_price_krw(levels['resistance_20d'])}")
    # 내 생각: 점수·촉매·위험·가격대를 보고 종목마다 다르게 쓴다.
    bits = []
    if cat_labels:
        bits.append(f"촉매({cat_labels[0]})가 있어서 재료는 있어요")
    else:
        bits.append("아직 재료가 없어서 차트만으로 버티는 자리예요")
    if accum['score'] >= 70:
        bits.append(f"매집 {accum['score']:.0f}점이면 모이는 모습이 꽤 보여요")
    elif accum['score'] >= 50:
        bits.append(f"매집 {accum['score']:.0f}점은 애매한 중간이에요")
    else:
        bits.append(f"매집 {accum['score']:.0f}점이면 아직 모이는 모습이 약해요")
    if fake_score >= 50:
        bits.append("가짜 상승 가능성이 높아서 따라가면 물릴 수 있어요")
    if risk_lines:
        bits.append("희석 조건이 있어서 오를 때 매도 물량이 나올 수 있어요")
    if levels.get("resistance_20d") and price:
        dist = (levels["resistance_20d"] / price - 1) * 100
        if dist <= 6:
            bits.append(f"저항이 {dist:.1f}% 위에 가까워서, 넘으면 볼 만하고 못 넘으면 눌릴 자리예요")
        elif dist > 20:
            bits.append(f"저항까지 {dist:.0f}%나 남아서 당장 터질 자리는 아니에요")
    if conclusion == "진입 가능":
        action = "저라면 소량만, 손절 후보를 깨면 바로 정리해요."
    elif accum['score'] >= 60 and cat_labels:
        action = "저라면 지켜보다가 저항 돌파에 거래량이 붙을 때 봐요."
    elif accum['score'] >= 60:
        action = "저라면 재료가 나올 때까지 기다리되, 거래량이 갑자기 붙으면 다시 봐요."
    else:
        action = "저라면 지금은 안 사고, 점수가 오르거나 재료가 나올 때 다시 봐요."
    concise += ["", "💬 <b>내 생각</b>", ". ".join(bits) + ". " + action]
    messages = []
    for part in (concise,):
        text = "\n".join(part)
        while len(text) > 4096:
            cut = text.rfind("\n", 0, 4096)
            if cut <= 0:
                cut = 4096
            messages.append(text[:cut])
            text = text[cut:].lstrip("\n")
        if text:
            messages.append(text)
    link = items[0].get("link", "") if items else ""
    return messages, _toss_buttons(ticker, link)


def build_explain_message(ticker, ctx):
    esc = lambda s: html.escape(str(s or ""))
    market = _ctx_market(ctx, ticker)
    items, full_text = _ctx_items_text(ctx, ticker)
    lines = _ticker_header(ticker, ctx, market, "🔎 종목 설명")
    lines += ["", "📊 <b>현재 상태</b>"]
    if market.get("volume") is not None:
        lines.append(f"• 오늘 거래량 {_fmt_num(market['volume'])}")
    if market.get("prev_volume") is not None:
        prev = f"• 어제 거래량 {_fmt_num(market['prev_volume'])}"
        if market.get("prev_ratio") is not None:
            prev += f" · 오늘은 어제 대비 {market['prev_ratio']:.2f}배"
        lines.append(prev)
    if market.get("ratio") is not None:
        lines.append(f"• {_rvol_text(market['ratio'], market.get('volume'))} (20일 평균 대비, 전체시장 15분 지연)")
    short = market.get("short") or {}
    outstanding = _shares_outstanding(full_text) if full_text else None
    if not outstanding:
        outstanding = short.get("shares_outstanding")
    if outstanding:
        lines.append(f"• 발행주식수 약 {_fmt_shares(outstanding)}")
        if market.get("price"):
            lines.append(f"• 시가총액 약 {_fmt_money(float(market['price']) * float(outstanding))}")
    if short.get("float_shares"):
        lines.append(f"• 유통주식수 약 {_fmt_shares(short['float_shares'])}")
    if short.get("short_percent") is not None or short.get("days_to_cover") is not None:
        parts = []
        if short.get("short_percent") is not None:
            parts.append(f"공매도 비율 {short['short_percent']:.1f}%")
        if short.get("days_to_cover") is not None:
            parts.append(f"상환 소요일수 {short['days_to_cover']:.1f}일")
        if short.get("settlement_date"):
            parts.append(f"{short['settlement_date']} 기준")
        lines.append("• " + " · ".join(parts) + " (FINRA 자료)")
    lines += ["", "📰 <b>최근 뉴스·공시 정리</b>"]
    if not items:
        lines.append("• 최근 피드에서 이 종목의 뉴스·공시를 찾지 못했어요.")
    for item in items:
        source_text = {
            "SEC 공시 (8-K)": "SEC 8-K 공시",
            "SEC 공시 (6-K)": "SEC 6-K 공시",
        }.get(item.get("source", ""), (item.get("source", "") + " 보도자료"))
        when = ""
        published_dt = item.get("published_dt")
        if published_dt:
            when = published_dt.astimezone(ZoneInfo("Asia/Seoul")).strftime("%m/%d %H:%M")
        matches = detect_catalysts(catalyst_text(item, f"{item.get('title', '')}\n{item.get('description', '')}\n{item.get('body', '')}"))
        labels = [m["label"] for m in matches[:3]]
        lines.append(f"• {esc(source_text)}" + (f" · {when} 한국시간" if when else ""))
        if labels:
            lines.append("  감지: " + esc(" · ".join(labels)))
            for match in strong_matches(matches)[:2]:
                explanation = CATALYST_EXPLANATIONS.get(match["label"])
                if explanation:
                    lines.append(f"  이유: {esc(explanation)}")
        else:
            lines.append("  감지된 촉매 없음")
        for key_number in extract_key_numbers(item.get("body", ""))[:2]:
            lines.append(f"  핵심 숫자: {esc(key_number)}")
    supplement = _ctx_supplement(ctx, ticker, full_text)
    risk_lines = build_risk_lines(supplement["text"], market.get("price"), supplement)
    lines += ["", "⚠️ <b>위험 요소</b>"]
    if risk_lines:
        lines.extend(f"• {esc(line)}" for line in risk_lines)
    else:
        lines.append("• 최근 본문과 과거 공시에서 워런트·전환사채·증자·ATM 조건이 확인되지 않았어요.")
    link = items[0].get("link", "") if items else ""
    return "\n".join(lines)[:4096], _toss_buttons(ticker, link)


def build_fake_message(ticker, ctx):
    esc = lambda s: html.escape(str(s or ""))
    market = _ctx_market(ctx, ticker)
    short = market.get("short") or {}
    ind = compute_trader_indicators(
        market, float_shares=short.get("float_shares"),
        shares_outstanding=short.get("shares_outstanding"))
    score, label, reasons = fake_rise_assessment(market, ind)
    acc_score, acc_reasons, acc_warnings = accumulation_signals(market, [], ind)
    lines = _ticker_header(ticker, ctx, market, "🕵️ 가짜 상승 판단")
    lines += ["", f"가짜 상승 가능성: <b>{score}점 / 100 · {esc(label)}</b>"]
    if reasons:
        lines += ["", "근거:"]
        lines.extend(f"• {esc(reason)}" for reason in reasons)
    else:
        lines.append("• 뚜렷한 분산 신호는 확인되지 않았어요.")
    lines += ["", "📊 <b>거래량 지표</b>"]
    if market.get("volume") is not None:
        lines.append(f"• 오늘 거래량 {_fmt_num(market['volume'])}")
    if ind.get("rvol20") is not None:
        lines.append(f"• {_rvol_text(ind['rvol20'])} (20일 평균 대비, 전체시장 15분 지연)")
    if ind.get("float_rotation") is not None:
        lines.append(f"• Float Rotation {ind['float_rotation']:.2f}x ({ind.get('float_basis', '유통주식')} 기준)")
    if ind.get("vwap_pct") is not None:
        lines.append(f"• VWAP {ind['vwap_pct']:+.1f}% (평균 체결가 {_fmt_price(ind['vwap'])})")
    flow = []
    if ind.get("cmf") is not None:
        flow.append(f"CMF {ind['cmf']:+.2f}")
    if ind.get("obv_up") is not None:
        flow.append("OBV 상승" if ind["obv_up"] else "OBV 하락/정체")
    if ind.get("up_down_ratio") is not None:
        flow.append(f"Up/Down Volume {ind['up_down_ratio']:.1f}x")
    if flow:
        lines.append("• " + " · ".join(flow))
    if acc_reasons:
        lines.append(f"• 매집 가능성 신호 {acc_score}점: " + esc(" · ".join(acc_reasons)))
    for warning in acc_warnings:
        lines.append(f"• ⚠️ {esc(warning)}")
    lines += ["", "점수는 단정이 아니에요. 촉매 원문과 함께 보세요."]
    return "\n".join(lines)[:4096], _toss_buttons(ticker)


def build_entry_message(ticker, ctx):
    esc = lambda s: html.escape(str(s or ""))
    market = _ctx_market(ctx, ticker)
    items, full_text = _ctx_items_text(ctx, ticker)
    short = market.get("short") or {}
    ind = compute_trader_indicators(
        market, float_shares=short.get("float_shares"),
        shares_outstanding=short.get("shares_outstanding"))
    price = float(market["price"]) if market.get("price") else None
    matches = []
    for item in items:
        matches.extend(detect_catalysts(catalyst_text(
            item, f"{item.get('title', '')}\n{item.get('description', '')}\n{item.get('body', '')}")))
    supplement = _ctx_supplement(ctx, ticker, full_text)
    risk_text = supplement["text"]
    risk_lines = build_risk_lines(risk_text, price, supplement)
    score, grade, checks = entry_checklist(market, ind, risk_lines, matches)
    lines = _ticker_header(ticker, ctx, market, "🎯 진입 판단")
    lines += ["", f"진입 체크리스트: <b>{score}점 · {esc(grade)}</b>"]
    lines.extend(f"{mark} {esc(text)}" for mark, text in checks)

    levels = support_resistance(market)
    lines += ["", "🧱 <b>지지·저항</b>"]
    level_labels = [
        ("support_5d", "최근 5일 저점(지지)"), ("resistance_5d", "최근 5일 고점(저항)"),
        ("support_20d", "최근 20일 저점(지지)"), ("resistance_20d", "최근 20일 고점(저항)"),
        ("vwap", "VWAP(평균 체결가)"), ("prev_close", "전일 종가"),
        ("day_low", "오늘 저가"), ("day_high", "오늘 고가"),
    ]
    shown = False
    for key, label in level_labels:
        if levels.get(key):
            distance = _distance_text(levels[key], price)
            lines.append(f"• {label} {_fmt_price(levels[key])}"
                         + (f"({distance})" if distance else ""))
            shown = True
    if not shown:
        lines.append("• 일봉 자료가 부족해 지지·저항을 계산할 수 없어요.")
    if ind.get("breakout_20d"):
        lines.append("• 20일 고가 돌파 상태예요.")
    if ind.get("vwap_pct") is not None:
        if ind["vwap_pct"] >= 5:
            lines.append(f"• VWAP보다 {ind['vwap_pct']:+.1f}% 위라 눌림을 기다리는 편이 나을 수 있어요.")
        elif ind["vwap_pct"] >= 0:
            lines.append(f"• VWAP 위 {ind['vwap_pct']:+.1f}%라 눌림 구간에 가까워요.")

    atr = compute_atr(market.get("bars"))
    lines += ["", "🛡️ <b>ATR 손절·목표</b>"]
    if atr and price:
        stop = price - 1.5 * atr
        target1 = price + 2 * atr
        target2 = price + 3 * atr
        risk = price - stop
        lines.append(f"• ATR(14일) {_fmt_price(atr)} · 현재가의 {atr / price * 100:.1f}%")
        lines.append(f"• 손절 후보 {_fmt_price_krw(stop)} (현재가 -1.5 ATR, {stop / price * 100 - 100:+.1f}%)")
        lines.append(f"• 목표1 {_fmt_price_krw(target1)} (+2 ATR, 손익비 {(target1 - price) / risk:.1f}:1)")
        lines.append(f"• 목표2 {_fmt_price_krw(target2)} (+3 ATR, 손익비 {(target2 - price) / risk:.1f}:1)")
    else:
        lines.append("• 일봉 자료가 부족해 ATR을 계산할 수 없어요.")

    lines += ["", "🧨 <b>희석 오버행 가격대</b>"]
    overhang = overhang_lines(risk_text, price)
    if overhang:
        lines.extend(f"• {esc(line)}" for line in overhang)
    else:
        lines.append("• 최근 본문과 과거 공시에서 워런트 행사가·전환가·공모가가 확인되지 않았어요.")
    if risk_lines:
        lines += ["", "⚠️ <b>위험 요소</b>"]
        lines.extend(f"• {esc(line)}" for line in risk_lines[:5])

    lines += ["", "🔥 <b>숏스퀴즈 재료</b>"]
    if short.get("short_percent") is not None or short.get("days_to_cover") is not None:
        if short.get("short_percent") is not None:
            lines.append(f"• 공매도 비율 {short['short_percent']:.1f}%")
        if short.get("days_to_cover") is not None:
            lines.append(f"• 상환 소요일수(Days to Cover) {short['days_to_cover']:.1f}일")
        if short.get("settlement_date"):
            lines.append(f"• {short['settlement_date']} 기준 FINRA 자료(실시간 아님)")
        if (short.get("short_percent") or 0) >= 10 and (short.get("days_to_cover") or 0) >= 3:
            lines.append("• 공매도가 많고 상환에 시간이 걸려 숏커버 재료가 있어요.")
    else:
        lines.append("• 공매도 자료를 확인하지 못했어요.")
    lines += ["", "등급은 참고용이에요. 매매 결정은 원문 확인 후 직접 하세요."]
    link = items[0].get("link", "") if items else ""
    return "\n".join(lines)[:4096], _toss_buttons(ticker, link)


def price_alert_reached(alert, price):
    if price is None:
        return False
    if alert.get("direction") == "below":
        return float(price) <= float(alert["target"])
    return float(price) >= float(alert["target"])



# ============================================================
# 0827 급등: 거래량 상위 종목 급등 점수 순위
# ============================================================
SURGE_LIST_MAX_SCORED = int(os.environ.get("SURGE_LIST_MAX_SCORED", "15"))
SURGE_LIST_MAX_LOOKUPS = int(os.environ.get("SURGE_LIST_MAX_LOOKUPS", "50"))
SURGE_LIST_TIME_LIMIT = float(os.environ.get("SURGE_LIST_TIME_LIMIT", "90"))


def parse_most_actives_response(data):
    """Alpaca Screener most-actives 응답을 후보 목록으로 바꾼다."""
    rows = []
    seen = set()
    items = data.get("most_actives") if isinstance(data, dict) else None
    for item in items or []:
        if not isinstance(item, dict):
            continue
        symbol = _valid_ticker(item.get("symbol"))
        if not symbol or symbol in seen:
            continue
        seen.add(symbol)
        rows.append({
            "symbol": symbol,
            "volume": item.get("volume"),
            "trade_count": item.get("trade_count"),
            "source": "거래량 상위",
        })
    return rows


def parse_movers_response(data):
    """Alpaca Screener movers 응답에서 상승률 상위만 후보로 뽑는다."""
    rows = []
    seen = set()
    items = data.get("gainers") if isinstance(data, dict) else None
    for item in items or []:
        if not isinstance(item, dict):
            continue
        symbol = _valid_ticker(item.get("symbol"))
        if not symbol or symbol in seen:
            continue
        seen.add(symbol)
        rows.append({
            "symbol": symbol,
            "volume": item.get("volume"),
            "trade_count": item.get("trade_count"),
            "percent_change": item.get("percent_change"),
            "source": "상승률 상위",
        })
    return rows


def fetch_surge_candidates():
    """거래량 상위 100개를 가져오고, 가능하면 상승률 상위를 보조로 합친다."""
    data = _alpaca_get(
        "/v1beta1/screener/stocks/most-actives?by=volume&top=100")
    candidates = parse_most_actives_response(data)
    known = {row["symbol"] for row in candidates}
    try:
        movers = _alpaca_get("/v1beta1/screener/stocks/movers?top=50")
        for row in parse_movers_response(movers):
            if row["symbol"] not in known:
                candidates.append(row)
                known.add(row["symbol"])
    except Exception as e:
        # 보조 자료 실패는 거래량 상위 결과만으로 계속한다.
        log("수집 실패", "Alpaca movers", repr(e))
    return candidates


def _surge_reason(result):
    """급등 점수 항목 중 기여도가 큰 근거를 한 줄로 요약한다."""
    components = sorted(
        result.get("components") or [],
        key=lambda item: (item[1] / item[2] if item[2] else 0, item[1]),
        reverse=True,
    )
    reasons = []
    for label, earned, maximum, detail in components:
        if earned <= 0 or not maximum or earned / maximum < 0.5:
            continue
        short_label = re.sub(r"\(.*\)", "", label).strip()
        reasons.append(f"{short_label} {detail}")
        if len(reasons) >= 2:
            break
    if result.get("penalties"):
        kind, penalty, _detail = result["penalties"][0]
        reasons.append(f"{kind} -{penalty:g}점")
    return " · ".join(reasons) if reasons else "뚜렷한 급등 근거는 약해요"


def build_surge_list_message(ctx, candidates=None, market_func=None,
                             fetch_func=None, time_limit=None):
    """거래량 상위 후보를 거래소·가격으로 거르고 급등 점수순으로 보여준다."""
    esc = lambda value: html.escape(str(value or ""))
    if candidates is None:
        try:
            candidates = (fetch_func or fetch_surge_candidates)()
        except Exception as e:
            log("수집 실패", "Alpaca most-actives", repr(e))
            return (
                "🚀 <b>0827 급등</b>\n\n"
                "거래량 상위 종목을 가져오지 못했어요. "
                "잠시 뒤 다시 보내주세요."
            ), None
    if not candidates:
        return (
            "🚀 <b>0827 급등</b>\n\n"
            "지금은 거래량 상위 종목 데이터가 없어요. "
            "주말이나 미국 장 마감 시간에는 순위가 비어 있을 수 있어요."
        ), None

    scored = score_surge_candidates(
        ctx, candidates, market_func=market_func, time_limit=time_limit)
    if not scored:
        return (
            "🚀 <b>0827 급등</b>\n\n"
            "거래량 상위 종목 중 Nasdaq·NYSE·NYSE American 상장이고 "
            "$0.10 이상 $3 미만인 종목을 찾지 못했어요.\n"
            "주말이나 미국 장 마감 시간에는 데이터가 오래됐거나 비어 있을 수 있어요."
        ), None
    return _format_surge_list(scored), _toss_buttons(scored[0]["ticker"])


def score_surge_candidates(ctx, candidates, market_func=None,
                           max_scored=None, max_lookups=None,
                           time_limit=None):
    """거래량 상위 후보를 거래소·가격으로 거르고 급등 점수를 계산한다."""
    get_market = market_func or (lambda ticker: _ctx_market(ctx, ticker))
    deadline = time.monotonic() + (
        SURGE_LIST_TIME_LIMIT if time_limit is None else float(time_limit))
    scored = []
    lookups = 0
    exchange_passed = 0
    for candidate in candidates:
        if len(scored) >= (SURGE_LIST_MAX_SCORED
                           if max_scored is None else max_scored):
            break
        if lookups >= (SURGE_LIST_MAX_LOOKUPS
                       if max_lookups is None else max_lookups) \
                or time.monotonic() >= deadline:
            break
        ticker = _valid_ticker(candidate.get("symbol"))
        info = ctx["by_ticker"].get(ticker, {})
        exchange = str(info.get("exchange") or "").strip()
        if not ticker or exchange.lower() not in ALLOWED_EXCHANGES:
            continue
        # 워런트·유닛·우선주 등 보통주가 아닌 증권은 순위에서 제외한다.
        if _security_rank(ticker, info)[1]:
            continue
        # 같은 회사의 보통주 티커가 따로 있으면 ABCDW 같은 파생 티커를 제외한다.
        siblings = [t for t in ctx["by_cik"].get(str(info.get("cik", "")).lstrip("0"), [])
                    if t in ctx["by_ticker"]]
        if siblings and ticker != min(
                siblings, key=lambda t: _security_rank(t, ctx["by_ticker"][t])):
            continue
        exchange_passed += 1
        lookups += 1
        try:
            market = dict(get_market(ticker) or {})
        except Exception as e:
            log("수집 실패", "급등 후보 시세", ticker, repr(e))
            continue
        price = market.get("price")
        try:
            price = float(price) if price is not None else None
        except (TypeError, ValueError):
            price = None
        if price is None or not (0.10 <= price < 3.00):
            continue
        market["price"] = price
        if market.get("volume") is None and candidate.get("volume") is not None:
            market["volume"] = candidate["volume"]
        if market.get("change_pct") is None and candidate.get("percent_change") is not None:
            market["change_pct"] = candidate["percent_change"]
        short = market.get("short") or {}
        indicators = compute_trader_indicators(
            market,
            float_shares=short.get("float_shares"),
            shares_outstanding=short.get("shares_outstanding"),
        )
        result = surge_score(market, indicators, None, [])
        scored.append({
            "ticker": ticker,
            "company": info.get("name") or "회사명 확인 불가",
            "exchange": exchange,
            "market": market,
            "indicators": indicators,
            "result": result,
            "candidate_volume": candidate.get("volume"),
            "source": candidate.get("source") or "거래량 상위",
        })

    scored.sort(
        key=lambda row: (
            row["result"]["score"],
            float(row["market"].get("volume") or row["candidate_volume"] or 0),
        ),
        reverse=True,
    )
    return scored


def _format_surge_list(scored):
    esc = lambda value: html.escape(str(value or ""))
    now_et = datetime.now(ZoneInfo("America/New_York"))
    lines = [
        "🚀 <b>0827 급등 · 거래량 상위 저가주 순위</b>",
        "",
        "미국 거래량 상위 종목 중 Nasdaq·NYSE·NYSE American, "
        "$0.10 이상 $3 미만만 골라 급등 점수순으로 정렬했어요.",
        f"기준 시각: 미국 동부 {now_et:%Y-%m-%d %H:%M}",
    ]
    fx_note = fx_note_line()
    if fx_note:
        lines.append(fx_note)
    lines.append("")
    for rank, row in enumerate(scored, 1):
        market = row["market"]
        result = row["result"]
        change = market.get("change_pct")
        change_text = f"{change:+.1f}%" if change is not None else "등락률 확인 불가"
        volume = market.get("volume")
        if volume is None:
            volume = row["candidate_volume"]
        volume_text = _fmt_num(volume)
        rvol = row["indicators"].get("rvol20")
        rvol_text = _rvol_text(rvol)
        toss_url = html.escape(toss_stock_url(row["ticker"]), quote=True)
        lines.append(
            f"<b>{rank}. {esc(_display_name(row['ticker'], row.get('company')))}</b> · {esc(row['company'])} "
            f"(<a href=\"{toss_url}\">토스</a>)"
        )
        lines.append(
            f"   {esc(row['exchange'])} · {_fmt_price_krw(market['price'])} · "
            f"{esc(change_text)} · 거래량 {esc(volume_text)} · {esc(rvol_text)}"
        )
        lines.append(
            f"   급등 점수 <b>{result['score']:.1f}점 ({esc(result['grade'])})</b> · "
            f"{esc(_surge_reason(result))}"
        )
    lines.extend([
        "",
        "점수는 확정 예측이 아니라 가능성 지표예요. "
        "자세히 보려면 <b>0827 티커</b>라고 보내주세요.",
    ])
    message = "\n".join(lines)
    if len(message) > 4096:
        message = message[:4090].rstrip() + "…"
    return message


SURGE_AUTO_THRESHOLD = float(os.environ.get("SURGE_AUTO_THRESHOLD", "60"))
SURGE_AUTO_INTERVAL = float(os.environ.get("SURGE_AUTO_INTERVAL", "100"))
SURGE_AUTO_RESCORE_GAP = float(
    os.environ.get("SURGE_AUTO_RESCORE_GAP", "15"))


def _is_trading_time(now):
    """데이장·프리장·정규장·애프터장 모든 장 시간인지 확인한다.

    한국시간 월요일 10:00부터 토요일 10:00까지 연속으로 본다.
    데이장(10:00~18:00), 프리장, 정규장, 애프터장을 모두 포함한다.
    """
    now_kst = now.astimezone(ZoneInfo("Asia/Seoul"))
    wd = now_kst.weekday()  # 월=0 ... 일=6
    if wd == 0:
        return now_kst.hour >= 10
    if 1 <= wd <= 4:
        return True
    if wd == 5:
        return now_kst.hour < 10
    return False


def check_surge_alerts(alerts, ctx, dry_run=False, send_func=None,
                       now=None, scored=None, fetch_func=None,
                       market_func=None):
    """실행마다(약 2분 주기) 급등 점수 기준 이상 종목을 자동 알림한다.

    같은 종목은 한국 날짜가 바뀌거나 점수가 크게 오를 때만
    다시 알린다. 데이장·프리장·정규장·애프터장 모든 장 시간에 돈다.
    """
    now = now or datetime.now(timezone.utc)
    now_et = now.astimezone(ZoneInfo("America/New_York"))
    if scored is None:
        if not _is_trading_time(now):
            return 0
        last = alerts.get("surge_last_scan")
        if last:
            try:
                last_dt = datetime.fromisoformat(str(last))
                if last_dt.tzinfo is None:
                    last_dt = last_dt.replace(tzinfo=timezone.utc)
                if (now - last_dt).total_seconds() < SURGE_AUTO_INTERVAL:
                    return 0
            except ValueError:
                pass
        if not dry_run:
            alerts["surge_last_scan"] = now.isoformat()
        try:
            candidates = (fetch_func or fetch_surge_candidates)()
        except Exception as e:
            log("수집 실패", "급등 자동 스캔 후보", repr(e))
            return 0
        scored = score_surge_candidates(
            ctx, candidates, market_func=market_func,
            max_scored=10, max_lookups=30, time_limit=60)
    today = now.astimezone(ZoneInfo("Asia/Seoul")).strftime("%Y-%m-%d")
    sent_map = alerts.get("surge_alerts")
    if not isinstance(sent_map, dict):
        sent_map = {}
        alerts["surge_alerts"] = sent_map
    qualifying = []
    for row in scored:
        score = row["result"]["score"]
        if score < SURGE_AUTO_THRESHOLD:
            continue
        prev = sent_map.get(row["ticker"]) or {}
        if prev.get("date") == today and \
                score < float(prev.get("score") or 0) + SURGE_AUTO_RESCORE_GAP:
            continue
        qualifying.append(row)
    if not qualifying:
        return 0
    esc = lambda value: html.escape(str(value or ""))
    lines = [
        "🚀 <b>급등 포착 알림</b>",
        "",
        f"급등 점수 {SURGE_AUTO_THRESHOLD:g}점 이상인 종목을 찾았어요. "
        "같은 종목은 점수가 크게 오를 때만 다시 알려드려요.",
        "",
    ]
    for row in qualifying:
        market = row["market"]
        result = row["result"]
        change = market.get("change_pct")
        change_text = (f"{change:+.1f}%" if change is not None
                       else "등락률 확인 불가")
        rvol = row["indicators"].get("rvol20")
        rvol_text = _rvol_text(rvol)
        toss_url = html.escape(toss_stock_url(row["ticker"]), quote=True)
        lines.append(
            f"<b>{esc(_display_name(row['ticker'], row.get('company')))}</b> · {esc(row['company'])} "
            f"(<a href=\"{toss_url}\">토스</a>)")
        lines.append(
            f"   {esc(row['exchange'])} · {_fmt_price_krw(market['price'])} · "
            f"{esc(change_text)} · {esc(rvol_text)}")
        lines.append(
            f"   급등 점수 <b>{result['score']:.1f}점 "
            f"({esc(result['grade'])})</b> · {esc(_surge_reason(result))}")
    lines.extend([
        "",
        "점수는 확정 예측이 아니라 가능성 지표예요. "
        "자세히 보려면 <b>0827 티커</b>라고 보내주세요.",
    ])
    message = "\n".join(lines)
    if len(message) > 4096:
        message = message[:4090].rstrip() + "…"
    if dry_run:
        log("DRY-RUN 급등 알림 예정",
            ", ".join(row["ticker"] for row in qualifying))
        print(message)
        return len(qualifying)
    send = send_func or send_telegram
    try:
        send(message, _toss_buttons(qualifying[0]["ticker"]))
    except Exception as e:
        log("급등 알림 전송 실패", repr(e))
        return 0
    for row in qualifying:
        sent_map[row["ticker"]] = {
            "date": today, "score": row["result"]["score"],
            "at": now.isoformat(),
        }
    log("급등 알림 발송",
        ", ".join(f"{row['ticker']} {row['result']['score']:.1f}점"
                  for row in qualifying))
    return len(qualifying)



# ============================================================
# 0827 매집: 급등 전 매집 포착 (가격은 조용한데 신호가 쌓이는 종목)
# ============================================================
ACCUM_LIST_MAX_SCORED = int(os.environ.get("ACCUM_LIST_MAX_SCORED", "15"))
ACCUM_LIST_MAX_LOOKUPS = int(os.environ.get("ACCUM_LIST_MAX_LOOKUPS", "50"))
ACCUM_LIST_TIME_LIMIT = float(os.environ.get("ACCUM_LIST_TIME_LIMIT", "90"))
ACCUM_AUTO_THRESHOLD = float(os.environ.get("ACCUM_AUTO_THRESHOLD", "70"))
ACCUM_AUTO_INTERVAL = float(os.environ.get("ACCUM_AUTO_INTERVAL", "120"))
ACCUM_WATCHLIST_MAX_AGE_DAYS = float(os.environ.get("ACCUM_WATCHLIST_MAX_AGE_DAYS", "14"))
# 촉매는 매집 알림에 참고로 첨부하되 점수 반영은 작게 제한한다.
ACCUM_CATALYST_MAX_POINTS = 2.0
ACCUM_CATALYST_LOOKUP_SECONDS = float(os.environ.get("ACCUM_CATALYST_LOOKUP_SECONDS", "20"))



def _clean_bars(market):
    bars = []
    for b in market.get("bars") or []:
        try:
            bars.append({
                "o": float(b["o"]) if b.get("o") is not None else float(b["c"]),
                "h": float(b["h"]), "l": float(b["l"]),
                "c": float(b["c"]), "v": float(b.get("v") or 0),
            })
        except (KeyError, TypeError, ValueError):
            continue
    price = market.get("price")
    high, low = market.get("day_high"), market.get("day_low")
    if price and high and low:
        bars.append({
            "o": float(market.get("day_open") or price), "h": float(high),
            "l": float(low), "c": float(market.get("day_close") or price),
            "v": float(market.get("volume") or 0),
        })
    return bars


def _ema_series(values, period):
    if not values:
        return []
    k = 2 / (period + 1)
    out = [float(values[0])]
    for value in values[1:]:
        out.append(float(value) * k + out[-1] * (1 - k))
    return out


def _rsi(closes, period=14):
    if len(closes) < period + 1:
        return None
    gains, losses = [], []
    for i in range(1, len(closes)):
        diff = closes[i] - closes[i - 1]
        gains.append(max(diff, 0.0))
        losses.append(max(-diff, 0.0))
    avg_gain = sum(gains[:period]) / period
    avg_loss = sum(losses[:period]) / period
    for i in range(period, len(gains)):
        avg_gain = (avg_gain * (period - 1) + gains[i]) / period
        avg_loss = (avg_loss * (period - 1) + losses[i]) / period
    if avg_loss == 0:
        return 100.0 if avg_gain > 0 else 50.0
    return 100 - 100 / (1 + avg_gain / avg_loss)


def _candle_pattern(bars):
    if not bars:
        return None, 0
    bar = bars[-1]
    body = abs(bar["c"] - bar["o"])
    span = bar["h"] - bar["l"]
    if span <= 0:
        return None, 0
    upper = bar["h"] - max(bar["o"], bar["c"])
    lower = min(bar["o"], bar["c"]) - bar["l"]
    if len(bars) >= 2:
        prev = bars[-2]
        if (prev["c"] < prev["o"] and bar["c"] > bar["o"]
                and bar["c"] >= prev["o"] and bar["o"] <= prev["c"]):
            return "상승 장악형(전일 하락봉을 감싸는 양봉)", 4
    if lower >= body * 2 and upper <= body and body / span <= 0.35:
        return "망치형(아래꼬리가 길어 저가 매수 유입)", 4
    if upper >= body * 2 and lower <= body and body / span <= 0.35:
        return "유성형(위꼬리가 길어 고가 매도 압력)", 0
    if body / span <= 0.1:
        return "도지(방향 결정 대기)", 2
    if bar["c"] > bar["o"] and body / span >= 0.7:
        return "강한 양봉(몸통이 큼)", 3
    return None, 1


def chart_analysis(market):
    """일봉 차트 분석: EMA·RSI·MACD·볼린저·박스권·거래량 집중·패턴.

    봉이 부족하면 빈 dict를 돌려준다. 점수 재료(subscores)는
    매집 점수에서 그대로 쓴다.
    """
    bars = _clean_bars(market)
    if len(bars) < 10:
        return {}
    closes = [b["c"] for b in bars]
    price = float(market["price"]) if market.get("price") else closes[-1]
    chart = {"bars": len(bars)}

    ema5 = _ema_series(closes, 5)
    ema20 = _ema_series(closes, 20)
    ema50 = _ema_series(closes, 50) if len(closes) >= 30 else []
    chart["ema5"], chart["ema20"] = ema5[-1], ema20[-1]
    chart["ema50"] = ema50[-1] if ema50 else None
    slope_ref = ema20[-6] if len(ema20) >= 6 else ema20[0]
    chart["ema20_slope_pct"] = (ema20[-1] / slope_ref - 1) * 100 if slope_ref else 0.0
    trend_points = 0.0
    trend_bits = []
    if price > ema20[-1]:
        trend_points += 2.5
        trend_bits.append("가격이 EMA20 위")
    if ema5[-1] > ema20[-1]:
        trend_points += 2.5
        trend_bits.append("EMA5>EMA20")
    if ema50 and ema20[-1] > ema50[-1]:
        trend_points += 2.0
        trend_bits.append("EMA20>EMA50")
    elif not ema50:
        trend_points += 1.0
    if chart["ema20_slope_pct"] > 0:
        trend_points += 1.0
        trend_bits.append("EMA20 우상향")
    if ema50 and ema5[-1] > ema20[-1] > ema50[-1]:
        chart["trend_label"] = "정배열 상승 추세"
    elif price > ema20[-1] and chart["ema20_slope_pct"] > 0:
        chart["trend_label"] = "단기 상승 전환"
    elif price < ema20[-1] and chart["ema20_slope_pct"] < 0:
        chart["trend_label"] = "하락 추세"
    else:
        chart["trend_label"] = "횡보·혼조"
    chart["trend_detail"] = " · ".join(trend_bits) or "EMA 기준 우위 없음"

    rsi = _rsi(closes)
    chart["rsi"] = rsi
    macd_line = [a - b for a, b in zip(_ema_series(closes, 12),
                                       _ema_series(closes, 26))]
    signal = _ema_series(macd_line, 9)
    hist = [a - b for a, b in zip(macd_line, signal)]
    chart["macd_hist"] = hist[-1]
    chart["macd_hist_rising"] = len(hist) >= 3 and hist[-1] > hist[-2] > hist[-3]
    chart["macd_above_signal"] = macd_line[-1] > signal[-1]
    momentum_points = 0.0
    if rsi is not None:
        if 45 <= rsi <= 65:
            momentum_points += 4.0
        elif 35 <= rsi < 45 or 65 < rsi <= 75:
            momentum_points += 2.5
        elif 25 <= rsi < 35:
            momentum_points += 1.5
        elif rsi > 75:
            momentum_points += 0.5
    if chart["macd_above_signal"]:
        momentum_points += 2.0
    if chart["macd_hist_rising"]:
        momentum_points += 2.0
    elif hist[-1] > 0:
        momentum_points += 1.0

    # 볼린저밴드(20, 2) 폭과 스퀴즈(폭이 최근 구간 하위인지)
    widths = []
    for i in range(19, len(closes)):
        window = closes[i - 19:i + 1]
        mean = sum(window) / 20
        var = sum((x - mean) ** 2 for x in window) / 20
        sd = var ** 0.5
        widths.append((4 * sd / mean * 100) if mean else 0.0)
    if widths:
        window = closes[-20:]
        mean = sum(window) / len(window)
        sd = (sum((x - mean) ** 2 for x in window) / len(window)) ** 0.5
        upper, lower = mean + 2 * sd, mean - 2 * sd
        chart["bb_width_pct"] = widths[-1]
        chart["bb_upper"], chart["bb_lower"] = upper, lower
        chart["bb_pct_b"] = ((price - lower) / (upper - lower)
                             if upper > lower else 0.5)
        recent_widths = widths[-40:]
        chart["bb_width_percentile"] = (
            sum(1 for w in recent_widths if w <= widths[-1])
            / len(recent_widths) * 100)
        chart["bb_squeeze"] = chart["bb_width_percentile"] <= 25
        chart["bb_upper_distance_pct"] = (upper / price - 1) * 100 if price else None
    # 당일 미완성 봉은 ATR 축소 판정을 왜곡하므로 제외한다.
    atr_recent = compute_atr(bars[-7:-1])
    atr_long = compute_atr(bars[-27:-6]) if len(bars) < 47 \
        else compute_atr(bars[-47:-26])
    chart["atr_contraction"] = (atr_recent / atr_long
                                if atr_recent and atr_long else None)
    squeeze_points = 0.0
    if chart.get("bb_squeeze"):
        squeeze_points += 4.0
    elif chart.get("bb_width_percentile") is not None \
            and chart["bb_width_percentile"] <= 45:
        squeeze_points += 2.0
    if chart["atr_contraction"] is not None:
        if chart["atr_contraction"] <= 0.7:
            squeeze_points += 4.0
        elif chart["atr_contraction"] <= 0.9:
            squeeze_points += 2.5
        elif chart["atr_contraction"] <= 1.1:
            squeeze_points += 1.0

    # 20일 박스권 위치와 지지·저항 거리
    box = bars[-20:]
    box_high = max(b["h"] for b in box)
    box_low = min(b["l"] for b in box)
    chart["box_high"], chart["box_low"] = box_high, box_low
    chart["box_position_pct"] = (
        (price - box_low) / (box_high - box_low) * 100
        if box_high > box_low else 50.0)
    pos = chart["box_position_pct"]
    chart["box_label"] = ("박스 상단" if pos >= 70 else
                          "박스 중단" if pos >= 35 else "박스 하단")
    chart["resistance_distance_pct"] = (box_high / price - 1) * 100 if price else None
    chart["support_distance_pct"] = (price / box_low - 1) * 100 if box_low else None
    if 60 <= pos <= 92:
        box_points = 6.0
    elif 92 < pos <= 105 or 45 <= pos < 60:
        box_points = 4.0
    elif 30 <= pos < 45:
        box_points = 2.5
    elif pos > 105:
        box_points = 1.0
    else:
        box_points = 1.5

    # 거래량 프로파일 대용: 가격대별 거래량 집중 구간(POC)
    if box_high > box_low:
        bins = [0.0] * 10
        for b in box:
            typical = (b["h"] + b["l"] + b["c"]) / 3
            idx = min(9, max(0, int((typical - box_low)
                                    / (box_high - box_low) * 10)))
            bins[idx] += b["v"]
        poc_idx = max(range(10), key=lambda i: bins[i])
        chart["poc_price"] = box_low + (box_high - box_low) * (poc_idx + 0.5) / 10
        total_vol = sum(bins)
        chart["poc_concentration_pct"] = (
            bins[poc_idx] / total_vol * 100 if total_vol else None)
        chart["above_poc"] = price >= chart["poc_price"]

    # 추세선: 최근 20일 고점·저점 회귀선까지 거리
    def _regression_last(values):
        n = len(values)
        xs = list(range(n))
        mx, my = sum(xs) / n, sum(values) / n
        denom = sum((x - mx) ** 2 for x in xs)
        slope = (sum((x - mx) * (y - my) for x, y in zip(xs, values)) / denom
                 if denom else 0.0)
        return my + slope * (n - 1 - mx), slope

    resist_line, resist_slope = _regression_last([b["h"] for b in box])
    support_line, support_slope = _regression_last([b["l"] for b in box])
    chart["trendline_resistance"] = resist_line
    chart["trendline_distance_pct"] = (
        (resist_line / price - 1) * 100 if price else None)
    chart["support_slope_up"] = support_slope > 0
    chart["resistance_slope_down"] = resist_slope < 0

    pattern, pattern_points = _candle_pattern(bars)
    chart["candle_pattern"] = pattern
    chart["subscores"] = {
        "trend": (round(min(trend_points, 8.0), 1), 8.0),
        "momentum": (round(min(momentum_points, 8.0), 1), 8.0),
        "squeeze": (round(min(squeeze_points, 8.0), 1), 8.0),
        "box": (round(box_points, 1), 6.0),
        "pattern": (float(pattern_points), 4.0),
    }
    total = sum(v[0] for v in chart["subscores"].values())
    maximum = sum(v[1] for v in chart["subscores"].values())
    chart["chart_score"] = round(total / maximum * 100, 1) if maximum else 0.0
    if chart["chart_score"] >= 70:
        chart["conclusion"] = "돌파 준비 구간으로 보여요"
    elif chart["chart_score"] >= 50:
        chart["conclusion"] = "방향이 잡히는 중이에요"
    elif chart["chart_score"] >= 35:
        chart["conclusion"] = "아직 확인이 더 필요해요"
    else:
        chart["conclusion"] = "차트만으로는 약해요"
    return chart


def chart_summary_lines(chart):
    """차트 분석 요약을 한국어 줄 목록으로 돌려준다(HTML 없음)."""
    if not chart:
        return ["일봉 자료가 부족해 차트 분석을 할 수 없어요."]
    lines = []
    ema_text = f"EMA5 {_fmt_price(chart['ema5'])} · EMA20 {_fmt_price(chart['ema20'])}"
    if chart.get("ema50"):
        ema_text += f" · EMA50 {_fmt_price(chart['ema50'])}"
    lines.append(f"추세: {chart['trend_label']} ({ema_text}, "
                 f"EMA20 기울기 {chart['ema20_slope_pct']:+.1f}%)")
    momentum = []
    if chart.get("rsi") is not None:
        rsi = chart["rsi"]
        label = ("과열" if rsi > 75 else "강함" if rsi >= 55 else
                 "중립" if rsi >= 45 else "약함" if rsi >= 30 else "과매도")
        momentum.append(f"RSI {rsi:.0f}({label})")
    momentum.append("MACD 히스토그램 상승 중" if chart.get("macd_hist_rising")
                    else "MACD 시그널 위" if chart.get("macd_above_signal")
                    else "MACD 시그널 아래")
    lines.append("모멘텀: " + " · ".join(momentum))
    volatility = []
    if chart.get("bb_width_pct") is not None:
        volatility.append(
            f"볼린저밴드 폭 {chart['bb_width_pct']:.1f}%"
            + (" (스퀴즈: 폭 축소)" if chart.get("bb_squeeze") else ""))
        if chart.get("bb_upper_distance_pct") is not None:
            volatility.append(
                f"상단밴드까지 {chart['bb_upper_distance_pct']:+.1f}%")
    if chart.get("atr_contraction") is not None:
        volatility.append(f"ATR 축소 비율 {chart['atr_contraction']:.2f}x")
    if volatility:
        lines.append("변동성: " + " · ".join(volatility))
    position = (f"위치: 20일 {chart['box_label']} "
                f"({chart['box_position_pct']:.0f}% 지점)")
    if chart.get("resistance_distance_pct") is not None:
        position += f" · 저항까지 {chart['resistance_distance_pct']:+.1f}%"
    if chart.get("support_distance_pct") is not None:
        position += f" · 지지 위 +{chart['support_distance_pct']:.1f}%"
    lines.append(position)
    if chart.get("poc_price"):
        lines.append(
            f"거래량 집중 가격대(POC) 약 {_fmt_price(chart['poc_price'])}"
            + (f" · 집중도 {chart['poc_concentration_pct']:.0f}%"
               if chart.get("poc_concentration_pct") is not None else "")
            + (" · 현재가가 그 위라 지지로 작용 가능"
               if chart.get("above_poc") else " · 현재가가 그 아래라 저항 가능"))
    if chart.get("trendline_distance_pct") is not None:
        lines.append(
            f"추세선 저항까지 {chart['trendline_distance_pct']:+.1f}%"
            + (" · 저점 추세선 우상향" if chart.get("support_slope_up") else ""))
    lines.append("캔들 패턴: " + (chart.get("candle_pattern")
                                  or "뚜렷한 패턴 없음"))
    lines.append(f"차트 종합: {chart['chart_score']:.0f}점 · {chart['conclusion']}")
    return lines


def accumulation_score(market, indicators=None, matches=None,
                       overhang_points=None, scheduled_catalyst=False):
    """급등 전 매집 점수(0~100). 이미 크게 오른 종목은 감점한다.

    반환 dict 형식은 surge_score와 같다.
    """
    ind = indicators if indicators is not None else compute_trader_indicators(
        market,
        float_shares=(market.get("short") or {}).get("float_shares"),
        shares_outstanding=(market.get("short") or {}).get("shares_outstanding"),
    )
    price = float(market["price"]) if market.get("price") else None
    change = market.get("change_pct")
    components = []
    excluded = []

    def add(label, earned, maximum, detail):
        components.append((label, round(float(earned), 1), float(maximum), detail))

    # OBV: 가격 횡보 중 OBV 상승(다이버전스)이 급등 전 대표 신호다.
    if ind.get("obv_up") is None:
        excluded.append("OBV")
    elif ind.get("obv_divergence"):
        add("OBV 다이버전스", 14, 14, "가격은 조용한데 OBV 상승")
    elif ind["obv_up"]:
        add("OBV 추세", 9, 14, "OBV 상승 추세")
    else:
        add("OBV 추세", 0, 14, "OBV 하락/정체")

    cmf = ind.get("cmf")
    if cmf is None:
        excluded.append("CMF")
    else:
        add("CMF(자금 흐름)", _tier_score(
            cmf, [(-0.1, 1), (0, 4), (0.05, 7), (0.1, 10), (0.25, 12)]),
            12, f"{cmf:+.2f}")

    up_down = ind.get("up_down_ratio")
    if up_down is None:
        excluded.append("Up/Down Volume")
    else:
        add("Up/Down Volume Ratio", _tier_score(
            up_down, [(0.7, 1), (1, 4), (1.5, 7), (2, 9), (3, 10)]),
            10, f"{up_down:.1f}x")

    if ind.get("higher_lows") is None:
        excluded.append("Higher Lows")
    else:
        add("Higher Lows(저점 상승)", 8 if ind["higher_lows"] else 0, 8,
            "최근 3일 저점 상승" if ind["higher_lows"] else "저점 상승 미확인")

    # Volume Dry-Up 후 거래량 증가 시작: 최근 5일 거래량이 마른 뒤
    # 오늘 거래량이 완만하게 늘기 시작하는 구간을 우대한다.
    bars = []
    for bar in market.get("bars") or []:
        try:
            bars.append({"h": float(bar["h"]), "v": float(bar["v"])})
        except (KeyError, TypeError, ValueError):
            continue
    rvol = ind.get("rvol20")
    if len(bars) < 10:
        excluded.append("Volume Dry-Up→증가 시작")
    else:
        prior = bars[-20:]
        avg20 = sum(b["v"] for b in prior) / len(prior)
        avg5 = sum(b["v"] for b in bars[-5:]) / 5
        dry = bool(avg20 > 0 and avg5 < avg20 * 0.75)
        rising = bool(rvol is not None and 1.2 <= rvol <= 5)
        if dry and rising:
            earned, detail = 10, "거래량 마름 뒤 증가 시작"
        elif dry:
            earned, detail = 6, "거래량이 마른 상태(증가 시작 전)"
        elif ind.get("dry_up_expansion"):
            earned, detail = 7, "거래량 마름 뒤 급증"
        elif rising:
            earned, detail = 4, "거래량 증가 중"
        else:
            earned, detail = 0, "패턴 미확인"
        add("Volume Dry-Up→증가 시작", earned, 10, detail)

    # RVOL은 1.5~4배의 완만한 증가를 우대하고 과열은 감점한다.
    if rvol is None:
        excluded.append("RVOL")
    else:
        if rvol < 0.8:
            earned = 1
        elif rvol < 1.2:
            earned = 4
        elif rvol < 1.5:
            earned = 8
        elif rvol <= 4:
            earned = 12
        elif rvol <= 6:
            earned = 8
        elif rvol <= 10:
            earned = 4
        else:
            earned = 1
        add("RVOL(완만한 증가 우대)", earned, 12, f"{rvol:.2f}x")

    # 20일 고점 돌파 직전(근접)을 우대한다.
    if not price or len(bars) < 5:
        excluded.append("20일 고점 근접")
    else:
        prior_high = max(b["h"] for b in bars[-20:])
        distance = (price / prior_high - 1) * 100 if prior_high else 0
        if -3 <= distance < 0:
            earned = 10
        elif -7 <= distance < -3:
            earned = 8
        elif -15 <= distance < -7:
            earned = 5
        elif -25 <= distance < -15:
            earned = 2
        elif 0 <= distance <= 5:
            earned = 7
        elif distance > 5:
            earned = 3
        else:
            earned = 0
        add("20일 고점 근접(돌파 직전)", earned, 10,
            "돌파" if distance >= 0 else f"고점까지 {-distance:.1f}% 남음")

    short = market.get("short") or {}
    float_shares = short.get("float_shares")
    shares_out = short.get("shares_outstanding")
    base = float_shares or shares_out
    if not base:
        excluded.append("저유통주식수(Float)")
    else:
        earned = 8 if base <= 3_000_000 else 7 if base <= 5_000_000 else \
            6 if base <= 10_000_000 else 4 if base <= 20_000_000 else \
            2 if base <= 50_000_000 else 0
        basis = "유통주식" if float_shares else "발행주식"
        if not float_shares:
            earned = min(earned, 4)
        add("저유통주식수(Float)", earned, 8,
            f"{basis} {_fmt_num(base)}")

    short_percent = short.get("short_percent")
    days_to_cover = short.get("days_to_cover")
    if short_percent is None and days_to_cover is None:
        excluded.append("공매도 비율")
    else:
        earned = 0.0
        details = []
        if short_percent is not None:
            earned += _tier_score(short_percent, [(5, 1), (10, 2.5), (20, 4)])
            details.append(f"공매도 {short_percent:.1f}%")
        if days_to_cover is not None:
            earned += _tier_score(days_to_cover, [(1, 0.5), (3, 1.5), (5, 2)])
            details.append(f"Days to Cover {days_to_cover:.1f}일")
        add("공매도·숏커버 재료", min(earned, 6), 6, " · ".join(details))

    # 최근 강한 촉매·예정 촉매는 참고 정보라 점수 반영을 작게 제한한다.
    # 차트·거래량 신호가 매집 순위의 중심이어야 한다.
    if matches is None and not scheduled_catalyst:
        excluded.append("촉매")
    else:
        strong = strong_matches(matches or [])
        general = [m for m in (matches or []) if not m.get("negative")]
        if strong or scheduled_catalyst:
            earned = ACCUM_CATALYST_MAX_POINTS
            detail = ("예정 촉매 있음" if scheduled_catalyst and not strong
                      else "강한 촉매: " + " · ".join(
                          m["label"] for m in strong[:2]))
        elif general:
            earned, detail = ACCUM_CATALYST_MAX_POINTS / 2, "일반 촉매 있음"
        else:
            earned, detail = 0, "최근 촉매 미확인"
        add("최근·예정 촉매(참고)", earned, ACCUM_CATALYST_MAX_POINTS,
            detail + " · 점수 반영 작음")

    # 가격이 아직 조용한 구간을 우대한다.
    if change is None:
        excluded.append("가격 조용함")
    else:
        if -3 <= change <= 3:
            earned = 4
        elif 3 < change <= 8:
            earned = 3
        elif 8 < change <= 15:
            earned = 1
        elif -8 <= change < -3:
            earned = 1
        else:
            earned = 0
        add("가격 아직 조용함", earned, 4, f"당일 {change:+.1f}%")

    # 차트 분석: 추세·모멘텀·변동성 축소·박스권 위치·캔들 패턴
    chart = chart_analysis(market)
    if not chart:
        excluded.append("차트 분석")
    else:
        sub = chart["subscores"]
        add("차트 추세(EMA 배열)", sub["trend"][0], sub["trend"][1],
            f"{chart['trend_label']} · {chart['trend_detail']}")
        rsi_text = f"RSI {chart['rsi']:.0f}" if chart.get("rsi") is not None else "RSI 확인 불가"
        add("차트 모멘텀(RSI·MACD)", sub["momentum"][0], sub["momentum"][1],
            rsi_text + (" · MACD 히스토그램 상승" if chart.get("macd_hist_rising")
                        else " · MACD 시그널 위" if chart.get("macd_above_signal")
                        else " · MACD 시그널 아래"))
        squeeze_detail = []
        if chart.get("bb_squeeze"):
            squeeze_detail.append("볼린저 스퀴즈")
        if chart.get("atr_contraction") is not None:
            squeeze_detail.append(f"ATR 축소 {chart['atr_contraction']:.2f}x")
        add("변동성 축소(볼린저·ATR)", sub["squeeze"][0], sub["squeeze"][1],
            " · ".join(squeeze_detail) or "축소 미확인")
        add("박스권 위치·저항 거리", sub["box"][0], sub["box"][1],
            f"20일 {chart['box_label']} {chart['box_position_pct']:.0f}% 지점"
            + (f" · 저항까지 {chart['resistance_distance_pct']:+.1f}%"
               if chart.get("resistance_distance_pct") is not None else ""))
        add("캔들 패턴", sub["pattern"][0], sub["pattern"][1],
            chart.get("candle_pattern") or "뚜렷한 패턴 없음")

    penalties = []
    if ind.get("distribution"):
        penalties.append(("Distribution(분산 의심)", 20,
                          "거래량 폭증인데 하락/저가 마감"))
    if change is not None and change >= 20:
        penalties.append(("이미 급등", 35,
                          f"당일 {change:+.1f}%로 급등 후 구간"))
    elif change is not None and change >= 15:
        penalties.append(("상승 과열", 15, f"당일 {change:+.1f}%"))
    elif change is not None and change >= 10:
        penalties.append(("이미 상승 진행", 5, f"당일 {change:+.1f}%"))
    if rvol is not None and rvol > 10:
        penalties.append(("RVOL 과열", 8, f"RVOL {rvol:.1f}x"))
    if price and overhang_points:
        worst = None
        for kind, point in overhang_points:
            distance = (float(point) / price - 1) * 100
            if 0 <= distance <= 15:
                penalty = 12
                detail = f"{kind} {_fmt_price(point)}가 현재가 바로 위({distance:+.1f}%)"
            elif distance < 0:
                penalty = 8
                detail = f"{kind} {_fmt_price(point)}가 현재가 아래({distance:+.1f}%)라 행사·전환 매도 가능"
            elif distance <= 50:
                penalty = 5
                detail = f"{kind} {_fmt_price(point)}가 현재가 위({distance:+.1f}%)"
            else:
                penalty = 2
                detail = f"{kind} {_fmt_price(point)}가 현재가보다 많이 위({distance:+.1f}%)"
            if worst is None or penalty > worst[1]:
                worst = ("희석 오버행", penalty, detail)
        if worst:
            penalties.append(worst)

    earned_total = sum(item[1] for item in components)
    available_max = sum(item[2] for item in components)
    normalized = (earned_total / available_max * 100) if available_max else 0.0
    score = max(0.0, min(100.0, normalized - sum(p[1] for p in penalties)))
    # IEX 조기 신호는 기존 점수 산식을 바꾸지 않고, 강한 경우에만
    # 정규화·패널티 뒤에 최대 +3점 보너스로 더한다(100점 상한 유지).
    iex_early = _iex_early_bonus(market, ind)
    if iex_early:
        score, applied = _apply_iex_early_bonus(score, iex_early["bonus"])
        iex_early = dict(iex_early, applied_bonus=applied)
        if applied <= 0:
            iex_early = None
    if score >= 75:
        grade = "강함"
    elif score >= 60:
        grade = "주목"
    elif score >= 45:
        grade = "보통"
    elif score >= 30:
        grade = "약함"
    else:
        grade = "낮음"
    return {
        "score": round(score, 1), "grade": grade,
        "components": components, "penalties": penalties,
        "excluded": excluded, "raw": round(earned_total, 1),
        "available_max": available_max, "normalized": round(normalized, 1),
        "chart": chart, "iex_early": iex_early,
    }


def _accumulation_candidates(ctx, watchlist=None, fetch_func=None, now=None):
    """최근 관심종목과 거래량·상승률 상위를 번갈아 섞어 후보를 만든다.

    관심종목은 촉매 알림이 나갈 때마다 쌓이고 지워지지 않으므로, 오래된
    종목이 앞에 있으면 점수 계산 상한(명령 15개·자동 10개)을 다 차지해
    거래량 상위 종목을 아예 보지 못한다. 그래서 최근 14일 안에 들어온
    관심종목만 최신순으로 쓰고, 거래량 상위와 1:2로 번갈아 배치해
    두 쪽 모두 상한 안에 들어오게 한다.
    """
    now = now or datetime.now(timezone.utc)
    cutoff = now - timedelta(days=ACCUM_WATCHLIST_MAX_AGE_DAYS)
    watch_rows = []
    for ticker, entry in (watchlist or {}).items():
        symbol = _valid_ticker(ticker)
        if not symbol:
            continue
        added_at = None
        catalysts = []
        if isinstance(entry, dict):
            catalysts = [{"label": str(label), "strong": True,
                          "negative": False}
                         for label in (entry.get("catalysts") or [])]
            raw_added = entry.get("added_at")
            if raw_added:
                try:
                    added_at = datetime.fromisoformat(str(raw_added))
                    if added_at.tzinfo is None:
                        added_at = added_at.replace(tzinfo=timezone.utc)
                except ValueError:
                    added_at = None
        if added_at is not None and added_at < cutoff:
            continue
        watch_rows.append((added_at, {"symbol": symbol,
                                      "source": "관심종목",
                                      "matches": catalysts or None}))
    # 날짜 없는 항목은 최근 것으로 보고 앞에, 나머지는 최신순.
    watch_rows.sort(key=lambda row: row[0] or now, reverse=True)

    surge_rows = []
    for row in (fetch_func or fetch_surge_candidates)():
        if _valid_ticker(row.get("symbol")):
            surge_rows.append(row)

    candidates = []
    known = set()

    def add(row):
        symbol = _valid_ticker(row.get("symbol"))
        if symbol and symbol not in known:
            known.add(symbol)
            candidates.append(row)

    watch_iter = iter(row for _, row in watch_rows)
    surge_iter = iter(surge_rows)
    watch_left = surge_left = True
    while watch_left or surge_left:
        if watch_left:
            try:
                add(next(watch_iter))
            except StopIteration:
                watch_left = False
        for _ in range(2):
            if surge_left:
                try:
                    add(next(surge_iter))
                except StopIteration:
                    surge_left = False
    return candidates


def score_accumulation_candidates(ctx, candidates, market_func=None,
                                  max_scored=None, max_lookups=None,
                                  time_limit=None):
    """후보를 거래소·가격·급등 여부로 거르고 매집 점수를 계산한다."""
    get_market = market_func or (lambda ticker: _ctx_market(ctx, ticker))
    deadline = time.monotonic() + (
        ACCUM_LIST_TIME_LIMIT if time_limit is None else float(time_limit))
    max_scored = ACCUM_LIST_MAX_SCORED if max_scored is None else max_scored
    max_lookups = ACCUM_LIST_MAX_LOOKUPS if max_lookups is None else max_lookups
    scored = []
    lookups = 0
    for candidate in candidates or []:
        if len(scored) >= max_scored:
            break
        if lookups >= max_lookups or time.monotonic() >= deadline:
            break
        ticker = _valid_ticker(candidate.get("symbol"))
        info = ctx["by_ticker"].get(ticker, {})
        exchange = str(info.get("exchange") or "").strip()
        if not ticker or exchange.lower() not in ALLOWED_EXCHANGES:
            continue
        if _security_rank(ticker, info)[1]:
            continue
        siblings = [t for t in ctx["by_cik"].get(
            str(info.get("cik", "")).lstrip("0"), []) if t in ctx["by_ticker"]]
        if siblings and ticker != min(
                siblings, key=lambda t: _security_rank(t, ctx["by_ticker"][t])):
            continue
        lookups += 1
        try:
            market = dict(get_market(ticker) or {})
        except Exception as e:
            log("수집 실패", "매집 후보 시세", ticker, repr(e))
            continue
        price = market.get("price")
        try:
            price = float(price) if price is not None else None
        except (TypeError, ValueError):
            price = None
        if price is None or not (0.10 <= price < 3.00):
            continue
        market["price"] = price
        if market.get("volume") is None and candidate.get("volume") is not None:
            market["volume"] = candidate["volume"]
        if market.get("change_pct") is None \
                and candidate.get("percent_change") is not None:
            market["change_pct"] = candidate["percent_change"]
        # 이미 크게 오른 종목은 급등 전 포착 대상에서 제외한다.
        if market.get("change_pct") is not None \
                and float(market["change_pct"]) >= 20:
            continue
        short = market.get("short") or {}
        indicators = compute_trader_indicators(
            market,
            float_shares=short.get("float_shares"),
            shares_outstanding=short.get("shares_outstanding"),
        )
        result = accumulation_score(
            market, indicators, candidate.get("matches"),
            candidate.get("overhang_points") or market.get("overhang_points"),
            scheduled_catalyst=bool(candidate.get("scheduled_catalyst")
                                    or market.get("scheduled_catalyst")),
        )
        scored.append({
            "ticker": ticker,
            "company": info.get("name") or "회사명 확인 불가",
            "exchange": exchange,
            "market": market,
            "indicators": indicators,
            "result": result,
            "candidate_volume": candidate.get("volume"),
            "source": candidate.get("source") or "거래량 상위",
        })
    scored.sort(
        key=lambda row: (
            row["result"]["score"],
            float(row["market"].get("volume")
                  or row["candidate_volume"] or 0),
        ),
        reverse=True,
    )
    return scored


def _accumulation_reasons(result, limit=3):
    components = sorted(
        result.get("components") or [],
        key=lambda item: (item[1] / item[2] if item[2] else 0, item[1]),
        reverse=True,
    )
    reasons = []
    for label, earned, maximum, detail in components:
        if earned <= 0 or not maximum or earned / maximum < 0.5:
            continue
        short_label = re.sub(r"\(.*\)", "", label).strip()
        reasons.append(f"{short_label}: {detail}")
        if len(reasons) >= limit:
            break
    for kind, penalty, detail in result.get("penalties") or []:
        reasons.append(f"{kind} -{penalty:g}점 ({detail})")
    return reasons



def _catalyst_attachment_from_item(item):
    """피드 항목에서 첨부용 촉매 정보를 뽑는다. 촉매가 없으면 None."""
    text = f"{item.get('title', '')}\n{item.get('description', '')}"
    matches = [m for m in detect_catalysts(text) if not m.get("negative")]
    if not matches:
        return None
    ordered = strong_matches(matches) + [m for m in matches if not m["strong"]]
    labels = [m["label"] for m in ordered[:2]]
    reason = ""
    for match in ordered:
        reason = CATALYST_EXPLANATIONS.get(match["label"], "")
        if reason:
            break
    if not reason:
        reason = "최근 공시·뉴스에서 촉매로 볼 만한 내용이 감지됐어요."
    source = item.get("source", "")
    source_text = {
        "SEC 공시 (8-K)": "SEC 8-K 공시",
        "SEC 공시 (6-K)": "SEC 6-K 공시",
    }.get(source, (source + " 보도자료") if source else "출처 확인 불가")
    return {
        "labels": labels,
        "reason": reason,
        "source": source_text,
        "published_dt": item.get("published_dt"),
        "published": item.get("published", ""),
        "link": item.get("link", ""),
    }


def _attach_recent_catalysts(ctx, rows, catalyst_func=None, time_limit=None):
    """매집 종목마다 최근 촉매 공시·뉴스를 찾아 row에 첨부한다.

    피드는 한 번만 가져와 종목마다 재사용하고, 시간 제한을 넘기거나
    조회에 실패해도 알림 자체는 막지 않는다.
    """
    rows = list(rows or [])
    if not rows:
        return rows
    if catalyst_func is not None:
        for row in rows:
            try:
                row["catalyst"] = catalyst_func(row["ticker"])
            except Exception as e:
                log("수집 실패", "매집 촉매 첨부", row.get("ticker"), repr(e))
                row["catalyst"] = None
            row["catalyst_checked"] = True
        return rows
    deadline = time.monotonic() + (
        ACCUM_CATALYST_LOOKUP_SECONDS if time_limit is None
        else float(time_limit))
    feed_items = ctx.get("catalyst_feed_items")
    if feed_items is None:
        feed_items = []
        for feed_url, source, feed_limit in SEC_CATALYST_FEEDS + PRESS_RELEASE_FEEDS:
            if time.monotonic() >= deadline:
                break
            try:
                feed_items.extend(fetch_feed_items(
                    feed_url, source, limit=feed_limit))
            except Exception as e:
                log("수집 실패", "매집 촉매 피드", source, repr(e))
        ctx["catalyst_feed_items"] = feed_items
    for row in rows:
        row["catalyst"] = None
        row["catalyst_checked"] = True
        if time.monotonic() >= deadline:
            continue
        ticker = row["ticker"]
        info = ctx["by_ticker"].get(ticker, {})
        for item in feed_items:
            if not _item_matches_ticker(item, ticker, info):
                continue
            attachment = _catalyst_attachment_from_item(item)
            if attachment:
                row["catalyst"] = attachment
                break
    return rows


def _format_accumulation_rows(scored, esc):
    lines = []
    for rank, row in enumerate(scored, 1):
        market = row["market"]
        result = row["result"]
        change = market.get("change_pct")
        change_text = f"{change:+.1f}%" if change is not None else "등락률 확인 불가"
        toss_url = html.escape(toss_stock_url(row["ticker"]), quote=True)
        lines.append(
            f"<b>{rank}. {esc(_display_name(row['ticker'], row.get('company')))}</b> · {esc(row['company'])} "
            f"(<a href=\"{toss_url}\">토스</a>)"
        )
        lines.append(
            f"   {esc(row['exchange'])} · {_fmt_price_krw(market['price'])} · "
            f"{esc(change_text)} · 매집 점수 "
            f"<b>{result['score']:.1f}점 ({esc(result['grade'])})</b>"
        )
        iex_line = format_iex_early_line(result)
        if iex_line:
            lines.append("   " + esc(iex_line))
        reasons = _accumulation_reasons(result)
        if reasons:
            lines.append("   " + esc(" · ".join(reasons[:2])))
            if len(reasons) > 2:
                lines.append("   " + esc(" · ".join(reasons[2:])))
        chart = result.get("chart") or {}
        if chart:
            chart_bits = [f"차트 {chart['chart_score']:.0f}점",
                          chart["trend_label"], chart["box_label"]]
            if chart.get("rsi") is not None:
                chart_bits.append(f"RSI {chart['rsi']:.0f}")
            if chart.get("bb_squeeze"):
                chart_bits.append("볼린저 스퀴즈")
            if chart.get("candle_pattern"):
                chart_bits.append(chart["candle_pattern"].split("(")[0])
            lines.append("   📈 " + esc(" · ".join(chart_bits))
                         + " — " + esc(chart["conclusion"]))
        if row.get("catalyst_checked") or "catalyst" in row:
            catalyst = row.get("catalyst")
            if not catalyst:
                lines.append("   📰 최근 촉매 공시·뉴스 없음")
            else:
                labels = " · ".join(catalyst.get("labels") or ["촉매 감지"])
                lines.append(
                    f"   📰 촉매: {esc(labels)} — {esc(catalyst.get('reason', ''))}")
                time_lines = _published_time_lines(catalyst)
                link = catalyst.get("link") or ""
                link_text = (
                    f' · <a href="{html.escape(link, quote=True)}">원문 보기</a>'
                    if link else "")
                lines.append(
                    f"      {esc(catalyst.get('source', ''))} · "
                    + esc(" · ".join(time_lines)) + link_text)
    return lines


def build_accumulation_list_message(ctx, candidates=None, watchlist=None,
                                    market_func=None, fetch_func=None,
                                    time_limit=None, catalyst_func=None):
    """0827 매집: 급등 전 매집 신호 종목 순위."""
    esc = lambda value: html.escape(str(value or ""))
    if candidates is None:
        try:
            candidates = _accumulation_candidates(
                ctx, watchlist if watchlist is not None
                else ctx.get("watchlist"), fetch_func=fetch_func)
        except Exception as e:
            log("수집 실패", "매집 후보 수집", repr(e))
            return (
                "🕵️ <b>0827 매집</b>\n\n"
                "후보 종목을 가져오지 못했어요. 잠시 뒤 다시 보내주세요."
            ), None
    if not candidates:
        return (
            "🕵️ <b>0827 매집</b>\n\n"
            "지금은 후보 종목 데이터가 없어요. "
            "주말이나 미국 장 마감 시간에는 비어 있을 수 있어요."
        ), None
    scored = score_accumulation_candidates(
        ctx, candidates, market_func=market_func, time_limit=time_limit)
    if not scored:
        return (
            "🕵️ <b>0827 매집</b>\n\n"
            "관심종목·거래량 상위 중 Nasdaq·NYSE·NYSE American 상장이고 "
            "$0.10 이상 $3 미만이며 아직 크게 오르지 않은 종목을 "
            "찾지 못했어요.\n"
            "주말이나 미국 장 마감 시간에는 데이터가 오래됐거나 "
            "비어 있을 수 있어요."
        ), None
    _attach_recent_catalysts(ctx, scored, catalyst_func=catalyst_func)
    now_et = datetime.now(ZoneInfo("America/New_York"))
    lines = [
        "🕵️ <b>0827 매집 · 급등 전 포착 순위</b>",
        "",
        "가격은 아직 조용한데 매집 신호가 쌓이는 종목을 점수순으로 "
        "정렬했어요. 당일 +20% 이상 이미 오른 종목은 제외했어요.",
        f"기준 시각: 미국 동부 {now_et:%Y-%m-%d %H:%M}",
    ]
    fx_note = fx_note_line()
    if fx_note:
        lines.append(fx_note)
    lines.append("")
    lines.extend(_format_accumulation_rows(scored, esc))
    lines.extend([
        "",
        "급등 전 포착은 확률이 아니라 가능성이에요. "
        "자세히 보려면 <b>0827 티커</b>라고 보내주세요.",
    ])
    message = "\n".join(lines)
    if len(message) > 4096:
        message = message[:4090].rstrip() + "…"
    return message, _toss_buttons(scored[0]["ticker"])


def _imminent_breakout(row):
    """매집 중 곧 터질 것 같은 종목만 엄격하게 거른다.

    모든 조건을 다 통과해야 한다: 매집 80점 이상, 차트 70점 이상,
    아직 크게 안 오름(-3~+12%), 저항 6% 이내·박스 상단, RVOL 1.5~6배,
    RSI 45~72, MACD 우위, 변동성 축소, 분산·큰 희석 오버행 없음.
    """
    result = row.get("result") or {}
    chart = result.get("chart") or {}
    market = row.get("market") or {}
    ind = row.get("indicators") or {}
    reasons = []
    if result.get("score", 0) < 80:
        return False, reasons
    reasons.append(f"매집 점수 {result['score']:.1f}점")
    if chart.get("chart_score", 0) < 70:
        return False, reasons
    reasons.append(f"차트 {chart['chart_score']:.0f}점 · {chart.get('conclusion','')}")
    change = market.get("change_pct")
    if change is None or not (-3 <= float(change) <= 12):
        return False, reasons
    reasons.append(f"당일 {float(change):+.1f}%로 아직 급등 전")
    resistance = chart.get("resistance_distance_pct")
    if resistance is None or float(resistance) > 6:
        return False, reasons
    if chart.get("box_position_pct", 0) < 65:
        return False, reasons
    reasons.append(f"20일 박스 {chart['box_position_pct']:.0f}% 지점 · 저항까지 {float(resistance):+.1f}%")
    rvol = ind.get("rvol20")
    iex_rvol = ind.get("iex_ratio")
    sip_ok = rvol is not None and 1.5 <= float(rvol) <= 6
    early_ok = (iex_rvol is not None and float(iex_rvol) >= 2
                and rvol is not None and float(rvol) >= 1)
    if not (sip_ok or early_ok):
        return False, reasons
    if early_ok and not sip_ok:
        reasons.append(f"실시간 거래량 급증(IEX RVOL {float(iex_rvol):.2f}x), 전체시장 RVOL {float(rvol):.2f}x")
    else:
        reasons.append(f"RVOL {float(rvol):.2f}x로 거래량 증가 시작")
    rsi = chart.get("rsi")
    if rsi is None or not (45 <= float(rsi) <= 72):
        return False, reasons
    reasons.append(f"RSI {float(rsi):.0f}로 과열 아님")
    if not (chart.get("macd_hist_rising") or chart.get("macd_above_signal")):
        return False, reasons
    reasons.append("MACD 히스토그램 상승 중" if chart.get("macd_hist_rising") else "MACD 시그널 위")
    if not (chart.get("bb_squeeze") or (chart.get("atr_contraction") is not None and float(chart["atr_contraction"]) <= 0.9)):
        return False, reasons
    reasons.append("볼린저 스퀴즈" if chart.get("bb_squeeze") else f"ATR 축소 {float(chart['atr_contraction']):.2f}x")
    for kind, penalty, detail in result.get("penalties") or []:
        if "Distribution" in kind or penalty >= 12:
            return False, reasons
    return True, reasons


def check_accumulation_alerts(alerts, ctx, watchlist=None, dry_run=False,
                              send_func=None, now=None, scored=None,
                              fetch_func=None, market_func=None,
                              catalyst_func=None):
    """매집 점수가 기준 이상이면 하루 1번만 자동 알림한다.

    자동 스캔은 ACCUM_AUTO_INTERVAL(기본 30분) 간격으로만 돌린다.
    발송한 종목 수를 돌려준다.
    """
    now = now or datetime.now(timezone.utc)
    if scored is None:
        # 데이장·프리장·정규장·애프터장 모든 장 시간에 돈다.
        if not _is_trading_time(now):
            return 0
        last = alerts.get("accumulation_last_scan")
        if last:
            try:
                last_dt = datetime.fromisoformat(str(last))
                if last_dt.tzinfo is None:
                    last_dt = last_dt.replace(tzinfo=timezone.utc)
                if (now - last_dt).total_seconds() < ACCUM_AUTO_INTERVAL:
                    return 0
            except ValueError:
                pass
        if not dry_run:
            alerts["accumulation_last_scan"] = now.isoformat()
        try:
            candidates = _accumulation_candidates(
                ctx, watchlist if watchlist is not None
                else ctx.get("watchlist"), fetch_func=fetch_func)
        except Exception as e:
            log("수집 실패", "매집 자동 스캔 후보", repr(e))
            return 0
        scored = score_accumulation_candidates(
            ctx, candidates, market_func=market_func,
            max_scored=10, max_lookups=30, time_limit=60)
    today = now.astimezone(ZoneInfo("Asia/Seoul")).strftime("%Y-%m-%d")
    sent_map = alerts.get("accumulation_alerts")
    if not isinstance(sent_map, dict):
        sent_map = {}
        alerts["accumulation_alerts"] = sent_map
    imminent_map = alerts.get("imminent_alerts")
    if not isinstance(imminent_map, dict):
        imminent_map = {}
        alerts["imminent_alerts"] = imminent_map
    imminent = []
    for row in scored:
        ok, reasons = _imminent_breakout(row)
        if ok and imminent_map.get(row["ticker"]) != today:
            row["imminent_reasons"] = reasons
            imminent.append(row)
    imminent_tickers = {row["ticker"] for row in imminent}
    qualifying = [
        row for row in scored
        if row["result"]["score"] >= ACCUM_AUTO_THRESHOLD
        and sent_map.get(row["ticker"]) != today
        and row["ticker"] not in imminent_tickers
    ]
    if not qualifying and not imminent:
        return 0
    _attach_recent_catalysts(ctx, imminent + qualifying, catalyst_func=catalyst_func)
    sent_total = 0
    if imminent:
        esc0 = lambda value: html.escape(str(value or ""))
        for row in imminent:
            market = row["market"]
            chart = row["result"].get("chart") or {}
            toss_url = html.escape(toss_stock_url(row["ticker"]), quote=True)
            lines = [
                "🚀 <b>급등 포착 · 급등 전 임박 신호</b>",
                "",
                f"<b>{esc0(_display_name(row['ticker'], row.get('company')))}</b> · {esc0(row['company'])} "
                f"(<a href=\"{toss_url}\">토스</a>)",
                f"{esc0(row['exchange'])} · {_fmt_price_krw(market['price'])} · "
                f"당일 {float(market.get('change_pct') or 0):+.1f}%",
                "",
                "<b>왜 곧 터질 것 같은지</b>",
            ]
            lines.extend("• " + esc0(r) for r in row.get("imminent_reasons") or [])
            iex_line = format_iex_early_line(row["result"])
            if iex_line:
                lines.append("• " + esc0(iex_line))
            reasons = _accumulation_reasons(row["result"], limit=5)
            if reasons:
                lines.extend(["", "<b>매집 근거</b>"])
                lines.extend("• " + esc0(r) for r in reasons)
            if chart:
                lines.extend(["", "<b>차트 자세히</b>"])
                lines.extend("• " + esc0(line) for line in chart_summary_lines(chart))
                if chart.get("ema20"):
                    lines.append(f"• 무효화 기준: EMA20 {_fmt_price(chart['ema20'])} 아래로 밀리면 신호 약해짐")
            catalyst = row.get("catalyst")
            lines.append("")
            if catalyst:
                labels = " · ".join(catalyst.get("labels") or ["촉매 감지"])
                lines.append(f"📰 촉매: {esc0(labels)} — {esc0(catalyst.get('reason',''))}")
                link = catalyst.get("link") or ""
                if link:
                    lines.append(f'   <a href="{html.escape(link, quote=True)}">원문 보기</a>')
            else:
                lines.append("📰 최근 촉매 공시·뉴스 없음 (차트·거래량 신호만으로 포착)")
            lines.extend(["", "확정이 아니라 엄격한 조건을 다 통과한 임박 후보예요. 자세히 보려면 <b>0827 " + esc0(row["ticker"]) + "</b>라고 보내주세요."])
            message = "\n".join(lines)
            if len(message) > 4096:
                message = message[:4090].rstrip() + "…"
            if dry_run:
                log("DRY-RUN 급등 포착(급등 전) 예정", row["ticker"])
                print(message)
                sent_total += 1
                continue
            send = send_func or send_telegram
            try:
                send(message, _toss_buttons(row["ticker"]))
            except Exception as e:
                log("급등 포착(급등 전) 전송 실패", repr(e))
                continue
            imminent_map[row["ticker"]] = today
            sent_map[row["ticker"]] = today
            sent_total += 1
            log("급등 포착(급등 전) 발송", row["ticker"])
    if not qualifying:
        return sent_total
    esc = lambda value: html.escape(str(value or ""))
    lines = [
        "🕵️ <b>매집 포착 알림 · 급등 전 신호</b>",
        "",
        f"매집 점수 {ACCUM_AUTO_THRESHOLD:g}점 이상인 종목을 찾았어요. "
        "같은 종목은 하루 1번만 알려드려요.",
        "",
    ]
    lines.extend(_format_accumulation_rows(qualifying, esc))
    lines.extend([
        "",
        "급등 전 포착은 확률이 아니라 가능성이에요. "
        "자세히 보려면 <b>0827 티커</b>라고 보내주세요.",
    ])
    message = "\n".join(lines)
    if len(message) > 4096:
        message = message[:4090].rstrip() + "…"
    if dry_run:
        log("DRY-RUN 매집 알림 예정",
            ", ".join(row["ticker"] for row in qualifying))
        print(message)
        return sent_total + len(qualifying)
    send = send_func or send_telegram
    try:
        send(message, _toss_buttons(qualifying[0]["ticker"]))
    except Exception as e:
        log("매집 알림 전송 실패", repr(e))
        return sent_total
    for row in qualifying:
        sent_map[row["ticker"]] = today
    log("매집 알림 발송",
        ", ".join(f"{row['ticker']} {row['result']['score']:.1f}점"
                  for row in qualifying))
    return sent_total + len(qualifying)


def handle_command(command, alerts, ctx):
    """명령 하나를 처리해 (답장, 버튼)을 돌려준다. 가격알림은 alerts에 저장한다."""
    esc = lambda s: html.escape(str(s or ""))
    name = command["name"]
    if name == "도움말":
        return COMMAND_HELP, None
    if name == "목표":
        if command.get("amount"):
            goal = _goal_state(alerts)
            goal["target"] = float(command["amount"])
            return ("🎯 목표 금액을 <b>" + _fmt_amount(goal["target"])
                    + "</b>으로 바꿨어요.\n\n"
                    + format_goal_progress(alerts)), None
        return format_goal_progress(alerts), None
    if name == "급등":
        return build_surge_list_message(ctx)
    if name == "매집":
        return build_accumulation_list_message(ctx)
    if name == "알림목록":
        price_alerts = alerts.get("price_alerts") or []
        if not price_alerts:
            return "🔔 등록된 가격 알림이 없어요.\n예: 알림 ABCD 1.50", None
        lines = ["🔔 <b>가격 알림 목록</b>", ""]
        for alert in price_alerts:
            arrow = "이하로 내려가면" if alert.get("direction") == "below" else "이상으로 오르면"
            lines.append(f"• {esc(_display_name(alert['ticker'], ctx['by_ticker'].get(alert['ticker'], {}).get('name')))} {_fmt_price(alert['target'])} {arrow} 알림")
        return "\n".join(lines), None
    if name == "알림삭제":
        ticker = command["ticker"]
        before = alerts.get("price_alerts") or []
        alerts["price_alerts"] = [a for a in before if a.get("ticker") != ticker]
        removed = len(before) - len(alerts["price_alerts"])
        if removed:
            return f"🗑️ {esc(_display_name(ticker, ctx['by_ticker'].get(ticker, {}).get('name')))} 가격 알림 {removed}개를 삭제했어요.", None
        return f"{esc(_display_name(ticker, ctx['by_ticker'].get(ticker, {}).get('name')))} 가격 알림이 등록돼 있지 않아요.", None
    if name == "수량":
        account, risk_pct, entry, stop = command["numbers"]
        result = calc_position_size(account, risk_pct, entry, stop)
        if not result or result["shares"] <= 0:
            return ("수량을 계산할 수 없어요. 진입가와 손절가가 다르거나, "
                    "리스크 금액이 1주 손실보다 커야 해요."), None
        lines = [
            "🧮 <b>포지션 수량 계산</b>", "",
            f"• 계좌금액 {_fmt_money(account)} · 리스크 {risk_pct:g}%",
            f"• 감수할 최대 손실 {_fmt_money(result['risk_amount'])}",
            f"• 진입가 {_fmt_price(entry)} · 손절가 {_fmt_price(stop)}"
            f" · 1주당 손실 {_fmt_price(result['per_share_risk'])}",
            f"• <b>적정 수량 {result['shares']:,}주</b>",
            f"• 포지션 금액 약 {_fmt_money(result['position_value'])}",
            f"• 손절 시 실제 손실 약 {_fmt_money(result['max_loss'])}",
        ]
        return "\n".join(lines), None

    ticker = command["ticker"]
    if ticker not in ctx["by_ticker"]:
        return (f"{esc(ticker)} 티커를 SEC 상장 목록에서 찾지 못했어요. "
                "티커를 다시 확인해주세요."), None
    if name == "종합":
        return build_report_messages(ticker, ctx)
    if name == "설명":
        return build_explain_message(ticker, ctx)
    if name == "진짜":
        return build_fake_message(ticker, ctx)
    if name == "진입":
        return build_entry_message(ticker, ctx)
    if name == "알림":
        market = _ctx_market(ctx, ticker)
        price = market.get("price")
        target = command["target"]
        direction = "below" if price is not None and target < float(price) else "above"
        price_alerts = alerts.setdefault("price_alerts", [])
        price_alerts[:] = [a for a in price_alerts
                           if not (a.get("ticker") == ticker
                                   and abs(float(a.get("target", 0)) - target) < 1e-9)]
        price_alerts.append({
            "ticker": ticker, "target": target, "direction": direction,
            "base_price": price,
            "created_at": datetime.now(timezone.utc).isoformat(),
        })
        arrow = "이하로 내려가면" if direction == "below" else "이상으로 오르면"
        now_text = f"현재가 {_fmt_price(price)} · " if price is not None else "현재가 확인 불가 · "
        return (f"🔔 {esc(_display_name(ticker, ctx['by_ticker'].get(ticker, {}).get('name')))} 가격 알림을 등록했어요.\n"
                f"{now_text}{_fmt_price(target)} {arrow} 알려드릴게요."), _toss_buttons(ticker)
    if name == "계산":
        numbers = command["numbers"]
        avg_price, quantity = numbers[0], numbers[1]
        market = _ctx_market(ctx, ticker)
        price = market.get("price")
        lines = [f"🧮 <b>{esc(_display_name(ticker, ctx['by_ticker'].get(ticker, {}).get('name')))} 평단 계산</b>", "",
                 f"• 평단가 {_fmt_price_krw(avg_price)} · {quantity:,.0f}주"
                 f" · 매수금액 {_fmt_money_krw(avg_price * quantity)}"]
        effective_avg, effective_qty = avg_price, quantity
        if len(numbers) == 4:
            added = calc_additional(avg_price, quantity, numbers[2], numbers[3])
            effective_avg, effective_qty = added["new_avg"], added["total_qty"]
            lines.append(f"• {_fmt_price(numbers[2])}에 {numbers[3]:,.0f}주 추가 매수 시")
            lines.append(f"• <b>새 평단가 {_fmt_price_krw(effective_avg)}</b>"
                         f" · 총 {effective_qty:,.0f}주"
                         f" · 총 매수금액 {_fmt_money_krw(added['total_cost'])}")
        if price is not None:
            result = calc_position(effective_avg, effective_qty, float(price))
            lines.append(f"• 현재가 {_fmt_price_krw(price)}")
            lines.append(f"• 평가금액 {_fmt_money_krw(result['value'])}")
            sign = "+" if result["profit"] >= 0 else "-"
            lines.append(f"• 손익 <b>{sign}{_fmt_money_krw(abs(result['profit']))}</b>"
                         f" ({result['pct']:+.2f}%)")
            for pct in (10, 20, 50, 100):
                lines.append(f"• 평단 대비 +{pct}% 가격: {_fmt_price(effective_avg * (1 + pct / 100))}")
        else:
            lines.append("• 현재가를 확인하지 못해 손익은 계산할 수 없어요.")
        fx_note = fx_note_line()
        if fx_note:
            lines += ["", fx_note]
        return "\n".join(lines), _toss_buttons(ticker)
    return COMMAND_HELP, None


def check_price_alerts(alerts, dry_run=False, send_func=None):
    """등록된 가격 알림을 확인해 도달하면 발송하고 삭제한다."""
    price_alerts = alerts.get("price_alerts") or []
    if not price_alerts:
        return 0
    send = send_func or send_telegram
    remaining = []
    fired = 0
    for alert in price_alerts:
        ticker = alert.get("ticker", "")
        try:
            market = get_alpaca_info(ticker)
            price = market.get("price")
        except Exception as e:
            log("가격알림 확인 실패", ticker, repr(e))
            remaining.append(alert)
            continue
        if not price_alert_reached(alert, price):
            remaining.append(alert)
            continue
        arrow = "이하로 내려왔어요" if alert.get("direction") == "below" else "이상으로 올랐어요"
        message = (
            f"🔔 <b>가격 알림 · {html.escape(_display_name(ticker))}</b>\n\n"
            f"목표가 {_fmt_price(alert['target'])} {arrow}.\n"
            f"현재가 <b>{_fmt_price(price)}</b>"
        )
        if dry_run:
            log("DRY-RUN 가격알림 예정", ticker, alert["target"], price)
            print(message)
            remaining.append(alert)  # dry-run에서는 삭제하지 않는다.
            fired += 1
            continue
        try:
            send(message, _toss_buttons(ticker))
        except Exception as e:
            log("가격알림 전송 실패", ticker, repr(e))
            remaining.append(alert)
            continue
        fired += 1
        log("가격알림 발송", ticker, alert["target"], price)
    if not dry_run:
        alerts["price_alerts"] = remaining
    return fired


# ============================================================
# 거래내역 사진/텍스트 정리 (OCR)
# ============================================================
_TRADE_KEYWORDS = ("매수", "매도", "입금", "출금", "손익", "수익", "손실",
                   "이익", "원금", "투자금", "거래", "정산", "환전")
_AMOUNT_RE = re.compile(
    r"(?P<sign>[+\-−])?\s*(?P<cur>\$|USD|KRW)?\s*"
    r"(?P<num>\d{1,3}(?:,\d{3})+(?:\.\d+)?|\d+(?:\.\d+)?)"
    r"\s*(?P<unit>만원|원|달러|USD|KRW)?")


def parse_trade_amounts(text):
    """거래내역 텍스트에서 금액을 뽑아 부호·종류를 분류한다."""
    entries = []
    for raw_line in str(text or "").splitlines():
        line = raw_line.strip()
        if not line or re.search(r"(합계|총합|총액|소계)", line):
            continue
        for m in _AMOUNT_RE.finditer(line):
            tail = line[m.end():m.end() + 2]
            if tail.startswith("%") or tail.startswith("주"):
                continue
            num_text = m.group("num")
            value = float(num_text.replace(",", ""))
            unit = m.group("unit") or ""
            if unit == "만원":
                value *= 10000
                unit = "원"
            currency = "달러" if (m.group("cur") in ("$", "USD")
                                  or unit in ("달러", "USD")) else "원"
            has_marker = bool(m.group("sign") or m.group("cur") or unit
                              or "," in num_text)
            keyword = any(k in line for k in _TRADE_KEYWORDS)
            if not has_marker and not (keyword and value >= 1000):
                continue
            if value == 0:
                continue
            # 날짜(2026-12-19 등) 조각 제외
            if re.fullmatch(r"20\d{2}", num_text) and not unit:
                continue
            sign = m.group("sign")
            if sign in ("-", "−"):
                signed = -value
            elif sign == "+":
                signed = value
            elif re.search(r"(손실|마이너스|매수|입금)", line):
                signed = -value
            elif re.search(r"(수익|이익|플러스|매도|출금|손익)", line):
                signed = value
            else:
                signed = value
            kind = ""
            if re.search(r"(원금|투자금|입금|매수)", line):
                kind = "원금"
            elif re.search(r"(손익|수익|손실|이익)", line):
                kind = "손익"
            entries.append({"value": signed, "abs": value,
                            "currency": currency, "kind": kind,
                            "line": line[:80]})
    return entries


def summarize_trade_amounts(entries):
    plus = sum(e["value"] for e in entries if e["value"] > 0)
    minus = sum(e["value"] for e in entries if e["value"] < 0)
    principal = sum(e["abs"] for e in entries if e["kind"] == "원금")
    return {"plus": plus, "minus": minus, "net": plus + minus,
            "principal": principal, "count": len(entries)}


def _fmt_amount(value, currency="원"):
    sign = "-" if value < 0 else ""
    return f"{sign}{abs(value):,.0f}{currency}"


DEFAULT_GOAL_AMOUNT = 100_000_000  # 목표 1억 원
_HOLDING_UI_WORDS = ("차트", "호가", "종목정보", "커뮤니티", "내 주식", "물타기",
                     "계산기", "보유 수량", "총 금액", "주 평균", "평균단가",
                     "현재가", "평가금액", "손익", "수익률", "주문", "매수",
                     "매도", "관심", "뉴스", "공시", "재무", "배당")


def _fix_ocr_decimal(token):
    """OCR에서 소수점이 빠진 달러 가격을 보정한다. 예: $0041 -> 0.41"""
    text = str(token or "").replace(",", "").strip()
    if "." in text:
        try:
            return float(text)
        except ValueError:
            return None
    if re.fullmatch(r"0\d{2,}", text):
        # $0041, $041 처럼 0으로 시작하면 소수점 누락으로 보고 /100
        return int(text) / 100.0
    try:
        return float(text)
    except ValueError:
        return None


def _normalize_ocr_text(text):
    """OCR 흔한 오인식을 보정한다: 전각, 숫자 속 O/l/I, 숫자 사이 공백."""
    raw = str(text or "")
    # 전각 숫자·기호를 반각으로
    raw = raw.translate({0xFF10 + i: str(i) for i in range(10)})
    raw = raw.translate({0xFF0C: ",", 0xFF0E: ".", 0xFF04: "$",
                         0xFF05: "%", 0x2212: "-", 0x2013: "-"})
    # $ O.41, $0041 같은 달러 가격의 O -> 0
    raw = re.sub(r"\$\s*([0-9OoIl|.,]+)",
                 lambda m: "$" + m.group(1).replace("O", "0").replace("o", "0")
                 .replace("l", "1").replace("I", "1").replace("|", "1"), raw)
    # 숫자가 섞인 토큰 안의 O/l/I/| 보정 (예: 8,O38 -> 8,038)
    def _fix_token(m):
        tok = m.group(0)
        if any(c.isdigit() for c in tok):
            return (tok.replace("O", "0").replace("o", "0")
                    .replace("l", "1").replace("I", "1").replace("|", "1"))
        return tok
    raw = re.sub(r"[0-9OoIl|][0-9OoIl|,\.]*", _fix_token, raw)
    # 423, 415 / 8, 038 / 0 . 41 처럼 끊긴 숫자 붙이기
    raw = re.sub(r"(\d),\s+(\d)", r"\1,\2", raw)
    raw = re.sub(r"(\d)\s+\.\s*(\d)", r"\1.\2", raw)
    raw = re.sub(r"(\d)\s+,\s*(\d)", r"\1,\2", raw)
    return raw


def _holding_missing_items(holding):
    labels = [("name", "종목명"), ("current_price", "현재가"),
              ("avg_price", "평균단가"), ("quantity", "보유 수량"),
              ("total_amount", "총 금액")]
    return [label for key, label in labels if not holding.get(key)]



def parse_holding_screen(text):
    """보유 종목 화면 OCR에서 종목명·현재가·평단·수량·총금액·등락률을 뽑는다."""
    raw = _normalize_ocr_text(text)
    lines = [ln.strip() for ln in raw.splitlines() if ln.strip()]
    holding = {}

    # 종목명: UI 문구를 제외하고 한글 비중이 높은 앞쪽 줄을 고른다.
    best_name, best_score = "", -1
    for idx, line in enumerate(lines[:12]):
        cleaned = re.sub(r"[^가-힣A-Za-z0-9&\.\- ]", " ", line).strip()
        cleaned = re.sub(r"\s+", " ", cleaned)
        compact = cleaned.replace(" ", "")
        if len(compact) < 2 or any(w in cleaned for w in _HOLDING_UI_WORDS):
            continue
        if re.search(r"(원|달러|주|%)\s*$", cleaned) and re.search(r"\d", cleaned):
            continue
        korean = len(re.findall(r"[가-힣]", cleaned))
        if korean < 2:
            continue
        score = korean * 2 - idx - len(re.findall(r"\d", cleaned)) * 2
        if score > best_score:
            best_name, best_score = cleaned, score
    if best_name:
        holding["name"] = best_name

    m = re.search(r"(?:수익률|손익률)[^\d+\-]{0,10}([+\-]?\d+(?:\.\d+)?)\s*%", raw)
    if m:
        holding["pnl_pct"] = float(m.group(1))
    m = re.search(r"([+\-]?\d+(?:\.\d+)?)\s*%", raw)
    if m:
        holding["change_pct"] = float(m.group(1))

    m = re.search(r"(?:보유\s*수량|잔고\s*수량|수량)[^\d]{0,24}([\d,]+)\s*주?", raw)
    if not m:
        m = re.search(r"([\d,]{2,})\s*주", raw)
    if m:
        holding["quantity"] = float(m.group(1).replace(",", ""))

    m = re.search(r"(?:총\s*금액|평가\s*금액|총\s*자산|보유\s*금액)"
                  r"[^\d]{0,24}([\d,]+)\s*원", raw)
    if m:
        holding["total_amount"] = float(m.group(1).replace(",", ""))

    m = re.search(r"(?:평균\s*단가|평단가|평단|주\s*평균|매입\s*평균|매수\s*평균|평균\s*매수가)"
                  r"[^$\d]{0,24}(\$)?\s*(\d[\d,]*(?:\.\d+)?)\s*(원|달러)?", raw)
    if m:
        avg = _fix_ocr_decimal(m.group(2))
        if avg:
            holding["avg_price"] = avg
            if m.group(1) or m.group(3) == "달러" or avg < 5:
                holding["avg_currency"] = "달러"
            else:
                holding["avg_currency"] = "원"

    m = re.search(r"(?:현재가|현재\s*가격|주가)[^\d$]{0,20}(\$)?\s*([\d,]+(?:\.\d+)?)\s*(원|달러)?", raw)
    if m:
        holding["current_price"] = float(m.group(2).replace(",", ""))
        holding["current_currency"] = "달러" if (m.group(1) or m.group(3) == "달러") else "원"
    else:
        candidates = []
        for line in lines:
            if any(w in line for w in ("총", "금액", "평균", "평단", "수량")):
                continue
            for m2 in re.finditer(r"([\d,]+)\s*원", line):
                value = float(m2.group(1).replace(",", ""))
                if value and value != holding.get("total_amount"):
                    candidates.append(value)
        if candidates:
            qty, total = holding.get("quantity"), holding.get("total_amount")
            if qty and total:
                # 수량 x 현재가 ≈ 총금액인 후보를 우선한다.
                candidates.sort(key=lambda v: abs(qty * v - total))
            holding["current_price"] = candidates[0]
            holding["current_currency"] = "원"

    # 교차 검증으로 빠진 항목 보완 (수량 x 현재가 ≈ 총금액)
    qty, total, cur = (holding.get("quantity"), holding.get("total_amount"),
                       holding.get("current_price"))
    if qty and total and not cur:
        holding["current_price"] = round(total / qty, 2)
        holding["current_currency"] = "원"
    elif qty and cur and holding.get("current_currency") == "원" and not total:
        holding["total_amount"] = round(qty * cur)
    elif total and cur and holding.get("current_currency") == "원" and not qty and cur:
        holding["quantity"] = round(total / cur)

    # 평단이 원화면 원금·손익까지 계산
    if (holding.get("avg_price") and holding.get("avg_currency") == "원"
            and holding.get("quantity") and holding.get("total_amount")):
        principal = holding["avg_price"] * holding["quantity"]
        holding["principal"] = round(principal)
        holding["pnl_amount"] = round(holding["total_amount"] - principal)
        if principal:
            holding.setdefault("pnl_pct",
                               round((holding["total_amount"] / principal - 1) * 100, 2))

    keys = [k for k in ("name", "quantity", "total_amount", "avg_price")
            if k in holding]
    return holding if len(keys) >= 2 else {}

def _goal_state(alerts):
    goal = alerts.get("goal") if isinstance(alerts, dict) else None
    if not isinstance(goal, dict):
        goal = {}
        if isinstance(alerts, dict):
            alerts["goal"] = goal
    if not goal.get("target"):
        goal["target"] = DEFAULT_GOAL_AMOUNT
    return goal


def _goal_lines(target, total, prev_total=None):
    remaining = max(target - total, 0)
    pct = total / target * 100 if target else 0
    filled = max(0, min(10, int(round(pct / 10))))
    bar = "█" * filled + "░" * (10 - filled)
    lines = [
        f"🎯 <b>목표 {_fmt_amount(target)}</b>",
        f"• 현재 총액 <b>{_fmt_amount(total)}</b>",
        f"• 달성률 <b>{pct:.2f}%</b>  {bar}",
    ]
    if remaining > 0:
        lines.append(f"• 목표까지 <b>{_fmt_amount(remaining)}</b> 남았어요")
    else:
        lines.append("• 🎉 목표를 달성했어요!")
    if prev_total is not None and prev_total != total:
        diff = total - prev_total
        if diff > 0:
            lines.append(f"• 지난 확인보다 <b>+{_fmt_amount(diff)}</b> — "
                         f"목표에 그만큼 가까워졌어요 📈")
        else:
            lines.append(f"• 지난 확인보다 <b>-{_fmt_amount(abs(diff))}</b> — "
                         f"목표에서 그만큼 멀어졌어요 📉")
    elif prev_total is not None:
        lines.append("• 지난 확인과 같은 금액이에요")
    return lines


def format_goal_progress(alerts, total=None, update=False):
    """목표 진행 상황. total을 주면 현재 총액으로 기록(update=True)할 수 있다."""
    goal = _goal_state(alerts if isinstance(alerts, dict) else {})
    target = float(goal.get("target") or DEFAULT_GOAL_AMOUNT)
    prev_total = goal.get("last_total")
    if total is None:
        total = prev_total
        prev_total = None
    if total is None:
        return ("🎯 <b>목표 " + _fmt_amount(target) + "</b>\n\n"
                "아직 확인한 총액이 없어요. 보유 종목 사진이나 거래내역을 "
                "보내주시면 현재 총액과 목표까지 남은 금액을 정리해드릴게요.")
    total = float(total)
    lines = _goal_lines(target, total,
                        float(prev_total) if prev_total is not None else None)
    if update and isinstance(alerts, dict):
        goal["last_total"] = total
        goal["last_at"] = datetime.now(timezone.utc).isoformat()
    return "\n".join(lines)


def format_trade_summary(text, source="텍스트", alerts=None):
    holding = parse_holding_screen(text)
    if holding:
        lines = [f"🧾 <b>보유 종목 정리 ({source})</b>", ""]
        if holding.get("name"):
            lines.append(f"📌 <b>{html.escape(holding['name'])}</b>")
        if holding.get("current_price") is not None:
            cur = holding.get("current_currency", "원")
            price_text = (f"${holding['current_price']:,.2f}" if cur == "달러"
                          else _fmt_amount(holding["current_price"]))
            line = f"• 현재가 {price_text}"
            if holding.get("change_pct") is not None:
                line += f" ({holding['change_pct']:+.1f}%)"
            lines.append(line)
        elif holding.get("change_pct") is not None:
            lines.append(f"• 등락률 {holding['change_pct']:+.1f}%")
        if holding.get("avg_price") is not None:
            cur = holding.get("avg_currency", "원")
            avg_text = (f"${holding['avg_price']:,.2f}" if cur == "달러"
                        else _fmt_amount(holding["avg_price"]))
            lines.append(f"• 평균단가 {avg_text}")
        if holding.get("quantity") is not None:
            lines.append(f"• 보유 수량 {holding['quantity']:,.0f}주")
        if holding.get("principal") is not None:
            lines.append(f"• 원금(평단 기준) {_fmt_amount(holding['principal'])}")
            pnl = holding.get("pnl_amount")
            if pnl is not None:
                pct = holding.get("pnl_pct")
                pct_text = f" ({pct:+.1f}%)" if pct is not None else ""
                lines.append(f"• 손익 {_fmt_amount(pnl)}{pct_text}")
        total = holding.get("total_amount")
        if total is not None:
            lines.append(f"• 총 금액 <b>{_fmt_amount(total)}</b>")
            lines += ["", format_goal_progress(alerts if alerts is not None else {}, total=total,
                                                update=alerts is not None)]
        missing = _holding_missing_items(holding)
        if missing:
            lines += ["", f"못 읽은 항목: {', '.join(missing)}",
                      "더 선명하게, 종목 정보 부분만 확대해서 캡처해 다시 보내주시면 더 정확히 읽어요."]
        lines += ["", "⚠️ 숫자를 잘못 읽었을 수 있어요. 위 내용이 맞는지 확인해주세요."]
        return "\n".join(lines)[:4096]

    entries = parse_trade_amounts(text)
    lines = [f"🧾 <b>거래내역 정리 ({source})</b>", ""]
    if not entries:
        lines += ["금액을 찾지 못했어요.",
                  "못 읽은 항목: 종목명, 현재가, 평균단가, 보유 수량, 총 금액",
                  "사진이 흐리거나 글자가 작으면 못 읽을 수 있어요. "
                  "종목 정보 부분만 확대해서 캡처한 선명한 사진으로 다시 보내주세요."]
        return "\n".join(lines)
    summary = summarize_trade_amounts(entries)
    for e in entries[:30]:
        mark = "➕" if e["value"] > 0 else "➖"
        kind = f" ({e['kind']})" if e["kind"] else ""
        lines.append(f"{mark} {_fmt_amount(e['value'], e['currency'])}{kind}")
    if len(entries) > 30:
        lines.append(f"… 외 {len(entries) - 30}개")
    lines += ["",
              f"플러스 합계: <b>{_fmt_amount(summary['plus'])}</b>",
              f"마이너스 합계: <b>{_fmt_amount(summary['minus'])}</b>",
              f"순합계: <b>{_fmt_amount(summary['net'])}</b>"]
    if summary["principal"]:
        lines.append(f"원금으로 보이는 금액: <b>{_fmt_amount(summary['principal'])}</b>")
    # 총자산/총 금액이 명시된 경우 목표 추적에 반영
    m = re.search(r"(?:총자산|총\s*자산|총\s*금액|평가금액)[^\d]{0,20}([\d,]+)\s*원",
                  str(text or ""))
    if m:
        total = float(m.group(1).replace(",", ""))
        lines += ["", format_goal_progress(alerts if alerts is not None else {}, total=total,
                                            update=alerts is not None)]
    lines += ["", "⚠️ 숫자를 잘못 읽었을 수 있어요. 위 금액이 맞는지 꼭 확인해주세요."]
    return "\n".join(lines)[:4096]


def looks_like_trade_text(text):
    entries = parse_trade_amounts(text)
    if len(entries) >= 3:
        return True
    return len(entries) >= 2 and any(k in str(text) for k in _TRADE_KEYWORDS)


def extract_photo_file_id(message):
    photos = (message or {}).get("photo") or []
    if not photos:
        return ""
    biggest = max(photos, key=lambda ph: int(ph.get("file_size") or 0)
                  or int(ph.get("width") or 0) * int(ph.get("height") or 0))
    return str(biggest.get("file_id") or "")


def download_telegram_photo(file_id):
    info = telegram_api("getFile", {"file_id": file_id}) or {}
    file_path = info.get("file_path")
    if not file_path:
        raise RuntimeError("사진 파일을 찾지 못했어요.")
    url = f"https://api.telegram.org/file/bot{TELEGRAM_TOKEN}/{file_path}"
    req = urllib.request.Request(url)
    with urllib.request.urlopen(req, timeout=30) as resp:
        return resp.read()


def _ocr_image_variants(data):
    """Pillow 전처리 버전들을 만든다. Pillow가 없으면 원본만 돌려준다."""
    variants = [("원본", data)]
    try:
        from PIL import Image, ImageEnhance, ImageFilter, ImageOps
    except Exception:
        return variants
    try:
        img = Image.open(io.BytesIO(data))
        img = ImageOps.exif_transpose(img).convert("L")
    except Exception:
        return variants
    # 작은 글자를 키우되 과도하게 커지지 않게 상한을 둔다.
    scale = 3 if max(img.size) < 1200 else 2 if max(img.size) < 2000 else 1
    if scale > 1:
        img = img.resize((img.width * scale, img.height * scale),
                         Image.LANCZOS)
    if max(img.size) > 3500:
        img.thumbnail((3500, 3500), Image.LANCZOS)
    gray = ImageOps.autocontrast(img)
    gray = ImageEnhance.Contrast(gray).enhance(1.6)
    gray = gray.filter(ImageFilter.SHARPEN)
    # 단순 Otsu 이진화
    hist = gray.histogram()
    total_px = sum(hist) or 1
    sum_all = sum(i * hist[i] for i in range(256))
    sum_bg = weight_bg = 0
    max_var, threshold = 0, 128
    for i in range(256):
        weight_bg += hist[i]
        if not weight_bg:
            continue
        weight_fg = total_px - weight_bg
        if not weight_fg:
            break
        sum_bg += i * hist[i]
        mean_bg = sum_bg / weight_bg
        mean_fg = (sum_all - sum_bg) / weight_fg
        var = weight_bg * weight_fg * (mean_bg - mean_fg) ** 2
        if var > max_var:
            max_var, threshold = var, i
    binary = gray.point(lambda px: 255 if px > threshold else 0)
    for name, image in (("확대·대비", gray), ("이진화", binary),
                        ("이진화 반전", ImageOps.invert(binary))):
        buf = io.BytesIO()
        image.save(buf, format="PNG")
        variants.append((name, buf.getvalue()))
    return variants


def _ocr_text_score(text):
    """OCR 결과 중 가장 그럴듯한 것을 고르는 점수."""
    if not text or not text.strip():
        return -100
    holding = parse_holding_screen(text)
    score = 0
    for key, weight in (("name", 6), ("current_price", 5), ("avg_price", 5),
                        ("quantity", 5), ("total_amount", 6),
                        ("change_pct", 2)):
        if holding.get(key):
            score += weight
    for label in ("보유", "수량", "총 금액", "총금액", "평균", "평단", "현재가"):
        if label in text:
            score += 2
    score += min(len(parse_trade_amounts(text)), 10)
    score += min(len(re.findall(r"[가-힣]", text)) / 20, 5)
    # 깨진 기호가 많으면 감점
    garbage = len(re.findall(r"[^가-힣A-Za-z0-9\s,.%$+\-()/]", text))
    score -= min(garbage / 5, 8)
    return score


def _run_tesseract(exe, data, psm):
    with tempfile.NamedTemporaryFile(suffix=".png", delete=False) as tmp:
        tmp.write(data)
        tmp_path = tmp.name
    try:
        result = subprocess.run(
            [exe, tmp_path, "stdout", "-l", "kor+eng", "--psm", str(psm)],
            capture_output=True, text=True, timeout=45)
    finally:
        try:
            os.unlink(tmp_path)
        except OSError:
            pass
    return result.stdout or "" if result.returncode == 0 else ""


def ocr_image_bytes(data):
    exe = shutil.which("tesseract")
    if not exe:
        raise RuntimeError("사진 글자 읽기(OCR)가 아직 설치되지 않았어요.")
    variants = _ocr_image_variants(data)
    attempts = [(name, blob, 6) for name, blob in variants]
    # 전처리본은 psm 4(열 단위)도 병행한다.
    attempts += [(name, blob, 4) for name, blob in variants[1:3]]
    best_text, best_score = "", -10 ** 9
    for name, blob, psm in attempts:
        try:
            text = _run_tesseract(exe, blob, psm)
        except Exception as e:
            log("OCR 시도 실패", name, psm, repr(e))
            continue
        score = _ocr_text_score(text)
        log("OCR 시도", name, f"psm{psm}", f"점수 {score:.1f}")
        if score > best_score:
            best_text, best_score = text, score
    if not best_text.strip():
        raise RuntimeError("사진 글자를 읽지 못했어요. 더 선명하게 찍어주세요.")
    return best_text

def handle_photo_message(message, alerts=None):
    file_id = extract_photo_file_id(message)
    if not file_id:
        return "사진을 찾지 못했어요. 다시 보내주세요."
    try:
        text = ocr_image_bytes(download_telegram_photo(file_id))
    except Exception as e:
        log("거래내역 사진 OCR 실패", repr(e))
        return ("사진을 읽지 못했어요... 더 크고 선명하게 찍어서 "
                "다시 보내주시거나, 거래내역을 텍스트로 보내주세요.")
    caption = str((message or {}).get("caption") or "")
    return format_trade_summary((caption + "\n" + text).strip(),
                                source="사진", alerts=alerts)



def process_telegram_commands(alerts, by_ticker, by_cik, dry_run=False,
                              updates=None, send_func=None, watchlist=None,
                              photo_handler=None):
    """새 텔레그램 메시지를 읽어 명령에 답장한다. 처리 건수를 돌려준다.

    - TELEGRAM_CHAT_ID와 같은 채팅 메시지만 처리한다.
    - offset을 alerts에 저장해 중복 답장을 막는다. dry_run에서는
      offset을 전진시키지 않아 실제 메시지가 사라지지 않는다.
    - 처음 실행(offset 없음)에는 과거 메시지에 답하지 않고 기준만 잡는다.
    """
    if updates is None:
        if not TELEGRAM_TOKEN or not TELEGRAM_CHAT_ID:
            return 0
        payload = {"timeout": 0, "allowed_updates": ["message"]}
        offset = alerts.get("telegram_offset")
        if offset is not None:
            payload["offset"] = int(offset)
        updates = telegram_api("getUpdates", payload) or []
    if not updates:
        return 0
    if alerts.get("telegram_offset") is None and not dry_run:
        alerts["telegram_offset"] = max(int(u.get("update_id", 0)) for u in updates) + 1
        log("텔레그램 명령", "과거 메시지는 건너뛰고 기준 offset만 저장")
        return 0
    send = send_func or send_telegram
    ctx = _command_context(by_ticker, by_cik, watchlist)
    handled = 0
    for update in updates:
        update_id = int(update.get("update_id", 0))
        offset = alerts.get("telegram_offset")
        if offset is not None and update_id < int(offset):
            continue  # 이미 처리한 메시지
        # 다른 실행이 같은 명령을 또 답하지 않게 텔레그램에 먼저 처리 완료를 알린다.
        if not dry_run and TELEGRAM_TOKEN:
            try:
                telegram_api("getUpdates", {"timeout": 0, "offset": update_id + 1,
                                           "allowed_updates": ["message"]})
            except Exception:
                pass
        message = update.get("message") or {}
        chat_id = str((message.get("chat") or {}).get("id", ""))
        text = message.get("text", "")
        try:
            if chat_id == str(TELEGRAM_CHAT_ID) and (text or message.get("photo")):
                if message.get("photo"):
                    reply = (photo_handler(message) if photo_handler
                         else handle_photo_message(message, alerts))
                    buttons = None
                else:
                    command = parse_command(text)
                    if command is None and looks_like_trade_text(text):
                        reply, buttons = format_trade_summary(text, alerts=alerts), None
                    elif command is None:
                        reply, buttons = (
                            "명령을 이해하지 못했어요. <b>0827</b>이라고 보내면 "
                            "사용법을 알려드릴게요.", None)
                    else:
                        reply, buttons = handle_command(command, alerts, ctx)
                replies = reply if isinstance(reply, list) else [reply]
                if dry_run:
                    log("DRY-RUN 명령 답장 예정", text[:80])
                    for one_reply in replies:
                        print(one_reply)
                        print("-" * 60, flush=True)
                else:
                    for index, one_reply in enumerate(replies):
                        send(one_reply,
                             buttons if index == len(replies) - 1 else None,
                             reply_to_message_id=message.get("message_id"))
                handled += 1
        except Exception as e:
            log("텔레그램 명령 처리 실패", text[:80], repr(e))
        finally:
            if not dry_run:
                alerts["telegram_offset"] = update_id + 1
    return handled


def run_once(dry_run=False):
    seen = load_json(SEEN_FILE, {})
    if not isinstance(seen, dict):
        seen = {}
    watchlist = load_json(WATCHLIST_FILE, {})
    if not isinstance(watchlist, dict):
        watchlist = {}
    alerts = load_json(ALERTS_FILE, {})
    if not isinstance(alerts, dict):
        alerts = {}
    counter = int(alerts.get("counter", 0) or 0)
    sent = alerts.get("sent", {})
    if not isinstance(sent, dict):
        sent = {}
    halt_state = alerts.get("halts", {})
    if not isinstance(halt_state, dict):
        halt_state = {}
    body_retry = alerts.get("body_retry", {})
    if not isinstance(body_retry, dict):
        body_retry = {}
    # 재시도 대기는 만료(첫 보류 후 12시간)와 큐 상한으로 정리한다.
    body_retry, _retry_dropped = _prune_body_retry(
        body_retry, datetime.now(timezone.utc))
    if _retry_dropped:
        log("원문 재시도 대기 정리",
            f"만료·상한 초과 {_retry_dropped}건 제거, "
            f"남은 대기 {len(body_retry)}건")

    _gnw_init_from_alerts(alerts, persist=not dry_run)
    _source_init_from_alerts(alerts, persist=not dry_run)
    _body_init_from_alerts(alerts, persist=not dry_run)

    def persist():
        alerts["counter"] = counter
        alerts["sent"] = sent
        alerts["halts"] = halt_state
        alerts["body_retry"] = body_retry
        alerts["globenewswire"] = _gnw_merge_state(
            alerts.get("globenewswire") or {}, _gnw_state())
        alerts["source_cooldowns"] = _source_merge_state(
            alerts.get("source_cooldowns") or {}, _source_state())
        alerts["body_cooldowns"] = _body_merge_state(
            alerts.get("body_cooldowns") or {}, _body_state())
        save_json(SEEN_FILE, seen)
        save_json(WATCHLIST_FILE, watchlist)
        save_json(ALERTS_FILE, alerts)

    if not dry_run and not alerts.get("commands_pinned_v1"):
        try:
            msg = ("📌 <b>명령어</b>\n"
                   "0827 — 도움말\n"
                   "0827 티커 — 종합 리포트\n"
                   "0827 매집 — 매집 순위\n"
                   "0827 급등 — 이미 오른 종목 순위\n"
                   "0827 목표 — 1억 목표 진행\n"
                   "알림 티커 가격 — 가격 알림\n\n"
                   "자동 알림: 강한 촉매 · 매집 · 급등 전 임박 신호")
            result = send_telegram(msg)
            mid = ((result.get("result") or {}).get("message_id"))
            if mid:
                pin_body = json.dumps({"chat_id": TELEGRAM_CHAT_ID, "message_id": mid, "disable_notification": True}).encode("utf-8")
                pin_req = urllib.request.Request(f"https://api.telegram.org/bot{TELEGRAM_TOKEN}/pinChatMessage", data=pin_body, headers={"Content-Type": "application/json"}, method="POST")
                with urllib.request.urlopen(pin_req, timeout=25) as resp:
                    resp.read()
            alerts["commands_pinned_v1"] = True
            persist()
        except Exception as e:
            log("명령어 고정 실패", repr(e))

    by_ticker, by_cik = load_sec_tickers()
    if not by_ticker:
        log("수집 실패", "SEC 티커 목록을 불러오지 못해 이번 실행을 중단합니다.")
        return 1

    # ---- 텔레그램 명령 답변 + 가격 도달 알림 (실패해도 수집은 계속) ----
    try:
        handled = process_telegram_commands(alerts, by_ticker, by_cik, dry_run=dry_run, watchlist=watchlist)
        if handled:
            log("텔레그램 명령", f"{handled}건 답장")
    except Exception as e:
        log("텔레그램 명령 처리 실패", repr(e))
    try:
        fired = check_price_alerts(alerts, dry_run=dry_run)
        if fired:
            log("가격알림", f"{fired}건 도달")
    except Exception as e:
        log("가격알림 확인 실패", repr(e))
    try:
        accum_ctx = _command_context(by_ticker, by_cik, watchlist)
        accum_fired = check_accumulation_alerts(
            alerts, accum_ctx, watchlist=watchlist, dry_run=dry_run)
        if accum_fired:
            log("매집 알림", f"{accum_fired}건 발송")
    except Exception as e:
        log("매집 자동 스캔 실패", repr(e))
    # 급등 자동 알림은 끔: 이미 오른 뒤에 와서 늦음.
    # 급등 전 매집 자동 알림만 켜고, 0827 급등 명령은 그대로 둠.
    if not dry_run:
        persist()

    # 수집이 길어져도 텔레그램 명령 답장이 다음 실행까지 밀리지 않게,
    # 수집 중간중간 20초 간격으로 새 명령만 빠르게 확인한다.
    _last_cmd_poll = [time.monotonic()]

    def maybe_poll_commands():
        now = time.monotonic()
        if now - _last_cmd_poll[0] < 20:
            return
        _last_cmd_poll[0] = now
        try:
            handled = process_telegram_commands(
                alerts, by_ticker, by_cik, dry_run=dry_run, watchlist=watchlist)
            if handled:
                log("텔레그램 명령", f"{handled}건 답장 (수집 중)")
                if not dry_run:
                    persist()
        except Exception as e:
            log("텔레그램 명령 처리 실패", repr(e))

    cutoff = None
    # 당일(미국 동부) 나온 뉴스·공시만 본다.
    _et_now = datetime.now(ZoneInfo("America/New_York"))
    cutoff = _et_now.replace(hour=0, minute=0, second=0, microsecond=0).astimezone(timezone.utc)
    total = sent_count = 0
    stop = False

    def dispatch(ticker, build_message, buttons, dedupe_key, title="",
                 count_alert=True, allow_over_cap=False):
        """번호를 붙여 발송한다. 실패하면 번호·기록을 확정하지 않는다.

        count_alert=False인 상세 후속 메시지는 번호와 실행당 상한을
        소비하지 않는다.
        """
        nonlocal counter, sent_count, stop
        if dedupe_key in sent:
            return True
        if count_alert and not allow_over_cap and sent_count >= MAX_ALERTS_PER_RUN:
            log("알림 상한 도달", f"이번 실행 {MAX_ALERTS_PER_RUN}건, 나머지는 다음 실행에서 발송")
            stop = True
            return False
        number = counter + 1 if count_alert else counter
        try:
            message = build_message(number)
        except Exception as e:
            log("알림 작성 실패", ticker, title[:120], repr(e))
            return False
        if dry_run:
            log("DRY-RUN 알림 예정", f"#{number}", ticker, title[:120])
            print(message)
            print("-" * 60, flush=True)
            if count_alert:
                counter = number
                sent_count += 1
            sent[dedupe_key] = "dry-run"
            return True
        try:
            send_telegram(message, buttons)
        except Exception as e:
            log("텔레그램 전송 실패", ticker, title[:120], repr(e))
            return False
        if count_alert:
            counter = number
            sent_count += 1
        sent[dedupe_key] = datetime.now(timezone.utc).isoformat()
        persist()
        log("알림 발송" if count_alert else "상세 알림 발송",
            f"#{counter}", ticker, title[:120])
        time.sleep(0.4)
        return True

    def buttons_for(ticker, link=""):
        buttons = [{"text": "📱 토스에서 종목 보기", "url": toss_stock_url(ticker)}]
        if link:
            buttons.append({"text": "📰 원문 보기", "url": link})
        return buttons

    def allowed_market(ticker, title=""):
        """거래소·증권종류·가격 필터를 통과하면 (market, exchange, company)를 준다."""
        info = by_ticker.get(ticker, {})
        exchange = info.get("exchange", "")
        if exchange.lower() not in ALLOWED_EXCHANGES:
            log("거래소 제외", ticker, exchange or "거래소 확인 불가", title[:100])
            return None
        if re.search(r"\b(warrants?|units?|rights?|preferred|depositary|notes?|debentures?)\b",
                     info.get("name", ""), re.I):
            log("증권종류 제외", ticker, info.get("name", "")[:80])
            return None
        market = get_alpaca_info(ticker)
        if not is_price_allowed(market.get("price")):
            log("가격 범위 제외", ticker, market["price"],
                f"${MIN_PRICE:.2f} 이상 ${MAX_PRICE:.2f} 미만 아님", title[:100])
            return None
        return market, exchange, info.get("name", "")

    # ---- 보도자료 + SEC 8-K/6-K 강한 촉매 ----
    # 피드는 병렬 수집하고, 제목·요약만으로 강한 촉매가 확정되는 항목부터
    # 최신순으로 처리해 새 뉴스가 먼저 나가게 한다.
    entries = []
    funnel = _new_funnel()
    for (feed_url, source, _limit), items, error in fetch_feeds_parallel(
            PRESS_RELEASE_FEEDS + SEC_CATALYST_FEEDS):
        if error is not None:
            log("수집 실패", source, feed_url, repr(error))
            funnel["source_latest"].setdefault(source, None)
            continue
        if source != "GlobeNewswire":
            log("수집 완료", source, len(items), "건")
        stamps = [item.get("published_dt") for item in items
                  if item.get("published_dt")]
        if stamps:
            newest = max(stamps)
            prev = funnel["source_latest"].get(source)
            if prev is None or newest > prev:
                funnel["source_latest"][source] = newest
        else:
            funnel["source_latest"].setdefault(source, None)
        entries.extend((source, item) for item in items)
    entries = sort_catalyst_entries(entries, by_ticker, by_cik, seen_ids=set(seen))
    # 이미 본 항목·재시도 대기 항목은 루프 전에 분리해 빠르게 건너뛴다.
    # entries 원본은 교차 확인(cross_sources)용으로 그대로 유지한다.
    pending_entries, _seen_skip, _retry_waiting = _partition_pending_entries(
        entries, set(seen), body_retry, datetime.now(timezone.utc))
    funnel["checked"] += len(entries)
    funnel["seen_skip"] += _seen_skip
    funnel["body_retry_waiting"] += _retry_waiting
    total += len(entries)

    def hold_for_body_retry(item_id, source, item):
        """원문 실패로 판정이 안 선 항목을 확정하지 않고 재시도를 예약한다.

        예약했으면 True( seen에 넣지 않음), 재시도를 다 썼으면 False.
        """
        now = datetime.now(timezone.utc)
        if item_id not in body_retry and len(body_retry) >= BODY_RETRY_QUEUE_MAX:
            funnel["body_retry_give_up"] += 1
            log("원문 실패 재시도 포기", source,
                f"재시도 대기 상한 {BODY_RETRY_QUEUE_MAX}건 도달",
                item["title"][:120])
            return False
        circuit_open = bool(item.get("_body_circuit_open"))
        new_state, scheduled = _body_retry_schedule(
            body_retry.get(item_id), now,
            count_attempt=not circuit_open,
            retry_at=item.get("_body_circuit_until") if circuit_open else None)
        if not scheduled:
            body_retry.pop(item_id, None)
            funnel["body_retry_give_up"] += 1
            log("원문 실패 재시도 포기", source,
                f"{BODY_RETRY_MAX}회 재시도 후에도 원문을 못 읽어 확정",
                item["title"][:120])
            return False
        body_retry[item_id] = new_state
        funnel["body_retry_scheduled"] += 1
        if circuit_open:
            funnel["body_circuit_held"] += 1
            log("원문 서킷 보류", source,
                f"시도 없이 보류, 재시도 횟수 유지 "
                f"({new_state['attempts']}/{BODY_RETRY_MAX}), "
                f"서킷 풀리면 다시 봄",
                item["title"][:120])
        else:
            log("원문 실패 보류", source,
                f"재시도 {new_state['attempts']}/{BODY_RETRY_MAX} 예약, "
                f"{BODY_RETRY_INTERVAL_MIN}분 뒤 다시 봄",
                item["title"][:120])
        return True

    for source, item in pending_entries:
        maybe_poll_commands()
        if stop:
            break
        item_id = str(item.get("id") or item.get("link") or item.get("title"))
        if not item_id or item_id in seen:
            continue
        hkey = headline_key(item.get("title", ""))
        published_dt = item.get("published_dt")
        # 날짜 가드: 접수/발표 시각을 확인할 수 없거나 당일(ET)이 아니면
        # 강한 촉매로 올리지 않는다. 피드 타임스탬프가 미래여도 제외한다.
        if not published_dt or (cutoff and published_dt < cutoff) or \
                published_dt > datetime.now(timezone.utc) + timedelta(hours=1):
            funnel["old_skip"] += 1
            log("날짜 제외", source,
                published_dt.isoformat() if published_dt else "시각 미확인",
                item["title"][:120])
            body_retry.pop(item_id, None)
            seen[item_id] = datetime.now(timezone.utc).isoformat()
            continue
        retry_action, _retry_info = _body_retry_next(
            body_retry.get(item_id), datetime.now(timezone.utc))
        if retry_action == "wait":
            # 루프 전 분리에서 이미 셌으므로 여기서는 건너뛰기만 한다.
            continue
        funnel["new_items"] += 1
        if published_dt:
            age_min = (datetime.now(timezone.utc) - published_dt).total_seconds() / 60
            if age_min <= 5:
                funnel["age_5m"] += 1
            elif age_min <= 30:
                funnel["age_30m"] += 1
            else:
                funnel["age_old"] += 1
        else:
            funnel["age_unknown"] += 1
        full_text = enrich_item(item, by_ticker, by_cik)
        if _sec_body_stale(item, full_text):
            funnel["old_skip"] += 1
            log("날짜 제외", source, "SEC 본문 날짜가 옛날", item["title"][:120])
            body_retry.pop(item_id, None)
            seen[item_id] = datetime.now(timezone.utc).isoformat()
            continue
        all_matches = detect_catalysts(catalyst_text(item, full_text))
        matches = strong_matches(all_matches) if STRONG_ONLY else all_matches
        if matches and STRONG_ONLY:
            # 원문 검증 게이트: 본문·발표일시·근거 문장이 확인될 때만 알린다.
            gate_tickers = find_tickers(
                full_text, by_ticker, by_cik, item.get("cik", ""))
            gate_ticker = gate_tickers[0] if gate_tickers else ""
            gate_company = (item.get("company")
                            or by_ticker.get(gate_ticker, {}).get("name", ""))
            verified_ok, verify_reason, verified_matches = \
                verify_strong_catalyst(item, gate_company, gate_ticker)
            if not verified_ok:
                funnel["verify_excluded"] += 1
                _funnel_example(
                    funnel, "strong_excluded_examples",
                    f"{gate_ticker or '티커 미확인'} · {matches[0]['label']} · "
                    f"원문 검증 제외({verify_reason})")
                log("원문 검증 제외", source, verify_reason,
                    item["title"][:120])
                if item.get("_body_fetch_failed") and hold_for_body_retry(
                        item_id, source, item):
                    continue
                body_retry.pop(item_id, None)
                seen[item_id] = datetime.now(timezone.utc).isoformat()
                continue
            matches = verified_matches
        if not matches:
            funnel["no_strong"] += 1
            general = ", ".join(m["label"] for m in all_matches[:3])
            if all_matches:
                funnel["general_only"] += 1
                ex_tickers = find_tickers(
                    full_text, by_ticker, by_cik, item.get("cik", ""))
                _funnel_example(
                    funnel, "general_only_examples",
                    f"{ex_tickers[0] if ex_tickers else '티커 미확인'} · "
                    f"{general} · {source} · {item['title'][:80]}")
            if item.get("_body_fetch_failed") and hold_for_body_retry(
                    item_id, source, item):
                # 원문을 못 읽은 상태라 '강한 촉매 없음'으로 확정하지 않는다.
                continue
            log("강한 촉매 없음", source, general or "감지 없음", item["title"][:120])
            body_retry.pop(item_id, None)
            seen[item_id] = datetime.now(timezone.utc).isoformat()
            continue
        tickers = find_tickers(full_text, by_ticker, by_cik, item.get("cik", ""))
        if not tickers:
            funnel["no_ticker"] += 1
            if item.get("_body_fetch_failed") and hold_for_body_retry(
                    item_id, source, item):
                continue
            log("티커 확인 불가", source, item["title"][:120])
            body_retry.pop(item_id, None)
            seen[item_id] = datetime.now(timezone.utc).isoformat()
            continue
        body_retry.pop(item_id, None)
        item_fully_processed = True
        for ticker in tickers:
            info = by_ticker.get(ticker, {})
            exchange = info.get("exchange", "") or infer_exchange_from_text(ticker, full_text)
            if exchange.lower() not in ALLOWED_EXCHANGES:
                funnel["exchange_excluded"] += 1
                _funnel_example(
                    funnel, "strong_excluded_examples",
                    f"{ticker} · {matches[0]['label']} · 거래소 제외"
                    f"({exchange or '거래소 확인 불가'})")
                log("거래소 제외", ticker, exchange or "거래소 확인 불가", item["title"][:100])
                continue
            if re.search(r"\b(warrants?|units?|rights?|preferred|depositary|notes?|debentures?)\b",
                         info.get("name", ""), re.I):
                funnel["security_excluded"] += 1
                _funnel_example(
                    funnel, "strong_excluded_examples",
                    f"{ticker} · {matches[0]['label']} · 증권종류 제외")
                log("증권종류 제외", ticker, info.get("name", "")[:80])
                continue
            dedupe_key = f"{item_id}|{ticker}"
            headline_dedupe = f"headline|{hkey}|{ticker}" if hkey else ""
            if dedupe_key in sent and dedupe_key + "|detail" in sent:
                funnel["duplicate_skip"] += 1
                continue
            if headline_dedupe and headline_dedupe in sent and dedupe_key not in sent:
                # 다른 와이어로 이미 알린 같은 헤드라인이다.
                funnel["duplicate_skip"] += 1
                continue
            company = item.get("company") or info.get("name", "")
            already_fast = dedupe_key in sent
            market = get_alpaca_info(ticker, fast=True)
            if not already_fast and not is_price_allowed(market.get("price")):
                funnel["price_excluded"] += 1
                _funnel_example(
                    funnel, "strong_excluded_examples",
                    f"{ticker} · {matches[0]['label']} · 가격 범위 제외"
                    f"(${market.get('price')})")
                log("가격 범위 제외", ticker, market["price"],
                    f"${MIN_PRICE:.2f} 이상 ${MAX_PRICE:.2f} 미만 아님", item["title"][:100])
                continue
            cross = cross_sources(item, ticker, entries, by_ticker, by_cik)

            def detail_builder(t=ticker, c=company, ex=exchange,
                               ck=info.get("cik", ""), fast_market=market,
                               cross=cross):
                # 상세 단계에서만 전체 시세·공매도·본문·과거 공시를 조회한다.
                # 상세도 원문 검증을 통과한 본문·촉매만 쓴다.
                detail_text = full_text
                detail_matches = matches
                full_market = get_alpaca_info(t)
                if full_market.get("price") is None:
                    full_market["price"] = fast_market.get("price")
                if full_market.get("change_pct") is None:
                    full_market["change_pct"] = fast_market.get("change_pct")
                full_market["short"] = get_short_interest(t)
                detail_cross = list(cross or [])
                for label in yahoo_cross_check(t, item):
                    if label not in detail_cross:
                        detail_cross.append(label)
                return format_alert(
                    0, t, c, item, detail_matches, {}, full_market, ex,
                    detail_text, cik=ck, detail=True, cross=detail_cross)

            was_sent_before = dedupe_key in sent
            ok = send_two_stage_alert(
                dispatch, ticker,
                lambda number, t=ticker, c=company, m=market, ex=exchange,
                       cross=cross: format_fast_alert(
                           number, t, c, item, matches, m, ex, full_text,
                           cross=cross),
                detail_builder,
                buttons_for(ticker, item.get("link", "")),
                dedupe_key, headline_dedupe, sent, item["title"],
            )
            if dedupe_key in sent and not was_sent_before:
                funnel["alerts_sent"] += 1
            if dedupe_key in sent:
                watchlist[ticker] = {
                    "company": company, "exchange": exchange,
                    "added_at": datetime.now(timezone.utc).isoformat(),
                    "source": source, "title": item["title"], "link": item["link"],
                    "catalysts": [m["label"] for m in matches],
                }
                if not dry_run:
                    persist()
            if not ok:
                item_fully_processed = False
                if stop:
                    break
                continue
        if item_fully_processed and not dry_run:
            seen[item_id] = datetime.now(timezone.utc).isoformat()
            persist()

    for funnel_line in _funnel_log_lines(funnel):
        log("제외 사유 집계", funnel_line)

    maybe_poll_commands()
    # ---- 내부자 공개시장 매수(Form 4) ----
    if not stop:
        try:
            form4_items = fetch_feed_items(SEC_FORM4_ATOM, "SEC 공시 (Form 4)", limit=100)
            log("수집 완료", "SEC Form 4", len(form4_items), "건")
        except Exception as e:
            log("수집 실패", "SEC Form 4", repr(e))
            form4_items = []
        for item in form4_items:
            if stop:
                break
            total += 1
            item_id = "form4|" + str(item.get("id") or item.get("link") or item.get("title"))
            if item_id in seen:
                continue
            if cutoff and item.get("published_dt") and item["published_dt"] < cutoff:
                seen[item_id] = datetime.now(timezone.utc).isoformat()
                continue
            try:
                buy = fetch_form4(item)
            except Exception as e:
                log("수집 실패", "Form 4 본문", item.get("link", ""), repr(e))
                continue
            if not buy:
                seen[item_id] = datetime.now(timezone.utc).isoformat()
                continue
            ticker = buy["ticker"]
            if ticker not in by_ticker:
                seen[item_id] = datetime.now(timezone.utc).isoformat()
                continue
            checked = allowed_market(ticker, item["title"])
            if not checked:
                seen[item_id] = datetime.now(timezone.utc).isoformat()
                continue
            market, exchange, _ = checked
            ok = dispatch(
                ticker,
                lambda number, b=buy, m=market, ex=exchange:
                    format_insider_alert(number, b, item, m, ex),
                buttons_for(ticker, item.get("link", "")),
                f"{item_id}|{ticker}", item["title"],
            )
            if ok and not dry_run:
                seen[item_id] = datetime.now(timezone.utc).isoformat()
                persist()

    maybe_poll_commands()
    # ---- 신규 대주주(SC 13D, 수정본 제외) ----
    if not stop:
        try:
            d13_items = fetch_feed_items(SEC_13D_ATOM, "SEC 공시 (SC 13D)", limit=100)
            log("수집 완료", "SEC SC 13D", len(d13_items), "건")
        except Exception as e:
            log("수집 실패", "SEC SC 13D", repr(e))
            d13_items = []
        for item in d13_items:
            if stop:
                break
            total += 1
            item_id = "13d|" + str(item.get("id") or item.get("link") or item.get("title"))
            if item_id in seen:
                continue
            if item.get("form") == "SC 13D/A" or re.search(r"SC 13D/A", item.get("title", ""), re.I):
                seen[item_id] = datetime.now(timezone.utc).isoformat()
                continue
            if cutoff and item.get("published_dt") and item["published_dt"] < cutoff:
                seen[item_id] = datetime.now(timezone.utc).isoformat()
                continue
            tickers = find_tickers(item["title"] + "\n" + item["description"],
                                   by_ticker, by_cik, item.get("cik", ""))
            if not tickers:
                seen[item_id] = datetime.now(timezone.utc).isoformat()
                continue
            ticker = tickers[0]
            checked = allowed_market(ticker, item["title"])
            if not checked:
                seen[item_id] = datetime.now(timezone.utc).isoformat()
                continue
            market, exchange, company = checked
            try:
                body = fetch_sec_filing_body(item)
            except Exception as e:
                log("수집 실패", "SC 13D 본문", item.get("link", ""), repr(e))
                body = ""
            percent = parse_13d_percent(body)
            company = item.get("company") or company
            ok = dispatch(
                ticker,
                lambda number, t=ticker, c=company, pc=percent, m=market, ex=exchange:
                    format_13d_alert(number, t, c, pc, item, m, ex),
                buttons_for(ticker, item.get("link", "")),
                f"{item_id}|{ticker}", item["title"],
            )
            if ok and not dry_run:
                seen[item_id] = datetime.now(timezone.utc).isoformat()
                persist()

    maybe_poll_commands()
    # ---- 거래정지·재개 ----
    if not stop:
        try:
            halt_events = parse_trade_halts(fetch_text(NASDAQ_HALTS_RSS, timeout=20, retries=2))
            log("수집 완료", "거래정지·재개", len(halt_events), "건")
        except Exception as e:
            log("수집 실패", "거래정지 RSS", repr(e))
            halt_events = []
        for event in halt_events:
            if stop:
                break
            total += 1
            ticker = event["symbol"]
            if ticker not in by_ticker:
                continue
            key = f"{ticker}|{event['reason']}|{event['halt_dt'].isoformat()}"
            state = halt_state.setdefault(key, {})
            halt_old = bool(cutoff and event["halt_dt"] < cutoff)
            resume_old = bool(event.get("resume_dt") and cutoff and event["resume_dt"] < cutoff)
            if halt_old and not state.get("halt_sent"):
                state["halt_sent"] = "skipped-old"
            if resume_old and not state.get("resume_sent"):
                state["resume_sent"] = "skipped-old"
            need_halt = not state.get("halt_sent")
            need_resume = bool(event.get("resume_dt")) and not state.get("resume_sent")
            if not need_halt and not need_resume:
                continue
            checked = allowed_market(ticker, f"거래정지 {ticker}")
            if not checked:
                state["halt_sent"] = state.get("halt_sent") or "skipped-filter"
                if event.get("resume_dt"):
                    state["resume_sent"] = state.get("resume_sent") or "skipped-filter"
                if not dry_run:
                    persist()
                continue
            market, exchange, company = checked
            if need_halt:
                ok = dispatch(
                    ticker,
                    lambda number, ev=event, c=company, m=market, ex=exchange:
                        format_halt_alert(number, ev, c, m, ex, resumed=False),
                    buttons_for(ticker, event.get("link", "")),
                    f"halt|{key}", f"거래정지 {ticker}",
                )
                if ok:
                    state["halt_sent"] = datetime.now(timezone.utc).isoformat()
                    if not dry_run:
                        persist()
            if need_resume and not stop:
                ok = dispatch(
                    ticker,
                    lambda number, ev=event, c=company, m=market, ex=exchange:
                        format_halt_alert(number, ev, c, m, ex, resumed=True),
                    buttons_for(ticker, event.get("link", "")),
                    f"resume|{key}", f"거래 재개 {ticker}",
                )
                if ok:
                    state["resume_sent"] = datetime.now(timezone.utc).isoformat()
                    if not dry_run:
                        persist()

    maybe_poll_commands()
    # ---- 예정 촉매 아침 요약(한국시간 8시 이후 하루 1회) ----
    if not stop:
        now_kst = datetime.now(ZoneInfo("Asia/Seoul"))
        today_key = now_kst.strftime("%Y-%m-%d")
        if now_kst.hour >= 8 and alerts.get("scheduled_summary_date") != today_key:
            try:
                events = fetch_scheduled_events(by_ticker)
                chosen = []
                for event in events[:SCHEDULED_PRICE_LOOKUP_LIMIT]:
                    market = get_alpaca_info(event["ticker"])
                    if not is_price_allowed(market.get("price")):
                        continue
                    event["price"] = market.get("price")
                    chosen.append(event)
                    if len(chosen) >= 20:
                        break
                if chosen:
                    ok = dispatch(
                        "예정 촉매",
                        lambda number, ev=chosen: format_scheduled_summary(number, ev),
                        [{"text": "📰 일정 출처 pdufa.bio", "url": "https://www.pdufa.bio"}],
                        f"scheduled|{today_key}", "예정 촉매 아침 요약",
                    )
                    if ok and not dry_run:
                        alerts["scheduled_summary_date"] = today_key
                        persist()
                elif not dry_run:
                    alerts["scheduled_summary_date"] = today_key
                    persist()
                    log("예정 촉매", "앞으로 7일 내 조건에 맞는 일정 없음")
            except Exception as e:
                log("수집 실패", "예정 촉매 일정", repr(e))

    if not dry_run:
        persist()
    log("실행 완료", f"확인 {total}건", f"알림 {sent_count}건", f"누적 번호 #{counter}")
    return 0


def run(dry_run=False, watch=False):
    if not watch:
        return run_once(dry_run=dry_run)
    deadline = time.monotonic() + max(WATCH_SECONDS, 0)
    result = 0
    by_ticker = by_cik = None
    while True:
        result = run_once(dry_run=dry_run)
        remaining = deadline - time.monotonic()
        if remaining <= 0:
            break
        # 다음 수집까지 기다리는 동안에도 15초마다 텔레그램 명령을 확인해
        # 0827 답장이 대기 시간만큼 늦어지지 않게 한다.
        wait_until = time.monotonic() + min(
            max(WATCH_INTERVAL_SECONDS, 5), remaining)
        while time.monotonic() < wait_until:
            time.sleep(min(15, max(wait_until - time.monotonic(), 0)))
            if time.monotonic() >= wait_until:
                break
            try:
                if by_ticker is None:
                    by_ticker, by_cik = load_sec_tickers()
                if by_ticker:
                    alerts = load_json(ALERTS_FILE, {})
                    if isinstance(alerts, dict):
                        before_offset = alerts.get("telegram_offset")
                        handled = process_telegram_commands(
                            alerts, by_ticker, by_cik, dry_run=dry_run)
                        if handled:
                            log("텔레그램 명령", f"{handled}건 답장 (대기 중)")
                        if not dry_run and (
                                handled or alerts.get("telegram_offset")
                                != before_offset):
                            save_json(ALERTS_FILE, alerts)
            except Exception as e:
                log("텔레그램 명령 처리 실패", repr(e))
    return result



def self_test():
    global _FX_FETCH_ENABLED
    _FX_FETCH_ENABLED = False  # 자체 테스트에서는 실제 환율 API를 부르지 않는다.
    # 한글 종목명 표기: 사전 / 음차 / 폴백
    assert _display_name("GAIA", "Gaia, Inc.") == "가이아(GAIA)"
    assert _display_name("NTZ", "Natuzzi S.p.A.") == "나투치(NTZ)"
    assert _display_name("EDTK", "Skillful Craftsman Education Technology Ltd") == \
        "스킬풀 크래프트맨 에듀케이션 테크놀로지(EDTK)"
    assert _display_name("INTS", "Intensity Therapeutics, Inc.") == \
        "인텐시티 테라퓨틱스(INTS)"
    assert _display_name("CRWS", "Crown Crafts, Inc.") == "크라운 크래프츠(CRWS)"
    _trans = _display_name("NVTA", "Nova Therapeutics, Inc.")
    assert _trans.endswith("(NVTA)") and "테라퓨틱스" in _trans, _trans
    assert _display_name("ABCD", "") == "ABCD"
    assert _display_name("EFGH", "XQZ 123 Holdings") == "XQZ 123 Holdings(EFGH)"
    assert _display_name("ZZZZ", "ZZZZ") == "ZZZZ"

    # gzip 해제
    assert decode_bytes(gzip.compress("임상 결과".encode())) == "임상 결과"

    # SEC 거래소 파일 형식과 CIK 매핑
    by_ticker, by_cik = parse_sec_tickers({
        "fields": ["cik", "name", "ticker", "exchange"],
        "data": [
            [1234567, "ABCD Therapeutics Inc", "ABCD", "Nasdaq"],
            [1234567, "ABCD Therapeutics Inc", "ABCDW", "Nasdaq"],
            [7654321, "OTC Example Inc", "OTCX", "OTC"],
        ],
    })
    assert find_tickers("8-K filing", by_ticker, by_cik, "1234567") == ["ABCD"]
    # CIK에 상장 티커가 없으면 본문 속 다른 티커를 잡지 않는다.
    assert find_tickers("8-K filing mentioning (NYSE: R)", by_ticker, by_cik, "1412502") == []
    assert find_tickers("ABCD Announces Results (NASDAQ: ABCD)", by_ticker, by_cik) == ["ABCD"]

    # 강한 촉매만 통과하고 일반 촉매는 통과하지 않는다.
    general = detect_catalysts(
        "The company announced a strategic partnership and a Phase 3 trial update."
    )
    assert not strong_matches(general)
    text = (
        "The Phase 2 trial met its primary endpoint. "
        "The company issued warrants to purchase 2,000,000 shares of common stock "
        "at an exercise price of $1.50 per share. "
        "The company also issued convertible notes in the aggregate principal amount "
        "of $5,000,000 with an initial conversion price of $1.10 per share. "
        "There were 20,000,000 shares of common stock outstanding."
    )
    matches = detect_catalysts(text)
    assert "주요 평가지표 달성" in {m["label"] for m in strong_matches(matches)}
    risk_lines = build_risk_lines(text, current_price=1.00)
    joined = "\n".join(risk_lines)
    assert "2,000,000주" in joined and "행사가 $1.50" in joined
    assert "현재가보다 50.0% 높음" in joined
    assert "전환가 $1.10" in joined and "4,545,455주" in joined
    assert "발행주식 20,000,000주 대비" in joined

    # PLBY 사례: non-exclusive, 법률 정의, 동사 warrants, no default는 오탐이면 안 된다.
    plby_text = (
        '"Miami JV IP Transactions" means the non-exclusive license of the Licensed IP '
        '(as defined in the Miami JV License Agreement). '
        'Each of the Credit Parties hereby represents and warrants that: '
        '"Series B Stock" means the shares of Series B Convertible Preferred Stock '
        '(as defined in the Series B Exchange Agreement). '
        'No Default or Event of Default has occurred and is continuing.'
    )
    assert not strong_matches(detect_catalysts(plby_text))
    assert build_risk_lines(plby_text, current_price=0.6921) == []

    # 문맥 오탐: 소개문구 Fast Track(ACIU), 옛 합병 설명(ANNA),
    # 다른 회사 거래 재개 계획(LGHL/Skyfame)은 강한 촉매가 아니다.
    aciu_text = (
        "AC Immune Announces Appointment of Chief Scientific Officer. "
        "The company appointed a new executive effective January 1.\n"
        "About AC Immune\n"
        "AC Immune is a clinical-stage biopharmaceutical company. "
        "Its lead program received Fast Track designation from the FDA "
        "and has orphan drug designation for another indication."
    )
    assert not strong_matches(detect_catalysts(aciu_text)), \
        detect_catalysts(aciu_text)
    anna_text = (
        "As previously announced, on March 3, 2025, the company entered "
        "into a definitive merger agreement with Example Corp. "
        "The background section describes the previously disclosed "
        "business combination agreement."
    )
    assert not strong_matches(detect_catalysts(anna_text)), \
        detect_catalysts(anna_text)
    lghl_text = (
        "Lion Wealth entered into a restructuring agreement in connection "
        "to a proposed restructuring of Skyfame to enable resumption of "
        "trading of Skyfame's shares on the Hong Kong Stock Exchange. "
        "The company issued a press release announcing progress on "
        "resumption. There can be no assurance that trading in Skyfame's "
        "shares will resume, and trading remains suspended."
    )
    assert not strong_matches(detect_catalysts(lghl_text)), \
        detect_catalysts(lghl_text)
    assert not strong_matches(detect_catalysts(
        "There is no assurance that trading will resume."))
    # 진짜 당일 확정 발표는 통과해야 한다.
    for sample, label in [
        ("The FDA approved the company's drug for commercial sale.",
         "FDA 승인·허가"),
        ("The company announced it received Fast Track designation "
         "from the FDA today.", "Fast Track 지정"),
        ("The company entered into a definitive merger agreement "
         "to acquire Example Corp.", "인수·합병 확정 발표"),
        ("Trading in its common stock has resumed on Nasdaq.",
         "거래 재개"),
        ("The company entered into a definitive merger agreement, "
         "subject to closing conditions.", "인수·합병 확정 발표"),
    ]:
        labels = {m["label"] for m in strong_matches(detect_catalysts(sample))}
        assert label in labels, (sample, labels)
    # 전환사채 교환은 해소가 아니고 새 원금·하한을 표시한다(LGHL형).
    lghl_conv = (
        "All outstanding obligations under the Original Debentures with "
        "aggregate original principal of $24,400,000 were exchanged for "
        "a new senior secured convertible debenture in the aggregate "
        "original principal amount of $16,777,500. The new debenture is "
        "convertible at a conversion price equal to the lower of $7.30 "
        "per ADS and a floor price of $0.152 per ADS, due December 11, 2029."
    )
    joined_conv = "\n".join(build_risk_lines(lghl_conv, current_price=0.6647))
    assert "해소됨" not in joined_conv and "교환됨" in joined_conv, joined_conv
    assert "$16.78M" in joined_conv and "전환가 하한 $0.152" in joined_conv, \
        joined_conv
    # RVOL 이상 표시
    assert "0.01x 미만" in _rvol_text(0.0006, 1911)
    assert "데이터 부족" in _rvol_text(None)
    assert _rvol_text(5.0, 3_000_000) == "RVOL 5.00x"

    # 가격 필터: $3.00도 제외한다.
    assert is_price_allowed(0.10)
    assert is_price_allowed(2.9999)
    assert not is_price_allowed(3.00)
    assert not is_price_allowed(269.20)
    assert is_price_allowed(None)

    # 짧은 알림 형식
    item = {
        "title": "ABCD Announces Positive Phase 2 Results",
        "source": "SEC 공시 (8-K)",
        "published": "",
        "published_dt": datetime(2026, 12, 18, 17, 19, tzinfo=ZoneInfo("America/New_York")),
        "link": "https://www.sec.gov/example",
    }
    message = format_alert(
        91, "ABCD", "ABCD Therapeutics Inc", item, matches, {},
        {"price": 1.00, "volume": 1_200_000, "avg_volume": 400_000,
         "ratio": 3.0, "note": ""},
        "Nasdaq", text,
    )
    assert "ALERT #91 · ABCD Therapeutics Inc(ABCD)" in message
    assert "발표 시각: 2026-12-19 07:19 한국시간" in message
    assert "미국 동부시간: 2026-12-18 17:19" in message
    assert "강한 촉매" in message and "워런트" in message
    assert "primary endpoint" not in message  # 영어 근거 문장을 그대로 보여주지 않는다.
    assert toss_stock_url("PLBY").endswith("/PLBY/order")

    # 헤드라인 중복 키: 와이어가 달라도 같은 제목은 하나로 묶인다.
    assert headline_key("ABCD Announces Positive Results!") == headline_key(
        "GlobeNewswire - ABCD announces positive results"
    )

    # GlobeNewswire: 전체 피드 7.5분·부분집합 30분 간격, 총 시간당 12회.
    # 직전 요청과 최소 2분 간격을 띄우고 반복 사이클은 캐시를 쓴다.
    gnw_xml = """<?xml version="1.0"?><rss><channel>
    <item><title>ABCD Announces Positive Results</title>
    <link>https://www.globenewswire.com/news-release/example</link>
    <guid>gnw-1</guid><pubDate>Sat, 19 Dec 2026 00:00:01 +0000</pubDate>
    <description>ABCD met its primary endpoint.</description></item>
    </channel></rss>"""
    gnw_now = datetime(2026, 12, 21, 3, 0, tzinfo=timezone.utc)
    gnw_calls = []

    def gnw_ok(url):
        gnw_calls.append(url)
        return gnw_xml

    _gnw_reset_runtime({}, persist=False)
    assert len(fetch_feed_items(
        GLOBENEWSWIRE_RSS, "GlobeNewswire", limit=100,
        fetch_func=gnw_ok, now=gnw_now)) == 1
    # 부분집합 피드는 직전 요청과 2분 간격이 지나야 시도한다.
    assert fetch_feed_items(
        GLOBENEWSWIRE_EARNINGS_RSS, "GlobeNewswire", limit=100,
        fetch_func=gnw_ok, now=gnw_now + timedelta(seconds=45)) == []
    assert len(gnw_calls) == 1
    assert len(fetch_feed_items(
        GLOBENEWSWIRE_EARNINGS_RSS, "GlobeNewswire", limit=100,
        fetch_func=gnw_ok, now=gnw_now + timedelta(minutes=2))) == 1
    assert len(fetch_feed_items(
        GLOBENEWSWIRE_MA_RSS, "GlobeNewswire", limit=100,
        fetch_func=gnw_ok, now=gnw_now + timedelta(minutes=4))) == 1
    assert len(gnw_calls) == 3
    # 같은 실행의 반복 사이클: 다시 요청하지 않는다.
    assert len(fetch_feed_items(
        GLOBENEWSWIRE_RSS, "GlobeNewswire", limit=100,
        fetch_func=gnw_ok, now=gnw_now + timedelta(minutes=5))) == 1
    assert len(gnw_calls) == 3
    gnw_state_after = dict(_gnw_state())

    # 실행을 넘나드는 피드별 간격: 전체 피드는 7.5분, 부분집합은 30분.
    _gnw_reset_runtime(gnw_state_after, persist=False)
    assert fetch_feed_items(
        GLOBENEWSWIRE_RSS, "GlobeNewswire",
        fetch_func=gnw_ok, now=gnw_now + timedelta(minutes=7)) == []
    assert len(gnw_calls) == 3
    _gnw_reset_runtime(gnw_state_after, persist=False)
    assert len(fetch_feed_items(
        GLOBENEWSWIRE_RSS, "GlobeNewswire",
        fetch_func=gnw_ok, now=gnw_now + timedelta(minutes=8))) == 1
    assert len(gnw_calls) == 4
    _gnw_reset_runtime(gnw_state_after, persist=False)
    assert fetch_feed_items(
        GLOBENEWSWIRE_EARNINGS_RSS, "GlobeNewswire",
        fetch_func=gnw_ok, now=gnw_now + timedelta(minutes=20)) == []
    _gnw_reset_runtime(gnw_state_after, persist=False)
    assert len(fetch_feed_items(
        GLOBENEWSWIRE_EARNINGS_RSS, "GlobeNewswire",
        fetch_func=gnw_ok, now=gnw_now + timedelta(minutes=33))) == 1

    # 다른 소스는 기존처럼 반복 수집한다.
    other_calls = []

    def other_ok(url):
        other_calls.append(url)
        return gnw_xml

    for _ in range(2):
        assert len(fetch_feed_items(
            PR_NEWSWIRE_RSS, "PR Newswire",
            fetch_func=other_ok, now=gnw_now)) == 1
    assert len(other_calls) == 2

    # 403: 짧게 재시도하지 않고 최소 1시간 쿨다운, 나머지 피드도 시도하지 않는다.
    def gnw_403(url):
        gnw_calls.append(url)
        raise urllib.error.HTTPError(url, 403, "Forbidden", {}, None)

    _gnw_reset_runtime({}, persist=False)
    before_403 = len(gnw_calls)
    assert fetch_feed_items(
        GLOBENEWSWIRE_RSS, "GlobeNewswire",
        fetch_func=gnw_403, now=gnw_now) == []
    assert len(gnw_calls) == before_403 + 1
    blocked_state = dict(_gnw_state())
    assert blocked_state["consecutive_blocks"] == 1
    assert _gnw_parse_time(blocked_state["cooldown_until"]) == (
        gnw_now + timedelta(hours=1))
    assert fetch_feed_items(
        GLOBENEWSWIRE_EARNINGS_RSS, "GlobeNewswire",
        fetch_func=gnw_403, now=gnw_now + timedelta(seconds=5)) == []
    assert len(gnw_calls) == before_403 + 1
    # 쿨다운 중 새 실행도 스킵한다.
    _gnw_reset_runtime(blocked_state, persist=False)
    assert fetch_feed_items(
        GLOBENEWSWIRE_RSS, "GlobeNewswire",
        fetch_func=gnw_ok, now=gnw_now + timedelta(minutes=30)) == []
    assert len(gnw_calls) == before_403 + 1
    # 쿨다운 뒤 다시 403이면 쿨다운이 2시간으로 늘어난다.
    _gnw_reset_runtime(blocked_state, persist=False)
    assert fetch_feed_items(
        GLOBENEWSWIRE_RSS, "GlobeNewswire",
        fetch_func=gnw_403, now=gnw_now + timedelta(hours=1, minutes=1)) == []
    assert _gnw_state()["consecutive_blocks"] == 2
    assert _gnw_parse_time(_gnw_state()["cooldown_until"]) == (
        gnw_now + timedelta(hours=3, minutes=1))

    # 429 + Retry-After가 더 길면 그 값을 존중한다(초/날짜 형식 모두).
    def gnw_429(url):
        raise urllib.error.HTTPError(
            url, 429, "Too Many Requests", {"Retry-After": "7200"}, None)

    _gnw_reset_runtime({}, persist=False)
    assert fetch_feed_items(
        GLOBENEWSWIRE_RSS, "GlobeNewswire",
        fetch_func=gnw_429, now=gnw_now) == []
    assert _gnw_parse_time(_gnw_state()["cooldown_until"]) == (
        gnw_now + timedelta(hours=2))
    assert _gnw_retry_after_seconds(
        "Mon, 21 Dec 2026 05:00:00 GMT", gnw_now) == 7200
    assert _gnw_cooldown_seconds(1) == 3600
    assert _gnw_cooldown_seconds(2) == 7200
    assert _gnw_cooldown_seconds(10) == GNW_COOLDOWN_MAX_SECONDS

    # 상태 병합: 오래된 상태가 긴 쿨다운을 짧게 되돌리지 않는다.
    merged_gnw = _gnw_merge_state(
        {"cooldown_until": (gnw_now + timedelta(hours=2)).isoformat(),
         "consecutive_blocks": 2,
         "last_attempt_at": gnw_now.isoformat()},
        {"cooldown_until": (gnw_now + timedelta(hours=1)).isoformat(),
         "consecutive_blocks": 1,
         "last_attempt_at": (gnw_now - timedelta(minutes=5)).isoformat()},
    )
    assert _gnw_parse_time(merged_gnw["cooldown_until"]) == (
        gnw_now + timedelta(hours=2))
    assert merged_gnw["consecutive_blocks"] == 2

    # 실제 파일 저장 회귀: 요청 전 저장이 runtime dict를 교체하면
    # 403 쿨다운과 성공 시각이 파일에서 빠지던 버그를 막는다.
    global ALERTS_FILE
    _old_alerts_file = ALERTS_FILE
    try:
        with tempfile.TemporaryDirectory() as _td:
            ALERTS_FILE = os.path.join(_td, "alerts.json")
            save_json(ALERTS_FILE, {"globenewswire": {
                "cooldown_until": (gnw_now - timedelta(hours=4)).isoformat(),
                "consecutive_blocks": 1,
                "last_status": "http_403",
            }})
            _gnw_reset_runtime(load_json(ALERTS_FILE, {})["globenewswire"],
                               persist=True)
            assert fetch_feed_items(
                GLOBENEWSWIRE_RSS, "GlobeNewswire",
                fetch_func=gnw_403, now=gnw_now) == []
            _saved = load_json(ALERTS_FILE, {})["globenewswire"]
            assert _saved["consecutive_blocks"] == 2, _saved
            assert _gnw_parse_time(_saved["cooldown_until"]) == (
                gnw_now + timedelta(hours=2)), _saved
            # 쿨다운이 지난 뒤 성공하면 성공 시각도 파일에 남는다.
            _gnw_reset_runtime(_saved, persist=True)
            assert len(fetch_feed_items(
                GLOBENEWSWIRE_RSS, "GlobeNewswire",
                fetch_func=gnw_ok,
                now=gnw_now + timedelta(hours=2, minutes=8))) == 1
            _saved = load_json(ALERTS_FILE, {})["globenewswire"]
            assert _saved["consecutive_blocks"] == 0, _saved
            assert _gnw_parse_time(_saved["last_success_at"]) == (
                gnw_now + timedelta(hours=2, minutes=8)), _saved
    finally:
        ALERTS_FILE = _old_alerts_file
        _gnw_reset_runtime({}, persist=False)

    # GlobeNewswire는 강한 촉매 후보가 아니면 원문을 긁지 않는다.
    gnw_item = {
        "title": "ABCD Update", "description": "General update.",
        "link": "https://www.globenewswire.com/news-release/example",
        "source": "GlobeNewswire", "cik": "", "body": "",
    }
    enrich_item(gnw_item, by_ticker, by_cik)
    assert gnw_item["body"] == "" and not gnw_item["_body_fetch_failed"]
    _gnw_reset_runtime({}, persist=False)

    # ---- 원문 검증 게이트: 본문·발표일시·근거 문장 전부 확인 ----
    gate_now = datetime(2026, 12, 21, 15, 0, tzinfo=timezone.utc)  # 10:00 ET
    gate_body = (
        "ABCD Therapeutics (NASDAQ: ABCD) today announced that the FDA "
        "approved its lead drug for commercial sale. The approval covers "
        "adult patients, and the company expects to launch the product "
        "with an initial order of $12 million under a supply agreement. "
        "The company will provide additional details on its commercial "
        "plans in the coming weeks and thanks its clinical investigators.")
    def gate_item(**over):
        base = {
            "title": "ABCD Announces FDA Approval",
            "description": "FDA approved the drug.",
            "link": "https://example.com/abcd", "source": "PR Newswire",
            "cik": "", "company": "ABCD Therapeutics Inc",
            "published": "Mon, 21 Dec 2026 14:30:00 +0000",
            "published_dt": datetime(2026, 12, 21, 14, 30,
                                     tzinfo=timezone.utc),
            "body": gate_body, "_body_fetch_failed": False,
        }
        base.update(over)
        return base
    ok, reason, verified = verify_strong_catalyst(
        gate_item(), "ABCD Therapeutics Inc", "ABCD", now=gate_now)
    assert ok and verified and verified[0]["label"] == "FDA 승인·허가", reason
    # 본문 없음(제목·요약만) 제외
    ok, reason, _ = verify_strong_catalyst(
        gate_item(body=""), "ABCD Therapeutics Inc", "ABCD", now=gate_now)
    assert not ok and "본문 없음" in reason, reason
    # 본문 수집 실패 제외
    ok, reason, _ = verify_strong_catalyst(
        gate_item(_body_fetch_failed=True), "ABCD Therapeutics Inc",
        "ABCD", now=gate_now)
    assert not ok and "수집 실패" in reason, reason
    # 발표일시 파싱 실패 제외
    ok, reason, _ = verify_strong_catalyst(
        gate_item(published="not-a-date", published_dt=None),
        "ABCD Therapeutics Inc", "ABCD", now=gate_now)
    assert not ok and "파싱 실패" in reason, reason
    # 옛 날짜 제외
    ok, reason, _ = verify_strong_catalyst(
        gate_item(published_dt=datetime(2026, 12, 18, 14, 30,
                                        tzinfo=timezone.utc)),
        "ABCD Therapeutics Inc", "ABCD", now=gate_now)
    assert not ok and "당일이 아님" in reason, reason
    # 본문에 근거 문장이 없으면 제외(제목에만 촉매)
    ok, reason, _ = verify_strong_catalyst(
        gate_item(body=("The company provided a general corporate update "
                        "and discussed its business operations, facilities, "
                        "employees and plans for the coming year in detail "
                        "without announcing any regulatory decision today.")),
        "ABCD Therapeutics Inc", "ABCD", now=gate_now)
    assert not ok and "근거 문장 없음" in reason, reason
    # SEC 공시는 접수 시각 기준으로 표시
    sec_item = gate_item(source="SEC 공시 (8-K)", cik="1234567",
                         body="[EX-99.1]\n" + gate_body)
    ok, reason, verified = verify_strong_catalyst(
        sec_item, "ABCD Therapeutics Inc", "ABCD", now=gate_now)
    assert ok and sec_item["_time_source"] == "SEC 접수 시각", reason
    assert "SEC 접수 시각 기준" in "\n".join(_published_time_lines(sec_item))

    # ---- 속도 개선: 2단계 알림·병렬 수집·우선순위·교차 확인 ----
    fast_message = format_fast_alert(
        92, "ABCD", "ABCD Therapeutics Inc", item, matches,
        {"price": 1.00, "change_pct": 12.0}, "Nasdaq", text,
        cross=["Business Wire"])
    assert "ALERT #92 · ABCD Therapeutics Inc(ABCD) · 빠른 알림" in fast_message
    assert "교차 확인" in fast_message and "Business Wire" in fast_message
    assert "공매도 비율" not in fast_message
    assert "상세 분석은 바로 이어서" in fast_message
    detail_message = format_alert(
        0, "ABCD", "ABCD Therapeutics Inc", item, matches, {},
        {"price": 1.00, "volume": 1_200_000, "ratio": 3.0},
        "Nasdaq", text, detail=True, cross=["SEC 8-K 공시", "Yahoo Finance"])
    assert "ABCD Therapeutics Inc(ABCD) 상세 분석" in detail_message
    assert "SEC 8-K 공시, Yahoo Finance" in detail_message

    # 상세 실패 시 빠른 알림은 재발송하지 않고 상세만 재시도한다.
    two_sent = {}
    two_calls = []
    detail_failures = [1]

    def fake_dispatch(ticker, build, buttons, key, title="",
                      count_alert=True, allow_over_cap=False):
        two_calls.append(key)
        if key.endswith("|detail") and detail_failures[0]:
            detail_failures[0] -= 1
            return False
        build(1)
        two_sent[key] = "sent"
        return True

    assert not send_two_stage_alert(
        fake_dispatch, "ABCD", lambda n: "fast", lambda: "detail",
        [], "item1|ABCD", "headline|abcd results|ABCD", two_sent, "t")
    assert two_calls == ["item1|ABCD", "item1|ABCD|detail"]
    assert send_two_stage_alert(
        fake_dispatch, "ABCD", lambda n: "fast", lambda: "detail",
        [], "item1|ABCD", "headline|abcd results|ABCD", two_sent, "t")
    assert two_calls == ["item1|ABCD", "item1|ABCD|detail", "item1|ABCD|detail"]
    # 다른 와이어의 같은 헤드라인은 이미 알린 것으로 본다.
    assert send_two_stage_alert(
        fake_dispatch, "ABCD", lambda n: "fast", lambda: "detail",
        [], "item2|ABCD", "headline|abcd results|ABCD", two_sent, "t")

    # 제외 사유 퍼널: 카운터와 대표 사례 상한, 최신순/이미 본 항목 후순위.
    funnel = _new_funnel()
    funnel.update({"checked": 685, "seen_skip": 600, "old_skip": 10,
                   "new_items": 75, "no_strong": 70, "general_only": 25,
                   "no_ticker": 2, "exchange_excluded": 1,
                   "price_excluded": 2, "alerts_sent": 0,
                   "age_5m": 3, "age_30m": 12, "age_old": 60})
    funnel["source_latest"] = {
        "PR Newswire": datetime.now(timezone.utc) - timedelta(minutes=7),
        "GlobeNewswire": None,
    }
    for i in range(5):
        _funnel_example(funnel, "strong_excluded_examples",
                        f"T{i} · 촉매 · 가격 범위 제외($9.99)")
    assert len(funnel["strong_excluded_examples"]) == FUNNEL_EXAMPLE_CAP
    funnel_lines = _funnel_log_lines(funnel)
    assert "확인 685건" in funnel_lines[0]
    assert "이미 본 항목 600" in funnel_lines[0]
    assert "일반 촉매만 25" in funnel_lines[0]
    assert "Form 4·13D·거래정지 제외" in funnel_lines[0]
    assert any("새 항목 경과: 5분 이내 3" in line for line in funnel_lines)
    assert any("PR Newswire 최신" in line and "분 전" in line
               for line in funnel_lines)
    assert any("GlobeNewswire 항목 없음/스킵" in line for line in funnel_lines)
    assert sum("강한 촉매 제외 예:" in line for line in funnel_lines) == 3

    now_dt = datetime.now(timezone.utc)
    sort_entries = [
        ("PR Newswire", {"id": "seen-new", "title": "old seen",
                         "description": "", "published_dt": now_dt}),
        ("PR Newswire", {"id": "new-old", "title": "older new",
                         "description": "",
                         "published_dt": now_dt - timedelta(hours=2)}),
        ("PR Newswire", {"id": "new-new", "title": "newer new",
                         "description": "",
                         "published_dt": now_dt - timedelta(minutes=1)}),
    ]
    sorted_ids = [item["id"] for _src, item in sort_catalyst_entries(
        sort_entries, {}, {}, seen_ids={"seen-new"})]
    assert sorted_ids == ["new-new", "new-old", "seen-new"], sorted_ids

    # 병렬 수집: 결과 순서와 실패 구분이 순차 수집과 같다.
    _source_reset_runtime({}, persist=False)
    _gnw_reset_runtime({}, persist=False)
    parallel_feeds = [
        (PR_NEWSWIRE_RSS, "PR Newswire", 10),
        (BUSINESS_WIRE_RSS, "Business Wire", 10),
        (NEWSWIRE_RSS, "ACCESS Newswire", 10),
    ]

    def parallel_ok(url):
        return gnw_xml

    parallel_results = fetch_feeds_parallel(parallel_feeds,
                                           fetch_func=parallel_ok)
    assert [r[0][1] for r in parallel_results] == [
        "PR Newswire", "Business Wire", "ACCESS Newswire"]
    assert all(len(r[1]) == 1 and r[2] is None for r in parallel_results)

    def parallel_fail(url):
        if "businesswire" in url:
            raise RuntimeError("down")
        return gnw_xml

    parallel_results = fetch_feeds_parallel(parallel_feeds,
                                           fetch_func=parallel_fail)
    assert parallel_results[1][1] is None
    assert isinstance(parallel_results[1][2], RuntimeError)
    assert len(parallel_results[0][1]) == 1

    # 소스별 쿨다운: 막힌 소스만 쉬고 나머지는 계속 수집한다.
    _source_reset_runtime({}, persist=False)
    source_calls = []

    def source_403(url):
        source_calls.append(url)
        raise urllib.error.HTTPError(url, 403, "Forbidden", {}, None)

    assert fetch_feed_items(
        PR_NEWSWIRE_RSS, "PR Newswire",
        fetch_func=source_403, now=gnw_now) == []
    assert len(source_calls) == 1
    assert fetch_feed_items(
        PR_NEWSWIRE_RSS, "PR Newswire",
        fetch_func=parallel_ok, now=gnw_now + timedelta(minutes=5)) == []
    assert len(fetch_feed_items(
        BUSINESS_WIRE_RSS, "Business Wire",
        fetch_func=parallel_ok, now=gnw_now + timedelta(minutes=5))) == 1
    # 쿨다운 뒤 성공하면 자동으로 정상 복귀한다.
    assert len(fetch_feed_items(
        PR_NEWSWIRE_RSS, "PR Newswire",
        fetch_func=parallel_ok, now=gnw_now + timedelta(minutes=16))) == 1
    assert _source_state()["PR Newswire"]["consecutive_blocks"] == 0
    _source_reset_runtime({}, persist=False)

    # 처리 우선순위: 제목·요약으로 확정되는 강한 촉매 > SEC > 나머지, 그룹 내 최신순.
    sort_by_ticker = {"ABCD": {"name": "ABCD Therapeutics Inc",
                               "exchange": "Nasdaq", "cik": "1234567"}}
    sort_by_cik = {"1234567": ["ABCD"]}
    base_dt = datetime(2026, 12, 21, 12, 0, tzinfo=timezone.utc)
    sort_entries = [
        ("PR Newswire", {"title": "General market update",
                         "description": "Nothing special.",
                         "published_dt": base_dt + timedelta(minutes=30),
                         "cik": "", "source": "PR Newswire"}),
        ("SEC 공시 (8-K)", {"title": "8-K - ABCD Therapeutics Inc (0001234567)",
                            "description": "Item 8.01",
                            "published_dt": base_dt + timedelta(minutes=20),
                            "cik": "1234567", "source": "SEC 공시 (8-K)"}),
        ("Business Wire", {
            "title": "ABCD Therapeutics Announces Positive Phase 2 Results",
            "description": "(NASDAQ: ABCD) met its primary endpoint with "
                           "statistically significant results.",
            "published_dt": base_dt + timedelta(minutes=10),
            "cik": "", "source": "Business Wire"}),
        ("PR Newswire", {
            "title": "ABCD Therapeutics Announces Positive Phase 3 Results",
            "description": "(NASDAQ: ABCD) positive topline results.",
            "published_dt": base_dt + timedelta(minutes=5),
            "cik": "", "source": "PR Newswire"}),
    ]
    sorted_entries = sort_catalyst_entries(
        sort_entries, sort_by_ticker, sort_by_cik)
    assert [e[1]["title"][:12] for e in sorted_entries] == [
        "ABCD Therape", "ABCD Therape", "8-K - ABCD T", "General mark"]
    assert sorted_entries[0][0] == "Business Wire"  # 강한 촉매 그룹 최신순

    # 교차 확인: 같은 헤드라인의 다른 와이어와 가까운 시각의 SEC 공시.
    cross_item = sort_entries[2][1]
    cross_found = cross_sources(
        cross_item, "ABCD", sort_entries, sort_by_ticker, sort_by_cik)
    assert "SEC 8-K 공시" in cross_found
    same_headline_entries = sort_entries + [(
        "GlobeNewswire",
        {"title": cross_item["title"], "description": "",
         "published_dt": base_dt, "cik": "", "source": "GlobeNewswire"})]
    cross_found = cross_sources(
        cross_item, "ABCD", same_headline_entries,
        sort_by_ticker, sort_by_cik)
    assert cross_found[0] == "SEC 8-K 공시"
    assert "GlobeNewswire" in cross_found

    # Yahoo Finance 교차 확인: 후보 티커 헤드라인에서 같은 소식을 찾는다.
    _YAHOO_CACHE.clear()
    _source_reset_runtime({}, persist=False)
    yahoo_xml = """<?xml version="1.0"?><rss><channel>
    <item><title>ABCD Therapeutics Announces Positive Phase 2 Results</title>
    <link>https://finance.yahoo.com/news/example</link>
    <guid>yahoo-1</guid><pubDate>Mon, 21 Dec 2026 12:10:00 +0000</pubDate>
    <description>ABCD met its primary endpoint.</description></item>
    </channel></rss>"""
    yahoo_calls = []

    def yahoo_ok(url):
        yahoo_calls.append(url)
        return yahoo_xml

    assert yahoo_cross_check(
        "ABCD", cross_item, fetch_func=yahoo_ok, now=base_dt) == ["Yahoo Finance"]
    # 10분 캐시: 다시 요청하지 않는다.
    assert yahoo_cross_check(
        "ABCD", cross_item, fetch_func=yahoo_ok,
        now=base_dt + timedelta(minutes=5)) == ["Yahoo Finance"]
    assert len(yahoo_calls) == 1
    _YAHOO_CACHE.clear()
    _source_reset_runtime({}, persist=False)

    # 거래정지 RSS 픽스처
    halt_raw = """<?xml version="1.0"?><rss><channel>
    <item><title>ABCD halt</title><symbol>ABCD</symbol><reasonCode>T1</reasonCode>
    <haltDate>12/18/2026</haltDate><haltTime>15:30:00</haltTime>
    <resumptionDate>12/18/2026</resumptionDate><resumptionTradeTime>16:00:00</resumptionTradeTime>
    <link>https://www.nasdaqtrader.com/trader.aspx?id=tradehalts</link></item>
    <item><title>OTCX halt</title><symbol>OTCX</symbol><reasonCode>H10</reasonCode>
    <haltDate>12/18/2026</haltDate><haltTime>15:31:00</haltTime></item>
    <item><title>VOL halt</title><symbol>VOLX</symbol><reasonCode>LUDP</reasonCode>
    <haltDate>12/18/2026</haltDate><haltTime>15:32:00</haltTime></item>
    <item><title>VOL2 halt</title><symbol>VOLY</symbol><reasonCode>M</reasonCode>
    <haltDate>12/18/2026</haltDate><haltTime>15:33:00</haltTime></item>
    </channel></rss>"""
    halts = parse_trade_halts(halt_raw)
    # 변동성 정지(LUDP/M)는 제외하고 SEC 정지(H10)는 포함한다.
    assert {h["symbol"] for h in halts} == {"ABCD", "OTCX"}
    assert halts[0]["resume_dt"] is not None
    halt_message = format_halt_alert(92, halts[0], "ABCD Therapeutics Inc",
                                     {"price": 1.0, "change_pct": 12.3}, "Nasdaq")
    assert "거래정지" in halt_message and "뉴스 발표 대기" in halt_message

    # Form 4 공개시장 매수만 합산하고 옵션 부여는 제외한다.
    form4_raw = """<ownershipDocument>
    <issuer><issuerName>ABCD Therapeutics Inc</issuerName><issuerTradingSymbol>ABCD</issuerTradingSymbol></issuer>
    <reportingOwner><reportingOwnerId><rptOwnerName>Jane Doe</rptOwnerName></reportingOwnerId>
    <reportingOwnerRelationship><isOfficer>1</isOfficer><officerTitle>Chief Executive Officer</officerTitle>
    </reportingOwnerRelationship></reportingOwner>
    <nonDerivativeTable>
    <nonDerivativeTransaction><transactionDate><value>2026-12-18</value></transactionDate>
    <transactionCoding><transactionCode>P</transactionCode></transactionCoding>
    <transactionAmounts><transactionShares><value>50000</value></transactionShares>
    <transactionPricePerShare><value>1.20</value></transactionPricePerShare>
    <transactionAcquiredDisposedCode><value>A</value></transactionAcquiredDisposedCode>
    </transactionAmounts></nonDerivativeTransaction>
    <nonDerivativeTransaction><transactionCoding><transactionCode>A</transactionCode></transactionCoding>
    <transactionAmounts><transactionShares><value>100000</value></transactionShares>
    <transactionPricePerShare><value>0</value></transactionPricePerShare>
    <transactionAcquiredDisposedCode><value>A</value></transactionAcquiredDisposedCode>
    </transactionAmounts></nonDerivativeTransaction>
    </nonDerivativeTable></ownershipDocument>"""
    buy = parse_form4_xml(form4_raw)
    assert buy and buy["ticker"] == "ABCD" and buy["total"] == 60000
    insider_message = format_insider_alert(93, buy, item, {"price": 1.0, "change_pct": 2.0}, "Nasdaq")
    assert "내부자 공개시장 매수" in insider_message and "$60.0K" in insider_message

    # 13D 지분율
    assert parse_13d_percent("Percent of Class: 9.8%") == 9.8

    # 예정 일정: 날짜 확정(day) + 허용 거래소 + 7일 이내만
    scheduled = filter_scheduled_events({"data": [
        {"ticker": "ABCD", "company": "ABCD Therapeutics Inc", "date": "2026-12-21",
         "date_precision": "day", "name": "Drug X", "type": "pdufa", "url": "https://www.pdufa.bio/x"},
        {"ticker": "ABCD", "company": "ABCD Therapeutics Inc", "date": "2026-12-22",
         "date_precision": "month", "name": "Drug Y", "type": "readout"},
        {"ticker": "OTCX", "company": "OTC Example Inc", "date": "2026-12-21",
         "date_precision": "day", "name": "Drug Z", "type": "pdufa"},
    ]}, by_ticker, today=datetime(2026, 12, 19).date())
    assert len(scheduled) == 1 and scheduled[0]["ticker"] == "ABCD"
    scheduled[0]["price"] = 1.0
    summary = format_scheduled_summary(94, scheduled)
    assert "예정 촉매 아침 요약" in summary and "pdufa.bio" in summary
    assert "tossinvest.com/stocks/ABCD/order" in summary

    # 공매도 응답 파싱
    short = parse_short_interest_response({"latest": {
        "short_interest": 2000000, "days_to_cover": 4.5,
        "short_percent_shares_outstanding": 0.10,
        "settlement_date": "2026-12-15", "float_shares": 15000000,
    }})
    assert short["short_percent"] == 10.0 and short["days_to_cover"] == 4.5
    assert short["float_shares"] == 15000000

    # 핵심 숫자
    keys = extract_key_numbers(
        "The company was awarded a $25 million government contract. "
        "The trial enrolled 320 patients and revenue was $8 million."
    )
    assert any("계약·수주 규모 $25.00M" in key for key in keys)
    assert any("320명" in key for key in keys)
    # 상장폐지 전후 촉매: 회복·유예·재개·재상장은 강한 촉매, 폐지 통지 자체는 아님
    for sample, label in [
        ("The company regained compliance with the Nasdaq minimum bid price rule.", "상장유지 기준 회복"),
        ("Nasdaq granted an extension to regain compliance until June 30, 2027.", "상장폐지 유예·연장 승인"),
        ("Trading in the common stock will resume on Nasdaq tomorrow.", "거래 재개"),
        ("The company announced its uplisting to Nasdaq.", "재상장·상위 거래소 이전"),
        ("The delisting determination was withdrawn and the shares will remain listed.", "상장폐지 결정 철회·상장 유지"),
    ]:
        labels = {m["label"] for m in strong_matches(detect_catalysts(sample))}
        assert label in labels, (sample, labels)
    notice_only = detect_catalysts(
        "The company received a delisting determination notice from Nasdaq "
        "for failure to meet the minimum bid price requirement."
    )
    assert not strong_matches(notice_only)
    denied = detect_catalysts("Nasdaq denied the extension to regain compliance.")
    assert "상장폐지 유예·연장 승인" not in {m["label"] for m in strong_matches(denied)}

    # 워런트 해소/미해소
    resolved_w = build_risk_lines(
        "The warrants to purchase 2,000,000 shares at an exercise price of $0.50 per share "
        "were exercised in full and no warrants remain outstanding. "
        "There were 20,000,000 shares of common stock outstanding.",
        current_price=1.00,
    )
    joined_w = "\n".join(resolved_w)
    assert "해소됨" in joined_w and "잠재 희석:" not in joined_w
    open_w = build_risk_lines(
        "Warrants to purchase 2,000,000 shares at an exercise price of $0.50 per share "
        "remain outstanding until December 31, 2028. "
        "There were 20,000,000 shares of common stock outstanding.",
        current_price=1.00,
    )
    joined_open = "\n".join(open_w)
    assert "아직 남아 있음" in joined_open and "매도 물량" in joined_open
    assert "현재가보다 50.0% 낮음" in joined_open and "만료 2028-12-31" in joined_open
    assert "발행주식 20,000,000주 대비 약 10.0%" in joined_open

    # 전환사채 상환 해소
    resolved_c = build_risk_lines(
        "The convertible notes in the aggregate principal amount of $5,000,000 "
        "with a conversion price of $1.10 per share were repaid in full.",
        current_price=1.00,
    )
    joined_c = "\n".join(resolved_c)
    assert "해소됨" in joined_c and "잠재 희석:" not in joined_c

    # 어제 대비 거래량 + 매집 가능성 신호
    market2 = {
        "price": 1.20, "volume": 3_000_000, "prev_volume": 1_000_000,
        "prev_ratio": 3.0, "avg_volume": 600_000, "ratio": 5.0,
        "change_pct": 18.0, "recent_volumes": [400000, 600000, 900000, 1000000],
        "day_high": 1.25, "day_low": 0.95, "day_close": 1.20,
        "short": {"short_percent": 14.0, "days_to_cover": 3.2,
                  "settlement_date": "2026-12-15", "shares_outstanding": 20000000},
    }
    score, reasons, warnings = accumulation_signals(market2, matches)
    assert score >= 4 and reasons
    message2 = format_alert(95, "ABCD", "ABCD Therapeutics Inc", item, matches, {},
                            market2, "Nasdaq", text)
    assert "오늘 거래량 3,000,000주" in message2
    assert "어제 거래량 1,000,000주" in message2 and "어제 대비 3.00배" in message2
    assert "RVOL 5.00x" in message2
    assert "매집 가능성 신호" in message2 and "단정은 아니에요" in message2
    assert "시가총액" in message2 and "공매도 비율 14.0%" in message2
    # 근거 없으면 매집 신호를 표시하지 않는다.
    quiet = format_alert(96, "ABCD", "ABCD Therapeutics Inc", item, matches, {},
                         {"price": 1.0, "volume": 100000, "prev_volume": 120000,
                          "prev_ratio": 0.83, "ratio": 0.9, "change_pct": -1.0},
                         "Nasdaq", text)
    assert "매집 가능성 신호" not in quiet

    # 전문 트레이더 지표 픽스처: 25일 상승 일봉 + 오늘 급증
    bars_fixture = []
    for i in range(25):
        base = 0.50 + i * 0.01
        bars_fixture.append({"o": base, "h": base + 0.06, "l": base - 0.02,
                             "c": base + 0.05, "v": 200000 + i * 10000, "vw": base + 0.02})
    market3 = {
        "price": 1.20, "volume": 3_000_000, "prev_volume": 1_000_000,
        "prev_ratio": 3.0, "avg_volume": 600_000, "ratio": 5.0,
        "change_pct": 18.0, "day_open": 1.10, "prev_close": 1.02,
        "day_high": 1.25, "day_low": 1.05, "day_close": 1.20, "vwap": 1.13,
        "bars": bars_fixture,
        "short": {"short_percent": 14.0, "days_to_cover": 3.2,
                  "float_shares": 1500000, "shares_outstanding": 20000000},
    }
    ind3 = compute_trader_indicators(market3, float_shares=1500000, shares_outstanding=20000000)
    assert ind3["float_rotation"] == 2.0 and ind3["float_basis"] == "유통주식"
    assert ind3["dollar_volume"] == 3_600_000
    assert ind3["vwap_pct"] > 3 and ind3["gap_pct"] > 3
    assert ind3["cmf"] > 0.1 and ind3["obv_up"] and ind3["up_down_ratio"] >= 3
    assert ind3["higher_lows"] and ind3["breakout_20d"] and not ind3["distribution"]
    score3, reasons3, warnings3 = accumulation_signals(market3, matches, ind3)
    assert score3 >= 8 and not warnings3
    joined3 = " ".join(reasons3)
    assert "Float Rotation" in joined3 and "CMF" in joined3 and "VWAP" in joined3
    message3 = format_alert(97, "ABCD", "ABCD Therapeutics Inc", item, matches, {},
                            market3, "Nasdaq", text)
    assert "Float Rotation 2.00x" in message3 and "Dollar Volume" in message3
    assert "VWAP 위" in message3 and "CMF" in message3 and "OBV" in message3
    # Distribution 감점: 거래량 폭증 + 하락 + 저가 마감
    market4 = dict(market3, price=0.80, change_pct=-15.0, day_open=1.00,
                   day_high=1.02, day_low=0.78, day_close=0.80, vwap=0.95)
    ind4 = compute_trader_indicators(market4, float_shares=1500000)
    assert ind4["distribution"]
    score4, _, warnings4 = accumulation_signals(market4, matches, ind4)
    assert warnings4 and "Distribution" in warnings4[0]
    message4 = format_alert(98, "ABCD", "ABCD Therapeutics Inc", item, matches, {},
                            market4, "Nasdaq", text)
    assert "Distribution 경고" in message4
    # ---- 텔레그램 명령 파싱 ----
    assert parse_command("설명 abcd") == {"name": "설명", "ticker": "ABCD"}
    assert parse_command("진짜 ABCD")["name"] == "진짜"
    assert parse_command("진입 ABCD")["name"] == "진입"
    assert parse_command("계산 ABCD 1.20 1,000")["numbers"] == [1.20, 1000.0]
    assert parse_command("계산 ABCD 1.20 1000 0.90 500")["numbers"] == [1.20, 1000.0, 0.90, 500.0]
    assert parse_command("수량 1000000 2 1.20 1.05")["numbers"] == [1000000.0, 2.0, 1.20, 1.05]
    assert parse_command("알림 ABCD 1.50") == {"name": "알림", "ticker": "ABCD", "target": 1.50}
    assert parse_command("알림목록")["name"] == "알림목록"
    assert parse_command("알림삭제 ABCD")["ticker"] == "ABCD"
    assert parse_command("0827")["name"] == "도움말"
    assert parse_command("0827 ABCD") == {"name": "종합", "ticker": "ABCD"}
    assert parse_command("0827/ABCD") == {"name": "종합", "ticker": "ABCD"}
    assert parse_command("0827abcd") == {"name": "종합", "ticker": "ABCD"}
    assert "0827 ABCD" in COMMAND_HELP and "0827 급등" in COMMAND_HELP
    assert parse_command("0827 급등") == {"name": "급등"}
    assert parse_command("급등") == {"name": "급등"}
    assert parse_command("/급등") == {"name": "급등"}
    assert "0827 급등" in COMMAND_HELP
    assert parse_command("0827 매집") == {"name": "매집"}
    assert parse_command("매집") == {"name": "매집"}
    assert parse_command("/매집") == {"name": "매집"}
    assert "0827 매집" in COMMAND_HELP
    assert parse_command("안녕") is None
    assert parse_command("설명") is None
    assert parse_command("계산 ABCD abc 100") is None

    # 평단/추가매수/수량 계산
    pos = calc_position(1.20, 1000, 1.50)
    assert abs(pos["profit"] - 300) < 1e-9 and abs(pos["pct"] - 25.0) < 1e-9
    added = calc_additional(1.20, 1000, 0.90, 500)
    assert abs(added["new_avg"] - 1.10) < 1e-9 and added["total_qty"] == 1500
    size = calc_position_size(1000000, 2, 1.20, 1.05)
    assert size["shares"] == 133333
    assert abs(size["risk_amount"] - 20000) < 1e-9
    assert size["max_loss"] <= 20000
    assert calc_position_size(1000000, 2, 1.20, 1.20) is None

    # ATR / 지지·저항 / 손익비 재료
    atr = compute_atr(bars_fixture)
    assert atr is not None and 0.05 < atr < 0.15
    levels = support_resistance(market3)
    assert levels["resistance_20d"] > levels["support_20d"]
    assert levels["vwap"] == 1.13 and levels["prev_close"] == 1.02

    # 가짜 상승 점수: 건강한 상승은 낮고, Distribution은 높다.
    fake_score, fake_label, _ = fake_rise_assessment(market3, ind3)
    assert fake_score < 20 and fake_label == "낮음"
    fake_score4, fake_label4, fake_reasons4 = fake_rise_assessment(market4, ind4)
    assert fake_score4 >= 40 and fake_reasons4
    # OBV/CMF가 없어도 평가는 중단되지 않고 항상 3개를 반환한다.
    # (0827 mtek에서 2개 반환으로 종합 리포트가 깨졌던 버그 회귀 방지)
    ind_no_flow = dict(ind4, obv_up=False, obv_divergence=False, cmf=None)
    fake_score5, fake_label5, fake_reasons5 = fake_rise_assessment(
        market4, ind_no_flow)
    assert fake_score5 >= 40 and fake_label5 in ("높음", "매우 높음")
    assert any("Distribution" in reason for reason in fake_reasons5)
    assert not any("OBV 상승" in reason or "매수 자금 유입" in reason
                   for reason in fake_reasons5)
    ind_neg_cmf = dict(ind4, obv_up=True, obv_divergence=False, cmf=-0.2)
    fake_score6, _, fake_reasons6 = fake_rise_assessment(market4, ind_neg_cmf)
    assert fake_score6 >= 40
    assert any("자금 유출" in reason for reason in fake_reasons6)

    # 진입 체크리스트 등급
    entry_score, entry_grade, entry_checks = entry_checklist(
        market3, ind3, [], matches)
    assert entry_grade == "진입 가능" and entry_score >= 6 and entry_checks
    bad_score, bad_grade, _ = entry_checklist(
        market4, ind4, ["워런트: 아직 남아 있음"], [])
    assert bad_grade in ("주의", "회피") and bad_score < entry_score

    # 급등 종합 점수: 건강한 급등은 높고, 데이터 부족 시 정규화된다.
    surge = surge_score(market3, ind3, matches, [])
    assert surge["score"] >= 60 and surge["available_max"] == 100
    assert surge["components"] and not surge["penalties"]
    sparse = surge_score({"price": 1.0, "volume": 100000, "ratio": 5.0,
                          "change_pct": 10.0}, {}, None, [])
    assert sparse["available_max"] < 100 and sparse["excluded"]
    assert sparse["score"] == sparse["normalized"]
    # 오버행이 현재가 바로 위면 패널티, Distribution도 패널티.
    penalized = surge_score(market3, ind3, matches,
                            [("워런트 행사가", 1.30)])
    assert penalized["penalties"] and penalized["score"] < surge["score"]
    dist_surge = surge_score(market4, ind4, [], [])
    assert any("Distribution" in p[0] for p in dist_surge["penalties"])
    assert dist_surge["score"] < surge["score"]

    # 희석 오버행 가격대
    overhang = overhang_lines(text, current_price=1.00)
    joined_overhang = "\n".join(overhang)
    assert "워런트 행사가 $1.50" in joined_overhang
    assert "전환가 $1.10" in joined_overhang

    # 명령 처리: 수량/가격알림 등록·목록·삭제 (네트워크 없이 캐시 주입)
    cmd_ctx = _command_context(by_ticker, by_cik)
    cmd_ctx["market"]["ABCD"] = dict(market3)
    cmd_alerts = {}
    reply, _ = handle_command(parse_command("수량 1000000 2 1.20 1.05"), cmd_alerts, cmd_ctx)
    assert "적정 수량 133,333주" in reply
    reply, buttons = handle_command(parse_command("알림 ABCD 1.50"), cmd_alerts, cmd_ctx)
    assert "가격 알림을 등록" in reply and buttons
    assert cmd_alerts["price_alerts"][0]["direction"] == "above"
    reply, _ = handle_command(parse_command("알림 ABCD 1.00"), cmd_alerts, cmd_ctx)
    assert cmd_alerts["price_alerts"][1]["direction"] == "below"
    reply, _ = handle_command(parse_command("알림목록"), cmd_alerts, cmd_ctx)
    assert "ABCD" in reply and "$1.50" in reply
    reply, _ = handle_command(parse_command("알림삭제 ABCD"), cmd_alerts, cmd_ctx)
    assert "삭제했어요" in reply and cmd_alerts["price_alerts"] == []
    reply, _ = handle_command(parse_command("계산 ABCD 1.20 1000"), cmd_alerts, cmd_ctx)
    assert "평단 계산" in reply and "현재가 $1.20" in reply
    cmd_ctx["items"]["ABCD"] = []
    cmd_ctx["text"]["ABCD"] = text
    reply, buttons = handle_command(parse_command("0827 ABCD"), cmd_alerts, cmd_ctx)
    assert isinstance(reply, list) and len(reply) == 1 and buttons
    joined_report = "\n".join(reply)
    assert "한눈에" in joined_report and "촉매" in joined_report
    assert "위험" in joined_report
    assert all(len(one) <= 4096 for one in reply)
    # 일봉이 없어 OBV/CMF를 못 구해도 종합 리포트가 깨지지 않는다.
    cmd_ctx["market"]["ABCD"] = dict(market3, bars=[])
    reply, buttons = handle_command(parse_command("0827 ABCD"), cmd_alerts, cmd_ctx)
    assert isinstance(reply, list) and buttons
    assert "한눈에" in "\n".join(reply)
    cmd_ctx["market"]["ABCD"] = dict(market3)
    # 도움말은 단순하게, 기존 명령은 호환 유지
    assert "0827 티커</b>에 다 들어있어요" in COMMAND_HELP
    assert "설명 ABCD" not in COMMAND_HELP
    assert "수량 1000000" not in COMMAND_HELP
    assert parse_command("설명 ABCD")["name"] == "설명"
    assert parse_command("계산 ABCD 1.20 1000")["name"] == "계산"
    reply, _ = handle_command(parse_command("설명 ZZZZ"), cmd_alerts, cmd_ctx)
    assert "찾지 못했어요" in reply

    # 0827 급등: most-actives/movers 파싱과 거래소·가격 필터, 점수 순위
    most_actives = parse_most_actives_response({"most_actives": [
        {"symbol": "abcd", "volume": 3000000, "trade_count": 12000},
        {"symbol": "ABCD", "volume": 1, "trade_count": 1},
        {"symbol": "OTCX", "volume": 9000000, "trade_count": 30000},
        {"symbol": "", "volume": 10},
    ]})
    assert [row["symbol"] for row in most_actives] == ["ABCD", "OTCX"]
    assert most_actives[0]["volume"] == 3000000
    movers = parse_movers_response({"gainers": [
        {"symbol": "QRST", "percent_change": 42.5, "price": 2.10},
    ], "losers": [{"symbol": "LOSE", "percent_change": -30.0}]})
    assert [row["symbol"] for row in movers] == ["QRST"]
    assert movers[0]["percent_change"] == 42.5

    surge_by_ticker = dict(by_ticker)
    surge_by_ticker.update({
        "EFGH": {"name": "Expensive Inc", "exchange": "NYSE", "cik": "111"},
        "IJKL": {"name": "Tiny Price Inc", "exchange": "NYSE American", "cik": "222"},
        "MNOP": {"name": "No Price Inc", "exchange": "Nasdaq", "cik": "333"},
        "QRST": {"name": "Quiet Surge Inc", "exchange": "Nasdaq", "cik": "444"},
    })
    surge_ctx = _command_context(surge_by_ticker, by_cik)
    weak_market = {
        "price": 2.10, "volume": 400000, "avg_volume": 500000, "ratio": 0.8,
        "change_pct": 1.0, "day_open": 2.05, "prev_close": 2.08,
        "day_high": 2.15, "day_low": 2.00, "day_close": 2.10, "vwap": 2.12,
        "bars": bars_fixture, "short": {},
    }
    surge_markets = {
        "ABCD": dict(market3),
        "EFGH": dict(weak_market, price=6.00),
        "IJKL": dict(weak_market, price=0.05),
        "MNOP": dict(weak_market, price=None),
        "QRST": weak_market,
    }
    surge_candidates = [
        {"symbol": "OTCX", "volume": 9000000, "source": "거래량 상위"},
        {"symbol": "ABCDW", "volume": 8000000, "source": "거래량 상위"},
        {"symbol": "EFGH", "volume": 7000000, "source": "거래량 상위"},
        {"symbol": "IJKL", "volume": 6000000, "source": "거래량 상위"},
        {"symbol": "MNOP", "volume": 5000000, "source": "거래량 상위"},
        {"symbol": "QRST", "volume": 400000, "source": "상승률 상위"},
        {"symbol": "ABCD", "volume": 3000000, "source": "거래량 상위"},
    ]
    surge_reply, surge_buttons = build_surge_list_message(
        surge_ctx, candidates=surge_candidates,
        market_func=lambda ticker: surge_markets[ticker])
    assert "<b>1. ABCD Therapeutics Inc(ABCD)</b>" in surge_reply and "급등 점수" in surge_reply
    assert "RVOL 5.00x" in surge_reply and "QRST" in surge_reply
    for excluded_ticker in ("OTCX", "ABCDW", "EFGH", "IJKL", "MNOP"):
        assert excluded_ticker not in surge_reply
    assert "tossinvest.com/stocks/ABCD/order" in surge_reply
    assert surge_buttons and "ABCD" in surge_buttons[0]["url"]
    assert len(surge_reply) <= 4096
    empty_reply, empty_buttons = build_surge_list_message(
        surge_ctx, candidates=[])
    assert "데이터가 없어요" in empty_reply and empty_buttons is None

    def failing_fetch():
        raise RuntimeError("fixture failure")

    error_reply, error_buttons = build_surge_list_message(
        surge_ctx, fetch_func=failing_fetch)
    assert "가져오지 못했어요" in error_reply and error_buttons is None

    # 자동 급등 포착: 60점 이상 알림, 같은 날 반복 방지, 점수 급등 시 재알림
    surge_scored = score_surge_candidates(
        surge_ctx, surge_candidates,
        market_func=lambda ticker: surge_markets[ticker])
    assert surge_scored and surge_scored[0]["ticker"] == "ABCD"
    surge_sent = []
    surge_alerts = {}
    surge_now = datetime(2026, 12, 21, 15, 0, tzinfo=timezone.utc)  # 월요일
    # 픽스처 점수가 기준 미만이어도 dedupe 로직을 검증할 수 있게
    # 기준을 임시로 낮춘다.
    saved_threshold = globals()["SURGE_AUTO_THRESHOLD"]
    globals()["SURGE_AUTO_THRESHOLD"] = 0
    try:
        assert check_surge_alerts(
            surge_alerts, surge_ctx, now=surge_now, scored=surge_scored,
            send_func=lambda m, b=None: surge_sent.append(m)) >= 1
        assert "급등 포착 알림" in surge_sent[-1]
        sent_count = len(surge_sent)
        assert check_surge_alerts(
            surge_alerts, surge_ctx, now=surge_now, scored=surge_scored,
            send_func=lambda m, b=None: surge_sent.append(m)) == 0
        assert len(surge_sent) == sent_count
        # 점수가 크게 오르면 같은 날에도 다시 알린다.
        boosted = [dict(row) for row in surge_scored]
        boosted[0] = dict(boosted[0], result=dict(
            boosted[0]["result"],
            score=boosted[0]["result"]["score"] + 20))
        assert check_surge_alerts(
            surge_alerts, surge_ctx, now=surge_now, scored=boosted,
            send_func=lambda m, b=None: surge_sent.append(m)) == 1
        # 다음 날에는 다시 알릴 수 있다.
        assert check_surge_alerts(
            surge_alerts, surge_ctx,
            now=surge_now + timedelta(days=1), scored=surge_scored,
            send_func=lambda m, b=None: surge_sent.append(m)) >= 1
    finally:
        globals()["SURGE_AUTO_THRESHOLD"] = saved_threshold
    # 스캔 간격 안이면 후보 수집을 하지 않는다.
    assert check_surge_alerts(
        {"surge_last_scan": surge_now.isoformat()}, surge_ctx,
        now=surge_now, fetch_func=failing_fetch) == 0
    # 주말(2026-12-19 토요일)에는 자동 스캔을 하지 않는다.
    assert check_surge_alerts(
        {}, surge_ctx,
        now=datetime(2026, 12, 19, 15, 0, tzinfo=timezone.utc),
        fetch_func=failing_fetch) == 0


    # 0827 매집: 조용한 매집은 고득점, 이미 급등/Distribution은 감점
    accum_bars = []
    for i in range(25):
        base = 0.95 + i * 0.004
        accum_bars.append({
            "o": base, "h": base + 0.05, "l": base - 0.01,
            "c": base + 0.04,
            "v": 500000 if i < 15 else 200000,
            "vw": base + 0.02,
        })
    quiet_market = {
        "price": 1.08, "volume": 700000, "prev_volume": 200000,
        "prev_ratio": 3.5, "avg_volume": 280000, "ratio": 2.5,
        "change_pct": 2.0, "day_open": 1.05, "prev_close": 1.06,
        "day_high": 1.10, "day_low": 1.03, "day_close": 1.08, "vwap": 1.06,
        "bars": accum_bars,
        "short": {"short_percent": 15.0, "days_to_cover": 4.0,
                  "float_shares": 4000000, "shares_outstanding": 12000000},
    }
    quiet_ind = compute_trader_indicators(
        quiet_market, float_shares=4000000, shares_outstanding=12000000)
    quiet_result = accumulation_score(quiet_market, quiet_ind, matches, [])
    assert quiet_result["score"] >= 70, quiet_result
    assert quiet_result["components"] and _accumulation_reasons(quiet_result)
    surged_market = dict(quiet_market, price=1.45, change_pct=35.0,
                         ratio=12.0, volume=3400000)
    surged_ind = compute_trader_indicators(
        surged_market, float_shares=4000000, shares_outstanding=12000000)
    surged_result = accumulation_score(surged_market, surged_ind, matches, [])
    assert surged_result["score"] <= quiet_result["score"] - 20, surged_result
    assert any("이미 급등" in kind for kind, _, _ in surged_result["penalties"])
    dist_result = accumulation_score(market4, ind4, matches, [])
    assert any("Distribution" in kind for kind, _, _ in dist_result["penalties"])
    assert dist_result["score"] < quiet_result["score"]
    # 차트 분석: EMA 배열·RSI·MACD·볼린저 스퀴즈·박스권·캔들 패턴
    chart_bars = []
    for i in range(60):
        # 앞부분은 흔들리고 뒷부분은 좁게 횡보해 변동성이 축소된다.
        spread = 0.08 if i < 35 else 0.012
        base = 0.90 + i * 0.002
        swing = 0.05 if i < 35 else 0.002
        chart_bars.append({
            "o": base, "h": base + spread, "l": base - spread,
            "c": base + (swing if i % 2 else -swing),
            "v": 300000, "vw": base,
        })
    chart_market = dict(quiet_market, price=1.03, change_pct=1.0,
                        day_open=1.02, day_high=1.04, day_low=0.94,
                        day_close=1.03, bars=chart_bars)
    chart = chart_analysis(chart_market)
    assert chart["ema5"] > chart["ema20"] > chart["ema50"]
    assert chart["trend_label"] == "정배열 상승 추세"
    assert chart["rsi"] is not None and 0 <= chart["rsi"] <= 100
    assert chart["macd_hist"] is not None
    assert chart["bb_squeeze"] and chart["bb_width_percentile"] <= 25
    assert chart["atr_contraction"] is not None and chart["atr_contraction"] < 1
    assert chart["box_label"] in ("박스 상단", "박스 중단", "박스 하단")
    assert chart["poc_price"] and chart["trendline_distance_pct"] is not None
    assert chart["candle_pattern"] and "망치형" in chart["candle_pattern"]
    chart_lines = chart_summary_lines(chart)
    joined_chart = " ".join(chart_lines)
    for keyword in ("추세", "RSI", "MACD", "볼린저", "박스", "POC",
                    "추세선", "캔들 패턴", "차트 종합"):
        assert keyword in joined_chart, keyword
    # 상승 장악형·도지 패턴
    engulfing = _candle_pattern([
        {"o": 1.10, "h": 1.12, "l": 1.00, "c": 1.02, "v": 1},
        {"o": 1.01, "h": 1.13, "l": 1.00, "c": 1.11, "v": 1},
    ])
    assert "장악형" in engulfing[0] and engulfing[1] == 4
    doji = _candle_pattern([
        {"o": 1.00, "h": 1.05, "l": 0.95, "c": 1.001, "v": 1}])
    assert "도지" in doji[0]
    assert chart_analysis({"price": 1.0, "bars": chart_bars[:5]}) == {}
    # 매집 점수에 차트 항목이 반영되고 결과에 차트가 실린다.
    chart_labels = [label for label, *_ in quiet_result["components"]]
    assert any("차트 추세" in label for label in chart_labels)
    assert any("변동성 축소" in label for label in chart_labels)
    assert quiet_result["chart"]["chart_score"] >= 0
    assert COMMAND_HELP.index("0827 매집") < COMMAND_HELP.index("0827 급등")

    # 원문 수집 실패 재시도: 확정하지 않고 간격을 두고 제한 횟수만 다시 본다
    retry_now = datetime(2026, 12, 21, 9, 0, tzinfo=timezone.utc)
    assert _body_retry_next(None, retry_now) == ("retry", 0)
    retry_state, retry_ok = _body_retry_schedule(None, retry_now)
    assert retry_ok and retry_state["attempts"] == 1
    assert _body_retry_next(retry_state, retry_now)[0] == "wait"
    assert _body_retry_next(
        retry_state,
        retry_now + timedelta(minutes=BODY_RETRY_INTERVAL_MIN))[0] == "retry"
    for _ in range(BODY_RETRY_MAX - 1):
        retry_state, retry_ok = _body_retry_schedule(retry_state, retry_now)
        assert retry_ok
    assert retry_state["attempts"] == BODY_RETRY_MAX
    retry_state, retry_ok = _body_retry_schedule(retry_state, retry_now)
    assert not retry_ok and retry_state is None

    # 원문 본문 서킷 브레이커: 403이면 그 소스 본문만 쉬고,
    # 같은 소스 다음 항목은 시도 없이 보류, 다른 소스는 계속 읽는다.
    circuit_now = datetime(2026, 12, 22, 12, 0, tzinfo=timezone.utc)
    _body_reset_runtime({}, persist=False)
    bw_calls = []
    def bw_403():
        bw_calls.append(1)
        raise urllib.error.HTTPError(
            "https://www.businesswire.com/example", 403, "Forbidden",
            {}, None)
    try:
        _fetch_body_with_circuit("Business Wire", bw_403, now=circuit_now)
        assert False, "403은 그대로 올라와야 한다"
    except urllib.error.HTTPError as e:
        assert e.code == 403
    bw_state = _body_state()["Business Wire"]
    assert _gnw_parse_time(bw_state["cooldown_until"]) == (
        circuit_now + timedelta(seconds=BODY_COOLDOWN_BASE_SECONDS)), bw_state
    try:
        _fetch_body_with_circuit(
            "Business Wire", lambda: bw_calls.append(2) or "본문",
            now=circuit_now + timedelta(minutes=5))
        assert False, "서킷이 열리면 시도 없이 보류해야 한다"
    except BodyCircuitOpen as e:
        assert e.cooldown_until == (
            circuit_now + timedelta(seconds=BODY_COOLDOWN_BASE_SECONDS))
    assert bw_calls == [1], bw_calls  # 두 번째 항목은 네트워크를 안 쳤다
    assert _fetch_body_with_circuit(
        "PR Newswire", lambda: "정상 본문",
        now=circuit_now + timedelta(minutes=5)) == "정상 본문"
    # 서킷이 풀린 뒤 성공하면 차단 기록이 지워진다.
    assert _fetch_body_with_circuit(
        "Business Wire", lambda: "회복 본문",
        now=circuit_now + timedelta(
            seconds=BODY_COOLDOWN_BASE_SECONDS + 60)) == "회복 본문"
    assert _body_state()["Business Wire"]["consecutive_blocks"] == 0
    # 429의 Retry-After가 기본 쿨다운보다 길면 존중한다.
    def bw_429():
        raise urllib.error.HTTPError(
            "https://www.businesswire.com/example", 429, "Too Many",
            {"Retry-After": "3600"}, None)
    try:
        _fetch_body_with_circuit("Business Wire", bw_429, now=circuit_now)
        assert False
    except urllib.error.HTTPError as e:
        assert e.code == 429
    assert _gnw_parse_time(
        _body_state()["Business Wire"]["cooldown_until"]) == (
        circuit_now + timedelta(seconds=3600))
    # enrich 경로: 첫 BW 항목 403, 다음 BW 항목은 서킷 보류 표시,
    # PR 항목은 정상 본문이 읽힌다.
    _body_reset_runtime({}, persist=False)
    saved_fetch_text = globals()["fetch_text"]
    fetch_calls = []
    def fake_fetch_text(url, **kwargs):
        fetch_calls.append(url)
        if "businesswire" in url:
            raise urllib.error.HTTPError(url, 403, "Forbidden", {}, None)
        return "<p>정상 원문 본문입니다.</p>"
    globals()["fetch_text"] = fake_fetch_text
    try:
        bw_item1 = {"title": "ABCD Update", "description": "d",
                    "link": "https://www.businesswire.com/a",
                    "source": "Business Wire", "cik": "", "body": ""}
        enrich_item(bw_item1, by_ticker, by_cik)
        assert bw_item1["_body_fetch_failed"]
        assert not bw_item1["_body_circuit_open"]
        bw_item2 = {"title": "EFGH Update", "description": "d",
                    "link": "https://www.businesswire.com/b",
                    "source": "Business Wire", "cik": "", "body": ""}
        enrich_item(bw_item2, by_ticker, by_cik)
        assert bw_item2["_body_fetch_failed"] and bw_item2["_body_circuit_open"]
        assert bw_item2["_body_circuit_until"] is not None
        pr_item = {"title": "IJKL Update", "description": "d",
                   "link": "https://www.prnewswire.com/c",
                   "source": "PR Newswire", "cik": "", "body": ""}
        enrich_item(pr_item, by_ticker, by_cik)
        assert not pr_item["_body_fetch_failed"]
        assert "정상 원문 본문" in pr_item["body"]
        assert fetch_calls == ["https://www.businesswire.com/a",
                               "https://www.prnewswire.com/c"], fetch_calls
    finally:
        globals()["fetch_text"] = saved_fetch_text
        _body_reset_runtime({}, persist=False)
    # 서킷 보류는 재시도 횟수를 소비하지 않고 서킷 종료에 다시 본다.
    held_state, held_ok = _body_retry_schedule(
        None, circuit_now, count_attempt=False,
        retry_at=circuit_now + timedelta(minutes=30))
    assert held_ok and held_state["attempts"] == 0
    assert _body_retry_next(held_state, circuit_now)[0] == "wait"
    assert _body_retry_next(
        held_state, circuit_now + timedelta(minutes=30))[0] == "retry"
    # 재시도 만료·서킷 보류 상한·큐 상한 (2026-12-23 실행 시간 단축).
    old_state = {"attempts": 0, "holds": 0,
                 "first_seen": (retry_now - timedelta(hours=13)).isoformat(),
                 "next_retry": retry_now.isoformat(),
                 "updated": retry_now.isoformat()}
    assert _body_retry_next(old_state, retry_now)[0] == "give_up"
    assert _body_retry_schedule(old_state, retry_now) == (None, False)
    hold_state = None
    for _ in range(BODY_RETRY_HOLD_MAX):
        hold_state, hold_ok = _body_retry_schedule(
            hold_state, retry_now, count_attempt=False,
            retry_at=retry_now + timedelta(minutes=30))
        assert hold_ok
    assert hold_state["holds"] == BODY_RETRY_HOLD_MAX
    assert hold_state["attempts"] == 0
    assert _body_retry_schedule(
        hold_state, retry_now, count_attempt=False,
        retry_at=retry_now + timedelta(minutes=30)) == (None, False)
    big_queue = {
        f"item-{i}": {"attempts": 1,
                      "first_seen": retry_now.isoformat(),
                      "updated": (retry_now + timedelta(seconds=i)).isoformat()}
        for i in range(BODY_RETRY_QUEUE_MAX + 50)}
    big_queue["expired"] = dict(old_state)
    pruned, dropped = _prune_body_retry(big_queue, retry_now)
    assert len(pruned) == BODY_RETRY_QUEUE_MAX, len(pruned)
    assert dropped == 51, dropped
    assert "expired" not in pruned and "item-0" not in pruned
    # 이미 본 항목·재시도 대기·중복은 루프 전에 분리된다.
    wait_state, _ = _body_retry_schedule(None, retry_now)
    sample_entries = [
        ("PR Newswire", {"id": "seen-1", "title": "old"}),
        ("PR Newswire", {"id": "wait-1", "title": "waiting"}),
        ("PR Newswire", {"id": "new-1", "title": "fresh"}),
        ("Business Wire", {"id": "new-1", "title": "fresh dup"}),
    ]
    pending, seen_skip, waiting = _partition_pending_entries(
        sample_entries, {"seen-1"}, {"wait-1": wait_state}, retry_now)
    assert [item["id"] for _src, item in pending] == ["new-1"], pending
    assert seen_skip == 3 and waiting == 1, (seen_skip, waiting)
    # 한 실행은 기본 1사이클만 돈다(외부 호출 2분 간격과 맞춤).
    assert WATCH_SECONDS == 0 or os.environ.get("WATCH_SECONDS")
    # 퍼널 로그에 재시도 보류 건수가 찍힌다.
    held_funnel = _new_funnel()
    held_funnel.update({"body_retry_scheduled": 4, "body_circuit_held": 3,
                        "body_retry_waiting": 2, "body_retry_give_up": 1})
    held_line = _funnel_log_lines(held_funnel)[0]
    assert "원문 재시도 보류 4건(서킷 보류 3건)" in held_line, held_line
    assert "재시도 대기 중 2건" in held_line
    assert "재시도 포기 1건" in held_line

    # IEX 조기 신호: 최근 5분 vs 직전 60분 기준선, 강한 경우만 최대 +3점
    iex_now = datetime(2026, 12, 21, 15, 32, 30, tzinfo=timezone.utc)
    def iex_bars(baseline_per_min, recent_per_min):
        bars = []
        start = iex_now.replace(second=0, microsecond=0) - timedelta(minutes=65)
        for i in range(65):
            per_min = baseline_per_min if i < 60 else recent_per_min
            bars.append({
                "t": (start + timedelta(minutes=i)).strftime("%Y-%m-%dT%H:%M:%SZ"),
                "v": per_min, "vw": 1.08, "n": 10,
            })
        return bars
    iex_signal = compute_iex_early_signal(
        iex_bars(2000, 10400), now=iex_now, price=1.08)
    assert abs(iex_signal["iex_early_ratio"] - 5.2) < 1e-9, iex_signal
    assert iex_signal["iex_early_volume"] == 52000
    assert iex_signal["iex_early_baseline"] == 10000
    # 신호 없음/데이터 없음/기준선 부족/오래된 데이터는 조용히 생략
    weak_signal = compute_iex_early_signal(
        iex_bars(2000, 2000), now=iex_now, price=1.08)
    assert weak_signal["iex_early_ratio"] == 1.0
    assert compute_iex_early_signal([], now=iex_now, price=1.08) == {}
    assert compute_iex_early_signal(
        iex_bars(100, 10000), now=iex_now, price=1.08) == {}
    assert compute_iex_early_signal(
        iex_bars(2000, 10400)[:20], now=iex_now, price=1.08) == {}
    assert compute_iex_early_signal(
        iex_bars(2000, 10400), now=iex_now + timedelta(minutes=20),
        price=1.08) == {}
    iex_market = dict(quiet_market, **iex_signal)
    assert _iex_early_bonus(iex_market, quiet_ind)["bonus"] == 3
    assert _iex_early_bonus(dict(iex_market, **weak_signal), quiet_ind) is None
    # 배율 단계 경계: 2.5배 +1, 3.5배 +2, 5배 +3, 그 아래 0
    for ratio, expected in ((2.49, None), (2.5, 1), (3.49, 1),
                            (3.5, 2), (4.99, 2), (5.0, 3), (20.0, 3)):
        tier = _iex_early_bonus(
            dict(iex_market, iex_early_ratio=ratio), quiet_ind)
        assert (tier["bonus"] if tier else None) == expected, (ratio, tier)
    # 최소 거래량·거래대금·기준선·체결 수 가드
    assert _iex_early_bonus(
        dict(iex_market, iex_early_volume=9999), quiet_ind) is None
    assert _iex_early_bonus(
        dict(iex_market, iex_early_dollar_volume=4999), quiet_ind) is None
    assert _iex_early_bonus(
        dict(iex_market, iex_early_baseline=999), quiet_ind) is None
    assert _iex_early_bonus(
        dict(iex_market, iex_early_trades=19), quiet_ind) is None
    # 분배 신호와 가격 과열·급락 시 보너스 차단
    assert _iex_early_bonus(
        iex_market, dict(quiet_ind, distribution=True)) is None
    assert _iex_early_bonus(
        dict(iex_market, change_pct=15.0), quiet_ind) is None
    assert _iex_early_bonus(
        dict(iex_market, change_pct=14.9), quiet_ind)["bonus"] == 3
    assert _iex_early_bonus(
        dict(iex_market, change_pct=-5.1), quiet_ind) is None
    # 매집 점수에 실제 반영되고 100점을 넘지 않는다.
    iex_result = accumulation_score(iex_market, quiet_ind, matches, [])
    assert iex_result["iex_early"]["applied_bonus"] == 3
    assert abs(iex_result["score"] - quiet_result["score"] - 3) < 0.05
    assert "최근 5분 거래량 평소의 5.2배 (+3점, IEX만" in \
        format_iex_early_line(iex_result)
    dist_iex_result = accumulation_score(
        iex_market, dict(quiet_ind, distribution=True), matches, [])
    assert dist_iex_result["iex_early"] is None
    hot_iex_result = accumulation_score(
        dict(iex_market, change_pct=15.0), quiet_ind, matches, [])
    assert hot_iex_result["iex_early"] is None
    assert _apply_iex_early_bonus(99, 3) == (100.0, 1.0)
    assert _apply_iex_early_bonus(100, 3) == (100.0, 0.0)
    assert format_iex_early_line(quiet_result) == ""

    overhang_result = accumulation_score(
        quiet_market, quiet_ind, matches, [("워런트 행사가", 1.15)])
    assert overhang_result["score"] < quiet_result["score"]
    assert any("희석 오버행" in kind
               for kind, _, _ in overhang_result["penalties"])

    accum_ctx = _command_context(
        surge_by_ticker, by_cik,
        watchlist={"ABCD": {"catalysts": ["FDA 승인·허가"]}})
    accum_markets = {
        "ABCD": quiet_market,
        "QRST": dict(quiet_market, price=2.80, change_pct=42.0),
        "EFGH": dict(quiet_market, price=6.00),
    }
    accum_candidates = _accumulation_candidates(
        accum_ctx, accum_ctx["watchlist"],
        fetch_func=lambda: [
            {"symbol": "QRST", "volume": 9000000, "source": "거래량 상위"},
            {"symbol": "EFGH", "volume": 8000000, "source": "거래량 상위"},
            {"symbol": "ABCD", "volume": 700000, "source": "거래량 상위"},
        ])
    assert accum_candidates[0]["symbol"] == "ABCD"
    assert accum_candidates[0]["source"] == "관심종목"
    # 촉매는 첨부하되 매집 점수 반영은 작게 제한한다.
    catalyst_component = [c for c in quiet_result["components"]
                          if "촉매" in c[0]][0]
    assert catalyst_component[2] <= 2, catalyst_component
    no_catalyst_result = accumulation_score(quiet_market, quiet_ind, [], [])
    assert abs(quiet_result["score"] - no_catalyst_result["score"]) < 3
    attachment = _catalyst_attachment_from_item({
        "title": "ABCD receives FDA approval (NASDAQ: ABCD)",
        "description": "", "source": "SEC 공시 (8-K)",
        "published_dt": datetime(2026, 12, 19, 14, 0, tzinfo=timezone.utc),
        "link": "https://example.com/filing",
    })
    assert attachment and "FDA 승인·허가" in attachment["labels"]
    assert attachment["source"] == "SEC 8-K 공시"
    assert _catalyst_attachment_from_item({
        "title": "ABCD announces quarterly update", "description": "",
        "source": "PR Newswire"}) is None
    catalyst_stub = lambda ticker: {
        "labels": ["FDA 승인·허가"],
        "reason": "FDA 승인 또는 허가가 확인됐어요.",
        "source": "SEC 8-K 공시",
        "published_dt": datetime(2026, 12, 19, 14, 0, tzinfo=timezone.utc),
        "link": "https://example.com/filing",
    } if ticker == "ABCD" else None
    accum_reply, accum_buttons = build_accumulation_list_message(
        accum_ctx, candidates=accum_candidates,
        market_func=lambda ticker: accum_markets[ticker],
        catalyst_func=catalyst_stub)
    assert "<b>1. ABCD Therapeutics Inc(ABCD)</b>" in accum_reply and "매집 점수" in accum_reply
    assert "QRST" not in accum_reply and "EFGH" not in accum_reply
    assert "확률이 아니라 가능성" in accum_reply
    assert "📈 차트" in accum_reply
    assert "📰 촉매: FDA 승인·허가" in accum_reply
    assert "FDA 승인 또는 허가" in accum_reply
    assert "2026-12-19 23:00 한국시간" in accum_reply
    assert "미국 동부시간: 2026-12-19 09:00" in accum_reply
    assert "https://example.com/filing" in accum_reply
    assert "tossinvest.com/stocks/ABCD/order" in accum_reply
    assert accum_buttons and "ABCD" in accum_buttons[0]["url"]
    assert len(accum_reply) <= 4096
    accum_error_reply, _ = build_accumulation_list_message(
        accum_ctx, fetch_func=failing_fetch)
    assert "가져오지 못했어요" in accum_error_reply

    # 자동 매집 알림: 기준 이상이면 하루 1번만, 스캔 간격 제한
    accum_scored = score_accumulation_candidates(
        accum_ctx, accum_candidates,
        market_func=lambda ticker: accum_markets[ticker])
    assert accum_scored and accum_scored[0]["result"]["score"] >= 70
    accum_sent = []
    accum_alerts = {}
    accum_now = datetime(2026, 12, 19, 15, 0, tzinfo=timezone.utc)
    assert check_accumulation_alerts(
        accum_alerts, accum_ctx, now=accum_now, scored=accum_scored,
        send_func=lambda m, b=None: accum_sent.append(m),
        catalyst_func=catalyst_stub) == 1
    assert "매집 포착 알림" in accum_sent[-1]
    assert "📰 촉매: FDA 승인·허가" in accum_sent[-1]
    assert check_accumulation_alerts(
        accum_alerts, accum_ctx, now=accum_now, scored=accum_scored,
        send_func=lambda m, b=None: accum_sent.append(m),
        catalyst_func=lambda ticker: None) == 0
    assert len(accum_sent) == 1
    # 다음 날에는 다시 알릴 수 있다.
    assert check_accumulation_alerts(
        accum_alerts, accum_ctx,
        now=accum_now + timedelta(days=1), scored=accum_scored,
        send_func=lambda m, b=None: accum_sent.append(m),
        catalyst_func=lambda ticker: None) == 1
    assert "최근 촉매 공시·뉴스 없음" in accum_sent[-1]
    # 마지막 스캔이 간격 안이면 후보 수집을 하지 않는다.
    interval_alerts = {"accumulation_last_scan": accum_now.isoformat()}
    assert check_accumulation_alerts(
        interval_alerts, accum_ctx, now=accum_now,
        fetch_func=failing_fetch) == 0
    # 주말(2026-12-19 토요일)에는 자동 스캔이 후보 수집 자체를 하지 않는다.
    assert check_accumulation_alerts(
        {}, accum_ctx, now=accum_now, fetch_func=failing_fetch) == 0

    # 오래된 관심종목은 매집 후보에서 빠지고, 최신 관심종목과 거래량
    # 상위가 번갈아 배치돼 점수 상한 안에 두 쪽 다 들어온다.
    mix_now = datetime(2026, 12, 21, 15, 0, tzinfo=timezone.utc)
    mix_watchlist = {
        "OLD1": {"added_at": (mix_now - timedelta(days=30)).isoformat()},
    }
    for i in range(20):
        mix_watchlist[f"W{i:02d}"] = {
            "added_at": (mix_now - timedelta(hours=i)).isoformat()}
    mix_candidates = _accumulation_candidates(
        accum_ctx, mix_watchlist, now=mix_now,
        fetch_func=lambda: [{"symbol": f"S{i:02d}", "source": "거래량 상위"}
                            for i in range(20)])
    mix_symbols = [row["symbol"] for row in mix_candidates]
    assert "OLD1" not in mix_symbols
    assert mix_symbols[0] == "W00"
    assert "S00" in mix_symbols[:10] and "W03" in mix_symbols[:10]

    # 가격 도달 판정 + 발송 후 삭제
    assert price_alert_reached({"direction": "above", "target": 1.50}, 1.50)
    assert not price_alert_reached({"direction": "above", "target": 1.50}, 1.49)
    assert price_alert_reached({"direction": "below", "target": 1.00}, 0.99)
    assert not price_alert_reached({"direction": "below", "target": 1.00}, None)
    sent_messages = []

    def fake_send(message, buttons=None, reply_to_message_id=None):
        sent_messages.append(message)
        return {"ok": True}

    global TELEGRAM_CHAT_ID, get_alpaca_info
    saved_chat_id = TELEGRAM_CHAT_ID
    saved_get_alpaca = get_alpaca_info
    try:
        TELEGRAM_CHAT_ID = "12345"
        get_alpaca_info = lambda ticker: {"price": 1.60}
        fire_alerts = {"price_alerts": [
            {"ticker": "ABCD", "target": 1.50, "direction": "above"},
            {"ticker": "ABCD", "target": 2.00, "direction": "above"},
        ]}
        assert check_price_alerts(fire_alerts, send_func=fake_send) == 1
        assert len(fire_alerts["price_alerts"]) == 1
        assert "가격 알림" in sent_messages[-1]

        # offset 중복 방지: 이미 처리한 update_id는 다시 답하지 않는다.
        sent_messages.clear()
        offset_alerts = {"telegram_offset": 10}
        updates = [
            {"update_id": 9, "message": {"message_id": 1,
             "chat": {"id": 12345}, "text": "도움말"}},
            {"update_id": 10, "message": {"message_id": 2,
             "chat": {"id": 12345}, "text": "도움말"}},
            {"update_id": 11, "message": {"message_id": 3,
             "chat": {"id": 99999}, "text": "도움말"}},
        ]
        handled = process_telegram_commands(
            offset_alerts, by_ticker, by_cik, updates=updates, send_func=fake_send)
        assert handled == 1 and len(sent_messages) == 1
        assert offset_alerts["telegram_offset"] == 12
        # 같은 업데이트를 다시 넣어도 답장이 늘지 않는다.
        handled = process_telegram_commands(
            offset_alerts, by_ticker, by_cik, updates=updates, send_func=fake_send)
        assert handled == 0 and len(sent_messages) == 1
        # 처음 실행(offset 없음)에는 과거 메시지에 답하지 않는다.
        fresh_alerts = {}
        handled = process_telegram_commands(
            fresh_alerts, by_ticker, by_cik, updates=updates, send_func=fake_send)
        assert handled == 0 and fresh_alerts["telegram_offset"] == 12
        # dry_run에서는 offset이 전진하지 않는다.
        dry_alerts = {"telegram_offset": 10}
        handled = process_telegram_commands(
            dry_alerts, by_ticker, by_cik, dry_run=True,
            updates=updates, send_func=fake_send)
        assert handled == 1 and dry_alerts["telegram_offset"] == 10

        # 거래내역 금액 파싱/합계
        trade_text = ("입금 1,000,000원\n매수 500,000원\n"
                      "수익 +120,000원\n손실 -30,000원\n매도 $200")
        trade_entries = parse_trade_amounts(trade_text)
        trade_summary = summarize_trade_amounts(trade_entries)
        assert trade_summary["count"] == 5
        assert trade_summary["plus"] == 120200
        assert trade_summary["minus"] == -1530000
        assert trade_summary["net"] == -1409800
        assert trade_summary["principal"] == 1500000
        trade_reply = format_trade_summary(trade_text)
        assert "플러스 합계" in trade_reply and "순합계" in trade_reply
        assert "잘못 읽었을 수" in trade_reply
        # 보유 종목 화면 OCR 예시 + 목표 1억 추적
        holding_text = ("파이브로바이오로직스\n528 -7.1%\n차트 호가 종목정보 커뮤니티\n"
                        "호가\n내 주식 물타기 계산기\n55원\n주 평균 원\n$0041\n"
                        "보유 수량 8,038주\n총 금액 423,415원")
        holding = parse_holding_screen(holding_text)
        assert holding["name"] == "파이브로바이오로직스", holding
        assert holding["current_price"] == 55
        assert holding["avg_price"] == 0.41
        assert holding["quantity"] == 8038
        assert holding["total_amount"] == 423415
        assert holding["change_pct"] == -7.1
        goal_alerts = {}
        holding_reply = format_trade_summary(holding_text, "사진", alerts=goal_alerts)
        assert "보유 종목 정리" in holding_reply
        assert "평균단가 $0.41" in holding_reply
        assert "8,038주" in holding_reply and "423,415원" in holding_reply
        assert "목표 100,000,000원" in holding_reply
        assert "99,576,585원" in holding_reply  # 목표까지 남은 금액
        assert "읽은 내용 일부" not in holding_reply
        assert goal_alerts["goal"]["last_total"] == 423415
        # OCR 오인식 보정: 숫자 속 O, 끊긴 숫자, 라벨 변형
        messy = ("파이브로바이오로직스\n현재가 55원 -7.1%\n평균단가 $O.41\n"
                 "보유수량 8,O38주\n총금액 423, 415원")
        messy_holding = parse_holding_screen(messy)
        assert messy_holding["quantity"] == 8038, messy_holding
        assert messy_holding["total_amount"] == 423415, messy_holding
        assert messy_holding["avg_price"] == 0.41, messy_holding
        assert _normalize_ocr_text("$0041 8,O38") == "$0041 8,038"
        # 교차 검증: 총금액이 없으면 수량 x 현재가로 보완
        derived = parse_holding_screen("테스트종목\n현재가 100원\n보유 수량 10주\n평단 80원")
        assert derived["total_amount"] == 1000, derived
        assert derived["principal"] == 800 and derived["pnl_amount"] == 200
        # 못 읽은 항목 안내
        partial_reply = format_trade_summary(
            "테스트종목\n보유 수량 10주\n총 금액 1,000원", "사진", alerts={})
        assert "못 읽은 항목" in partial_reply and "평균단가" in partial_reply
        assert "확대해서 캡처" in partial_reply
        # OCR 점수: 항목이 많은 결과가 높다
        assert _ocr_text_score(holding_text) > _ocr_text_score("깨진 @@@ 텍스트")
        # 전처리: Pillow가 있으면 확대·이진화 버전이 생긴다
        try:
            from PIL import Image as _PILImage
            _buf = io.BytesIO()
            _PILImage.new("RGB", (200, 100), "white").save(_buf, format="PNG")
            _variants = _ocr_image_variants(_buf.getvalue())
            assert len(_variants) >= 3, _variants
            assert _variants[0][0] == "원본"
        except ImportError:
            assert _ocr_image_variants(b"not-an-image") == [("원본", b"not-an-image")]
        # 수익이 나면 가까워지고, 손실이면 멀어진다
        up_reply = format_goal_progress(goal_alerts, total=523415, update=True)
        assert "+100,000원" in up_reply and "가까워졌어요" in up_reply
        down_reply = format_goal_progress(goal_alerts, total=423415, update=True)
        assert "-100,000원" in down_reply and "멀어졌어요" in down_reply
        # 목표 명령 파싱
        assert parse_command("0827 목표")["name"] == "목표"
        assert parse_command("목표 1억")["amount"] == 100_000_000
        assert parse_command("목표 5000만원")["amount"] == 50_000_000
        assert parse_command("0827 목표 200000000")["amount"] == 200_000_000
        assert looks_like_trade_text(trade_text)
        assert not looks_like_trade_text("0827 ABCD")
        assert "거래내역 사진" in COMMAND_HELP
        # photo 메시지 인식: 가장 큰 사진 선택 + 답장
        assert extract_photo_file_id({"photo": [
            {"file_id": "small", "file_size": 100},
            {"file_id": "big", "file_size": 999}]}) == "big"
        sent_messages.clear()
        photo_alerts = {"telegram_offset": 20}
        photo_updates = [{"update_id": 20, "message": {"message_id": 9,
            "chat": {"id": 12345},
            "photo": [{"file_id": "big", "file_size": 999}]}}]
        handled = process_telegram_commands(
            photo_alerts, by_ticker, by_cik, updates=photo_updates,
            send_func=fake_send,
            photo_handler=lambda msg: format_trade_summary(trade_text, "사진"))
        assert handled == 1 and "거래내역 정리 (사진)" in sent_messages[-1]
        # 텍스트 거래내역도 정리, 기존 명령은 그대로
        sent_messages.clear()
        text_alerts = {"telegram_offset": 30}
        text_updates = [{"update_id": 30, "message": {"message_id": 10,
            "chat": {"id": 12345}, "text": trade_text}}]
        handled = process_telegram_commands(
            text_alerts, by_ticker, by_cik, updates=text_updates,
            send_func=fake_send)
        assert handled == 1 and "거래내역 정리" in sent_messages[-1]
    finally:
        TELEGRAM_CHAT_ID = saved_chat_id
        get_alpaca_info = saved_get_alpaca

    # ---- 과거 공시에서 워런트·전환사채 조건 보완 ----
    recent_date = datetime.now(timezone.utc).strftime("%Y-%m-%d")
    submissions_fixture = {"filings": {"recent": {
        "form": ["10-Q", "424B5", "8-K", "4"],
        "filingDate": [recent_date, recent_date, recent_date, recent_date],
        "accessionNumber": ["0001234567-26-000003", "0001234567-26-000002",
                            "0001234567-26-000001", "0001234567-26-000004"],
        "primaryDocument": ["q.htm", "prospectus.htm", "8k.htm", "form4.xml"],
    }}}
    picked = parse_sec_submissions(submissions_fixture)
    assert [r["form"] for r in picked] == ["424B5", "8-K", "10-Q"]
    assert _risk_terms_missing("The company announced positive results.")
    def fake_body(filing, link):
        assert "Archives/edgar/data/1234567/" in link
        if filing["form"] == "424B5":
            return ("The company issued warrants to purchase 2,000,000 shares "
                    "at an exercise price of $1.50 per share, expiring "
                    "December 31, 2028. The offering consists of 3,000,000 "
                    "shares at a public offering price of $1.20 per share. "
                    "Convertible notes in the aggregate principal amount of "
                    "$5,000,000 with a conversion price of $1.10 per share "
                    "maturing June 30, 2027. The company may sell up to "
                    "$10,000,000 of shares under an at-the-market offering program.")
        return "No relevant terms."
    supplemented = supplement_risk_terms(
        "1234567", "The company announced positive results.",
        submissions_data=submissions_fixture, body_fetcher=fake_body)
    assert supplemented["sources"] and supplemented["sources"][0][0] == "424B5"
    supp_lines = build_risk_lines(supplemented["text"], 1.00, supplemented)
    supp_joined = "\n".join(supp_lines)
    assert "행사가 $1.50" in supp_joined and "전환가 $1.10" in supp_joined
    assert "조건 출처: SEC 424B5 공시" in supp_joined
    # 못 찾으면 어디까지 찾아봤는지 표시한다.
    empty_supp = supplement_risk_terms(
        "1234567", "Positive results.", submissions_data=submissions_fixture,
        body_fetcher=lambda filing, link: "Nothing here.")
    empty_lines = build_risk_lines(empty_supp["text"], 1.00, empty_supp)
    assert any("찾아봤지만" in line for line in empty_lines)
    # CIK 없으면 네트워크 없이 원래 본문 유지
    assert supplement_risk_terms("", "x")["text"] == "x"

    # ---- 원화 표시: 환율 파싱/변환/실패 시 생략 ----
    fx_parsed = parse_fx_response({
        "result": "success", "rates": {"KRW": 1400.0},
        "time_last_update_utc": "Sat, 19 Dec 2026 00:00:01 +0000"})
    assert fx_parsed == (1400.0, "Sat, 19 Dec 2026 00:00:01 +0000",
                         "open.er-api.com")
    assert parse_fx_response({"rates": {"KRW": 1350.5},
                              "date": "2026-12-19"})[0] == 1350.5
    assert parse_fx_response({"result": "error", "rates": {"KRW": 1400}}) is None
    assert parse_fx_response({"rates": {}}) is None
    assert parse_fx_response(None) is None
    assert _fmt_price_krw(1.20, rate=1400) == "약 1,680원 ($1.20)"
    assert _fmt_money_krw(1200, rate=1400) == "약 1,680,000원 ($1.2K)"
    # 환율 조회 실패: 캐시에 실패를 남기고 원화만 생략, 다시 조회하지 않는다.
    _FX_CACHE.update({"rate": None, "as_of": "", "source": "",
                      "fetched": False})
    fx_calls = []
    def failing_fx(url):
        fx_calls.append(url)
        raise RuntimeError("network down")
    assert get_usd_krw(fetch_func=failing_fx) is None
    assert get_usd_krw(fetch_func=failing_fx) is None
    assert len(fx_calls) == 1
    assert _fmt_price_krw(1.20) == "$1.20"
    assert fx_note_line() == ""
    # 환율 성공: 캐시되고 기준/출처 줄이 나온다.
    _FX_CACHE.update({"rate": None, "as_of": "", "source": "",
                      "fetched": False})
    ok_fx = lambda url: json.dumps({
        "result": "success", "rates": {"KRW": 1400.0},
        "time_last_update_utc": "Sat, 19 Dec 2026 00:00:01 +0000"})
    assert get_usd_krw(fetch_func=ok_fx) == 1400.0
    assert _fmt_price_krw(1.20) == "약 1,680원 ($1.20)"
    fx_note = fx_note_line()
    assert "1달러 = 약 1,400원" in fx_note and "open.er-api.com" in fx_note
    # 이후 테스트/실행에 영향 없게 캐시를 비우고 조회 비활성 유지
    _FX_CACHE.update({"rate": None, "as_of": "", "source": "",
                      "fetched": True})

    log("SELF-TEST", "통과")
    return 0


def main(argv=None):
    parser = argparse.ArgumentParser(description="미국 저가주 촉매 감지 텔레그램 봇")
    parser.add_argument("--dry-run", action="store_true", help="발송하지 않고 감지 결과만 출력")
    parser.add_argument("--watch", action="store_true", help="약 4분간 45초 간격으로 반복 수집")
    parser.add_argument("--test-telegram", action="store_true", help="텔레그램 테스트 메시지 발송")
    parser.add_argument("--self-test", action="store_true", help="네트워크 없이 내부 로직 점검")
    args = parser.parse_args(argv)

    if args.self_test:
        return self_test()
    if args.test_telegram:
        send_telegram("✅ <b>촉매 감지 봇 테스트</b>\n텔레그램 연결이 정상입니다.")
        log("텔레그램 테스트", "발송 완료")
        return 0
    if not args.dry_run and (not TELEGRAM_TOKEN or not TELEGRAM_CHAT_ID):
        log("설정 오류", "TELEGRAM_TOKEN과 TELEGRAM_CHAT_ID를 설정하세요.")
        return 2
    return run(dry_run=args.dry_run, watch=args.watch or os.environ.get("WATCH_MODE", "").lower() in ("1", "true", "yes"))


if __name__ == "__main__":
    sys.exit(main())
