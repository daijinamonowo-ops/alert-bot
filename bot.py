#!/usr/bin/env python3
"""
미국 저가주 촉매 감지 텔레그램 봇

핵심 원칙
- Nasdaq·NYSE·NYSE American 상장 종목 중 강한 촉매만 알린다.
- 가격을 확인할 수 있으면 $0.10 이상 $5 미만인 종목만 통과시킨다.
  가격 조회에 실패한 상장 종목은 버리지 않고 가격 확인 불가로 표시한다.
- 거래량과 워런트·전환사채·증자 같은 위험 요소는 제외 조건이 아니라
  수량·행사가·전환가·잠재 희석 물량까지 계산해 짧게 표시한다.
- SEC 8-K/6-K는 제목만 보지 않고 공시 본문과 Exhibit 첨부문서까지 읽는다.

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

# 가격을 확인할 수 있을 때 적용하는 필터다. 상한은 $5 '미만'이다.
MIN_PRICE = float(os.environ.get("MIN_PRICE", "0.10"))
MAX_PRICE = float(os.environ.get("MAX_PRICE", "5.00"))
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
SEC_8K_ATOM = (
    "https://www.sec.gov/cgi-bin/browse-edgar?action=getcurrent"
    "&type=8-K&company=&dateb=&owner=include&count=100&output=atom"
)
SEC_6K_ATOM = (
    "https://www.sec.gov/cgi-bin/browse-edgar?action=getcurrent"
    "&type=6-K&company=&dateb=&owner=include&count=100&output=atom"
)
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
# 가격을 확인할 수 있을 때만 $0.10 이상 $5 미만을 적용한다. 가격 조회 실패 종목은 버리지 않는다.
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
    ("임상/FDA", "Fast Track 지정", r"fast track designation|granted fast track", True),
    ("임상/FDA", "Breakthrough Therapy 지정", r"breakthrough therapy designation|granted breakthrough", True),
    ("임상/FDA", "Orphan Drug 지정", r"orphan drug designation|granted orphan", True),
    ("임상/FDA", "임상 개시·환자 등록", r"first patient (dosed|enrolled|treated)|enrollment (completed|complete)|patient enrollment|initiates? (a |the )?(phase|clinical)|commences? (a |the )?(phase|clinical)", False),
    ("임상/FDA", "임상 중단 해제", r"clinical hold (lifted|removed)|fda lifts clinical hold", True),

    # 계약 / 수주
    ("계약/수주", "정부·국방 계약 수주", r"(awarded|receives?|secures?|wins?|selected for).{0,90}(u\.?s\.? )?(government|department of defense|dod|army|navy|air force|nasa).{0,50}contract|(u\.?s\.? )?(government|department of defense|dod|army|navy|air force|nasa).{0,50}(awards?|contract award)", True),
    ("계약/수주", "계약 수주", r"(awarded|wins|won|secures|receives) (a |an |the )?.{0,40}contract|contract award", True),
    ("계약/수주", "대규모 공급·장기 계약", r"(multi-year|long-term|supply|definitive) (contract|agreement)|purchase order|initial order|large order", False),
    ("계약/수주", "신규 고객·프로젝트 선정", r"selected by|new customer|major customer|project award", False),

    # 인수합병 / 투자 / 매각
    ("인수합병/투자", "인수·합병 확정 발표", r"definitive (merger|acquisition) agreement|merger agreement|agrees? to acquire|to be acquired by|all-stock merger|business combination agreement", True),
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
    ("파트너십/라이선스", "독점 라이선스·글로벌 권리 계약", r"exclusive (license|licensing|rights|distribution)|global (license|licensing|rights)|worldwide (license|licensing|rights)", True),
    ("파트너십/라이선스", "라이선스 계약", r"licensing agreement|license agreement|distribution agreement", False),
    ("파트너십/라이선스", "글로벌 협력·공동 사업", r"global partnership|co-development|research collaboration|commercialization agreement", False),

    # 실적 / 사업
    ("실적/사업", "역대 최고 매출·실적", r"record (revenue|sales|earnings|net income)", True),
    ("실적/사업", "매출 증가·실적 개선", r"revenue (growth|increased|increase)|sales growth|raises guidance|raised guidance|raises outlook|improved profitability", False),
    ("실적/사업", "흑자 전환", r"turned profitable|achieves profitability|positive net income|first profitable", True),
    ("실적/사업", "신규 사업·상업 생산", r"new business|enters? (the )?.{0,30}market|commercial production|begins? commercial", False),
    ("실적/사업", "정부 보조금·지원금", r"government grant|federal grant|grant award|government funding|subsidy award", False),
    ("실적/사업", "대규모 자금 조달·투자 유치", r"secures? .{0,30}(financing|funding|investment)|closes? .{0,30}(financing|funding)", False),

    # 부정적·희석 공시도 숨기지 않고 알린다.
    ("부정/희석 공시", "공모·유상증자 발표", r"public offering|registered direct offering|underwritten offering|private placement|offering of (common stock|shares)", False),
    ("부정/희석 공시", "역분할 발표", r"reverse stock split|reverse split", False),
    ("부정/희석 공시", "상장 유지 위험", r"deficiency notice|minimum bid price|delisting|nasdaq.{0,40}non-compliance|listing compliance", False),
    ("부정/희석 공시", "Going Concern·채무불이행", r"going concern|event of default|debt default|bankruptcy|chapter 11", False),
    ("부정/희석 공시", "임상 실패·임상 중단", r"failed to meet|did not meet|missed (its |the )?primary endpoint|clinical hold|trial discontinued|study terminated", False),
    ("부정/희석 공시", "합병·계약 해지", r"merger agreement terminated|terminates? (the )?(merger|acquisition) agreement|contract termination", False),
]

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


def fetch_text(url, headers=None, timeout=25, retries=3):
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
            if e.code not in (408, 429, 500, 502, 503, 504) or attempt == retries:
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
def send_telegram(message):
    if not TELEGRAM_TOKEN or not TELEGRAM_CHAT_ID:
        raise RuntimeError("TELEGRAM_TOKEN 또는 TELEGRAM_CHAT_ID 환경변수가 없습니다.")
    url = f"https://api.telegram.org/bot{TELEGRAM_TOKEN}/sendMessage"
    payload = json.dumps({
        "chat_id": TELEGRAM_CHAT_ID,
        "text": message[:4096],
        "parse_mode": "HTML",
        "disable_web_page_preview": True,
    }).encode("utf-8")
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


def load_sec_tickers():
    for url in SEC_TICKER_URLS:
        try:
            raw = json.loads(fetch_text(url, headers={"Accept": "application/json"}, timeout=30))
            by_ticker, by_cik = parse_sec_tickers(raw)
            if by_ticker:
                log("SEC 티커 로드", len(by_ticker), "개")
                return by_ticker, by_cik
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


def detect_catalysts(text):
    matches, seen_labels = [], set()
    for category, label, pattern, strong in CATALYST_RULES:
        if label in seen_labels:
            continue
        match = re.search(pattern, text or "", flags=re.I)
        if match:
            evidence = _evidence_sentence(text, match.start(), match.end())
            # 해지·철회·실패 문맥의 키워드는 긍정 촉매로 세지 않는다.
            if label not in NEGATIVE_LABELS and re.search(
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


def _parse_warrants(text):
    sentences = _relevant_sentences(text, r"\bwarrants?\b")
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
                r"(?:expire[sd]?|expiration date(?: is)?)\s+(?:on\s+)?"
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
    return {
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
    shares = max(share_counts) if share_counts else None
    if shares is None and principal and price:
        shares = principal / price
    return {
        "principal": principal,
        "price": price,
        "prices": prices,
        "shares": shares,
        "maturity": maturity,
        "interest": interest,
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
        if re.search(required_pattern, sentence, re.I):
            return re.sub(r"\s+", " ", sentence).strip()[:200]
    return ""


def build_risk_lines(text, current_price=None):
    """감지된 위험만, 조건과 잠재 물량까지 계산해 짧은 줄로 만든다."""
    lines = []
    immediate_shares = 0.0
    potential_shares = 0.0

    warrants = _parse_warrants(text)
    if warrants:
        total = sum(entry["count"] for entry in warrants["entries"])
        potential_shares += total
        details = []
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
        if warrants["prefunded"]:
            details.append("프리펀드라 현재가와 무관하게 사실상 즉시 전환 가능")
        elif warrants["prices"] and current_price:
            lowest = min(warrants["prices"])
            if lowest > float(current_price):
                details.append("행사가를 넘어야 행사 유인이 생김")
            else:
                details.append("이미 행사 유인 구간")
        if warrants["blocker"]:
            details.append(f"보유 한도 {warrants['blocker']}")
        if warrants["expiration"]:
            details.append(f"만료 {warrants['expiration']}")
        if not details:
            details.append(f"본문 언급: \"{warrants['evidence'][:160]}\"")
            details.append("수량·행사가 확인 불가")
        lines.append("⚠️ 워런트: " + " · ".join(details))

    convertibles = _parse_convertibles(text)
    if convertibles:
        if convertibles["shares"]:
            potential_shares += convertibles["shares"]
        details = []
        if convertibles["principal"]:
            details.append(f"원금 {_fmt_money(convertibles['principal'])}")
        if convertibles["interest"]:
            details.append(f"금리 {convertibles['interest']}")
        if convertibles["price"]:
            item = f"전환가 {_fmt_price(convertibles['price'])}"
            distance = _distance_text(convertibles["price"], current_price)
            if distance:
                item += f"({distance})"
            details.append(item)
            if current_price:
                if convertibles["price"] > float(current_price):
                    details.append("전환가를 넘어야 전환 가치 우위")
                else:
                    details.append("이미 전환 가치 우위 구간")
        if convertibles["shares"]:
            details.append(f"전환 시 약 {_fmt_shares(convertibles['shares'])}")
        if convertibles["maturity"]:
            details.append(f"만기 {convertibles['maturity']}")
        if not details:
            details.append(f"본문 언급: \"{convertibles['evidence'][:160]}\"")
            details.append("원금·전환가 확인 불가")
        lines.append("⚠️ 전환사채: " + " · ".join(details))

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
            details.append(f"본문 언급: \"{offering['evidence'][:160]}\"")
            details.append("수량·발행가 확인 불가")
        lines.append("⚠️ 증자: " + " · ".join(details))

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
            details.append(f"본문 언급: \"{atm['evidence'][:160]}\"")
            details.append("한도 확인 불가")
        lines.append("⚠️ ATM: " + " · ".join(details))

    shelf = _parse_shelf_or_resale(text)
    if shelf and (shelf["amount"] or shelf["shares"]):
        details = []
        if shelf["amount"]:
            details.append(f"등록 한도 {_fmt_money(shelf['amount'])}")
        if shelf["shares"]:
            details.append(f"재판매 등록 {_fmt_shares(shelf['shares'])}")
        lines.append("⚠️ 선반등록/재판매: " + " · ".join(details))

    reverse = _concrete_risk_evidence(
        text,
        r"reverse (?:stock )?split",
        r"announc|effect|effective|approved|1-for-\d+|one-for-",
    )
    if reverse:
        ratio = re.search(r"1-for-(\d+)", reverse, re.I)
        lines.append(
            "⚠️ 역분할: " + (f"1-for-{ratio.group(1)}" if ratio else reverse[:160])
        )

    listing = _concrete_risk_evidence(
        text,
        r"deficiency notice|minimum bid price|delisting|non-compliance|listing compliance",
        r"received|notice|determination|non-compliance|failed to|not in compliance",
    )
    if listing:
        lines.append(f"⚠️ 상장 위험: \"{listing[:180]}\"")

    going = _concrete_risk_evidence(
        text,
        r"going concern|event of default|debt default|bankruptcy|chapter 11",
        r"substantial doubt|going concern|occurred|notice of default|filed|petition",
    )
    if going:
        lines.append(f"⚠️ 존속/채무 위험: \"{going[:180]}\"")

    total_new = immediate_shares + potential_shares
    if total_new:
        parts = []
        if immediate_shares:
            parts.append(f"즉시 발행 {_fmt_shares(immediate_shares)}")
        if potential_shares:
            parts.append(f"행사·전환·ATM 가능 약 {_fmt_shares(potential_shares)}")
        outstanding = _shares_outstanding(text)
        if outstanding:
            parts.append(
                f"발행주식 {_fmt_shares(outstanding)} 대비 약 {total_new / outstanding * 100:.1f}%"
            )
        else:
            parts.append("발행주식수 확인 불가라 희석률은 계산 불가")
        lines.append(f"잠재 희석 물량: 약 {_fmt_shares(total_new)} (" + " · ".join(parts) + ")")

    return lines[:7]


# ============================================================
# RSS / Atom 수집
# ============================================================
def fetch_feed_items(url, source):
    raw = fetch_text(url, timeout=30)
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
        m = re.search(r"\((\d{6,10})\)\s*\(Filer\)", title, re.I)
        if m:
            cik = m.group(1).lstrip("0")
        company = ""
        m = re.match(r"(?:8-K|6-K)\s*-\s*(.+?)\s*\(\d{6,10}\)", title, re.I)
        if m:
            company = m.group(1).strip()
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
            "body": "",
        })
    return items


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


def fetch_sec_filing_body(item):
    base = sec_filing_base(item.get("link", ""), item.get("description", ""))
    if not base:
        # 인덱스를 만들 수 없으면 링크 페이지 자체라도 읽는다.
        if item.get("link"):
            return clean_text(fetch_text(item["link"], timeout=30))[:300_000]
        return ""

    index = json.loads(fetch_text(base + "index.json", headers={"Accept": "application/json"}, timeout=30))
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
    for _, name, doc_type in candidates[:6]:
        url = base + urllib.parse.quote(name)
        try:
            time.sleep(0.12)  # SEC 권장 요청 간격 준수
            text = clean_text(fetch_text(url, timeout=30))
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


def fetch_pr_body(item):
    if not item.get("link"):
        return ""
    return clean_text(fetch_text(item["link"], timeout=30))[:300_000]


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


def enrich_item(item, by_ticker, by_cik):
    """제목·요약만으로 부족하면 원문 본문까지 읽는다. SEC는 항상 본문을 읽는다."""
    base_text = f"{item['title']}\n{item['description']}"
    if item["source"].startswith("SEC 공시"):
        try:
            item["body"] = fetch_sec_filing_body(item)
        except Exception as e:
            log("수집 실패", "SEC 공시 본문", item.get("link", ""), repr(e))
    elif not find_tickers(base_text, by_ticker, by_cik, item.get("cik", "")) or not strong_matches(detect_catalysts(base_text)):
        try:
            item["body"] = fetch_pr_body(item)
        except Exception as e:
            log("수집 실패", "뉴스 원문", item.get("link", ""), repr(e))
    return f"{base_text}\n{item.get('body', '')}"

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


def get_alpaca_info(ticker):
    info = {
        "price": None, "volume": None, "avg_volume": None,
        "ratio": None, "note": "",
    }
    if not ALPACA_API_KEY or not ALPACA_SECRET_KEY:
        info["note"] = "Alpaca 키가 설정되지 않아 확인 불가"
        return info
    symbol = urllib.parse.quote(ticker.replace(".", "-"), safe="")
    try:
        snap = _alpaca_get(f"/v2/stocks/{symbol}/snapshot?feed=iex")
        latest = snap.get("latestTrade") or {}
        daily = snap.get("dailyBar") or {}
        info["price"] = latest.get("p") or daily.get("c")
        info["volume"] = daily.get("v")
    except Exception as e:
        log("수집 실패", "Alpaca snapshot", ticker, repr(e))
        info["note"] = "Alpaca 시세 조회 실패"
    try:
        start = (datetime.now(timezone.utc) - timedelta(days=45)).strftime("%Y-%m-%d")
        bars_data = _alpaca_get(
            f"/v2/stocks/{symbol}/bars?timeframe=1Day&start={start}"
            f"&limit=30&feed=iex&sort=desc"
        )
        bars = bars_data.get("bars") or []
        today = datetime.now(timezone.utc).strftime("%Y-%m-%d")
        past_volumes = [
            float(b["v"]) for b in bars
            if b.get("v") is not None and not str(b.get("t", "")).startswith(today)
        ][:20]
        if past_volumes:
            info["avg_volume"] = sum(past_volumes) / len(past_volumes)
        if info["volume"] is None and bars:
            info["volume"] = bars[0].get("v")
        if info["price"] is None and bars:
            info["price"] = bars[0].get("c")
    except Exception as e:
        log("수집 실패", "Alpaca bars", ticker, repr(e))
        if not info["note"]:
            info["note"] = "Alpaca 거래량 조회 실패"
    if info["volume"] is not None and info["avg_volume"]:
        info["ratio"] = float(info["volume"]) / float(info["avg_volume"])
    return info


def _fmt_num(value):
    return f"{float(value):,.0f}주" if value is not None else "확인 불가"


def format_alert(number, ticker, company, item, matches, risks, market, exchange="", full_text=""):
    """강한 촉매와 실제 위험 조건만 짧게 보여준다."""
    esc = lambda s: html.escape(str(s or ""))
    price = market.get("price")
    price_text = _fmt_price(price) if price is not None else "가격 확인 불가"
    lines = [
        f"🚨 <b>ALERT #{number} · {esc(ticker)} · {esc(exchange or '거래소 확인 불가')} · {esc(price_text)}</b>",
    ]
    meta = [company or "회사명 확인 불가", item.get("source", "")]
    published_dt = item.get("published_dt")
    if published_dt:
        kst = timezone(timedelta(hours=9))
        meta.append(published_dt.astimezone(kst).strftime("%m/%d %H:%M KST"))
    elif item.get("published"):
        meta.append(str(item["published"])[:40])
    lines.append(esc(" · ".join(str(part) for part in meta if part)))

    title = re.sub(r"\s+", " ", item.get("title", "")).strip()
    if title and not re.match(r"(?:8-K|6-K)\s*-", title, re.I):
        lines.append(f"<b>{esc(title[:180])}</b>")

    shown_matches = strong_matches(matches)[:3]
    if shown_matches:
        labels = ", ".join(match["label"] for match in shown_matches)
        extra = len(strong_matches(matches)) - len(shown_matches)
        if extra > 0:
            labels += f" 외 {extra}개"
        lines.append(f"🔥 <b>강한 촉매:</b> {esc(labels)}")
        for match in shown_matches:
            if match.get("evidence"):
                lines.append(f"근거: “{esc(match['evidence'][:220])}”")

    volume = market.get("volume")
    ratio = market.get("ratio")
    if volume is not None or ratio is not None:
        volume_text = _fmt_num(volume) if volume is not None else "확인 불가"
        ratio_text = f"평균 대비 {ratio:.2f}배" if ratio is not None else "평균 대비 확인 불가"
        lines.append(f"거래량: {volume_text} · {ratio_text} (Alpaca IEX)")
    elif market.get("note"):
        lines.append(f"거래량: 확인 불가 ({esc(market['note'])})")

    risk_lines = build_risk_lines(full_text, price) if full_text else []
    if risk_lines:
        lines.extend(esc(line) for line in risk_lines)
    else:
        lines.append("위험: 본문에서 워런트·전환사채·증자·ATM 조건 확인 안 됨")

    if item.get("link"):
        lines.append(
            f'<a href="{html.escape(item["link"], quote=True)}">원문 열기</a>'
            " · 키워드 감지 결과이므로 매매 전 원문 확인 필요"
        )
    else:
        lines.append("키워드 감지 결과이므로 매매 전 원문 확인 필요")
    return "\n".join(lines)[:4096]


# ============================================================
# 메인
# ============================================================
def run(dry_run=False):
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

    def persist():
        alerts["counter"] = counter
        alerts["sent"] = sent
        save_json(SEEN_FILE, seen)
        save_json(WATCHLIST_FILE, watchlist)
        save_json(ALERTS_FILE, alerts)

    by_ticker, by_cik = load_sec_tickers()
    if not by_ticker:
        log("수집 실패", "SEC 티커 목록을 불러오지 못해 이번 실행을 중단합니다.")
        return 1

    feeds = [(PR_NEWSWIRE_RSS, "PR Newswire"), (SEC_8K_ATOM, "SEC 공시 (8-K)"), (SEC_6K_ATOM, "SEC 공시 (6-K)")]
    cutoff = None
    if LOOKBACK_HOURS > 0:
        cutoff = datetime.now(timezone.utc) - timedelta(hours=LOOKBACK_HOURS)

    total = sent_count = 0
    stop = False
    for feed_url, source in feeds:
        if stop:
            break
        try:
            items = fetch_feed_items(feed_url, source)
            log("수집 완료", source, len(items), "건")
        except Exception as e:
            log("수집 실패", source, feed_url, repr(e))
            continue

        for item in items:
            if stop:
                break
            total += 1
            item_id = str(item.get("id") or item.get("link") or item.get("title"))
            if not item_id or item_id in seen:
                continue
            published_dt = item.get("published_dt")
            if cutoff and published_dt and published_dt < cutoff:
                seen[item_id] = datetime.now(timezone.utc).isoformat()
                continue

            full_text = enrich_item(item, by_ticker, by_cik)
            all_matches = detect_catalysts(catalyst_text(item, full_text))
            matches = strong_matches(all_matches) if STRONG_ONLY else all_matches
            if not matches:
                general = ", ".join(m["label"] for m in all_matches[:3])
                log("강한 촉매 없음", source, general or "감지 없음", item["title"][:120])
                seen[item_id] = datetime.now(timezone.utc).isoformat()
                continue
            tickers = find_tickers(full_text, by_ticker, by_cik, item.get("cik", ""))
            if not tickers:
                log("티커 확인 불가", source, item["title"][:120])
                seen[item_id] = datetime.now(timezone.utc).isoformat()
                continue

            risks = {}
            item_fully_processed = True
            for ticker in tickers:
                info = by_ticker.get(ticker, {})
                exchange = info.get("exchange", "") or infer_exchange_from_text(ticker, full_text)
                # OTC·비상장 종목은 제외한다.
                if exchange.lower() not in ALLOWED_EXCHANGES:
                    log("거래소 제외", ticker, exchange or "거래소 확인 불가", item["title"][:100])
                    continue
                # 워런트·유닛·신주인수권 자체는 보통주가 아니므로 제외한다.
                if re.search(r"\b(warrants?|units?|rights?|preferred|depositary|notes?|debentures?)\b", info.get("name", ""), re.I):
                    log("증권종류 제외", ticker, info.get("name", "")[:80])
                    continue
                dedupe_key = f"{item_id}|{ticker}"
                if dedupe_key in sent:
                    continue
                if sent_count >= MAX_ALERTS_PER_RUN:
                    log("알림 상한 도달", f"이번 실행 {MAX_ALERTS_PER_RUN}건, 나머지는 다음 실행에서 발송")
                    item_fully_processed = False
                    stop = True
                    break
                company = item.get("company") or by_ticker.get(ticker, {}).get("name", "")
                market = get_alpaca_info(ticker)
                if not is_price_allowed(market.get("price")):
                    log("가격 범위 제외", ticker, market["price"],
                        f"${MIN_PRICE:.2f} 이상 ${MAX_PRICE:.2f} 미만 아님", item["title"][:100])
                    continue
                number = counter + 1
                message = format_alert(
                    number, ticker, company, item, matches, risks, market, exchange, full_text
                )
                if dry_run:
                    log("DRY-RUN 알림 예정", f"#{number}", ticker, item["title"][:120])
                    print(message)
                    print("-" * 60, flush=True)
                    counter = number
                    sent[dedupe_key] = "dry-run"
                    sent_count += 1
                    continue
                try:
                    send_telegram(message)
                except Exception as e:
                    # 전송 실패 시 번호·seen·sent를 확정하지 않아 다음 실행에서 재시도한다.
                    log("텔레그램 전송 실패", ticker, item["title"][:120], repr(e))
                    item_fully_processed = False
                    continue
                counter = number
                sent[dedupe_key] = datetime.now(timezone.utc).isoformat()
                sent_count += 1
                watchlist[ticker] = {
                    "company": company,
                    "exchange": exchange,
                    "added_at": datetime.now(timezone.utc).isoformat(),
                    "source": source,
                    "title": item["title"],
                    "link": item["link"],
                    "catalysts": [m["label"] for m in matches],
                }
                persist()  # 발송 직후 저장해 재실행 중복을 줄인다.
                log("알림 발송", f"#{counter}", ticker, item["title"][:120])
                time.sleep(0.4)

            if item_fully_processed and not dry_run:
                seen[item_id] = datetime.now(timezone.utc).isoformat()
                persist()

    if not dry_run:
        persist()
    log("실행 완료", f"확인 {total}건", f"알림 {sent_count}건", f"누적 번호 #{counter}")
    return 0


def self_test():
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

    # 가격 필터: $5 exactly도 제외한다.
    assert is_price_allowed(0.10)
    assert is_price_allowed(4.9999)
    assert not is_price_allowed(5.00)
    assert not is_price_allowed(269.20)
    assert is_price_allowed(None)

    # 짧은 알림 형식
    item = {
        "title": "ABCD Announces Positive Phase 2 Results",
        "source": "SEC 공시 (8-K)",
        "published": "",
        "published_dt": None,
        "link": "https://www.sec.gov/example",
    }
    message = format_alert(
        91, "ABCD", "ABCD Therapeutics Inc", item, matches, {},
        {"price": 1.00, "volume": 1_200_000, "avg_volume": 400_000,
         "ratio": 3.0, "note": ""},
        "Nasdaq", text,
    )
    assert "ALERT #91 · ABCD · Nasdaq · $1.00" in message
    assert "강한 촉매" in message and "워런트" in message
    assert "본문에서 확인되지 않음" not in message
    assert len(message.splitlines()) <= 12
    log("SELF-TEST", "통과")
    return 0


def main(argv=None):
    parser = argparse.ArgumentParser(description="미국 저가주 촉매 감지 텔레그램 봇")
    parser.add_argument("--dry-run", action="store_true", help="발송하지 않고 감지 결과만 출력")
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
    return run(dry_run=args.dry_run)


if __name__ == "__main__":
    sys.exit(main())
