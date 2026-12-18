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

    # AI / 기술 / 제품
    ("AI/기술", "AI 기술·플랫폼 발표", r"(launches|announces|unveils|introduces|deploys).{0,60}(artificial intelligence|ai platform|ai technology|ai solution|generative ai)", False),
    ("AI/기술", "반도체·로봇·양자·데이터센터", r"(launches|announces|unveils|introduces|deploys|commercializes).{0,60}(semiconductor|ai chip|robot|quantum|data center)", False),
    ("AI/기술", "기술 상용화·제품 출시·양산", r"commercial launch|commercial deployment|commercial production|mass production|product launch|now commercially available|begins? production", True),
    ("AI/기술", "특허 취득", r"patent (granted|issued|allowed)|granted a patent|patent award", False),

    # 에너지 / 자원 / 우주
    ("에너지/자원/우주", "자원 발견·시추 결과", r"(gold|lithium|uranium|rare earth|copper|oil|gas|mineral) discovery|discovery of|drilling results|high-grade (gold|lithium|uranium|copper|mineral)|assay results", True),
    ("에너지/자원/우주", "자원량 발표", r"resource estimate|mineral resource|indicated resource|inferred resource|reserve estimate", False),
    ("에너지/자원/우주", "우주·위성 계약", r"satellite contract|space contract|launch contract|nasa award", True),
    ("에너지/자원/우주", "리튬·우라늄·희토류 사업 발표", r"(lithium|uranium|rare earth).{0,50}(project|acquisition|agreement|production|discovery|resource)", False),

    # 파트너십 / 라이선스
    ("파트너십/라이선스", "전략적 파트너십", r"strategic partnership|strategic collaboration|joint venture|collaboration agreement", False),
    ("파트너십/라이선스", "라이선스·독점 계약", r"licensing agreement|license agreement|exclusive (license|partnership|agreement|distribution)|distribution agreement", True),
    ("파트너십/라이선스", "글로벌 협력·공동 사업", r"global partnership|co-development|research collaboration|commercialization agreement", False),

    # 실적 / 사업
    ("실적/사업", "역대 최고 매출·실적", r"record (revenue|sales|earnings|quarter|results)", True),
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

# 위험 요소: 알림을 막지 않고 별도로 표시한다.
RISK_RULES = {
    "워런트": [r"pre-funded warrant", r"\bwarrants?\b", r"warrant exercise"],
    "전환사채": [r"convertible (note|debenture|preferred|security)", r"conversion price"],
    "증자": [r"public offering", r"registered direct offering", r"underwritten offering",
             r"private placement", r"offering of (common stock|shares)", r"shares outstanding increased"],
    "ATM": [r"at-the-market", r"\batm (offering|program|facility)\b", r"equity distribution agreement"],
    "희석 가능성": [r"\bdilution\b", r"\bdilutive\b", r"shelf registration", r"resale registration",
                 r"selling stockholders", r"equity line", r"standby equity"],
    "상장 위험": [r"deficiency notice", r"minimum bid price", r"delisting", r"going concern",
                r"reverse stock split", r"trading suspension", r"event of default"],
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

    def add(ticker, name, cik):
        ticker = str(ticker or "").upper().strip()
        name = str(name or "").strip()
        cik = str(cik or "").strip().lstrip("0")
        if not ticker or not re.fullmatch(r"[A-Z][A-Z0-9.\-]{0,9}", ticker):
            return
        # 같은 티커가 여러 번 나오면 이름이 있는 항목을 우선한다.
        if ticker not in by_ticker or (name and not by_ticker[ticker].get("name")):
            by_ticker[ticker] = {"name": name, "cik": cik}
        if cik:
            by_cik.setdefault(cik, []).append(ticker)

    if isinstance(raw, dict) and "fields" in raw and "data" in raw:
        fields = [str(f).lower() for f in raw["fields"]]
        for row in raw["data"]:
            item = dict(zip(fields, row))
            add(item.get("ticker"), item.get("name") or item.get("title"), item.get("cik") or item.get("cik_str"))
    elif isinstance(raw, dict):
        for row in raw.values():
            if isinstance(row, dict):
                add(row.get("ticker"), row.get("title") or row.get("name"),
                    row.get("cik_str") or row.get("cik"))
    elif isinstance(raw, list):
        for row in raw:
            if isinstance(row, dict):
                add(row.get("ticker"), row.get("title") or row.get("name"),
                    row.get("cik_str") or row.get("cik"))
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


def find_tickers(text, by_ticker, by_cik, cik_hint=""):
    found = []

    def add(ticker):
        ticker = (ticker or "").upper().strip()
        if ticker in by_ticker and ticker not in found:
            found.append(ticker)

    # 1) SEC 공시는 CIK가 가장 정확하다.
    cik = str(cik_hint or "").strip().lstrip("0")
    if cik and cik in by_cik:
        for ticker in by_cik[cik]:
            add(ticker)
        if found:
            return found

    upper = (text or "").upper()
    # 2) (NASDAQ: ABCD), NYSE: ABCD, OTC: ABCD, Ticker: ABCD, $ABCD
    for pattern in (
        r"\((?:NASDAQ|NYSE(?:\s+AMERICAN)?|AMEX|OTC(?:QX|QB)?)\s*:\s*([A-Z][A-Z0-9.\-]{0,9})\)",
        r"\b(?:NASDAQ|NYSE(?:\s+AMERICAN)?|AMEX|OTC(?:QX|QB)?)\s*:\s*\$?([A-Z][A-Z0-9.\-]{0,9})\b",
        r"\bTICKER(?:\s+SYMBOL)?\s*[:\-]\s*\$?([A-Z][A-Z0-9.\-]{0,9})\b",
        r"\$([A-Z][A-Z0-9.\-]{0,9})\b",
    ):
        for match in re.findall(pattern, upper):
            add(match)
    if found:
        return found[:5]

    # 3) 회사명 일치. 긴 이름부터 검사해 부분 일치를 줄인다.
    normalized_text = " " + normalize_company(upper) + " "
    candidates = []
    for ticker, info in by_ticker.items():
        name = normalize_company(info.get("name", ""))
        if len(name) >= 6 and f" {name} " in normalized_text:
            candidates.append((len(name), ticker))
    for _, ticker in sorted(candidates, reverse=True)[:5]:
        add(ticker)
    return found


# ============================================================
# 촉매 / 위험 감지
# ============================================================
def detect_catalysts(text):
    low = (text or "").lower()
    matches, seen_labels = [], set()
    for category, label, pattern, strong in CATALYST_RULES:
        if label in seen_labels:
            continue
        m = re.search(pattern, low, flags=re.I)
        if m:
            matches.append({
                "category": category,
                "label": label,
                "evidence": re.sub(r"\s+", " ", m.group(0)).strip()[:120],
                "strong": strong,
                "negative": label in NEGATIVE_LABELS,
            })
            seen_labels.add(label)
    return matches


def catalyst_strength(matches):
    if matches and all(m["negative"] for m in matches):
        return "부정적 촉매"
    if any(m["strong"] and not m["negative"] for m in matches):
        return "강한 촉매"
    return "일반 촉매"


def detect_risks(text):
    low = (text or "").lower()
    risks = {}
    for label, patterns in RISK_RULES.items():
        evidence = []
        for pattern in patterns:
            m = re.search(pattern, low, flags=re.I)
            if m:
                evidence.append(re.sub(r"\s+", " ", m.group(0)).strip()[:80])
        risks[label] = evidence
    return risks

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
        m = re.match(r"8-K\s*-\s*(.+?)\s*\(\d{6,10}\)", title, re.I)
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


def enrich_item(item, by_ticker, by_cik):
    """제목·요약만으로 부족하면 원문 본문까지 읽는다. SEC는 항상 본문을 읽는다."""
    base_text = f"{item['title']}\n{item['description']}"
    if item["source"] == "SEC 공시":
        try:
            item["body"] = fetch_sec_filing_body(item)
        except Exception as e:
            log("수집 실패", "SEC 8-K 본문", item.get("link", ""), repr(e))
    elif not find_tickers(base_text, by_ticker, by_cik, item.get("cik", "")) or not detect_catalysts(base_text):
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


def format_alert(number, ticker, company, item, matches, risks, market):
    esc = lambda s: html.escape(str(s or ""))
    lines = [
        f"🚨 <b>ALERT #{number}</b>",
        "",
        f"종목: <b>{esc(ticker)}</b>",
        f"회사명: {esc(company or '확인 불가')}",
        f"가격: {'$' + format(float(market['price']), ',.4f') if market.get('price') is not None else '확인 불가'}",
        f"출처: {esc(item['source'])}",
    ]
    if item.get("published"):
        lines.append(f"발표 시각: {esc(item['published'][:80])}")
    lines += ["", f"<b>{esc(item['title'][:300])}</b>", "", "[촉매]"]
    for m in matches:
        lines.append(f"- {esc(m['category'])}: {esc(m['label'])}")
    lines += ["", "[촉매 강도]", catalyst_strength(matches), "", "[거래량 정보]"]
    ratio = market.get("ratio")
    lines += [
        f"- 최근 거래량: {_fmt_num(market.get('volume'))}",
        f"- 평균 거래량(최근 20거래일): {_fmt_num(market.get('avg_volume'))}",
        f"- 거래량 비율: {ratio:.2f}배" if ratio is not None else "- 거래량 비율: 확인 불가",
        f"- 2배 여부: {'예' if ratio is not None and ratio >= 2 else '아니오' if ratio is not None else '확인 불가'}",
        f"- 3배 여부: {'예' if ratio is not None and ratio >= 3 else '아니오' if ratio is not None else '확인 불가'}",
    ]
    if market.get("note"):
        lines.append(f"- 비고: {esc(market['note'])}")
    lines.append("- Alpaca IEX 기준이며 전체 거래소 통합 거래량이 아닙니다.")
    if market.get("price") is not None:
        in_range = MIN_PRICE <= float(market["price"]) <= MAX_PRICE
        lines.append(
            f"- 참고 가격 범위(${MIN_PRICE:.2f}~${MAX_PRICE:.2f}): "
            f"{'범위 안' if in_range else '범위 밖 (그래도 알림 발송)'}"
        )
    lines += ["", "[위험 요소]"]
    for label in ("워런트", "전환사채", "증자", "ATM", "희석 가능성", "상장 위험"):
        evidence = risks.get(label) or []
        lines.append(f"- {label}: {'감지됨' if evidence else '본문에서 확인되지 않음'}")
    if item.get("link"):
        lines += ["", "[원문]", f'<a href="{html.escape(item["link"], quote=True)}">뉴스·공시 원문 열기</a>']
    lines += [
        "",
        "[주의]",
        "거래량·가격·위험 요소는 참고 정보이며, 촉매가 감지되면 이와 무관하게 알림을 발송합니다.",
        "키워드 감지 결과이므로 매매 전 원문을 직접 확인하세요.",
    ]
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

    feeds = [(PR_NEWSWIRE_RSS, "PR Newswire"), (SEC_8K_ATOM, "SEC 공시")]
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
            matches = detect_catalysts(full_text)
            if not matches:
                log("촉매 없음", source, item["title"][:120])
                seen[item_id] = datetime.now(timezone.utc).isoformat()
                continue
            tickers = find_tickers(full_text, by_ticker, by_cik, item.get("cik", ""))
            if not tickers:
                log("티커 확인 불가", source, item["title"][:120])
                seen[item_id] = datetime.now(timezone.utc).isoformat()
                continue

            risks = detect_risks(full_text)
            item_fully_processed = True
            for ticker in tickers:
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
                number = counter + 1
                message = format_alert(number, ticker, company, item, matches, risks, market)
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
    # SEC title 형식
    by_ticker, by_cik = parse_sec_tickers({
        "0": {"cik_str": 1234567, "ticker": "ABCD", "title": "ABCD Therapeutics Inc"}
    })
    assert by_ticker["ABCD"]["name"] == "ABCD Therapeutics Inc"
    assert find_tickers("8-K - ABCD Therapeutics Inc (0001234567) (Filer)",
                        by_ticker, by_cik, "1234567") == ["ABCD"]
    assert find_tickers("ABCD Announces Results (NASDAQ: ABCD)",
                        by_ticker, by_cik) == ["ABCD"]
    # 촉매와 위험 요소 동시 감지
    text = ("Phase 2 trial met its primary endpoint. The company also issued "
            "pre-funded warrants and may use an at-the-market offering.")
    matches = detect_catalysts(text)
    labels = {m["label"] for m in matches}
    assert "주요 평가지표 달성" in labels
    assert catalyst_strength(matches) == "강한 촉매"
    risks = detect_risks(text)
    assert risks["워런트"] and risks["ATM"]
    # 거래량·가격 정보가 없어도 메시지 생성 가능
    item = {"title": "ABCD Phase 2 Results", "source": "SEC 공시",
            "published": "", "link": "https://www.sec.gov/example"}
    message = format_alert(1, "ABCD", "ABCD Therapeutics Inc", item, matches, risks,
                           {"price": None, "volume": None, "avg_volume": None,
                            "ratio": None, "note": "확인 불가"})
    assert "ALERT #1" in message and "워런트: 감지됨" in message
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
