from __future__ import annotations

import argparse
import json
import os
import re
import sqlite3
import ssl
import time
import unicodedata
import urllib.error
import urllib.parse
import urllib.request
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple

try:
    import certifi
except ImportError:
    certifi = None

DEFAULT_DB_PATH = Path("ancient_greek.db")
DEFAULT_MODEL = "gemini-3.5-flash-lite"
GEMINI_API_BASE = "https://generativelanguage.googleapis.com/v1beta/models"

LSJ_TOKEN_RE = re.compile(r"⟪(D|B|G)⟫([\s\S]*?)⟪/\1⟫")
INNER_TAG_RE = re.compile(r"⟪/?[^⟫]+⟫")
WHITESPACE_RE = re.compile(r"\s+")
CF_CUT_RE = re.compile(r"(?:^|[\s,;:\x28\x5b])cf\.", re.IGNORECASE)
GAP_BREAK_RE = re.compile(
    r"[,;:!?.—\-\x28\x29\x5b\x5d]|(?:\b(?:or|and|nor|but|with|without|c|gen|dat|acc|nom|voc|inf|part|subj|opt|impv|med|pass|act|intr|trans|abs|sc|cf|etc)\b)",
    re.IGNORECASE,
)

LSJ_NON_DEF_ABBREV_RE = re.compile(
    r"^(?:cf|v\.l|f\.l|s\.v\.l|abs|absol|med|pass|act|impf|aor|fut|pf|plpf|"
    r"inf|part|subj|opt|impv|imper|c|etc|ib|id|sc|sq|sqq|prob|dub|"
    r"falsa|fort|leg|om|codd|al|poet|adv|subst|adj|opp|freq|later|prop|"
    r"metaph|esp|gen|dat|acc|nom|voc|sg|pl|du|masc|fem|neut|dim|"
    r"comp|superl|intr|trans|impers|dep|att|ion|dor|aeol|ep|hom|lacon|"
    r"boeot|cret|cypr|thess|lesb|arc|pamph|delph|phoc|locr|el|meg|"
    r"cor|arg|rhod|ther|co|heracl|syrac|tarent|inscrr|inscr|pap|schol|"
    r"lex|gramm|gloss|v|s\.v|sub|ap|e\.g|i\.e|viz|scil|fortasse|sensu|"
    r"euphem|iron|parod|proverb|ellipt|pleonast|brachylog|periphr|lit|fig)$",
    re.IGNORECASE,
)

LSJ_EDITORIAL_NOTE_RE = re.compile(
    r"^(?:infinitive|participle|subjunctive|optative|imperative|indicative|genitive|dative|accusative|aorist|perfect|imperfect|future|present)\s+(?:is|are|was|were|may|can|with|added|used)\b"
    r"|\b(?:is added to|to indicate that|constructed with|construed with|followed by|governed by|takes a|takes the|used with|used in the|not found in|only in the)\b",
    re.IGNORECASE,
)


def load_dotenv_if_present(env_path: Path = Path(".env")) -> None:
    if not env_path.exists() or not env_path.is_file():
        return
    for raw_line in env_path.read_text(encoding="utf-8", errors="replace").splitlines():
        line = raw_line.strip()
        if not line or line.startswith("#") or "=" not in line:
            continue
        k, v = line.split("=", 1)
        k = k.strip()
        v = v.strip().strip('"').strip("'")
        if k and k not in os.environ:
            os.environ[k] = v


def clean_greek_text(text: str) -> str:
    if not text:
        return ""
    decomposed = unicodedata.normalize("NFD", text.strip())
    filtered = "".join(ch for ch in decomposed if ch not in ("\u0304", "\u0306"))
    return unicodedata.normalize("NFC", filtered)


def normalize_lsj_spaces(text: str) -> str:
    s = WHITESPACE_RE.sub(" ", text)
    s = re.sub(r"\s+([,.;:!?\x29\x5d])", r"\1", s)
    s = re.sub(r"([\x28\x5b])\s+", r"\1", s)
    return s.strip()


def _split_top_level_delims(text: str, delims: str = ";") -> List[str]:
    parts: List[str] = []
    buf: List[str] = []
    paren_depth = 0
    bracket_depth = 0

    for ch in text:
        if ch == "(":
            paren_depth += 1
        elif ch == ")" and paren_depth > 0:
            paren_depth -= 1
        elif ch == "[":
            bracket_depth += 1
        elif ch == "]" and bracket_depth > 0:
            bracket_depth -= 1

        if ch in delims and paren_depth == 0 and bracket_depth == 0:
            seg = "".join(buf).strip()
            if seg:
                parts.append(seg)
            buf.clear()
        else:
            buf.append(ch)

    tail = "".join(buf).strip()
    if tail:
        parts.append(tail)
    return parts


def _is_non_definition_token(clean_span: str) -> bool:
    stripped = clean_span.strip(" ,;:-—.\t\r\n")
    if len(stripped) < 2:
        return True
    if LSJ_NON_DEF_ABBREV_RE.match(stripped):
        return True
    if LSJ_EDITORIAL_NOTE_RE.search(stripped):
        return True
    words = [w.strip(".") for w in stripped.split() if w.strip(".")]
    if words and all(
        LSJ_NON_DEF_ABBREV_RE.match(w) or w.lower() in ("and", "or", "with", "in", "of", "the", "a")
        for w in words
    ):
        return True
    return False


def _can_bridge_phrasal_gap(gap_text: str) -> bool:
    clean = normalize_lsj_spaces(INNER_TAG_RE.sub("", gap_text))
    if not clean:
        return True
    if GAP_BREAK_RE.search(clean):
        return False
    words = clean.split()
    if len(words) > 3:
        return False
    return all(re.match(r"^[A-Za-z]+$", w) for w in words)


def _extract_line_def_phrases(line_body: str) -> List[str]:
    m_cf = CF_CUT_RE.search(line_body)
    if m_cf:
        line_body = line_body[: m_cf.start()].strip()
    if not line_body or "⟪D⟫" not in line_body:
        return []

    tokens: List[Tuple[str, str]] = []
    last_idx = 0
    for m in LSJ_TOKEN_RE.finditer(line_body):
        if m.start() > last_idx:
            tokens.append(("TEXT", line_body[last_idx : m.start()]))
        tokens.append((m.group(1), m.group(2)))
        last_idx = m.end()
    if last_idx < len(line_body):
        tokens.append(("TEXT", line_body[last_idx:]))

    phrases: List[str] = []
    seen: set[str] = set()
    cur_group: List[str] = []
    pending_gap: Optional[str] = None

    def flush_group() -> None:
        nonlocal cur_group, pending_gap
        if cur_group:
            raw_phrase = " ".join(cur_group)
            for sub in _split_top_level_delims(raw_phrase, ";"):
                cleaned = normalize_lsj_spaces(sub).strip(" ,;:-—\t\r\n")
                if len(cleaned) < 2 or _is_non_definition_token(cleaned):
                    continue
                key = cleaned.lower()
                if key not in seen:
                    seen.add(key)
                    phrases.append(cleaned)
            cur_group = []
        pending_gap = None

    for kind, val in tokens:
        if kind == "D":
            raw_inner = normalize_lsj_spaces(INNER_TAG_RE.sub("", val))
            raw_inner = raw_inner.lstrip(",;:-— \t\r\n").rstrip(";:-— \t\r\n")
            if not raw_inner or _is_non_definition_token(raw_inner):
                flush_group()
                continue

            if cur_group and pending_gap is not None and _can_bridge_phrasal_gap(pending_gap):
                if not cur_group[-1].endswith((",", ";")) and not raw_inner.startswith((",", ";")):
                    cur_group.append(raw_inner)
                    pending_gap = ""
                    continue

            flush_group()
            cur_group = [raw_inner]
            pending_gap = ""

        elif kind in ("B", "G"):
            flush_group()

        else:
            if cur_group:
                pending_gap = (pending_gap or "") + val

    flush_group()
    return phrases


def _extract_structural_heading(line_body: str) -> str:
    m_cf = CF_CUT_RE.search(line_body)
    if m_cf:
        line_body = line_body[: m_cf.start()].strip()
    no_cites = re.sub(r"⟪(B|G)⟫[\s\S]*?⟪/\1⟫", " ", line_body)
    cleaned = normalize_lsj_spaces(INNER_TAG_RE.sub("", no_cites)).strip(" ,;:-—\t\r\n")
    if not cleaned or len(cleaned) > 65:
        return ""
    if re.match(r"^(?:v\.|cf\.|sq\.|ib\.|id\.)", cleaned, re.IGNORECASE):
        return ""
    return cleaned


def extract_lsj_tiered_defs(lsj_raw: Optional[str]) -> List[Dict[str, Any]]:
    if not lsj_raw:
        return []

    raw_tiers: List[Dict[str, Any]] = []

    for raw_line in lsj_raw.splitlines():
        line = raw_line.strip()
        if not line:
            continue

        depth = 1
        badge = ""
        is_header = False

        if line.startswith("⟪H⟫"):
            is_header = True
            body = line[3:].strip()
        else:
            s_match = re.match(r"^⟪S:(\d+):([^⟫]*)⟫\s*(.*)$", line)
            if s_match:
                depth = max(1, min(4, int(s_match.group(1)) or 1))
                badge = s_match.group(2).strip()
                body = s_match.group(3).strip()
            else:
                body = line

        if not body:
            continue

        phrases = _extract_line_def_phrases(body)
        if phrases:
            raw_tiers.append({
                "depth": depth,
                "badge": badge,
                "en": "; ".join(phrases),
                "has_def": True,
                "is_structural": False,
            })
        elif not is_header and badge:
            struct_label = _extract_structural_heading(body)
            if struct_label:
                raw_tiers.append({
                    "depth": depth,
                    "badge": badge,
                    "en": struct_label,
                    "has_def": False,
                    "is_structural": True,
                })

    kept_reversed: List[Dict[str, Any]] = []
    active_def_depths: set[int] = set()

    for item in reversed(raw_tiers):
        d = item["depth"]
        if item["has_def"]:
            kept_reversed.append({
                "depth": d,
                "badge": item["badge"],
                "en": item["en"],
                "is_structural": False,
            })
            active_def_depths = {ad for ad in active_def_depths if ad < d}
            active_def_depths.add(d)
        else:
            if any(ad > d for ad in active_def_depths):
                kept_reversed.append({
                    "depth": d,
                    "badge": item["badge"],
                    "en": item["en"],
                    "is_structural": True,
                })
            active_def_depths = {ad for ad in active_def_depths if ad < d}

    kept_reversed.reverse()
    return kept_reversed


def ensure_lexicon_columns(conn: sqlite3.Connection) -> List[str]:
    cur = conn.cursor()
    cur.execute("PRAGMA table_info(entries)")
    cols = {row[1] for row in cur.fetchall()}
    added: List[str] = []
    for col_name in ("ko_gloss", "ko_lsj", "ko_wikt", "user_note"):
        if col_name not in cols:
            cur.execute(f"ALTER TABLE entries ADD COLUMN {col_name} TEXT")
            added.append(f"entries.{col_name}")

    cur.execute("PRAGMA table_info(senses)")
    sense_cols = {row[1] for row in cur.fetchall()}
    if "ko_gloss" not in sense_cols:
        cur.execute("ALTER TABLE senses ADD COLUMN ko_gloss TEXT")
        added.append("senses.ko_gloss")

    if added:
        conn.commit()
    return added


def _build_ssl_context(insecure: bool = False) -> ssl.SSLContext:
    if insecure:
        return ssl._create_unverified_context()
    if certifi is not None:
        return ssl.create_default_context(cafile=certifi.where())
    return ssl.create_default_context()


def list_available_models(api_key: str, insecure: bool = False) -> None:
    url = f"{GEMINI_API_BASE}?key={urllib.parse.quote(api_key, safe='')}"
    ctx = _build_ssl_context(insecure=insecure)
    req = urllib.request.Request(url, method="GET")
    with urllib.request.urlopen(req, timeout=30.0, context=ctx) as resp:
        data = json.loads(resp.read().decode("utf-8", errors="replace"))

    print("=== 현재 API 키로 사용 가능한 Gemini 모델 목록 ===")
    for m in data.get("models") or []:
        methods = m.get("supportedGenerationMethods") or []
        if "generateContent" in methods:
            name = re.sub(r"^models/", "", m.get("name") or "")
            disp = m.get("displayName") or ""
            print(f"• {name:<32} ({disp})")


def print_db_stats(conn: sqlite3.Connection) -> None:
    cur = conn.cursor()
    total = cur.execute("SELECT COUNT(*) FROM entries WHERE is_form_of = 0").fetchone()[0]
    with_lsj = cur.execute(
        "SELECT COUNT(*) FROM entries WHERE is_form_of = 0 AND lsj_defs IS NOT NULL AND TRIM(lsj_defs) != ''"
    ).fetchone()[0]
    done_ko_gloss = cur.execute(
        "SELECT COUNT(*) FROM entries WHERE is_form_of = 0 AND ko_gloss IS NOT NULL AND TRIM(ko_gloss) != ''"
    ).fetchone()[0]
    done_ko_lsj = cur.execute(
        "SELECT COUNT(*) FROM entries WHERE is_form_of = 0 AND ko_lsj IS NOT NULL AND TRIM(ko_lsj) != ''"
    ).fetchone()[0]
    tiered_ko_lsj = cur.execute(
        """
        SELECT COUNT(*) FROM entries
        WHERE is_form_of = 0
          AND ko_lsj IS NOT NULL
          AND (
              TRIM(ko_lsj) LIKE '[[1,%'
              OR TRIM(ko_lsj) LIKE '[[2,%'
              OR TRIM(ko_lsj) LIKE '[[3,%'
              OR TRIM(ko_lsj) LIKE '[[4,%'
          )
        """
    ).fetchone()[0]
    done_ko_wikt = cur.execute(
        "SELECT COUNT(*) FROM entries WHERE is_form_of = 0 AND ko_wikt IS NOT NULL AND TRIM(ko_wikt) != ''"
    ).fetchone()[0]
    done_senses_ko = cur.execute(
        "SELECT COUNT(*) FROM senses WHERE ko_gloss IS NOT NULL AND TRIM(ko_gloss) != ''"
    ).fetchone()[0]

    print("=== ancient_greek.db 한국어 뜻풀이 현황 (is_form_of = 0 기준) ===")
    print(f"• 전체 기본 표제어      : {total:,}개")
    print(f"• LSJ 본문 보유         : {with_lsj:,}개")
    print(f"• ko_gloss 완료         : {done_ko_gloss:,}개")
    print(f"• ko_lsj 완료 (전체)    : {done_ko_lsj:,}개 (계층형 {tiered_ko_lsj:,}개 / 구형 {max(0, done_ko_lsj - tiered_ko_lsj):,}개)")
    print(f"• ko_wikt 완료          : {done_ko_wikt:,}개")
    print(f"• 개별 senses.ko_gloss  : {done_senses_ko:,}건")


def fetch_candidate_entries(
    conn: sqlite3.Connection,
    limit: Optional[int],
    overwrite: bool,
    upgrade_hierarchy: bool,
    include_form_of: bool,
    target_word: Optional[str],
    order_mode: str,
) -> List[Dict[str, Any]]:
    cur = conn.cursor()

    where_clauses: List[str] = []
    params: List[Any] = []

    if not include_form_of:
        where_clauses.append("e.is_form_of = 0")

    if target_word:
        hw_clean = clean_greek_text(target_word)
        where_clauses.append("e.headword = ?")
        params.append(hw_clean)
    elif upgrade_hierarchy:
        where_clauses.append(
            """
            (
                (
                    e.lsj_defs IS NOT NULL AND TRIM(e.lsj_defs) != ''
                    AND e.ko_lsj IS NOT NULL AND TRIM(e.ko_lsj) != ''
                    AND TRIM(e.ko_lsj) NOT LIKE '[[1,%'
                    AND TRIM(e.ko_lsj) NOT LIKE '[[2,%'
                    AND TRIM(e.ko_lsj) NOT LIKE '[[3,%'
                    AND TRIM(e.ko_lsj) NOT LIKE '[[4,%'
                )
                OR EXISTS (
                    SELECT 1 FROM senses s
                    WHERE s.entry_id = e.id
                      AND s.gloss LIKE '% — %'
                      AND s.ko_gloss IS NOT NULL
                      AND TRIM(s.ko_gloss) != ''
                )
            )
            """
        )
    elif not overwrite:
        where_clauses.append(
            """
            (
                (e.lsj_defs IS NOT NULL AND TRIM(e.lsj_defs) != '' AND (e.ko_lsj IS NULL OR TRIM(e.ko_lsj) = ''))
                OR
                ((e.ko_gloss IS NULL OR TRIM(e.ko_gloss) = '') AND (e.ko_wikt IS NULL OR TRIM(e.ko_wikt) = ''))
            )
            """
        )

    where_sql = ("WHERE " + " AND ".join(where_clauses)) if where_clauses else ""

    if order_mode == "id":
        order_sql = "ORDER BY e.id ASC"
    else:
        order_sql = """
        ORDER BY
            CASE WHEN e.lsj_defs IS NOT NULL AND TRIM(e.lsj_defs) != '' THEN 0 ELSE 1 END ASC,
            (
                (SELECT COUNT(*) FROM forms f WHERE f.entry_id = e.id) * 10 +
                (SELECT COUNT(*) FROM senses s WHERE s.entry_id = e.id) * 20
            ) DESC,
            e.id ASC
        """

    limit_sql = f"LIMIT {int(limit)}" if limit is not None and limit > 0 else ""

    rows = cur.execute(
        f"""
        SELECT
            e.id, e.headword, e.pos, e.grammar_json, e.lsj_defs,
            e.ko_gloss, e.ko_lsj, e.ko_wikt
        FROM entries e
        {where_sql}
        {order_sql}
        {limit_sql}
        """,
        params,
    ).fetchall()

    if not rows:
        return []

    entry_ids = [r[0] for r in rows]
    placeholders = ", ".join("?" for _ in entry_ids)
    senses_by_eid: Dict[int, List[Dict[str, Any]]] = {eid: [] for eid in entry_ids}

    for sid, eid, gloss, s_ko, tags in cur.execute(
        f"""
        SELECT id, entry_id, gloss, ko_gloss, tags
        FROM senses
        WHERE entry_id IN ({placeholders})
        ORDER BY entry_id ASC, sense_order ASC
        """,
        entry_ids,
    ).fetchall():
        if tags in ("LSJ", "Diorisis"):
            continue
        if gloss and gloss.strip():
            senses_by_eid[eid].append({
                "sense_id": sid,
                "en": gloss.strip(),
                "existing_ko": (s_ko or "").strip(),
            })

    candidates: List[Dict[str, Any]] = []
    for eid, hw, pos, g_json, lsj_defs, ko_gloss, ko_lsj, ko_wikt in rows:
        lsj_tiers = extract_lsj_tiered_defs(lsj_defs)
        wikt_items = senses_by_eid.get(eid, [])[:25]
        if not lsj_tiers and not wikt_items and not lsj_defs:
            continue

        lsj_fallback_snippet = ""
        if not lsj_tiers and lsj_defs:
            lsj_fallback_snippet = normalize_lsj_spaces(INNER_TAG_RE.sub("", lsj_defs))[:280]

        candidates.append({
            "id": eid,
            "headword": hw,
            "pos": pos,
            "grammar": json.loads(g_json) if g_json else None,
            "lsj_tiers": lsj_tiers,
            "lsj_snippet": lsj_fallback_snippet,
            "wikt_items": wikt_items,
            "existing_ko_gloss": ko_gloss or "",
            "existing_ko_lsj": ko_lsj or "",
            "existing_ko_wikt": ko_wikt or "",
        })

    return candidates


def build_gemini_prompt(batch: Sequence[Dict[str, Any]]) -> str:
    payload_items = []
    for item in batch:
        tier_inputs = [
            {
                "tier": f"{t['badge']} (depth {t['depth']})" if t["badge"] else f"header (depth {t['depth']})",
                "en": t["en"],
            }
            for t in item["lsj_tiers"]
        ]
        wikt_inputs = []
        for w in item["wikt_items"]:
            parts = [seg.strip() for seg in w["en"].split(" — ") if seg.strip()]
            if len(parts) > 1:
                wikt_inputs.append({"parent_context": " — ".join(parts[:-1]), "en": parts[-1]})
            else:
                wikt_inputs.append({"en": w["en"]})

        payload_items.append({
            "id": item["id"],
            "headword": item["headword"],
            "pos": item["pos"],
            "grammar": item["grammar"],
            "lsj_tiers": tier_inputs,
            "lsj_snippet": item["lsj_snippet"],
            "wikt_en_list": wikt_inputs,
        })

    instructions = (
        "당신은 고전 그리스어(Ancient Greek) 문헌학 및 사전편찬 전문가입니다.\n"
        "아래 JSON 배열의 각 표제어 항목에 대해 계층 구조를 반영한 간결하고 정확한 한국어 사전 뜻풀이를 생성하세요.\n\n"
        "[필수 규칙]\n"
        "1. 태(Voice)·품사 구분 및 어휘 선택:\n"
        "   - 능동태(-ω, -μι)와 중간·수동태(-ομαι, -μαι)의 의미 차이를 엄격히 반영하세요.\n"
        "   - 동사는 '~하다, ~되다' 형태의 사전 표제어 풀이로, 명사·형용사·불변화사는 품사에 맞는 자연스러운 한국어 역어로 작성하세요.\n"
        "   - 한국어 표준 어휘와 고전·인문학 번역에서 실제로 통용되는 말만 사용하고, 영어 단어를 억지로 직역해 사전에 없는 신조어나 어색한 한자어 조어를 절대 만들어내지 마세요. 한 단어로 옮기기 어려운 경우 짧은 구(예: '~하는 사람', '~하는 상태')로 자연스럽게 풀어 쓰세요.\n"
        "   - 영문 문법 해설이나 용법 설명 문장은 한국어 역어 문장에 섞어 쓰지 마세요.\n"
        "2. lsj_ko_list (LSJ 계층별 1:1 대역):\n"
        "   - 입력의 `lsj_tiers`는 LSJ의 계층 깊이(depth 1~4)와 기호(A, I, 1, a 등) 단위로 묶인 뜻풀이 배열입니다.\n"
        "   - 한 계층 안에 세미콜론(;)으로 묶인 여러 뜻풀이가 있으면 한국어에서도 같은 층위 문자열 안에 세미콜론(;)으로 자연스럽게 묶어 번역하세요.\n"
        "   - `WITH GEN.`, `WITH ACC.`, `Med.`, `Pass.` 같은 구조적 문법 분기 표제는 `(속격과 함께)`, `(대격과 함께)`, `(중간태)`, `(수동태)`처럼 간결한 한국어 표지로 번역하세요.\n"
        "   - 입력 `lsj_tiers`의 **순서와 개수를 100% 동일하게 유지**하여 1:1 한국어 문자열 배열로 반환하세요. (`lsj_tiers`가 비어 있으면 `[]`)\n"
        "3. wikt_ko_list (Wiktionary 계층 뜻풀이 1:1 대역):\n"
        "   - 입력의 `wikt_en_list` 각 원소의 `parent_context` 필드는 상위 문법·분류 참고용이므로 **절대 한국어 번역에 포함하지 말고**, 오직 `en` 필드의 뜻풀이만 간결하게 번역하세요.\n"
        "   - 입력 `wikt_en_list`와 순서·개수를 100% 동일하게 유지하세요. (`wikt_en_list`가 비어 있으면 `[]`)\n"
        "4. ko_wikt 및 ko_gloss:\n"
        "   - `ko_wikt`: `wikt_ko_list`의 핵심 뜻풀이를 세미콜론(;)으로 구분해 요약.\n"
        "   - `ko_gloss`: LSJ와 Wiktionary 전체를 아우르는 표제어 대표 한국어 뜻풀이.\n"
        "5. 반드시 아래 스키마의 순수 JSON 배열만 반환하세요.\n\n"
        "출력 스키마:\n"
        '[{"id": 123, "ko_gloss": "대표 뜻풀이", "lsj_ko_list": ["첫째 계층 역어", "둘째 계층 역어"], "wikt_ko_list": ["첫째 Wikt 역어"], "ko_wikt": "Wiktionary 요약 풀이"}]\n\n'
        "입력 데이터:\n"
        + json.dumps(payload_items, ensure_ascii=False)
    )
    return instructions


def call_gemini_batch(
    batch: Sequence[Dict[str, Any]],
    api_key: str,
    model: str = DEFAULT_MODEL,
    timeout: float = 60.0,
    insecure: bool = False,
    max_retries: int = 4,
) -> List[Dict[str, Any]]:
    clean_model = re.sub(r"^models/", "", model.strip())
    url = f"{GEMINI_API_BASE}/{urllib.parse.quote(clean_model, safe='')}:generateContent?key={urllib.parse.quote(api_key, safe='')}"
    prompt_text = build_gemini_prompt(batch)

    body_dict = {
        "contents": [
            {
                "role": "user",
                "parts": [{"text": prompt_text}],
            }
        ],
        "generationConfig": {
            "temperature": 0.15,
            "responseMimeType": "application/json",
        },
    }
    raw_body = json.dumps(body_dict, ensure_ascii=False).encode("utf-8")
    ctx = _build_ssl_context(insecure=insecure)

    last_err: Optional[Exception] = None
    for attempt in range(1, max_retries + 1):
        req = urllib.request.Request(
            url,
            data=raw_body,
            headers={"Content-Type": "application/json; charset=utf-8"},
            method="POST",
        )
        try:
            with urllib.request.urlopen(req, timeout=timeout, context=ctx) as resp:
                resp_json = json.loads(resp.read().decode("utf-8", errors="replace"))

            candidates = resp_json.get("candidates") or []
            if not candidates:
                raise RuntimeError(f"Gemini 응답에 candidates가 없습니다: {resp_json}")

            parts = (candidates[0].get("content") or {}).get("parts") or []
            text_out = "".join(p.get("text", "") for p in parts).strip()
            if text_out.startswith("```"):
                text_out = re.sub(r"^```(?:json)?\s*|\s*```$", "", text_out).strip()

            parsed = json.loads(text_out)
            if not isinstance(parsed, list):
                raise ValueError("Gemini JSON 응답 최상위가 배열(list)이 아닙니다.")
            return parsed

        except urllib.error.HTTPError as exc:
            last_err = exc
            err_body = ""
            try:
                err_body = exc.read().decode("utf-8", errors="replace")[:400]
            except Exception:
                pass
            if exc.code in (429, 500, 502, 503, 504) and attempt < max_retries:
                wait_sec = min(30.0, 2.0 ** attempt)
                print(f"  [재시도 {attempt}/{max_retries}] HTTP {exc.code} — {wait_sec:.1f}초 대기 후 재호출...")
                time.sleep(wait_sec)
                continue
            raise RuntimeError(f"Gemini API HTTP {exc.code}: {err_body}") from exc

        except (urllib.error.URLError, TimeoutError, json.JSONDecodeError, ValueError) as exc:
            last_err = exc
            if attempt < max_retries:
                wait_sec = min(20.0, 1.5 * attempt)
                print(f"  [재시도 {attempt}/{max_retries}] 일시 오류({exc}) — {wait_sec:.1f}초 대기...")
                time.sleep(wait_sec)
                continue
            raise

    raise RuntimeError(f"Gemini 배치 호출 실패: {last_err}")


def save_batch_results(
    conn: sqlite3.Connection,
    batch: Sequence[Dict[str, Any]],
    api_results: List[Dict[str, Any]],
    overwrite: bool,
    upgrade_hierarchy: bool = False,
) -> int:
    by_id: Dict[int, Dict[str, Any]] = {}
    for res in api_results:
        if isinstance(res, dict) and isinstance(res.get("id"), int):
            by_id[res["id"]] = res

    cur = conn.cursor()
    updated = 0

    for item in batch:
        eid = item["id"]
        res = by_id.get(eid)
        if not res:
            continue

        ko_gloss = str(res.get("ko_gloss") or "").strip()
        ko_wikt = str(res.get("ko_wikt") or "").strip()
        lsj_ko_list = res.get("lsj_ko_list") or []
        wikt_ko_list = res.get("wikt_ko_list") or []
        lsj_tiers = item["lsj_tiers"]
        wikt_items = item["wikt_items"]

        ko_lsj_val = ""
        if lsj_tiers and isinstance(lsj_ko_list, list) and len(lsj_ko_list) > 0:
            pair_count = min(len(lsj_tiers), len(lsj_ko_list))
            tiered_rows: List[List[Any]] = []
            for i in range(pair_count):
                tier_info = lsj_tiers[i]
                en_str = tier_info["en"]
                ko_str = str(lsj_ko_list[i] or "").strip()
                if en_str and ko_str:
                    tiered_rows.append([
                        int(tier_info["depth"]),
                        str(tier_info["badge"] or ""),
                        en_str,
                        ko_str,
                    ])
            if tiered_rows:
                ko_lsj_val = json.dumps(tiered_rows, ensure_ascii=False)

        sense_updated = False
        cleaned_wikt_kos: List[str] = []
        if wikt_items and isinstance(wikt_ko_list, list):
            s_count = min(len(wikt_items), len(wikt_ko_list))
            for i in range(s_count):
                w_item = wikt_items[i]
                new_s_ko = str(wikt_ko_list[i] or "").strip()
                if new_s_ko:
                    cleaned_wikt_kos.append(new_s_ko)
                is_sub_sense = " — " in w_item["en"]
                if new_s_ko and (overwrite or (upgrade_hierarchy and is_sub_sense) or not w_item["existing_ko"]):
                    cur.execute(
                        "UPDATE senses SET ko_gloss = ? WHERE id = ?",
                        (new_s_ko, w_item["sense_id"]),
                    )
                    sense_updated = True

        if not ko_wikt and cleaned_wikt_kos:
            ko_wikt = "; ".join(dict.fromkeys(cleaned_wikt_kos))

        final_gloss = ko_gloss if (overwrite or not item["existing_ko_gloss"]) else item["existing_ko_gloss"]
        final_lsj = ko_lsj_val if (overwrite or upgrade_hierarchy or not item["existing_ko_lsj"]) else item["existing_ko_lsj"]
        final_wikt = ko_wikt if (overwrite or (upgrade_hierarchy and sense_updated) or not item["existing_ko_wikt"]) else item["existing_ko_wikt"]

        entry_changed = (
            final_gloss != item["existing_ko_gloss"]
            or final_lsj != item["existing_ko_lsj"]
            or final_wikt != item["existing_ko_wikt"]
        )
        if entry_changed:
            cur.execute(
                """
                UPDATE entries
                SET ko_gloss = ?, ko_lsj = ?, ko_wikt = ?
                WHERE id = ?
                """,
                (
                    final_gloss or None,
                    final_lsj or None,
                    final_wikt or None,
                    eid,
                ),
            )

        if entry_changed or sense_updated:
            updated += 1

    conn.commit()
    return updated


def main() -> None:
    load_dotenv_if_present()

    parser = argparse.ArgumentParser(
        description="AI Studio Gemini API로 ancient_greek.db의 계층형 ko_lsj([depth, badge, en, ko]) 및 ko_gloss · ko_wikt · senses.ko_gloss를 채웁니다."
    )
    parser.add_argument(
        "-d", "--db", type=Path, default=DEFAULT_DB_PATH, help="ancient_greek.db 경로 (기본값: ancient_greek.db)"
    )
    parser.add_argument(
        "--api-key",
        type=str,
        default=os.environ.get("GEMINI_API_KEY", ""),
        help="Google AI Studio API 키 (미지정 시 GEMINI_API_KEY 환경 변수 또는 .env 사용)",
    )
    parser.add_argument(
        "--model", type=str, default=DEFAULT_MODEL, help=f"Gemini 모델명 (기본값: {DEFAULT_MODEL})"
    )
    parser.add_argument(
        "--list-models", action="store_true", help="현재 API 키로 사용 가능한 Gemini 모델 목록을 출력하고 종료"
    )
    parser.add_argument(
        "--batch-size", type=int, default=10, help="1회 API 호출당 처리할 표제어 수 (기본값: 10)"
    )
    parser.add_argument(
        "--limit", type=int, default=None, help="이번 실행에서 처리할 최대 표제어 수"
    )
    parser.add_argument(
        "--delay", type=float, default=0.8, help="배치 간 대기 시간(초, 기본값: 0.8)"
    )
    parser.add_argument(
        "--word", type=str, default=None, help="특정 표제어 1개만 지정하여 번역/갱신 (예: ὁράω)"
    )
    parser.add_argument(
        "--order",
        choices=("freq", "id"),
        default="freq",
        help="처리 우선순위: freq(활용형·뜻풀이 많은 핵심 어휘 우선, 기본값) / id(DB ID 순)",
    )
    parser.add_argument(
        "--overwrite", action="store_true", help="이미 한국어 풀이가 있는 항목도 모두 덮어쓰기"
    )
    parser.add_argument(
        "--upgrade-hierarchy",
        action="store_true",
        help="기존 구형(평면 2원소) ko_lsj 및 Wiktionary 하위 의미를 계층형으로 재번역 업그레이드",
    )
    parser.add_argument(
        "--include-form-of", action="store_true", help="굴절형 전용 항목(is_form_of=1)도 포함"
    )
    parser.add_argument(
        "--dry-run", action="store_true", help="API를 호출하지 않고 대상 표제어와 계층별 추출 결과만 미리보기"
    )
    parser.add_argument(
        "--stats", action="store_true", help="DB의 현재 한국어 뜻풀이 채움 통계만 출력하고 종료"
    )
    parser.add_argument(
        "--insecure", action="store_true", help="SSL 인증서 검증 건너뛰기"
    )
    args = parser.parse_args()

    if args.list_models:
        if not args.api_key:
            raise ValueError("GEMINI_API_KEY가 설정되지 않았습니다.")
        list_available_models(args.api_key, insecure=args.insecure)
        return

    if not args.db.exists():
        raise FileNotFoundError(f"DB 파일을 찾을 수 없습니다: {args.db}")

    conn = sqlite3.connect(str(args.db), timeout=30.0)
    conn.execute("PRAGMA journal_mode=WAL;")
    conn.execute("PRAGMA synchronous=NORMAL;")
    added_cols = ensure_lexicon_columns(conn)
    if added_cols:
        print(f"DB 컬럼 추가됨: {', '.join(added_cols)}")

    if args.stats:
        print_db_stats(conn)
        conn.close()
        return

    candidates = fetch_candidate_entries(
        conn,
        limit=args.limit,
        overwrite=args.overwrite,
        upgrade_hierarchy=args.upgrade_hierarchy,
        include_form_of=args.include_form_of,
        target_word=args.word,
        order_mode=args.order,
    )

    if not candidates:
        print("처리할 대상 표제어가 없습니다. (이미 채워졌거나 조건에 맞는 항목이 없음)")
        print_db_stats(conn)
        conn.close()
        return

    print(f"대상 표제어: {len(candidates):,}개 | 모델: {args.model} | 배치 크기: {args.batch_size}")

    if args.dry_run:
        for item in candidates[:10]:
            print(f"\n[ID {item['id']}] {item['headword']} ({item['pos']})")
            print(f"  LSJ 계층 ({len(item['lsj_tiers'])}개):")
            for t in item["lsj_tiers"]:
                indent = "    " + ("  " * (t["depth"] - 1))
                b_str = f"[{t['badge']}] " if t["badge"] else ""
                print(f"{indent}{b_str}{t['en']}")
            print(f"  Wiktionary 뜻풀이: {[ (w['en'], w['existing_ko']) for w in item['wikt_items'][:6] ]}")
        conn.close()
        return

    if not args.api_key:
        conn.close()
        raise ValueError(
            "GEMINI_API_KEY가 설정되지 않았습니다. "
            "`export GEMINI_API_KEY=...` 또는 `.env` 파일로 지정해 주세요."
        )

    total_updated = 0
    total_batches = (len(candidates) + args.batch_size - 1) // args.batch_size

    try:
        for b_idx in range(total_batches):
            start = b_idx * args.batch_size
            batch = candidates[start : start + args.batch_size]
            sample_hws = ", ".join(x["headword"] for x in batch[:4])
            print(f"[{b_idx + 1}/{total_batches}] {len(batch)}개 처리 중 ({sample_hws} ...)...")

            api_results = call_gemini_batch(
                batch,
                api_key=args.api_key,
                model=args.model,
                insecure=args.insecure,
            )
            saved_cnt = save_batch_results(
                conn,
                batch,
                api_results,
                overwrite=args.overwrite,
                upgrade_hierarchy=args.upgrade_hierarchy,
            )
            total_updated += saved_cnt
            print(f"  -> DB 반영 {saved_cnt}/{len(batch)}건 (누적 {total_updated:,}건)")

            if b_idx + 1 < total_batches and args.delay > 0:
                time.sleep(args.delay)

    except KeyboardInterrupt:
        print("\n사용자에 의해 중단되었습니다. 직전 배치까지 DB에 안전하게 저장되었습니다.")
    finally:
        print_db_stats(conn)
        conn.close()


if __name__ == "__main__":
    main()