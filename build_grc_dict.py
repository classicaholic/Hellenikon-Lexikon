from __future__ import annotations

import argparse
import gzip
import io
import json
import re
import sqlite3
import tarfile
import unicodedata
import xml.etree.ElementTree as ET
import zipfile
from collections import defaultdict
from datetime import datetime, timezone
from pathlib import Path
from typing import Any

IGNORED_FORM_TAGS = {
    "table-tags",
    "inflection-template",
    "class",
    "romanization",
    "canonical",
}

LATIN_RE = re.compile(r"[A-Za-z]")
DIGIT_RE = re.compile(r"\d")
TRAILING_DIGITS_RE = re.compile(r"\d+$")
GREEK_LETTER_RE = re.compile(r"[\u0370-\u03FF\u1F00-\u1FFF]")
WHITESPACE_RE = re.compile(r"\s+")
ROMAN_NUM_RE = re.compile(r"^[IVXLCDM]+$")

LSJ_BIBL_BLOCK_RE = re.compile(r"⟪B⟫[\s\S]*?⟪/B⟫")
LSJ_QUOTE_BLOCK_RE = re.compile(r"⟪G⟫[\s\S]*?⟪/G⟫")
INNER_TAG_RE = re.compile(r"⟪/?[^⟫]+⟫")
LEADING_EN_CONNECTOR_RE = re.compile(
    r"(?:^|[\s,;:—\-])((?:(?:to|in|into|on|upon|at|by|for|from|of|with|without|as|or|and|not|a|an|the)\s+){1,2})$",
    re.IGNORECASE,
)

SHORT_GRAM_ABBREV_RE = re.compile(
    r"^(?:cf|sc|ib|id|v|c|al|om|sq|pl|sg|du|st|et|ex|in\.|op)$",
    re.IGNORECASE,
)

MP_SECTION_RE = re.compile(
    r"(?:⟪S:\d+:[^⟫]*⟫\s*)?(?:\bPass\.|\bMed\.|\bMed\.\s*and\s*Pass\.|\bPass\.\s*and\s*Med\.)",
    re.IGNORECASE,
)

DIALECT_TAGS = {
    "Attic", "Epic", "Ionic", "Doric", "Aeolic",
    "Koine", "Poetic", "Homeric", "Byzantine",
}

VOICE_TRANS_TAGS = {
    "active", "middle", "passive", "mediopassive",
    "deponent", "transitive", "intransitive",
    "impersonal", "defective", "contracted",
}

GREEK_PREVERBS = (
    "ἀμφι", "ἀμφ",
    "ἀνα", "ἀν",
    "ἀντι", "ἀντ", "ἀνθ",
    "ἀπο", "ἀπ", "ἀφ",
    "δια", "δι",
    "εἰσ", "ἐσ",
    "ἐκ", "ἐξ",
    "ἐν", "ἐμ", "ἐγ",
    "ἐπι", "ἐπ", "ἐφ",
    "κατα", "κατ", "καθ",
    "μετα", "μετ", "μεθ",
    "παρα", "παρ",
    "περι",
    "προσ",
    "προ",
    "συν", "συμ", "συγ", "συλ", "συ",
    "ὑπερ",
    "ὑπο", "ὑπ", "ὑφ",
)

BETA_LETTERS = {
    "a": "α", "b": "β", "g": "γ", "d": "δ", "e": "ε", "z": "ζ",
    "h": "η", "q": "θ", "i": "ι", "k": "κ", "l": "λ", "m": "μ",
    "n": "ν", "c": "ξ", "o": "ο", "p": "π", "r": "ρ", "s": "σ",
    "j": "ς", "t": "τ", "u": "υ", "v": "ϝ", "f": "φ", "x": "χ",
    "y": "ψ", "w": "ω",
}

BETA_DIACRITICS = {
    ")": "\u0313",
    "(": "\u0314",
    "/": "\u0301",
    "\\": "\u0300",
    "=": "\u0342",
    "+": "\u0308",
    "|": "\u0345",
}

POS_NORMALIZE_MAP = {
    "n": "noun",
    "noun": "noun",
    "v": "verb",
    "verb": "verb",
    "a": "adj",
    "adj": "adj",
    "adjective": "adj",
    "p": "pron",
    "pron": "pron",
    "pronoun": "pron",
    "d": "adv",
    "adv": "adv",
    "adverb": "adv",
    "r": "prep",
    "prep": "prep",
    "preposition": "prep",
    "c": "conj",
    "conj": "conj",
    "conjunction": "conj",
    "g": "particle",
    "part": "particle",
    "particle": "particle",
    "l": "article",
    "art": "article",
    "article": "article",
    "m": "num",
    "num": "num",
    "numeral": "num",
    "i": "intj",
    "intj": "intj",
    "interjection": "intj",
    "proper": "name",
    "proper noun": "name",
    "name": "name",
}

MORPHEUS_PERSON_MAP = {"1": "first-person", "2": "second-person", "3": "third-person"}
MORPHEUS_NUMBER_MAP = {"s": "singular", "d": "dual", "p": "plural"}
MORPHEUS_TENSE_MAP = {
    "p": "present",
    "i": "imperfect",
    "f": "future",
    "a": "aorist",
    "r": "perfect",
    "l": "pluperfect",
    "t": "future-perfect",
}
MORPHEUS_MOOD_MAP = {
    "i": "indicative",
    "s": "subjunctive",
    "o": "optative",
    "m": "imperative",
    "n": "infinitive",
    "p": "participle",
}
MORPHEUS_VOICE_MAP = {
    "a": "active",
    "m": "middle",
    "p": "passive",
    "e": "mediopassive",
}
MORPHEUS_GENDER_MAP = {"m": "masculine", "f": "feminine", "n": "neuter"}
MORPHEUS_CASE_MAP = {
    "n": "nominative",
    "g": "genitive",
    "d": "dative",
    "a": "accusative",
    "v": "vocative",
}
MORPHEUS_DEGREE_MAP = {"c": "comparative", "s": "superlative"}

WORD_TAG_MAP = {
    "pres": "present",
    "present": "present",
    "imperf": "imperfect",
    "impf": "imperfect",
    "imperfect": "imperfect",
    "fut": "future",
    "future": "future",
    "aor": "aorist",
    "aorist": "aorist",
    "perf": "perfect",
    "pf": "perfect",
    "perfect": "perfect",
    "plup": "pluperfect",
    "pluperf": "pluperfect",
    "pluperfect": "pluperfect",
    "futperf": "future-perfect",
    "act": "active",
    "active": "active",
    "mid": "middle",
    "middle": "middle",
    "pass": "passive",
    "passive": "passive",
    "mp": "mediopassive",
    "mid/pass": "mediopassive",
    "mediopassive": "mediopassive",
    "ind": "indicative",
    "indic": "indicative",
    "indicative": "indicative",
    "subj": "subjunctive",
    "subjunctive": "subjunctive",
    "opt": "optative",
    "optative": "optative",
    "imperat": "imperative",
    "impv": "imperative",
    "imperative": "imperative",
    "inf": "infinitive",
    "infin": "infinitive",
    "infinitive": "infinitive",
    "part": "participle",
    "ptcp": "participle",
    "participle": "participle",
    "1st": "first-person",
    "1sg": "first-person, singular",
    "1pl": "first-person, plural",
    "2nd": "second-person",
    "2sg": "second-person, singular",
    "2pl": "second-person, plural",
    "3rd": "third-person",
    "3sg": "third-person, singular",
    "3pl": "third-person, plural",
    "sg": "singular",
    "sing": "singular",
    "singular": "singular",
    "du": "dual",
    "dual": "dual",
    "pl": "plural",
    "plur": "plural",
    "plural": "plural",
    "nom": "nominative",
    "nominative": "nominative",
    "gen": "genitive",
    "genitive": "genitive",
    "dat": "dative",
    "dative": "dative",
    "acc": "accusative",
    "accusative": "accusative",
    "voc": "vocative",
    "vocative": "vocative",
    "masc": "masculine",
    "masculine": "masculine",
    "fem": "feminine",
    "feminine": "feminine",
    "neut": "neuter",
    "neuter": "neuter",
    "comp": "comparative",
    "comparative": "comparative",
    "superl": "superlative",
    "superlative": "superlative",
    "contr": "contracted",
    "uncontr": "uncontracted",
    "indeclform": "indeclinable",
    "attic": "Attic",
    "epic": "Epic",
    "ionic": "Ionic",
    "doric": "Doric",
    "aeolic": "Aeolic",
    "koine": "Koine",
    "poetic": "Poetic",
    "homeric": "Homeric",
}

CANONICAL_TAG_ORDER: dict[str, tuple[int, int]] = {
    "nominative": (20, 1),
    "genitive": (20, 2),
    "dative": (20, 3),
    "accusative": (20, 4),
    "vocative": (20, 5),
    "first-person": (30, 1),
    "second-person": (30, 2),
    "third-person": (30, 3),
    "singular": (40, 1),
    "singular-only": (40, 1),
    "dual": (40, 2),
    "plural": (40, 3),
    "plural-only": (40, 3),
    "masculine": (50, 1),
    "feminine": (50, 2),
    "neuter": (50, 3),
    "common": (50, 4),
    "present": (60, 1),
    "imperfect": (60, 2),
    "future": (60, 3),
    "aorist": (60, 4),
    "perfect": (60, 5),
    "pluperfect": (60, 6),
    "future-perfect": (60, 7),
    "active": (70, 1),
    "active-only": (70, 1),
    "middle": (70, 2),
    "middle-only": (70, 2),
    "passive": (70, 3),
    "passive-only": (70, 3),
    "mediopassive": (70, 4),
    "deponent": (70, 5),
    "indicative": (80, 1),
    "subjunctive": (80, 2),
    "optative": (80, 3),
    "imperative": (80, 4),
    "infinitive": (80, 5),
    "participle": (80, 6),
    "verbal-adjective": (80, 7),
    "gerundive": (80, 8),
    "positive": (90, 1),
    "comparative": (90, 2),
    "superlative": (90, 3),
    "first-declension": (100, 1),
    "second-declension": (100, 2),
    "third-declension": (100, 3),
    "indeclinable": (100, 4),
    "irregular": (100, 5),
    "contracted": (100, 6),
    "uncontracted": (100, 7),
    "Attic": (120, 1),
    "Epic": (120, 2),
    "Homeric": (120, 3),
    "Ionic": (120, 4),
    "Doric": (120, 5),
    "Aeolic": (120, 6),
    "Koine": (120, 7),
    "Poetic": (120, 8),
    "Byzantine": (120, 9),
}

LSJ_GRAM_ABBREV_RE = re.compile(
    r"^(?:cf\.|v\.l\.|f\.l\.|s\.v\.l\.|abs\.|med\.|pass\.|act\.|impf\.|aor\.|fut\.|pf\.|plpf\.|"
    r"inf\.|part\.|subj\.|opt\.|impv\.|imper\.|c\.|etc\.|ib\.|id\.|sc\.|sq\.|sqq\.|prob\.|dub\.|"
    r"falsa|fort\.|leg\.|om\.|codd\.|al\.|poet\.|adv\.|subst\.|adj\.|opp\.|freq\.|later|prop\.|"
    r"metaph\.|esp\.|gen\.|dat\.|acc\.|nom\.|voc\.|sg\.|pl\.|du\.|masc\.|fem\.|neut\.|dim\.|"
    r"comp\.|superl\.|intr\.|trans\.|impers\.|dep\.|att\.|ion\.|dor\.|aeol\.|ep\.|hom\.|lacon\.|"
    r"boeot\.|cret\.|cypr\.|thess\.|lesb\.|arc\.|pamph\.|delph\.|phoc\.|locr\.|el\.|meg\.|"
    r"cor\.|arg\.|rhod\.|ther\.|co\.|heracl\.|syrac\.|tarent\.|inscrr\.|inscr\.|pap\.|schol\.|"
    r"lex\.|gramm\.|gloss\.|v\.|s\.v\.|sub|ap\.|e\.g\.|i\.e\.|viz\.|scil\.|fortasse|sensu|"
    r"euphem\.|iron\.|parod\.|proverb\.|ellipt\.|pleonast\.|brachylog\.|periphr\.|absol\.|"
    r"with\s+plpf\.\s+pass\.|c\.\s+dat\.\s+pers\.|c\.\s+gen\.|c\.\s+acc\.|c\.\s+inf\.)$",
    re.IGNORECASE,
)


def canonicalize_tags_list(raw_tags: list[str]) -> list[str]:
    cleaned: list[str] = []
    seen: set[str] = set()
    for t in raw_tags:
        tok = t.strip()
        if not tok:
            continue
        norm = WORD_TAG_MAP.get(tok.lower(), tok)
        if norm not in seen:
            seen.add(norm)
            cleaned.append(norm)

    cleaned.sort(
        key=lambda tok: (
            CANONICAL_TAG_ORDER.get(tok, CANONICAL_TAG_ORDER.get(tok.lower(), (110, 50))),
            tok,
        )
    )
    return cleaned


def canonicalize_tags_str(tags_str: str | None) -> str | None:
    if not tags_str:
        return None
    ordered = canonicalize_tags_list([t.strip() for t in tags_str.split(",") if t.strip()])
    return ", ".join(ordered) if ordered else None


def normalize_pos(raw_pos: str | None) -> str | None:
    if not raw_pos:
        return None
    return POS_NORMALIZE_MAP.get(raw_pos.strip().lower())


def beta_to_unicode(text: str) -> str:
    if not text or not LATIN_RE.search(text):
        return text

    out: list[str] = []
    upper_next = False
    pending_marks: list[str] = []

    for ch in text:
        if ch == "*":
            upper_next = True
            continue
        if ch in ("_", "^"):
            continue
        if ch in BETA_DIACRITICS:
            mark = BETA_DIACRITICS[ch]
            if upper_next:
                pending_marks.append(mark)
            elif out:
                out.append(mark)
            continue

        lower = ch.lower()
        if lower in BETA_LETTERS:
            grk = BETA_LETTERS[lower]
            if upper_next or ch.isupper():
                grk = grk.upper()
                upper_next = False
            out.append(grk)
            if pending_marks:
                out.extend(pending_marks)
                pending_marks.clear()
        else:
            upper_next = False
            pending_marks.clear()
            out.append(ch)

    joined = unicodedata.normalize("NFC", "".join(out))
    chars = list(joined)
    for i, c in enumerate(chars):
        if c not in ("σ", "ς"):
            continue
        prev_grk = i > 0 and bool(GREEK_LETTER_RE.match(chars[i - 1]))
        next_grk = i + 1 < len(chars) and bool(GREEK_LETTER_RE.match(chars[i + 1]))
        if c == "σ" and prev_grk and not next_grk:
            chars[i] = "ς"
        elif c == "ς" and next_grk:
            chars[i] = "σ"
    return "".join(chars)


def clean_greek_text(text: str) -> str:
    if not text:
        return ""
    decomposed = unicodedata.normalize("NFD", text.strip())
    filtered = "".join(ch for ch in decomposed if ch not in ("\u0304", "\u0306"))
    return unicodedata.normalize("NFC", filtered)


def clean_lsj_headword(raw_hw: str) -> str:
    if not raw_hw:
        return ""
    primary = re.split(r"[,;]", raw_hw, maxsplit=1)[0].strip()
    primary = primary.replace("-", "").replace("†", "").replace("*", "")
    primary = TRAILING_DIGITS_RE.sub("", primary).strip()
    return clean_greek_text(beta_to_unicode(primary))


def make_search_key(text: str) -> str:
    if not text:
        return ""
    decomposed = unicodedata.normalize("NFD", text.strip())
    stripped = "".join(ch for ch in decomposed if unicodedata.category(ch) != "Mn")
    return unicodedata.normalize("NFC", stripped).lower().replace("ς", "σ")


def is_valid_greek_token(text: str) -> bool:
    if not text or text == "-":
        return False
    if LATIN_RE.search(text) or DIGIT_RE.search(text):
        return False
    return bool(GREEK_LETTER_RE.search(text))


def infer_pos_from_headword(headword: str) -> str:
    if headword.endswith(("ω", "ῶ", "μι", "μαι")):
        return "verb"
    if headword.endswith(("ως", "ῶς")):
        return "adv"
    return "unknown"


def generate_lemma_variants(lemma_clean: str, pos: str | None) -> list[str]:
    variants = [lemma_clean]
    if pos in ("verb", None, "unknown"):
        if lemma_clean.endswith("ῶ"):
            stem = lemma_clean[:-1]
            variants.extend([stem + "άω", stem + "έω", stem + "όω"])
        elif lemma_clean.endswith("ῶμαι"):
            stem = lemma_clean[:-4]
            variants.extend([stem + "άομαι", stem + "έομαι", stem + "όομαι"])
        elif lemma_clean.endswith(("άω", "έω", "όω")):
            variants.append(lemma_clean[:-2] + "ῶ")
        elif lemma_clean.endswith(("άομαι", "έομαι", "όομαι")):
            variants.append(lemma_clean[:-5] + "ῶμαι")
    return variants


def parse_morpheus_tag_string(raw_code: str, dialect_raw: str = "") -> tuple[str | None, str | None]:
    code = raw_code.strip()
    if not code:
        return None, None

    pos: str | None = None
    tags: list[str] = []

    if len(code) == 9 and (code[0].lower() in POS_NORMALIZE_MAP or code[0] == "-"):
        c0 = code[0].lower()
        pos = POS_NORMALIZE_MAP.get(c0)
        if c0 == "u":
            return None, None

        tense = MORPHEUS_TENSE_MAP.get(code[3].lower())
        voice = MORPHEUS_VOICE_MAP.get(code[5].lower())
        mood = MORPHEUS_MOOD_MAP.get(code[4].lower())
        person = MORPHEUS_PERSON_MAP.get(code[1])
        gender = MORPHEUS_GENDER_MAP.get(code[6].lower())
        case = MORPHEUS_CASE_MAP.get(code[7].lower())
        number = MORPHEUS_NUMBER_MAP.get(code[2].lower())
        degree = MORPHEUS_DEGREE_MAP.get(code[8].lower())

        for item in (case, person, number, gender, tense, voice, mood, degree):
            if item:
                tags.append(item)
    else:
        tokens = re.split(r"[\s,;]+", code.lower())
        for tok in tokens:
            if not tok or tok == "-":
                continue
            if tok in POS_NORMALIZE_MAP and tok not in ("part",):
                pos = POS_NORMALIZE_MAP[tok]
                continue

            sub_tokens = [tok] if tok in WORD_TAG_MAP else tok.split("/")
            for st in sub_tokens:
                mapped = WORD_TAG_MAP.get(st)
                if mapped:
                    for item in mapped.split(", "):
                        if item not in tags:
                            tags.append(item)

    if dialect_raw:
        for d_tok in re.split(r"[\s,;]+", dialect_raw.strip().lower()):
            d_mapped = WORD_TAG_MAP.get(d_tok)
            if d_mapped and d_mapped not in tags:
                tags.append(d_mapped)

    ordered = canonicalize_tags_list(tags)
    return pos, (", ".join(ordered) if ordered else None)


def _split_top_level_semicolons(text: str) -> list[str]:
    parts: list[str] = []
    buf: list[str] = []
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

        if ch == ";" and paren_depth == 0 and bracket_depth == 0:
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


def extract_lsj_grouped_defs(lsj_raw: str | None) -> list[str]:
    if not lsj_raw:
        return []

    defs: list[str] = []
    seen: set[str] = set()

    for raw_line in lsj_raw.splitlines():
        line = raw_line.strip()
        if not line:
            continue
        if line.startswith("⟪H⟫"):
            line = line[3:].strip()
        else:
            line = re.sub(r"^⟪S:\d+:[^⟫]*⟫\s*", "", line).strip()
        if not line:
            continue

        for seg in _split_top_level_semicolons(line):
            first_d = seg.find("⟪D⟫")
            if first_d == -1:
                continue

            start_pos = first_d
            prefix = seg[:first_d]
            clean_prefix = INNER_TAG_RE.sub("", prefix)
            m_conn = LEADING_EN_CONNECTOR_RE.search(clean_prefix)
            if m_conn:
                conn_txt = m_conn.group(1)
                if prefix.endswith(conn_txt):
                    start_pos = first_d - len(conn_txt)

            chunk = seg[start_pos:]
            chunk = LSJ_BIBL_BLOCK_RE.sub("", chunk)
            chunk = LSJ_QUOTE_BLOCK_RE.sub("", chunk)
            chunk = INNER_TAG_RE.sub("", chunk)

            chunk = WHITESPACE_RE.sub(" ", chunk)
            chunk = re.sub(r"\s+([,.;:!?)\]])", r"\1", chunk)
            chunk = re.sub(r"([(\[])\s+", r"\1", chunk)
            chunk = re.sub(r"\(\s*\)|\[\s*\]", "", chunk)
            chunk = re.sub(r"(?:\s*,\s*){2,}", ", ", chunk)
            cleaned = chunk.strip(",;:-— \t\r\n")

            if len(cleaned) < 2:
                continue
            if SHORT_GRAM_ABBREV_RE.match(cleaned.rstrip(".")):
                continue

            key = cleaned.lower()
            if key not in seen:
                seen.add(key)
                defs.append(cleaned)

    return defs


def _norm_gloss_for_match(text: str) -> str:
    s = re.sub(r"\([^)]*\)", " ", text.lower())
    s = re.sub(r"[^a-z0-9\s]", " ", s)
    return WHITESPACE_RE.sub(" ", s).strip()


def match_kaikki_ko_translations(
    parsed_senses_meta: list[dict[str, Any]],
    top_translations: list[Any],
) -> tuple[list[str | None], str | None, str | None]:
    n_senses = len(parsed_senses_meta)
    sense_ko_buckets: list[list[str]] = [[] for _ in range(n_senses)]
    all_ko_words: list[str] = []
    unmatched_ko: list[str] = []

    def add_unique(target_list: list[str], word: str) -> None:
        if word and word not in target_list:
            target_list.append(word)

    for idx, sm in enumerate(parsed_senses_meta):
        for w in sm.get("direct_ko") or []:
            add_unique(sense_ko_buckets[idx], w)
            add_unique(all_ko_words, w)

    norm_exact_map: dict[str, list[int]] = defaultdict(list)
    norm_sense_entries: list[tuple[int, str, set[str]]] = []

    for idx, sm in enumerate(parsed_senses_meta):
        candidates = list(sm.get("raw_glosses") or [])
        if sm.get("gloss_text"):
            candidates.append(sm["gloss_text"])
        for g in candidates:
            ng = _norm_gloss_for_match(g)
            if not ng:
                continue
            if idx not in norm_exact_map[ng]:
                norm_exact_map[ng].append(idx)
            tokens = {tok for tok in ng.split() if len(tok) >= 3}
            norm_sense_entries.append((idx, ng, tokens))

    for tr in top_translations:
        if not isinstance(tr, dict):
            continue
        if tr.get("code") != "ko" and tr.get("lang_code") != "ko":
            continue
        w = (tr.get("word") or "").strip()
        if not w:
            continue
        add_unique(all_ko_words, w)

        tr_sense = (tr.get("sense") or "").strip()
        matched_indices: list[int] = []

        if tr_sense and n_senses > 0:
            norm_tr = _norm_gloss_for_match(tr_sense)
            if norm_tr in norm_exact_map:
                matched_indices = list(norm_exact_map[norm_tr])
            elif len(norm_tr) >= 3:
                for idx, ng, _ in norm_sense_entries:
                    if norm_tr in ng or ng in norm_tr:
                        if idx not in matched_indices:
                            matched_indices.append(idx)

                if not matched_indices:
                    tr_tokens = {tok for tok in norm_tr.split() if len(tok) >= 3}
                    if tr_tokens:
                        best_idx = -1
                        best_score = 0.0
                        for idx, _, s_tokens in norm_sense_entries:
                            if not s_tokens:
                                continue
                            overlap = len(tr_tokens & s_tokens)
                            if overlap > 0:
                                score = overlap / max(len(tr_tokens), len(s_tokens))
                                if score >= 0.5 and score > best_score:
                                    best_score = score
                                    best_idx = idx
                        if best_idx >= 0:
                            matched_indices.append(best_idx)

        if not matched_indices and n_senses == 1 and not tr_sense:
            matched_indices = [0]

        if matched_indices:
            for idx in matched_indices:
                add_unique(sense_ko_buckets[idx], w)
        else:
            add_unique(unmatched_ko, w)

    per_sense_ko: list[str | None] = [
        (", ".join(bucket) if bucket else None) for bucket in sense_ko_buckets
    ]

    wikt_summary_parts: list[str] = []
    for bucket in sense_ko_buckets:
        if bucket:
            joined = ", ".join(bucket)
            if joined not in wikt_summary_parts:
                wikt_summary_parts.append(joined)
    for w in unmatched_ko:
        if all(w not in part for part in wikt_summary_parts):
            wikt_summary_parts.append(w)

    ko_wikt_val = "; ".join(wikt_summary_parts) if wikt_summary_parts else None
    ko_gloss_val = ", ".join(all_ko_words) if all_ko_words else None

    return per_sense_ko, ko_wikt_val, ko_gloss_val


def extract_grammar_info(
    headword: str,
    pos: str,
    entry_tags: list[str],
    head_templates: list[dict],
    clean_forms: list[tuple[str, list[str]]],
) -> str | None:
    tag_set = set(entry_tags)
    expansion = ""
    if head_templates and isinstance(head_templates[0], dict):
        expansion = head_templates[0].get("expansion") or ""

    info: dict = {}

    dialects = [t for t in entry_tags if t in DIALECT_TAGS]
    if dialects:
        info["dialects"] = list(dict.fromkeys(dialects))

    genders = []
    if "common" in tag_set or ("masculine" in tag_set and "feminine" in tag_set):
        genders.append("common (m./f.)")
    else:
        for g in ("masculine", "feminine", "neuter"):
            if g in tag_set:
                genders.append(g)

    if not genders and pos in ("noun", "name") and expansion:
        if re.search(r"\bm\b", expansion) and re.search(r"\bf\b", expansion):
            genders.append("common (m./f.)")
        elif re.search(r"\bm\b", expansion):
            genders.append("masculine")
        elif re.search(r"\bf\b", expansion):
            genders.append("feminine")
        elif re.search(r"\bn\b", expansion):
            genders.append("neuter")

    is_plural_tantum = "plural" in tag_set and "singular" not in tag_set
    if genders:
        info["gender"] = ", ".join(genders)
        g0 = genders[0]
        if is_plural_tantum:
            art_map = {
                "masculine": "οἱ (pl.)",
                "feminine": "αἱ (pl.)",
                "neuter": "τά (pl.)",
                "common (m./f.)": "οἱ / αἱ (pl.)",
            }
        else:
            art_map = {
                "masculine": "ὁ",
                "feminine": "ἡ",
                "neuter": "τό",
                "common (m./f.)": "ὁ / ἡ",
            }
        if g0 in art_map:
            info["article"] = art_map[g0]

    decl = None
    lower_exp = expansion.lower()
    if "first-declension" in tag_set or "first declension" in lower_exp:
        decl = "1st declension"
    elif "second-declension" in tag_set or "second declension" in lower_exp:
        decl = "2nd declension"
    elif "third-declension" in tag_set or "third declension" in lower_exp:
        decl = "3rd declension"
    elif "indeclinable" in tag_set or "indeclinable" in lower_exp:
        decl = "indeclinable"
    elif "irregular" in tag_set or "irregular" in lower_exp:
        decl = "irregular"
    if decl:
        info["decl"] = decl

    if pos in ("noun", "name"):
        target_num = "plural" if is_plural_tantum else "singular"
        for f_text, f_tags in clean_forms:
            ft = set(f_tags)
            if "genitive" in ft and target_num in ft and "dual" not in ft:
                info["genitive"] = f_text
                break

    if pos == "adj":
        fem_nom = None
        neut_nom = None
        for f_text, f_tags in clean_forms:
            ft = set(f_tags)
            if "nominative" in ft and "singular" in ft:
                if "feminine" in ft and not fem_nom:
                    fem_nom = f_text
                if "neuter" in ft and not neut_nom:
                    neut_nom = f_text
        adj_parts = []
        if fem_nom and fem_nom != headword:
            adj_parts.append(f"fem. {fem_nom}")
        if neut_nom and neut_nom != headword:
            adj_parts.append(f"neut. {neut_nom}")
        if adj_parts:
            info["adj_forms"] = ", ".join(adj_parts)

    if pos == "verb":
        vt = [t for t in entry_tags if t in VOICE_TRANS_TAGS]
        if vt:
            info["voice_trans"] = list(dict.fromkeys(vt))

        def find_pp(tense: str, voices: tuple[str, ...]) -> str | None:
            for v in voices:
                for f_text, f_tags in clean_forms:
                    ft = set(f_tags)
                    if (
                        tense in ft
                        and v in ft
                        and "indicative" in ft
                        and "first-person" in ft
                        and "singular" in ft
                    ):
                        return f_text
            return None

        pps = []
        fut = find_pp("future", ("active", "middle"))
        if fut:
            pps.append(f"fut. {fut}")
        aor = find_pp("aorist", ("active", "middle"))
        if aor:
            pps.append(f"aor. {aor}")
        aor_pass = find_pp("aorist", ("passive",))
        if aor_pass and aor_pass != aor:
            pps.append(f"aor. pass. {aor_pass}")
        perf = find_pp("perfect", ("active", "mediopassive", "middle"))
        if perf:
            pps.append(f"pf. {perf}")
        if pps:
            info["principal_parts"] = pps

    return json.dumps(info, ensure_ascii=False) if info else None


def init_db(conn: sqlite3.Connection) -> None:
    cur = conn.cursor()
    cur.executescript(
        """
        PRAGMA journal_mode = OFF;
        PRAGMA synchronous = OFF;
        PRAGMA locking_mode = EXCLUSIVE;
        PRAGMA temp_store = MEMORY;
        PRAGMA cache_size = -262144;

        DROP TABLE IF EXISTS forms;
        DROP TABLE IF EXISTS senses;
        DROP TABLE IF EXISTS entries;

        CREATE TABLE entries (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            headword TEXT NOT NULL,
            headword_raw TEXT NOT NULL,
            search_key TEXT NOT NULL,
            pos TEXT NOT NULL,
            grammar_json TEXT,
            etymology TEXT,
            lsj_defs TEXT,
            is_form_of INTEGER NOT NULL DEFAULT 0,
            ko_gloss TEXT,
            ko_lsj TEXT,
            ko_wikt TEXT,
            user_note TEXT
        );

        CREATE TABLE senses (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            entry_id INTEGER NOT NULL,
            sense_order INTEGER NOT NULL,
            gloss TEXT NOT NULL,
            ko_gloss TEXT,
            tags TEXT,
            topics TEXT,
            example_grc TEXT,
            example_eng TEXT,
            form_of_lemma TEXT,
            FOREIGN KEY (entry_id) REFERENCES entries(id) ON DELETE CASCADE
        );

        CREATE TABLE forms (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            entry_id INTEGER NOT NULL,
            form TEXT NOT NULL,
            form_raw TEXT NOT NULL,
            search_key TEXT NOT NULL,
            tags TEXT,
            FOREIGN KEY (entry_id) REFERENCES entries(id) ON DELETE CASCADE
        );
        """
    )
    conn.commit()


def ensure_lexicon_columns(conn: sqlite3.Connection) -> list[str]:
    cur = conn.cursor()
    cur.execute("PRAGMA table_info(entries)")
    cols = {row[1] for row in cur.fetchall()}
    added: list[str] = []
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


def _active_candidate_keys(mp_headword: str) -> list[str]:
    sk = make_search_key(mp_headword)
    candidates: list[str] = []

    def add(cand: str) -> None:
        if cand and cand not in candidates:
            candidates.append(cand)

    if sk.endswith("ομαι"):
        candidates.append(sk[:-4] + "ω")

    if sk.endswith("νυμαι"):
        add(sk[:-3] + "μι")
    elif sk.endswith("αμαι"):
        stem = sk[:-4]
        add(stem + "ημι")
        add(stem + "αω")
    elif sk.endswith("εμαι"):
        stem = sk[:-4]
        add(stem + "ημι")
        add(stem + "εω")
    elif sk.endswith("υμαι"):
        add(sk[:-3] + "μι")
    elif sk.endswith("μαι"):
        add(sk[:-3] + "μι")

    return candidates


def _extract_mediopassive_lsj(active_hw: str, full_lsj: str) -> tuple[str, bool]:
    blocks = [b.strip() for b in full_lsj.split("\n\n") if b.strip()]
    matched_sections: list[str] = []

    for block in blocks:
        lines = block.splitlines()
        split_idx: int | None = None
        for i, line in enumerate(lines):
            if line.startswith("⟪H⟫"):
                continue
            if MP_SECTION_RE.search(line):
                split_idx = i
                break

        if split_idx is not None:
            sub = "\n".join(lines[split_idx:]).strip()
            if sub:
                matched_sections.append(sub)

    if matched_sections:
        header = f"⟪H⟫[LSJ: {active_hw} 항목의 중간·수동태(Med./Pass.) 분기 연결]"
        return header + "\n" + "\n\n".join(matched_sections), True

    header = f"⟪H⟫[LSJ: 능동태 표제어 {active_hw} 항목 참조]"
    return header + "\n" + full_lsj.strip(), False


def link_mediopassive_lsj(
    conn: sqlite3.Connection,
    log_path: Path | None = None,
) -> tuple[int, int]:
    cur = conn.cursor()
    cur.execute(
        """
        SELECT id, headword, pos, lsj_defs
        FROM entries
        WHERE is_form_of = 0
          AND lsj_defs IS NOT NULL
          AND TRIM(lsj_defs) != ''
        ORDER BY id ASC
        """
    )
    active_by_key: dict[str, list[tuple[int, str, str, str]]] = defaultdict(list)
    for eid, hw, pos, lsj_defs in cur.fetchall():
        active_by_key[make_search_key(hw)].append((eid, hw, pos, lsj_defs))

    cur.execute(
        """
        SELECT id, headword, pos
        FROM entries
        WHERE is_form_of = 0
          AND (lsj_defs IS NULL OR TRIM(lsj_defs) = '')
        ORDER BY id ASC
        """
    )
    missing_rows = cur.fetchall()

    linked_total = 0
    mp_extracted_total = 0
    mp_branch_records: list[dict] = []
    active_copy_records: list[dict] = []
    updates: list[tuple[str, int]] = []

    for eid, hw, pos in missing_rows:
        sk = make_search_key(hw)
        if not sk.endswith("μαι"):
            continue
        if pos not in ("verb", "part", "participle"):
            continue

        matched_active = None
        for ck in _active_candidate_keys(hw):
            rows = active_by_key.get(ck, [])
            if not rows:
                continue
            verb_rows = [r for r in rows if r[2] == "verb"]
            matched_active = verb_rows[0] if verb_rows else rows[0]
            break

        if not matched_active:
            continue

        act_id, act_hw, act_pos, act_lsj = matched_active
        linked_lsj, has_mp_branch = _extract_mediopassive_lsj(act_hw, act_lsj)
        updates.append((linked_lsj, eid))
        linked_total += 1

        record = {
            "entry_id": eid,
            "headword": hw,
            "pos": pos,
            "source_active_id": act_id,
            "source_active_headword": act_hw,
            "source_active_pos": act_pos,
            "mode": "mp_branch_extracted" if has_mp_branch else "active_full_copied",
        }
        if has_mp_branch:
            mp_extracted_total += 1
            mp_branch_records.append(record)
        else:
            active_copy_records.append(record)

    if updates:
        cur.executemany("UPDATE entries SET lsj_defs = ? WHERE id = ?", updates)
    conn.commit()

    if log_path is not None:
        log_payload = {
            "generated_at": datetime.now(timezone.utc).isoformat(),
            "summary": {
                "total_linked": linked_total,
                "mp_branch_extracted_count": len(mp_branch_records),
                "active_full_copied_count": len(active_copy_records),
            },
            "mp_branch_extracted": mp_branch_records,
            "active_full_copied": active_copy_records,
        }
        log_path.parent.mkdir(parents=True, exist_ok=True)
        log_path.write_text(
            json.dumps(log_payload, ensure_ascii=False, indent=2),
            encoding="utf-8",
        )
        print(f"Saved mediopassive LSJ link log -> {log_path}")

    return (linked_total, mp_extracted_total)


def create_indexes_and_prune_forms(conn: sqlite3.Connection, batch_size: int = 25000) -> int:
    """
    영구 인덱스를 한 번만 생성한 뒤, 해당 인덱스를 재사용하여
    동일 (entry_id, form) 내의 불완전 하위 태그 행을 제거하고 WAL 모드로 마무리합니다.
    """
    print("Creating permanent indexes...")
    cur = conn.cursor()
    cur.executescript(
        """
        CREATE INDEX idx_entries_headword ON entries(headword);
        CREATE INDEX idx_entries_search_key ON entries(search_key);
        CREATE INDEX idx_senses_entry_id ON senses(entry_id);
        CREATE INDEX idx_forms_entry_id ON forms(entry_id);
        CREATE INDEX idx_forms_form ON forms(form);
        CREATE INDEX idx_forms_search_key ON forms(search_key);
        """
    )
    conn.commit()

    print("Pruning redundant subset form rows...")
    read_cur = conn.cursor()
    read_cur.execute("SELECT id, entry_id, form, tags FROM forms ORDER BY entry_id ASC, form ASC, id ASC")

    to_delete: list[tuple[int]] = []
    deleted_total = 0

    cur_key: tuple[int, str] | None = None
    group_rows: list[tuple[int, frozenset[str]]] = []

    def flush_group(rows: list[tuple[int, frozenset[str]]]) -> None:
        if len(rows) <= 1:
            return
        for i, (row_id, set_a) in enumerate(rows):
            for j, (_, set_b) in enumerate(rows):
                if i == j:
                    continue
                if set_a < set_b:
                    to_delete.append((row_id,))
                    break

    while True:
        chunk = read_cur.fetchmany(100000)
        if not chunk:
            break
        for fid, eid, form, tags in chunk:
            key = (eid, form)
            t_set = frozenset(t.strip() for t in (tags or "").split(",") if t.strip())
            if cur_key is None:
                cur_key = key
                group_rows = [(fid, t_set)]
            elif key == cur_key:
                group_rows.append((fid, t_set))
            else:
                flush_group(group_rows)
                cur_key = key
                group_rows = [(fid, t_set)]

            if len(to_delete) >= batch_size:
                cur.executemany("DELETE FROM forms WHERE id = ?", to_delete)
                deleted_total += len(to_delete)
                to_delete.clear()

    if group_rows:
        flush_group(group_rows)

    if to_delete:
        cur.executemany("DELETE FROM forms WHERE id = ?", to_delete)
        deleted_total += len(to_delete)
        to_delete.clear()

    conn.commit()
    print(f"Subset form pruning complete: removed {deleted_total:,} redundant rows.")

    cur.execute("ANALYZE")
    conn.commit()
    if deleted_total > 50000:
        print("Running VACUUM to reclaim freed space...")
        conn.execute("VACUUM")

    cur.executescript(
        """
        PRAGMA locking_mode = NORMAL;
        PRAGMA journal_mode = WAL;
        PRAGMA synchronous = NORMAL;
        """
    )
    conn.commit()
    return deleted_total


def open_text_file(path: Path):
    if path.suffix.lower() == ".gz":
        return gzip.open(path, "rt", encoding="utf-8", errors="replace")
    return path.open("r", encoding="utf-8", errors="replace")


# ==============================================================================
# LSJ Top-Down TEI XML Parser (중간 그리스어 완전 추출 + 계층 정규화)
# ==============================================================================

def _classify_sense_rank(n_val: str, level_attr: str) -> int:
    """
    LSJ 분기 기호의 논리적 위계를 1~4 순위로 판별합니다.
    (1: 대문자 A, B, C... / 2: 로마자 I, II, III... / 3: 아라비아 숫자 1, 2, 3... / 4: 소문자 a, b...)
    """
    if n_val:
        if len(n_val) == 1 and "A" <= n_val <= "Z" and n_val not in ("I", "V", "X"):
            return 1
        if ROMAN_NUM_RE.match(n_val):
            # 단독 I/V/X가 앞 문맥에서 A, B와 함께 쓰였는지 여부는 엔트리 단위 정규화에서 보정
            return 1 if n_val in ("I", "V", "X") and level_attr == "1" else 2
        if n_val.isdigit():
            return 3
        return 4
    if level_attr.isdigit():
        return max(1, min(4, int(level_attr)))
    return 1


def _clean_inline_spaces(s: str) -> str:
    s = WHITESPACE_RE.sub(" ", s)
    s = re.sub(r"\s+([,.;:!?)\]])", r"\1", s)
    s = re.sub(r"([(\[])\s+", r"\1", s)
    return s


def _collect_inline_text(node: ET.Element, in_greek: bool = False) -> str:
    tag = node.tag.split("}")[-1]
    lang = (
        node.attrib.get("{http://www.w3.org/XML/1998/namespace}lang")
        or node.attrib.get("lang")
        or ""
    ).lower()

    is_explicit_non_greek = lang in ("la", "latin", "en", "eng", "fr", "de")
    is_greek_element = (
        lang in ("greek", "grc")
        or tag in ("orth", "quote", "mentioned")
        or (tag == "foreign" and not is_explicit_non_greek)
    )
    node_is_greek = (in_greek or is_greek_element) and not is_explicit_non_greek

    def conv(txt: str | None, grk: bool) -> str:
        if not txt:
            return ""
        flat = WHITESPACE_RE.sub(" ", txt)
        if grk and LATIN_RE.search(flat):
            return clean_greek_text(beta_to_unicode(flat))
        return clean_greek_text(flat) if grk else flat

    parts: list[str] = []
    if node.text:
        parts.append(conv(node.text, node_is_greek))

    for child in node:
        ctag = child.tag.split("}")[-1]
        if ctag == "sense":
            continue
        parts.append(_collect_inline_text(child, node_is_greek))
        if child.tail:
            parts.append(conv(child.tail, node_is_greek))

    inner = _clean_inline_spaces("".join(parts))
    stripped = inner.strip()
    if not stripped:
        return inner

    is_def_tag = (
        tag == "tr"
        or (tag == "hi" and (node.attrib.get("rend") or "").lower() in ("ital", "italic"))
    )
    if is_def_tag and not node_is_greek:
        clean_check = stripped.rstrip(",;:").strip()
        if LSJ_GRAM_ABBREV_RE.match(clean_check) or len(clean_check) <= 2:
            return inner
        return f"⟪D⟫{stripped}⟪/D⟫"

    if tag == "bibl":
        return f"⟪B⟫{stripped}⟪/B⟫"

    # 최외곽 그리스어 태그에서만 ⟪G⟫ 마커를 부여 (중첩 ⟪G⟫ 방지)
    if not in_greek and node_is_greek and tag in ("orth", "quote", "foreign", "mentioned"):
        return f"⟪G⟫{stripped}⟪/G⟫"

    return inner


def _walk_lsj_entry(entry_elem: ET.Element) -> str:
    raw_sections: list[tuple[str, int, str, str]] = []  # (kind, raw_rank, lvl, text)
    header_buf: list[str] = []
    skipped_primary_orth = False

    def flush_header() -> None:
        txt = _clean_inline_spaces("".join(header_buf)).lstrip(",;: ").strip()
        header_buf.clear()
        if txt and len(txt) > 2:
            raw_sections.append(("H", 0, "", txt))

    def process_sense(sense_el: ET.Element, fallback_rank: int) -> None:
        lvl = (sense_el.attrib.get("n") or "").strip()
        level_attr = (sense_el.attrib.get("level") or "").strip()
        rank = _classify_sense_rank(lvl, level_attr) if (lvl or level_attr) else fallback_rank

        own_buf: list[str] = []
        if sense_el.text:
            own_buf.append(WHITESPACE_RE.sub(" ", sense_el.text))

        child_senses: list[ET.Element] = []
        for ch in sense_el:
            ctag = ch.tag.split("}")[-1]
            if ctag == "sense":
                child_senses.append(ch)
                if ch.tail:
                    own_buf.append(WHITESPACE_RE.sub(" ", ch.tail))
            else:
                own_buf.append(_collect_inline_text(ch, False))
                if ch.tail:
                    own_buf.append(WHITESPACE_RE.sub(" ", ch.tail))

        own_txt = _clean_inline_spaces("".join(own_buf)).lstrip(",;: ").strip()
        if own_txt or lvl:
            raw_sections.append(("S", rank, lvl, own_txt))

        for sub in child_senses:
            process_sense(sub, min(4, rank + 1))

    if entry_elem.text:
        header_buf.append(WHITESPACE_RE.sub(" ", entry_elem.text))

    for child in entry_elem:
        ctag = child.tag.split("}")[-1]
        if ctag == "orth" and not skipped_primary_orth:
            # 첫 번째 주 표제어 <orth>는 카드 제목에 이미 표시되므로 본문 앞 중복만 생략하고,
            # 이후 등장하는 변이형·방언형 <orth>(ὁρῶ, ὁρόω, ὄρημι, ὁρέω 등)는 모두 보존
            skipped_primary_orth = True
            if child.tail:
                header_buf.append(WHITESPACE_RE.sub(" ", child.tail))
            continue

        if ctag == "sense":
            flush_header()
            process_sense(child, 1)
            if child.tail:
                t = _clean_inline_spaces(child.tail).lstrip(",;: ").strip()
                if t:
                    raw_sections.append(("S", 1, "", t))
        else:
            header_buf.append(_collect_inline_text(child, False))
            if child.tail:
                header_buf.append(WHITESPACE_RE.sub(" ", child.tail))

    flush_header()

    # 엔트리 내 최상위 sense 분기가 항상 depth 1에서 시작하도록 정규화
    sense_ranks = [rank for kind, rank, _, _ in raw_sections if kind == "S" and rank > 0]
    min_rank = min(sense_ranks) if sense_ranks else 1
    rank_shift = max(0, min_rank - 1)

    formatted_lines: list[str] = []
    for kind, rank, lvl, txt in raw_sections:
        if kind == "H":
            formatted_lines.append(f"⟪H⟫{txt}")
        else:
            norm_depth = max(1, min(4, rank - rank_shift))
            formatted_lines.append(f"⟪S:{norm_depth}:{lvl}⟫ {txt}".strip())

    return "\n".join(formatted_lines)


def _iter_lsj_xml_stream(file_obj):
    context = ET.iterparse(file_obj, events=("end",))
    for _, elem in context:
        tag = elem.tag.split("}")[-1]
        if tag not in ("entryFree", "entry"):
            continue

        key_raw = (elem.attrib.get("key") or "").strip()
        orth_el = elem.find(".//{*}orth")
        if orth_el is None:
            orth_el = elem.find(".//orth")

        orth_text = "".join(orth_el.itertext()).strip() if orth_el is not None else ""
        hw_clean = clean_lsj_headword(orth_text) if orth_text else ""
        if not is_valid_greek_token(hw_clean) and key_raw:
            hw_clean = clean_lsj_headword(key_raw)

        if not is_valid_greek_token(hw_clean):
            elem.clear()
            continue

        gr_info: dict = {}
        gen_el = elem.find(".//{*}gen")
        if gen_el is None:
            gen_el = elem.find(".//gen")
        pos_inferred = infer_pos_from_headword(hw_clean)

        if gen_el is not None and gen_el.text:
            g_txt = gen_el.text.strip().lower()
            if "ὁ" in g_txt and "ἡ" in g_txt:
                gr_info["gender"] = "common (m./f.)"
                gr_info["article"] = "ὁ / ἡ"
                pos_inferred = "noun"
            elif "ὁ" in g_txt or g_txt.startswith("m"):
                gr_info["gender"] = "masculine"
                gr_info["article"] = "ὁ"
                pos_inferred = "noun"
            elif "ἡ" in g_txt or g_txt.startswith("f"):
                gr_info["gender"] = "feminine"
                gr_info["article"] = "ἡ"
                pos_inferred = "noun"
            elif "τό" in g_txt or g_txt.startswith("n"):
                gr_info["gender"] = "neuter"
                gr_info["article"] = "τό"
                pos_inferred = "noun"

        lsj_text = _walk_lsj_entry(elem)
        if lsj_text:
            yield hw_clean, pos_inferred, gr_info, lsj_text

        elem.clear()


def iter_lsj_records(path: Path):
    if path.is_dir():
        xml_files = sorted(
            p for p in path.rglob("*.xml")
            if p.is_file() and not p.name.startswith(".") and "lsj" in p.name.lower()
        )
        if not xml_files:
            xml_files = sorted(
                p for p in path.rglob("*.xml")
                if p.is_file() and not p.name.startswith(".")
            )
        print(f"Found {len(xml_files)} LSJ XML file(s) in directory: {path}")
        for xf in xml_files:
            print(f"  Parsing LSJ XML: {xf.name}...")
            with xf.open("rb") as f:
                yield from _iter_lsj_xml_stream(f)
        return

    name_lower = path.name.lower()
    if name_lower.endswith(".zip"):
        with zipfile.ZipFile(path, "r") as zf:
            members = sorted(
                m for m in zf.namelist()
                if not m.endswith("/")
                and "__MACOSX" not in m
                and not Path(m).name.startswith(".")
                and Path(m).suffix.lower() == ".xml"
                and "lsj" in Path(m).name.lower()
            )
            if not members:
                members = sorted(
                    m for m in zf.namelist()
                    if not m.endswith("/")
                    and "__MACOSX" not in m
                    and not Path(m).name.startswith(".")
                    and Path(m).suffix.lower() == ".xml"
                )
            print(f"Found {len(members)} LSJ XML file(s) inside ZIP: {path.name}")
            for member in members:
                print(f"  Parsing LSJ ZIP entry: {Path(member).name}...")
                with zf.open(member, "r") as f:
                    yield from _iter_lsj_xml_stream(f)
        return

    if ".xml" in name_lower:
        print(f"Parsing LSJ XML: {path.name}...")
        with path.open("rb") as f:
            yield from _iter_lsj_xml_stream(f)


def merge_lsj_files(conn: sqlite3.Connection, lsj_paths: list[Path], next_entry_id: list[int]) -> int:
    cur = conn.cursor()
    print("Building lemma index for LSJ merge...")

    exact_by_hw_pos: dict[tuple[str, str], int] = {}
    exact_by_hw: dict[str, list[tuple[int, str]]] = defaultdict(list)
    by_skey_pos: dict[tuple[str, str], int] = {}
    by_skey: dict[str, list[tuple[int, str]]] = defaultdict(list)
    existing_lsj_by_id: dict[int, str] = {}

    cur.execute(
        """
        SELECT id, headword, search_key, pos
        FROM entries
        ORDER BY is_form_of ASC, id ASC
        """
    )
    for eid, hw, skey, pos in cur.fetchall():
        if (hw, pos) not in exact_by_hw_pos:
            exact_by_hw_pos[(hw, pos)] = eid
        exact_by_hw[hw].append((eid, pos))

        if (skey, pos) not in by_skey_pos:
            by_skey_pos[(skey, pos)] = eid
        by_skey[skey].append((eid, pos))

    def lookup_single(cand: str, pos: str) -> int | None:
        if pos != "unknown" and (cand, pos) in exact_by_hw_pos:
            return exact_by_hw_pos[(cand, pos)]
        if cand in exact_by_hw:
            return exact_by_hw[cand][0][0]
        skey = make_search_key(cand)
        if pos != "unknown" and (skey, pos) in by_skey_pos:
            return by_skey_pos[(skey, pos)]
        if skey in by_skey:
            return by_skey[skey][0][0]
        return None

    def lookup_entry(hw: str, pos: str) -> int | None:
        for cand in generate_lemma_variants(hw, pos):
            eid = lookup_single(cand, pos)
            if eid is not None:
                return eid
        return None

    updated_count = 0
    created_count = 0
    new_entries_batch: list[tuple[int, str, str, str, str, str | None, str]] = []
    new_senses_batch: list[tuple[int, str]] = []

    for l_path in lsj_paths:
        if not l_path.exists():
            print(f"[Warning] LSJ path not found, skipping: {l_path}")
            continue

        for hw_clean, pos_inferred, gr_info, lsj_text in iter_lsj_records(l_path):
            eid = lookup_entry(hw_clean, pos_inferred)
            if eid is not None:
                if eid in existing_lsj_by_id:
                    if lsj_text not in existing_lsj_by_id[eid]:
                        existing_lsj_by_id[eid] += "\n\n" + lsj_text
                else:
                    existing_lsj_by_id[eid] = lsj_text
                    updated_count += 1
            else:
                new_eid = next_entry_id[0]
                next_entry_id[0] += 1
                skey = make_search_key(hw_clean)
                g_json = json.dumps(gr_info, ensure_ascii=False) if gr_info else None
                new_entries_batch.append((new_eid, hw_clean, hw_clean, skey, pos_inferred, g_json, lsj_text))

                clean_first = re.sub(r"⟪/?[^⟫]+⟫", "", lsj_text.splitlines()[0]).strip()[:220]
                new_senses_batch.append((new_eid, clean_first))

                exact_by_hw_pos[(hw_clean, pos_inferred)] = new_eid
                exact_by_hw[hw_clean].append((new_eid, pos_inferred))
                by_skey_pos[(skey, pos_inferred)] = new_eid
                by_skey[skey].append((new_eid, pos_inferred))
                existing_lsj_by_id[new_eid] = lsj_text
                created_count += 1

    if new_entries_batch:
        cur.executemany(
            """
            INSERT INTO entries (id, headword, headword_raw, search_key, pos, grammar_json, lsj_defs, is_form_of)
            VALUES (?, ?, ?, ?, ?, ?, ?, 0)
            """,
            new_entries_batch,
        )
    if new_senses_batch:
        cur.executemany(
            """
            INSERT INTO senses (entry_id, sense_order, gloss, tags)
            VALUES (?, 1, ?, 'LSJ')
            """,
            new_senses_batch,
        )
    if existing_lsj_by_id:
        cur.executemany(
            "UPDATE entries SET lsj_defs = ? WHERE id = ?",
            [(txt, eid) for eid, txt in existing_lsj_by_id.items()],
        )
    conn.commit()

    print(
        f"LSJ merge complete: enriched {updated_count:,} Kaikki entries and "
        f"created {created_count:,} new LSJ entries."
    )
    return created_count


# ==============================================================================
# Korean Wiktionary Merger (N+1 제거)
# ==============================================================================

def merge_korean_kaikki(conn: sqlite3.Connection, ko_paths: list[Path]) -> int:
    cur = conn.cursor()
    cur.execute("SELECT id, headword, search_key, pos, ko_gloss, ko_wikt FROM entries ORDER BY is_form_of ASC, id ASC")
    by_hw_pos: dict[tuple[str, str], list[int]] = defaultdict(list)
    by_hw: dict[str, list[int]] = defaultdict(list)
    by_skey: dict[str, list[int]] = defaultdict(list)
    existing_ko: dict[int, str] = {}
    existing_wikt: dict[int, str] = {}

    for eid, hw, skey, pos, ko, ko_w in cur.fetchall():
        by_hw_pos[(hw, pos)].append(eid)
        by_hw[hw].append(eid)
        by_skey[skey].append(eid)
        if ko:
            existing_ko[eid] = ko
        if ko_w:
            existing_wikt[eid] = ko_w

    senses_by_eid: dict[int, list[tuple[int, str | None]]] = defaultdict(list)
    cur.execute(
        "SELECT id, entry_id, ko_gloss FROM senses WHERE COALESCE(tags, '') NOT IN ('LSJ', 'Diorisis') ORDER BY entry_id ASC, sense_order ASC"
    )
    for sid, eid, s_ko in cur.fetchall():
        senses_by_eid[eid].append((sid, s_ko))

    ko_senses_by_key: dict[tuple[str, str | None], list[list[str]]] = defaultdict(list)

    for k_path in ko_paths:
        if not k_path.exists():
            print(f"[Warning] Korean Kaikki file not found, skipping: {k_path}")
            continue
        print(f"Reading Korean Wiktionary dump from {k_path}...")
        with open_text_file(k_path) as f:
            for line in f:
                line = line.strip()
                if not line:
                    continue
                obj = json.loads(line)
                if obj.get("lang_code") != "grc" and obj.get("lang") != "고대 그리스어":
                    continue
                hw = clean_greek_text((obj.get("word") or "").strip())
                if not hw:
                    continue
                pos_norm = normalize_pos(obj.get("pos") or "")
                for s in obj.get("senses") or []:
                    s_glosses: list[str] = []
                    for g in s.get("glosses") or []:
                        g_clean = g.strip()
                        if g_clean and g_clean not in s_glosses:
                            s_glosses.append(g_clean)
                    if s_glosses:
                        ko_senses_by_key[(hw, pos_norm)].append(s_glosses)

    entry_updates: list[tuple[str, str, int]] = []
    sense_ko_updates: list[tuple[str, int]] = []

    for (hw, pos_norm), sense_lists in ko_senses_by_key.items():
        target_ids = (
            (by_hw_pos.get((hw, pos_norm)) if pos_norm else None)
            or by_hw.get(hw)
            or by_skey.get(make_search_key(hw))
            or []
        )
        if not target_ids:
            continue

        flat_glosses: list[str] = []
        for sl in sense_lists:
            for g in sl:
                if g not in flat_glosses:
                    flat_glosses.append(g)
        merged_str = "; ".join(flat_glosses)

        for eid in target_ids:
            cur_ko = existing_ko.get(eid, "")
            cur_wikt = existing_wikt.get(eid, "")
            new_ko = f"{cur_ko}; {merged_str}" if (cur_ko and merged_str not in cur_ko) else (cur_ko or merged_str)
            new_wikt = f"{cur_wikt}; {merged_str}" if (cur_wikt and merged_str not in cur_wikt) else (cur_wikt or merged_str)
            if new_ko != cur_ko or new_wikt != cur_wikt:
                entry_updates.append((new_ko, new_wikt, eid))
                existing_ko[eid] = new_ko
                existing_wikt[eid] = new_wikt

            db_senses = senses_by_eid.get(eid, [])
            for idx, (sid, s_ko) in enumerate(db_senses):
                if not s_ko and idx < len(sense_lists):
                    sense_ko_updates.append((", ".join(sense_lists[idx]), sid))

    if entry_updates:
        cur.executemany("UPDATE entries SET ko_gloss = ?, ko_wikt = ? WHERE id = ?", entry_updates)
    if sense_ko_updates:
        cur.executemany("UPDATE senses SET ko_gloss = ? WHERE id = ?", sense_ko_updates)
    conn.commit()

    print(
        f"Korean Wiktionary merge complete: updated {len(entry_updates):,} entries "
        f"and {len(sense_ko_updates):,} individual senses."
    )
    return len(entry_updates)


# ==============================================================================
# Diorisis & Morphology Parser
# ==============================================================================

NL_TAG_RE = re.compile(r"</?NL>", re.IGNORECASE)


def _iter_xml_stream(file_obj):
    context = ET.iterparse(file_obj, events=("end",))
    for _, elem in context:
        tag = elem.tag.split("}")[-1]

        if tag == "word":
            form_raw = (elem.attrib.get("form") or "").strip()
            if form_raw:
                for child in elem:
                    if child.tag.split("}")[-1] != "lemma":
                        continue
                    lemma_raw = (child.attrib.get("entry") or "").strip()
                    if not lemma_raw:
                        continue
                    pos_mapped = normalize_pos(
                        child.attrib.get("POS") or child.attrib.get("pos") or ""
                    )
                    analyses = [
                        sub for sub in child if sub.tag.split("}")[-1] == "analysis"
                    ]
                    if analyses:
                        for an in analyses:
                            morph_raw = (an.attrib.get("morph") or "").strip()
                            _, tags_str = parse_morpheus_tag_string(morph_raw)
                            yield form_raw, lemma_raw, pos_mapped, tags_str
                    else:
                        yield form_raw, lemma_raw, pos_mapped, None
            elem.clear()

        elif tag == "analysis":
            form_el = elem.find(".//form")
            lemma_el = elem.find(".//lemma")
            if form_el is not None and lemma_el is not None and form_el.text and lemma_el.text:
                pos_mapped = normalize_pos(elem.findtext(".//pos") or "")
                tag_fields = []
                for field in ("tense", "voice", "mood", "person", "gender", "case", "number", "degree", "dialect"):
                    val = (elem.findtext(f".//{field}") or "").strip()
                    if val:
                        tag_fields.append(val)
                _, parsed_tags = parse_morpheus_tag_string(" ".join(tag_fields))
                yield form_el.text.strip(), lemma_el.text.strip(), pos_mapped, parsed_tags
                elem.clear()


def _extract_tokens_recursive(node):
    if isinstance(node, list):
        for item in node:
            yield from _extract_tokens_recursive(item)
        return

    if not isinstance(node, dict):
        return

    raw_lemma_field = node.get("lemma")
    form_raw = (
        node.get("form")
        or node.get("word")
        or node.get("token")
        or node.get("surface")
        or node.get("text")
    )
    if isinstance(form_raw, str) and form_raw.strip() and raw_lemma_field:
        form_clean_raw = form_raw.strip()
        lemma_items = (
            raw_lemma_field
            if isinstance(raw_lemma_field, list)
            else [raw_lemma_field]
        )
        for lemma_obj in lemma_items:
            if isinstance(lemma_obj, str) and lemma_obj.strip():
                pos_mapped = normalize_pos(node.get("POS") or node.get("pos") or "")
                morph_raw = (node.get("morph") or "").strip()
                _, tags_str = parse_morpheus_tag_string(morph_raw)
                yield form_clean_raw, lemma_obj.strip(), pos_mapped, tags_str
            elif isinstance(lemma_obj, dict):
                lemma_raw = (
                    lemma_obj.get("entry")
                    or lemma_obj.get("lemma")
                    or lemma_obj.get("dict")
                    or lemma_obj.get("headword")
                    or lemma_obj.get("base")
                    or ""
                ).strip()
                if not lemma_raw:
                    continue
                pos_mapped = normalize_pos(
                    lemma_obj.get("POS")
                    or lemma_obj.get("pos")
                    or node.get("POS")
                    or node.get("pos")
                    or ""
                )
                analyses = lemma_obj.get("analyses") or node.get("analyses") or []
                if analyses:
                    for an in analyses:
                        morph_raw = (
                            (an.get("morph") or an.get("tag") or "").strip()
                            if isinstance(an, dict)
                            else str(an).strip()
                        )
                        _, tags_str = parse_morpheus_tag_string(morph_raw)
                        yield form_clean_raw, lemma_raw, pos_mapped, tags_str
                else:
                    morph_raw = (lemma_obj.get("morph") or node.get("morph") or "").strip()
                    _, tags_str = parse_morpheus_tag_string(morph_raw)
                    yield form_clean_raw, lemma_raw, pos_mapped, tags_str
        return

    for val in node.values():
        if isinstance(val, (dict, list)):
            yield from _extract_tokens_recursive(val)


def _iter_json_bytes(raw_bytes: bytes):
    doc = json.loads(raw_bytes.decode("utf-8", errors="replace"))
    yield from _extract_tokens_recursive(doc)


def _iter_morpheus_cruncher_lines(lines):
    current_form = ""
    for raw_line in lines:
        line = raw_line.strip()
        if not line:
            continue

        if "<NL>" in line:
            inner = NL_TAG_RE.sub("", line).strip()
            cols = inner.split("\t")
            head_part = cols[0].strip() if cols else inner
            tokens = head_part.split()
            if len(tokens) >= 2:
                pos_mapped = normalize_pos(tokens[0])
                lemma_tok = tokens[1].strip()
                tag_tokens = tokens[2:] + ([cols[1].strip()] if len(cols) >= 2 and cols[1].strip() else [])
                _, tags_str = parse_morpheus_tag_string(" ".join(tag_tokens))
                form_out = current_form or lemma_tok
                yield form_out, lemma_tok, pos_mapped, tags_str
            continue

        if line.startswith("$"):
            parts = line[1:].split()
            if parts:
                current_form = parts[0].strip()
            continue

        if "from " in line:
            m = re.search(r"\bfrom\s+([^\s,;]+)(.*)$", line)
            if m:
                lemma_tok = m.group(1).strip()
                rest = m.group(2).strip()
                pos_mapped, tags_str = parse_morpheus_tag_string(rest)
                form_out = current_form or lemma_tok
                yield form_out, lemma_tok, pos_mapped, tags_str
            continue

        if not line.startswith("<") and "\t" not in line and "," not in line and len(line.split()) == 1:
            current_form = line


def iter_morpheus_records(path: Path):
    if path.is_dir():
        files = sorted(
            p for p in path.rglob("*")
            if p.is_file() and not p.name.startswith(".") and p.suffix.lower() in (".xml", ".json", ".jsonl", ".tsv", ".csv", ".txt", ".gz")
        )
        total = len(files)
        print(f"Found {total:,} morphology/corpus file(s) in directory: {path}")
        for idx, sub_path in enumerate(files, start=1):
            if idx % 100 == 0 or idx == total:
                print(f"  Reading file {idx:,}/{total:,} ({sub_path.name})...")
            yield from iter_morpheus_records(sub_path)
        return

    name_lower = path.name.lower()

    if name_lower.endswith(".zip"):
        with zipfile.ZipFile(path, "r") as zf:
            all_names = zf.namelist()
            members = sorted(
                m for m in all_names
                if not m.endswith("/")
                and "__MACOSX" not in m
                and not Path(m).name.startswith(".")
                and Path(m).suffix.lower() in (".xml", ".json", ".jsonl", ".tsv", ".csv", ".txt")
            )
            total = len(members)
            print(f"Found {total:,} data file(s) inside ZIP: {path.name}")
            if total == 0:
                nested = [m for m in all_names if m.lower().endswith((".zip", ".tar.gz", ".tgz"))]
                for n_name in nested:
                    print(f"  Opening nested archive: {n_name}")
                    raw_nested = zf.read(n_name)
                    if n_name.lower().endswith(".zip"):
                        with zipfile.ZipFile(io.BytesIO(raw_nested), "r") as inner_zf:
                            for im in sorted(inner_zf.namelist()):
                                if Path(im).suffix.lower() == ".json" and not Path(im).name.startswith("."):
                                    yield from _iter_json_bytes(inner_zf.read(im))
                                elif Path(im).suffix.lower() == ".xml" and not Path(im).name.startswith("."):
                                    with inner_zf.open(im) as xf:
                                        yield from _iter_xml_stream(xf)
                    else:
                        with tarfile.open(fileobj=io.BytesIO(raw_nested), mode="r:gz") as tf:
                            for tm in tf.getmembers():
                                if tm.isfile() and Path(tm.name).suffix.lower() == ".json":
                                    f_obj = tf.extractfile(tm)
                                    if f_obj:
                                        yield from _iter_json_bytes(f_obj.read())
                return

            for idx, member in enumerate(members, start=1):
                if idx % 100 == 0 or idx == total:
                    print(f"  Reading ZIP entry {idx:,}/{total:,} ({Path(member).name})...")
                m_low = member.lower()
                if m_low.endswith(".xml"):
                    with zf.open(member, "r") as raw_bin:
                        yield from _iter_xml_stream(raw_bin)
                elif m_low.endswith(".json"):
                    yield from _iter_json_bytes(zf.read(member))
                else:
                    text_io = io.TextIOWrapper(zf.open(member, "r"), encoding="utf-8", errors="replace")
                    yield from _iter_delimited_or_cruncher(text_io, m_low.endswith(".jsonl"))
        return

    if ".xml" in name_lower:
        with open_text_file(path) as f:
            yield from _iter_xml_stream(f)
        return

    if name_lower.endswith(".json") or name_lower.endswith(".json.gz"):
        with open_text_file(path) as f:
            yield from _iter_json_bytes(f.read().encode("utf-8"))
        return

    with open_text_file(path) as f:
        yield from _iter_delimited_or_cruncher(f, ".jsonl" in name_lower)


def _iter_delimited_or_cruncher(f, is_jsonl: bool):
    if is_jsonl:
        for line in f:
            line = line.strip()
            if not line:
                continue
            obj = json.loads(line)
            form_raw = (obj.get("form") or obj.get("word") or "").strip()
            lemma_raw = (obj.get("lemma") or obj.get("headword") or "").strip()
            pos_val = obj.get("pos") or obj.get("POS") or ""
            code = (obj.get("morph") or obj.get("code") or obj.get("tags") or "").strip()
            dialect = (obj.get("dialect") or "").strip()
            if form_raw and lemma_raw:
                pos_from_code, tags_str = parse_morpheus_tag_string(code, dialect)
                pos_final = normalize_pos(str(pos_val)) or pos_from_code
                yield form_raw, lemma_raw, pos_final, tags_str
        return

    cruncher_buffer: list[str] = []
    for line in f:
        s = line.strip()
        if not s or s.startswith("#"):
            continue
        if "<NL>" in s or s.startswith("$") or "from " in s:
            cruncher_buffer.append(s)
            continue

        sep = "\t" if "\t" in s else ("," if "," in s and "\t" not in s else None)
        parts = s.split(sep) if sep else s.split()
        if len(parts) >= 2:
            form_raw = parts[0].strip()
            lemma_raw = parts[1].strip()
            if form_raw.lower() in ("form", "token", "word") and lemma_raw.lower() in ("lemma", "headword"):
                continue
            p2 = parts[2].strip() if len(parts) >= 3 else ""
            p3 = parts[3].strip() if len(parts) >= 4 else ""
            pos_direct = normalize_pos(p2)
            if pos_direct:
                _, tags_str = parse_morpheus_tag_string(p3)
                yield form_raw, lemma_raw, pos_direct, tags_str
            else:
                pos_from_code, tags_str = parse_morpheus_tag_string(" ".join(x for x in (p2, p3) if x))
                yield form_raw, lemma_raw, pos_from_code, tags_str
        elif len(parts) == 1 and not s.startswith("<"):
            cruncher_buffer.append(s)

    if cruncher_buffer:
        yield from _iter_morpheus_cruncher_lines(cruncher_buffer)


def find_simplex_root(lemma_clean: str, existing_hw_set: set[str]) -> str | None:
    for pref in GREEK_PREVERBS:
        if not lemma_clean.startswith(pref) or len(lemma_clean) <= len(pref) + 2:
            continue
        rem = lemma_clean[len(pref):]
        candidates = [rem]
        if rem.startswith("ρ") and not rem.startswith("ῥ"):
            candidates.append("ῥ" + rem[1:])
            if rem.startswith("ρρ"):
                candidates.append("ῥ" + rem[2:])
        for cand in candidates:
            if cand in existing_hw_set:
                return cand
    return None


def merge_morpheus_files(
    conn: sqlite3.Connection,
    morpheus_paths: list[Path],
    seen_global_forms: set[tuple[int, str, str | None]],
    next_entry_id: list[int],
    source_label: str = "Diorisis/Morphology",
    batch_size: int = 50000,
) -> tuple[int, int]:
    cur = conn.cursor()
    print(f"Building lemma lookup table for {source_label} merge...")

    cur.execute(
        """
        SELECT entry_id, form_of_lemma
        FROM senses
        WHERE form_of_lemma IS NOT NULL AND form_of_lemma != ''
        """
    )
    fof_target_by_id: dict[int, str] = {}
    for eid, target_hw in cur.fetchall():
        if eid not in fof_target_by_id:
            fof_target_by_id[eid] = target_hw

    exact_by_hw_pos: dict[tuple[str, str], int] = {}
    exact_by_hw: dict[str, list[tuple[int, str]]] = defaultdict(list)
    by_skey_pos: dict[tuple[str, str], int] = {}
    by_skey: dict[str, list[tuple[int, str]]] = defaultdict(list)
    is_fof_by_id: dict[int, int] = {}

    cur.execute(
        """
        SELECT id, headword, search_key, pos, is_form_of
        FROM entries
        ORDER BY is_form_of ASC, id ASC
        """
    )
    for eid, hw, skey, pos, is_fof in cur.fetchall():
        is_fof_by_id[eid] = is_fof
        if (hw, pos) not in exact_by_hw_pos:
            exact_by_hw_pos[(hw, pos)] = eid
        exact_by_hw[hw].append((eid, pos))

        if (skey, pos) not in by_skey_pos:
            by_skey_pos[(skey, pos)] = eid
        by_skey[skey].append((eid, pos))

    known_hw_set = set(exact_by_hw.keys())

    def lookup_single(cand: str, pos: str | None) -> int | None:
        if pos and (cand, pos) in exact_by_hw_pos:
            return exact_by_hw_pos[(cand, pos)]
        if cand in exact_by_hw:
            return exact_by_hw[cand][0][0]
        skey = make_search_key(cand)
        if pos and (skey, pos) in by_skey_pos:
            return by_skey_pos[(skey, pos)]
        if skey in by_skey:
            return by_skey[skey][0][0]
        return None

    new_entries_batch: list[tuple[int, str, str, str, str]] = []
    new_senses_batch: list[tuple[int, str, str, str | None]] = []

    def resolve_or_create_entry_id(lemma_clean: str, pos: str | None) -> tuple[int | None, bool]:
        for cand in generate_lemma_variants(lemma_clean, pos):
            eid = lookup_single(cand, pos)
            if eid is not None:
                if is_fof_by_id.get(eid) == 1 and eid in fof_target_by_id:
                    redirected = lookup_single(fof_target_by_id[eid], pos)
                    if redirected is not None:
                        return redirected, False
                return eid, False

        if not is_valid_greek_token(lemma_clean):
            return None, False

        new_eid = next_entry_id[0]
        next_entry_id[0] += 1
        effective_pos = pos or infer_pos_from_headword(lemma_clean)
        skey = make_search_key(lemma_clean)
        new_entries_batch.append((new_eid, lemma_clean, lemma_clean, skey, effective_pos))

        simplex_root = find_simplex_root(lemma_clean, known_hw_set)
        gloss_text = (
            f"Classical Greek lemma attested in {source_label} (see simplex root or Logeion for full definition)."
            if simplex_root
            else f"Classical Greek lemma attested in {source_label} (consult Logeion for full LSJ definition)."
        )
        new_senses_batch.append((new_eid, gloss_text, source_label, simplex_root))

        exact_by_hw_pos[(lemma_clean, effective_pos)] = new_eid
        exact_by_hw[lemma_clean].append((new_eid, effective_pos))
        by_skey_pos[(skey, effective_pos)] = new_eid
        by_skey[skey].append((new_eid, effective_pos))
        return new_eid, True

    added_forms = 0
    created_entries = 0
    raw_yielded = 0
    seen_raw_records: set[tuple[str, str, str | None, str | None]] = set()
    form_batch: list[tuple[int, str, str, str, str | None]] = []

    def flush_batches() -> None:
        if new_entries_batch:
            cur.executemany(
                """
                INSERT INTO entries (id, headword, headword_raw, search_key, pos, is_form_of)
                VALUES (?, ?, ?, ?, ?, 0)
                """,
                new_entries_batch,
            )
            new_entries_batch.clear()
        if new_senses_batch:
            cur.executemany(
                """
                INSERT INTO senses (entry_id, sense_order, gloss, tags, form_of_lemma)
                VALUES (?, 1, ?, ?, ?)
                """,
                new_senses_batch,
            )
            new_senses_batch.clear()
        if form_batch:
            cur.executemany(
                """
                INSERT INTO forms (entry_id, form, form_raw, search_key, tags)
                VALUES (?, ?, ?, ?, ?)
                """,
                form_batch,
            )
            form_batch.clear()
        conn.commit()

    for m_path in morpheus_paths:
        if not m_path.exists():
            print(f"[Warning] Path not found, skipping: {m_path}")
            continue
        print(f"Merging {source_label} data from {m_path}...")

        for form_raw, lemma_raw, pos, tags_str in iter_morpheus_records(m_path):
            raw_yielded += 1
            norm_tags = canonicalize_tags_str(tags_str)
            raw_sig = (form_raw, lemma_raw, pos, norm_tags)
            if raw_sig in seen_raw_records:
                continue
            seen_raw_records.add(raw_sig)

            lemma_stripped = TRAILING_DIGITS_RE.sub("", lemma_raw.strip())
            lemma_uni = clean_greek_text(beta_to_unicode(lemma_stripped))
            if not lemma_uni:
                continue

            form_uni = clean_greek_text(beta_to_unicode(form_raw))
            if not is_valid_greek_token(form_uni):
                continue

            entry_id, is_new = resolve_or_create_entry_id(lemma_uni, pos)
            if entry_id is None:
                continue
            if is_new:
                created_entries += 1

            dedup_key = (entry_id, form_uni, norm_tags)
            if dedup_key in seen_global_forms:
                continue
            seen_global_forms.add(dedup_key)

            form_skey = make_search_key(form_uni)
            form_batch.append((entry_id, form_uni, form_raw, form_skey, norm_tags))
            added_forms += 1

            if len(form_batch) >= batch_size:
                flush_batches()

    flush_batches()

    print(
        f"[{source_label}] merge complete: scanned {raw_yielded:,} tokens, "
        f"added {added_forms:,} new unique inflected forms, "
        f"created {created_entries:,} missing lemmas."
    )
    return created_entries, added_forms


def inherit_compound_verb_forms(
    conn: sqlite3.Connection,
    seen_global_forms: set[tuple[int, str, str | None]],
) -> None:
    cur = conn.cursor()
    cur.execute(
        """
        SELECT e.id, e.headword, e.search_key, COUNT(f.id) AS f_cnt
        FROM entries e
        LEFT JOIN forms f ON f.entry_id = e.id
        WHERE e.pos = 'verb' AND e.is_form_of = 0
        GROUP BY e.id
        """
    )
    verb_rows = cur.fetchall()
    simplex_by_hw: dict[str, tuple[int, str]] = {}
    all_verbs: list[tuple[int, str]] = []

    for eid, hw, skey, f_cnt in verb_rows:
        if f_cnt >= 5:
            simplex_by_hw[hw] = (eid, skey)
        all_verbs.append((eid, hw))

    simplex_forms_cache: dict[int, list[tuple[str, str | None]]] = {}
    batch: list[tuple[int, str, str, str, str | None]] = []
    added = 0

    for comp_id, comp_hw in all_verbs:
        for pref in GREEK_PREVERBS:
            if not comp_hw.startswith(pref) or len(comp_hw) <= len(pref) + 2:
                continue
            rem = comp_hw[len(pref):]
            candidates = [rem]
            if rem.startswith("ρ") and not rem.startswith("ῥ"):
                candidates.append("ῥ" + rem[1:])
                if rem.startswith("ρρ"):
                    candidates.append("ῥ" + rem[2:])

            matched_simplex = None
            for cand in candidates:
                if cand in simplex_by_hw:
                    matched_simplex = simplex_by_hw[cand]
                    break

            if not matched_simplex:
                continue

            simp_id, simp_skey = matched_simplex
            if simp_id == comp_id:
                continue

            if simp_id not in simplex_forms_cache:
                cur.execute(
                    "SELECT DISTINCT form, tags FROM forms WHERE entry_id = ?",
                    (simp_id,),
                )
                simplex_forms_cache[simp_id] = cur.fetchall()

            stem_prefix = simp_skey[:2]
            for s_form, s_tags in simplex_forms_cache[simp_id]:
                s_form_skey = make_search_key(s_form)
                if not s_form_skey.startswith(stem_prefix):
                    continue
                new_form = unicodedata.normalize("NFC", pref + s_form)
                norm_tags = canonicalize_tags_str(s_tags)
                dedup_key = (comp_id, new_form, norm_tags)
                if dedup_key in seen_global_forms:
                    continue
                seen_global_forms.add(dedup_key)
                batch.append(
                    (comp_id, new_form, new_form, make_search_key(new_form), norm_tags)
                )
                added += 1
            break

    if batch:
        cur.executemany(
            """
            INSERT INTO forms (entry_id, form, form_raw, search_key, tags)
            VALUES (?, ?, ?, ?, ?)
            """,
            batch,
        )
        conn.commit()

    print(f"Compound verb inheritance complete: added {added:,} forms.")


def build_database(
    jsonl_path: Path,
    db_path: Path,
    lsj_paths: list[Path] | None = None,
    morpheus_paths: list[Path] | None = None,
    morph_db_paths: list[Path] | None = None,
    ko_kaikki_paths: list[Path] | None = None,
    mp_log_path: Path | None = None,
    batch_size: int = 20000,
) -> None:
    conn = sqlite3.connect(db_path)
    init_db(conn)
    cur = conn.cursor()

    entry_count = 0
    next_entry_id = [1]
    ko_from_en_count = 0
    ko_sense_matched_count = 0
    entry_batch: list[tuple[Any, ...]] = []
    sense_batch: list[tuple[Any, ...]] = []
    form_batch: list[tuple[Any, ...]] = []
    seen_global_forms: set[tuple[int, str, str | None]] = set()

    with open_text_file(jsonl_path) as f:
        for line in f:
            line = line.strip()
            if not line:
                continue

            data = json.loads(line)
            if data.get("lang_code") != "grc":
                continue

            headword_raw = data.get("word", "").strip()
            if not headword_raw:
                continue

            headword = clean_greek_text(headword_raw)
            search_key = make_search_key(headword)
            pos = data.get("pos", "unknown").strip()
            etymology = data.get("etymology_text")
            entry_tags = data.get("tags") or []
            head_templates = data.get("head_templates") or []

            senses = data.get("senses") or []
            if not senses:
                continue

            parsed_senses_meta: list[dict[str, Any]] = []
            all_form_of = True

            for idx, sense in enumerate(senses, start=1):
                raw_g_list = [g.strip() for g in (sense.get("glosses") or sense.get("raw_glosses") or []) if g and g.strip()]
                if not raw_g_list:
                    continue
                gloss_text = " — ".join(raw_g_list)
                if not gloss_text:
                    continue

                sense_tags = canonicalize_tags_list(sense.get("tags") or [])
                if "form-of" not in sense_tags:
                    all_form_of = False

                sense_topics = sense.get("topics") or []
                form_of_list = sense.get("form_of") or []
                form_of_lemma = (
                    clean_greek_text(form_of_list[0].get("word", ""))
                    if form_of_list and isinstance(form_of_list[0], dict)
                    else None
                )

                ex_grc = None
                ex_eng = None
                for ex in sense.get("examples") or []:
                    if isinstance(ex, dict) and ex.get("text"):
                        ex_grc = clean_greek_text(ex.get("text", ""))
                        ex_eng = (ex.get("english") or ex.get("translation") or "").strip() or None
                        break

                direct_ko: list[str] = []
                for tr in sense.get("translations") or []:
                    if isinstance(tr, dict) and (tr.get("code") == "ko" or tr.get("lang_code") == "ko"):
                        w = (tr.get("word") or "").strip()
                        if w and w not in direct_ko:
                            direct_ko.append(w)

                parsed_senses_meta.append({
                    "order": idx,
                    "raw_glosses": raw_g_list,
                    "gloss_text": gloss_text,
                    "tags": ", ".join(sense_tags) if sense_tags else None,
                    "topics": ", ".join(sense_topics) if sense_topics else None,
                    "ex_grc": ex_grc,
                    "ex_eng": ex_eng,
                    "form_of_lemma": form_of_lemma or None,
                    "direct_ko": direct_ko,
                })

            if not parsed_senses_meta:
                continue

            per_sense_ko, ko_wikt_val, ko_gloss_val = match_kaikki_ko_translations(
                parsed_senses_meta,
                data.get("translations") or [],
            )
            if ko_gloss_val:
                ko_from_en_count += 1
            ko_sense_matched_count += sum(1 for k in per_sense_ko if k)

            clean_forms: list[tuple[str, list[str]]] = []
            dedup_forms: list[tuple[str, str, str, str | None]] = []
            seen_forms = set()

            for form_obj in data.get("forms") or []:
                form_raw = (form_obj.get("form") or "").strip()
                if not form_raw or form_raw == "-" or LATIN_RE.search(form_raw):
                    continue

                f_tags_raw = form_obj.get("tags") or []
                if any(tag in IGNORED_FORM_TAGS for tag in f_tags_raw):
                    continue

                f_tags = canonicalize_tags_list(f_tags_raw)
                form_clean = clean_greek_text(form_raw)
                form_skey = make_search_key(form_clean)
                tags_str = ", ".join(f_tags) if f_tags else None

                dedup_key = (form_clean, tags_str)
                if dedup_key in seen_forms:
                    continue
                seen_forms.add(dedup_key)

                clean_forms.append((form_clean, f_tags))
                dedup_forms.append((form_clean, form_raw, form_skey, tags_str))

            is_form_of = 1 if all_form_of else 0
            grammar_json = (
                None
                if is_form_of
                else extract_grammar_info(
                    headword, pos, entry_tags, head_templates, clean_forms
                )
            )

            entry_id = next_entry_id[0]
            next_entry_id[0] += 1
            entry_count += 1

            entry_batch.append((
                entry_id,
                headword,
                headword_raw,
                search_key,
                pos,
                grammar_json,
                etymology,
                is_form_of,
                ko_gloss_val,
                ko_wikt_val,
            ))

            for sm, s_ko in zip(parsed_senses_meta, per_sense_ko):
                sense_batch.append((
                    entry_id,
                    sm["order"],
                    sm["gloss_text"],
                    s_ko,
                    sm["tags"],
                    sm["topics"],
                    sm["ex_grc"],
                    sm["ex_eng"],
                    sm["form_of_lemma"],
                ))

            for f_clean, f_raw, f_skey, t_str in dedup_forms:
                form_batch.append((entry_id, f_clean, f_raw, f_skey, t_str))
                seen_global_forms.add((entry_id, f_clean, t_str))

            if entry_count % batch_size == 0:
                cur.executemany(
                    """
                    INSERT INTO entries (id, headword, headword_raw, search_key, pos, grammar_json, etymology, is_form_of, ko_gloss, ko_wikt)
                    VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?)
                    """,
                    entry_batch,
                )
                cur.executemany(
                    """
                    INSERT INTO senses (entry_id, sense_order, gloss, ko_gloss, tags, topics, example_grc, example_eng, form_of_lemma)
                    VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?)
                    """,
                    sense_batch,
                )
                cur.executemany(
                    """
                    INSERT INTO forms (entry_id, form, form_raw, search_key, tags)
                    VALUES (?, ?, ?, ?, ?)
                    """,
                    form_batch,
                )
                conn.commit()
                entry_batch.clear()
                sense_batch.clear()
                form_batch.clear()
                print(f"Processed {entry_count:,} Kaikki entries...")

    if entry_batch:
        cur.executemany(
            """
            INSERT INTO entries (id, headword, headword_raw, search_key, pos, grammar_json, etymology, is_form_of, ko_gloss, ko_wikt)
            VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?)
            """,
            entry_batch,
        )
    if sense_batch:
        cur.executemany(
            """
            INSERT INTO senses (entry_id, sense_order, gloss, ko_gloss, tags, topics, example_grc, example_eng, form_of_lemma)
            VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?)
            """,
            sense_batch,
        )
    if form_batch:
        cur.executemany(
            """
            INSERT INTO forms (entry_id, form, form_raw, search_key, tags)
            VALUES (?, ?, ?, ?, ?)
            """,
            form_batch,
        )
    conn.commit()
    print(
        f"Extracted {ko_from_en_count:,} Korean entry translations "
        f"({ko_sense_matched_count:,} matched to individual English senses) from Kaikki JSONL."
    )

    created_lsj_entries = 0
    if lsj_paths:
        created_lsj_entries = merge_lsj_files(conn, lsj_paths, next_entry_id)

    created_morph_entries = 0
    added_morph_forms = 0
    if morph_db_paths:
        created_morph_entries, added_morph_forms = merge_morpheus_files(
            conn, morph_db_paths, seen_global_forms, next_entry_id, source_label="Morphology"
        )

    created_corpus_entries = 0
    added_corpus_forms = 0
    if morpheus_paths:
        created_corpus_entries, added_corpus_forms = merge_morpheus_files(
            conn, morpheus_paths, seen_global_forms, next_entry_id, source_label="Diorisis"
        )

    if ko_kaikki_paths:
        merge_korean_kaikki(conn, ko_kaikki_paths)

    inherit_compound_verb_forms(conn, seen_global_forms)

    added_cols = ensure_lexicon_columns(conn)
    effective_mp_log = mp_log_path or db_path.with_name(f"{db_path.stem}_mediopassive_lsj_log.json")
    linked_mp_total, mp_extracted_total = link_mediopassive_lsj(conn, log_path=effective_mp_log)
    if added_cols:
        print(f"Added lexicon columns: {', '.join(added_cols)}")
    print(
        f"Mediopassive LSJ link complete: linked {linked_mp_total:,} entries "
        f"(extracted Med./Pass. sections: {mp_extracted_total:,})."
    )

    pruned_forms = create_indexes_and_prune_forms(conn)
    conn.close()

    total_entries = entry_count + created_lsj_entries + created_morph_entries + created_corpus_entries
    print(
        f"Summary -> Kaikki entries: {entry_count:,}, +LSJ new entries: {created_lsj_entries:,}, "
        f"+Morphology new entries: {created_morph_entries:,} (new forms: {added_morph_forms:,}), "
        f"+Diorisis new entries: {created_corpus_entries:,} (new forms: {added_corpus_forms:,}), "
        f"Med./Pass. linked: {linked_mp_total:,}, Subset forms pruned: {pruned_forms:,}."
    )
    print(f"Done! Saved {total_entries:,} entries -> {db_path}")


def run_test_query(db_path: Path, query: str) -> None:
    conn = sqlite3.connect(db_path)
    cur = conn.cursor()
    q_clean = clean_greek_text(beta_to_unicode(query))
    q_skey = make_search_key(q_clean)

    print(f"\n=== Test Query: '{q_clean}' (search_key: '{q_skey}') ===")
    cur.execute(
        """
        SELECT e.headword, e.pos, f.form, f.tags, COALESCE(e.ko_gloss, ''), SUBSTR(COALESCE(e.lsj_defs, ''), 1, 240)
        FROM forms f
        JOIN entries e ON e.id = f.entry_id
        WHERE f.form = ? OR f.search_key = ?
        LIMIT 10
        """,
        (q_clean, q_skey),
    )
    rows = cur.fetchall()
    if not rows:
        print("No inflected form matches found.")
    else:
        for hw, pos, form, tags, ko, lsj_snip in rows:
            print(f"  {form} -> lemma: {hw} ({pos}) [{tags}]")
            if ko:
                print(f"    KO: {ko}")
            if lsj_snip:
                print(f"    LSJ: {lsj_snip.replace(chr(10), ' ')}...")

    row = cur.execute("SELECT lsj_defs FROM entries WHERE headword = ? LIMIT 1", (q_clean,)).fetchone()
    grouped = extract_lsj_grouped_defs(row[0]) if row and row[0] else []
    if grouped:
        print(f"  LSJ Semicolon-Grouped Units ({len(grouped)}): {grouped[:6]}")
    conn.close()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(
        description="Build an Ancient Greek SQLite lexicon from Kaikki.org JSONL + LSJ XML + Morphology + Diorisis v1.51."
    )
    parser.add_argument(
        "-i",
        "--input",
        type=Path,
        default=Path("kaikki.org-dictionary-AncientGreek.jsonl"),
        help="Input Kaikki JSONL path",
    )
    parser.add_argument(
        "-o",
        "--output",
        type=Path,
        default=Path("ancient_greek.db"),
        help="Output SQLite DB path",
    )
    parser.add_argument(
        "-l",
        "--lsj",
        type=Path,
        nargs="*",
        default=None,
        help="Perseus LSJ XML file(s), directory, or ZIP archive",
    )
    parser.add_argument(
        "--morph",
        type=Path,
        nargs="*",
        default=None,
        help="Morphology / lemmatizer data file(s) or directory (TSV/CSV/JSONL/JSON/XML/cruncher <NL> output)",
    )
    parser.add_argument(
        "-m",
        "--morpheus",
        type=Path,
        nargs="*",
        default=None,
        help="DiorisisCorpus1.51.zip or directory/files",
    )
    parser.add_argument(
        "-k",
        "--ko-kaikki",
        type=Path,
        nargs="*",
        default=None,
        help="Optional Korean Wiktionary dump (ko-extract.jsonl.gz)",
    )
    parser.add_argument(
        "--mp-log",
        type=Path,
        default=None,
        help="Output JSON log path for mediopassive LSJ links (default: <output_stem>_mediopassive_lsj_log.json)",
    )
    parser.add_argument(
        "-t",
        "--test",
        type=str,
        default=None,
        help="Test lookup word after building DB (e.g. 'ὁράω')",
    )
    args = parser.parse_args()

    if not args.input.exists():
        raise FileNotFoundError(f"Input file not found: {args.input}")

    build_database(
        args.input,
        args.output,
        lsj_paths=args.lsj,
        morpheus_paths=args.morpheus,
        morph_db_paths=args.morph,
        ko_kaikki_paths=args.ko_kaikki,
        mp_log_path=args.mp_log,
    )

    if args.test:
        run_test_query(args.output, args.test)