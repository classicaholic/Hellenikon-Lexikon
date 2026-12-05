from __future__ import annotations

import argparse
import json
import math
import re
import sqlite3
import unicodedata
from collections import defaultdict
from datetime import datetime, timezone
from pathlib import Path

DEFAULT_MAX_MB = 1.0  # 3글자 이상 샤드 목표 최대 크기(MB)
MAX_PREFIX_DEPTH = 6
GREEK_ALPHA = "αβγδεζηθικλμνξοπρστυφχψω"
GREEK_ORDER = {ch: idx for idx, ch in enumerate(GREEK_ALPHA)}

ENG_WORD_RE = re.compile(r"[a-z]{3,}")
LSJ_DEF_RE = re.compile(r"⟪D⟫([\s\S]*?)⟪/D⟫")
ALPHA_DIV_RE = re.compile(r"^(?:⟪S:\d+:([A-Z])⟫|\[([A-Z])\])")
ROMAN_DIV_RE = re.compile(r"^(?:⟪S:\d+:([IVXLCDM]+)⟫|\[([IVXLCDM]+)\])")

ENG_STOPWORDS = {
    "the", "and", "for", "with", "from", "into", "upon", "that", "this",
    "one", "ones", "etc", "act", "mid", "pass", "intr", "trans", "abs",
    "gen", "dat", "acc", "nom", "inf", "part", "subj", "opt", "impv",
    "freq", "later", "poet", "metaph", "esp", "opp", "also", "used",
    "have", "has", "had", "not", "but", "out", "off", "over", "under",
}

_ALA_SINGLE_MAP = {
    "α": "a", "β": "b", "γ": "g", "δ": "d", "ε": "e", "ζ": "z",
    "η": "ē", "θ": "th", "ι": "i", "κ": "k", "λ": "l", "μ": "m",
    "ν": "n", "ξ": "x", "ο": "o", "π": "p", "ρ": "r", "σ": "s",
    "ς": "s", "τ": "t", "υ": "y", "ϝ": "w", "φ": "ph", "χ": "ch",
    "ψ": "ps", "ω": "ō",
}
_DIPHTHONG_FIRST = {"α", "ε", "η", "ο", "υ"}
_DIPHTHONG_SECOND = {"ι", "υ"}
_GAMMA_NASAL_NEXT = {"γ", "κ", "ξ", "χ"}


def romanize_ala_lc_2010(text: str) -> str:
    """Transliterate Ancient Greek to ALA-LC (2010) Romanization."""
    if not text:
        return ""
    nfd = unicodedata.normalize("NFD", text).replace("\u2019", "'").replace("\u1FBD", "'")

    clusters: list[dict] = []
    for ch in nfd:
        if unicodedata.category(ch) == "Mn" and clusters:
            clusters[-1]["marks"] += ch
        else:
            clusters.append({"base": ch, "marks": "", "lead_h": False})

    is_all_caps = bool(re.search(r"[Α-Ω]", text) and not re.search(r"[α-ω]", text))
    is_diphthong_u = [False] * len(clusters)

    for i in range(len(clusters) - 1):
        c1 = clusters[i]
        c2 = clusters[i + 1]
        b1 = c1["base"].lower()
        b2 = c2["base"].lower()
        if (
            b1 in _DIPHTHONG_FIRST
            and b2 in _DIPHTHONG_SECOND
            and "\u0308" not in c1["marks"]
            and "\u0345" not in c1["marks"]
            and "\u0308" not in c2["marks"]
        ):
            if b1 == "υ" and b2 == "ι":
                is_diphthong_u[i] = True
                if "\u0314" in c2["marks"]:
                    c2["marks"] = c2["marks"].replace("\u0314", "")
                    c1["lead_h"] = True
            elif b1 != "υ":
                if b2 == "υ":
                    is_diphthong_u[i + 1] = True
                if "\u0314" in c2["marks"]:
                    c2["marks"] = c2["marks"].replace("\u0314", "")
                    c1["lead_h"] = True

    out: list[str] = []
    for i, c in enumerate(clusters):
        lower = c["base"].lower()
        is_upper = c["base"] != lower and c["base"] == c["base"].upper()
        has_rough = c["lead_h"] or ("\u0314" in c["marks"])

        if lower not in _ALA_SINGLE_MAP:
            out.append(c["base"])
            continue

        rom = _ALA_SINGLE_MAP[lower]
        if lower == "υ" and is_diphthong_u[i]:
            rom = "u"
        if lower == "γ" and i + 1 < len(clusters):
            next_low = clusters[i + 1]["base"].lower()
            if next_low in _GAMMA_NASAL_NEXT:
                rom = "n"

        if lower == "ρ":
            prev_low = clusters[i - 1]["base"].lower() if i > 0 else ""
            if has_rough:
                rom = "rh"
            elif prev_low == "ρ":
                rom = "rh"
        elif has_rough:
            rom = "h" + rom

        if is_upper and rom:
            rom = rom.upper() if is_all_caps else (rom[0].upper() + rom[1:])
        out.append(rom)

    return "".join(out)


def make_roman_key(text: str) -> str:
    if not text:
        return ""
    decomposed = unicodedata.normalize("NFD", text.strip().lower())
    stripped = "".join(ch for ch in decomposed if unicodedata.category(ch) != "Mn")
    return re.sub(r"[^a-z]", "", stripped)


def extract_standard_greek(search_key: str) -> str:
    for ch in search_key:
        if ch.isalpha():
            if ch not in GREEK_ORDER:
                return ""
            break
    chars = [ch for ch in search_key if ch in GREEK_ORDER]
    return "".join(chars)


def greek_key_tuple(s: str) -> tuple[int, ...]:
    return tuple(GREEK_ORDER.get(ch, 99) for ch in s)


def _stem_eng(word: str) -> str:
    if len(word) > 5 and word.endswith("ing"):
        return word[:-3]
    if len(word) > 4 and word.endswith("ed"):
        return word[:-2]
    if len(word) > 4 and word.endswith("es"):
        return word[:-2]
    if len(word) > 3 and word.endswith("s") and not word.endswith("ss"):
        return word[:-1]
    return word


def extract_eng_keywords(text: str) -> set[str]:
    out: set[str] = set()
    for w in ENG_WORD_RE.findall(text.lower()):
        if w in ENG_STOPWORDS:
            continue
        out.add(w)
        out.add(_stem_eng(w))
    return out


def _split_lsj_into_branches(raw_lsj: str) -> list[tuple[str, str]]:
    branches: list[tuple[str, str]] = []

    for part in raw_lsj.split("\n\n"):
        part = part.strip()
        if not part:
            continue

        lines = [ln.strip() for ln in part.splitlines() if ln.strip()]
        alpha_indices: list[tuple[int, str]] = []
        roman_indices: list[tuple[int, str]] = []

        for idx, ln in enumerate(lines):
            ma = ALPHA_DIV_RE.match(ln)
            if ma:
                alpha_indices.append((idx, (ma.group(1) or ma.group(2) or "").strip()))
            mr = ROMAN_DIV_RE.match(ln)
            if mr:
                roman_indices.append((idx, (mr.group(1) or mr.group(2) or "").strip()))

        split_points = alpha_indices if len(alpha_indices) >= 2 else (
            roman_indices if len(roman_indices) >= 2 else []
        )

        if split_points:
            pre_lines = lines[: split_points[0][0]]
            for pos, (start_idx, label) in enumerate(split_points):
                end_idx = split_points[pos + 1][0] if pos + 1 < len(split_points) else len(lines)
                slice_lines = lines[start_idx:end_idx]
                if pos == 0 and pre_lines:
                    slice_lines = pre_lines + slice_lines
                branches.append((label, "\n".join(slice_lines)))
        else:
            branches.append(("", part))

    return branches


def distribute_homograph_lsj(
    homographs: list[dict],
    extra_entries_out: list[tuple[str, dict]],
    next_synthetic_id: list[int],
) -> None:
    if len(homographs) <= 1:
        return

    homograph_kw: list[set[str]] = []
    for h in homographs:
        sense_text = " ".join(s.get("g", "") for s in h.get("senses") or [])
        homograph_kw.append(extract_eng_keywords(sense_text))

    if sum(1 for kw in homograph_kw if kw) <= 1:
        return

    all_branches: list[tuple[str, str]] = []
    seen_branch_texts: set[str] = set()

    for h in homographs:
        raw_lsj = h.pop("lsj", None)
        if not raw_lsj:
            continue
        for label, b_txt in _split_lsj_into_branches(raw_lsj):
            if b_txt and b_txt not in seen_branch_texts:
                seen_branch_texts.add(b_txt)
                all_branches.append((label, b_txt))

    if not all_branches:
        return

    assigned: list[list[str]] = [[] for _ in homographs]
    unmatched_alpha: list[tuple[str, str]] = []

    for label, b_txt in all_branches:
        defs_only = " ".join(
            re.sub(r"⟪/?[^⟫]+⟫", "", m.group(1))
            for m in LSJ_DEF_RE.finditer(b_txt)
        )
        branch_kw = extract_eng_keywords(defs_only or re.sub(r"⟪/?[^⟫]+⟫", "", b_txt))

        best_idx = 0
        best_score = 0.0
        for idx, h_kw in enumerate(homograph_kw):
            if not h_kw:
                continue
            overlap = len(branch_kw & h_kw)
            if overlap > 0:
                norm_score = overlap / math.sqrt(len(h_kw))
                if norm_score > best_score:
                    best_score = norm_score
                    best_idx = idx

        if best_score > 0.0:
            assigned[best_idx].append(b_txt)
        elif len(label) == 1 and "A" <= label <= "Z":
            unmatched_alpha.append((label, b_txt))
        else:
            assigned[0].append(b_txt)

    for idx, h in enumerate(homographs):
        if assigned[idx]:
            h["lsj"] = "\n\n".join(assigned[idx])

    if unmatched_alpha:
        base_h = homographs[-1]
        letters = extract_standard_greek(base_h["sk"])
        for u_idx, (_, b_txt) in enumerate(unmatched_alpha, start=1):
            syn_id = next_synthetic_id[0]
            next_synthetic_id[0] += 1
            syn_entry: dict = {
                "id": syn_id,
                "hw": base_h["hw"],
                "sk": base_h["sk"],
                "pos": base_h["pos"],
                "fof": 0,
                "freq": max(1, base_h["freq"] - u_idx),
                "senses": [],
                "lsj": b_txt,
            }
            if base_h.get("ko_lsj"):
                syn_entry["ko_lsj"] = base_h["ko_lsj"]
            extra_entries_out.append((letters, syn_entry))


def export_shards(db_path: Path, out_dir: Path, max_mb: float = DEFAULT_MAX_MB) -> None:
    max_bytes = int(max_mb * 1024 * 1024)
    out_dir.mkdir(parents=True, exist_ok=True)

    for old_file in out_dir.glob("*.json"):
        if old_file.name not in ("ko_overrides.json", "overrides.json"):
            old_file.unlink()

    conn = sqlite3.connect(db_path)
    cur = conn.cursor()

    cur.execute("PRAGMA table_info(entries)")
    cols = {row[1] for row in cur.fetchall()}
    gloss_col = (
        "ko_gloss"
        if "ko_gloss" in cols
        else ("custom_gloss" if "custom_gloss" in cols else "NULL")
    )
    ko_lsj_col = "ko_lsj" if "ko_lsj" in cols else "NULL"
    ko_wikt_col = "ko_wikt" if "ko_wikt" in cols else "NULL"
    gram_col = "grammar_json" if "grammar_json" in cols else "NULL"
    lsj_col = "lsj_defs" if "lsj_defs" in cols else "NULL"

    print("1/4. 뜻풀이(senses) 로딩 중...")
    senses_by_entry: dict[int, list[dict]] = defaultdict(list)
    cur.execute("PRAGMA table_info(senses)")
    sense_cols = {row[1] for row in cur.fetchall()}
    s_ko_col = "ko_gloss" if "ko_gloss" in sense_cols else "NULL"

    if "topics" in sense_cols and "example_grc" in sense_cols:
        cur.execute(
            f"""
            SELECT entry_id, gloss, {s_ko_col}, tags, topics, example_grc, example_eng, form_of_lemma
            FROM senses
            ORDER BY entry_id ASC, sense_order ASC
            """
        )
        for entry_id, gloss, s_ko, tags, topics, ex_grc, ex_eng, form_of_lemma in cur.fetchall():
            item: dict = {"g": gloss}
            if s_ko and str(s_ko).strip():
                item["ko"] = str(s_ko).strip()
            if tags:
                item["t"] = tags
            if topics:
                item["tp"] = topics
            if ex_grc:
                item["ex"] = [ex_grc, ex_eng or ""]
            if form_of_lemma:
                item["l"] = form_of_lemma
            senses_by_entry[entry_id].append(item)
    else:
        cur.execute(
            f"""
            SELECT entry_id, gloss, {s_ko_col}, tags, form_of_lemma
            FROM senses
            ORDER BY entry_id ASC, sense_order ASC
            """
        )
        for entry_id, gloss, s_ko, tags, form_of_lemma in cur.fetchall():
            item = {"g": gloss}
            if s_ko and str(s_ko).strip():
                item["ko"] = str(s_ko).strip()
            if tags:
                item["t"] = tags
            if form_of_lemma:
                item["l"] = form_of_lemma
            senses_by_entry[entry_id].append(item)

    print("2/4. 표제어(entries) 및 LSJ 사전 본문 준비 중...")
    prepared_entries: list[tuple[str, dict]] = []
    entry_meta: dict[int, list] = {}
    entry_sense_counts: dict[int, int] = {}
    prefix_weights_3plus: dict[str, int] = defaultdict(int)
    max_eid = 0

    cur.execute(
        f"""
        SELECT id, headword, search_key, pos, {gram_col}, etymology, {lsj_col},
               is_form_of, {gloss_col}, {ko_lsj_col}, {ko_wikt_col}, user_note
        FROM entries
        ORDER BY is_form_of ASC, id ASC
        """
    )
    for eid, hw, skey, pos, g_json, etym, lsj_defs, is_fof, ko_gloss, ko_lsj, ko_wikt, user_note in cur.fetchall():
        if eid > max_eid:
            max_eid = eid
        entry_senses = senses_by_entry.get(eid, [])
        if not entry_senses and not lsj_defs:
            continue

        is_pure_lsj = (
            bool(lsj_defs)
            and len(entry_senses) == 1
            and entry_senses[0].get("t") in ("LSJ", "Diorisis")
        )

        effective_senses = [] if is_pure_lsj else entry_senses
        entry_sense_counts[eid] = len(effective_senses)

        grammar_obj = json.loads(g_json) if g_json else None
        entry_obj: dict = {
            "id": eid,
            "hw": hw,
            "sk": skey,
            "pos": pos,
            "fof": is_fof,
            "freq": 0,
            "senses": effective_senses,
        }
        if grammar_obj:
            entry_obj["gr"] = grammar_obj
        if lsj_defs:
            entry_obj["lsj"] = lsj_defs
        if etym:
            entry_obj["etym"] = etym
        if ko_gloss:
            entry_obj["ko"] = ko_gloss
        if ko_lsj and ko_lsj.strip():
            raw_ko_lsj = ko_lsj.strip()
            if raw_ko_lsj.startswith("["):
                try:
                    entry_obj["ko_lsj"] = json.loads(raw_ko_lsj)
                except json.JSONDecodeError:
                    entry_obj["ko_lsj"] = raw_ko_lsj
            else:
                entry_obj["ko_lsj"] = raw_ko_lsj
        if ko_wikt and ko_wikt.strip():
            entry_obj["ko_wikt"] = ko_wikt.strip()
        if user_note:
            entry_obj["note"] = user_note

        letters = extract_standard_greek(skey)
        est_bytes = len(json.dumps(entry_obj, ensure_ascii=False, separators=(",", ":")).encode("utf-8"))
        if len(letters) >= 3:
            prefix_weights_3plus[letters[:MAX_PREFIX_DEPTH]] += est_bytes

        prepared_entries.append((letters, entry_obj))
        first_gloss = (
            lsj_defs.splitlines()[0][:220]
            if is_pure_lsj and lsj_defs
            else (entry_senses[0]["g"] if entry_senses else "")
        )
        entry_meta[eid] = [hw, pos, first_gloss, ko_gloss or "", grammar_obj, 0]

    print("3/4. 굴절형(forms) 로딩, 출현 빈도 산출 및 동형이의어·로마자 색인 정리 중...")
    cur.execute("SELECT entry_id, form, search_key, tags FROM forms")
    raw_forms: list[tuple[str, int, str, str, str | None]] = []
    seen_form_sigs: set[tuple[int, str, str | None]] = set()
    group_form_counts: dict[tuple[str, str], int] = defaultdict(int)

    for eid, form, skey, tags in cur.fetchall():
        if eid not in entry_meta:
            continue
        letters = extract_standard_greek(skey)
        if len(letters) >= 3:
            prefix_weights_3plus[letters[:MAX_PREFIX_DEPTH]] += 52
        raw_forms.append((letters, eid, form, skey, tags))

        sig = (eid, form, tags)
        if sig not in seen_form_sigs:
            seen_form_sigs.add(sig)
            hw, pos = entry_meta[eid][0], entry_meta[eid][1]
            group_form_counts[(hw, pos)] += 1

    conn.close()

    homograph_groups: dict[tuple[str, str], list[dict]] = defaultdict(list)

    for _, entry_obj in prepared_entries:
        eid = entry_obj["id"]
        hw = entry_obj["hw"]
        pos = entry_obj["pos"]
        is_fof = entry_obj["fof"]

        if is_fof:
            freq_score = 0
        else:
            corpus_forms = group_form_counts.get((hw, pos), 0)
            s_cnt = entry_sense_counts.get(eid, 0)
            freq_score = (corpus_forms * 10) + (s_cnt * 20)
            homograph_groups[(hw, pos)].append(entry_obj)

        entry_obj["freq"] = freq_score
        entry_meta[eid][5] = freq_score

    extra_entries: list[tuple[str, dict]] = []
    next_syn_id = [max_eid + 100000]

    for group_entries in homograph_groups.values():
        if len(group_entries) > 1:
            group_entries.sort(key=lambda e: (-e["freq"], e["id"]))
            distribute_homograph_lsj(group_entries, extra_entries, next_syn_id)

    if extra_entries:
        prepared_entries.extend(extra_entries)

    rom_targets_freq: dict[str, dict[str, int]] = defaultdict(dict)
    for _, entry_obj in prepared_entries:
        hw = entry_obj["hw"]
        sk = entry_obj["sk"]
        freq = entry_obj["freq"]
        fof = entry_obj["fof"]
        rom = romanize_ala_lc_2010(hw)
        rkey = make_roman_key(rom)
        if not rkey or not sk:
            continue
        score = (0 if fof else 1000000) + freq
        if sk not in rom_targets_freq[rkey] or score > rom_targets_freq[rkey][sk]:
            rom_targets_freq[rkey][sk] = score

    rom_buckets: dict[str, dict[str, list[str]]] = defaultdict(dict)
    for rkey, sk_scores in rom_targets_freq.items():
        first_ch = rkey[0]
        bucket_name = f"_rom_{first_ch}" if "a" <= first_ch <= "z" else "_rom_misc"
        ordered_sks = [
            sk for sk, _ in sorted(sk_scores.items(), key=lambda kv: (-kv[1], kv[0]))
        ]
        rom_buckets[bucket_name][rkey] = ordered_sks

    atomic_buckets: dict[str, int] = {}

    def split_oversized(items_by_prefix: dict[str, int], depth: int) -> None:
        buckets: dict[str, dict[str, int]] = defaultdict(dict)
        totals: dict[str, int] = defaultdict(int)

        for pref, w in items_by_prefix.items():
            key = pref if len(pref) <= depth else pref[:depth]
            buckets[key][pref] = w
            totals[key] += w

        for key, sub_map in buckets.items():
            if depth >= MAX_PREFIX_DEPTH or totals[key] <= max_bytes:
                atomic_buckets[key] = totals[key]
            else:
                exact_w = sum(w for k, w in sub_map.items() if len(k) == depth)
                longer_map = {k: w for k, w in sub_map.items() if len(k) > depth}
                if exact_w > 0:
                    atomic_buckets[key] = exact_w
                if longer_map:
                    split_oversized(longer_map, depth + 1)

    split_oversized(prefix_weights_3plus, 3)

    sorted_atoms = sorted(atomic_buckets.items(), key=lambda kv: greek_key_tuple(kv[0]))
    merged_ranges: list[tuple[str, str, str]] = []

    cur_start: str | None = None
    cur_end: str | None = None
    cur_bytes = 0

    for pref, w in sorted_atoms:
        if cur_start is None:
            cur_start = pref
            cur_end = pref
            cur_bytes = w
        elif cur_bytes + w <= max_bytes:
            cur_end = pref
            cur_bytes += w
        else:
            s_name = cur_start if cur_start == cur_end else f"{cur_start}-{cur_end}"
            merged_ranges.append((cur_start, cur_end, s_name))
            cur_start = pref
            cur_end = pref
            cur_bytes = w

    if cur_start is not None and cur_end is not None:
        s_name = cur_start if cur_start == cur_end else f"{cur_start}-{cur_end}"
        merged_ranges.append((cur_start, cur_end, s_name))

    range_starts_tuples = [(greek_key_tuple(st), name) for st, _, name in merged_ranges]

    def resolve_shard_key(letters: str) -> str:
        if not letters:
            return "_misc"
        if len(letters) == 1:
            return "_len1"
        if len(letters) == 2:
            return "_len2"
        if not range_starts_tuples:
            return "_misc"
        lt = greek_key_tuple(letters)
        chosen = range_starts_tuples[0][1]
        for st_tup, s_name in range_starts_tuples:
            if st_tup <= lt:
                chosen = s_name
            else:
                break
        return chosen

    shards: dict[str, dict] = defaultdict(
        lambda: {"entries": [], "lemmas": {}, "tags": [], "forms": []}
    )
    tag_index_per_shard: dict[str, dict[str, int]] = defaultdict(dict)
    seen_per_shard: dict[str, set[tuple]] = defaultdict(set)

    for letters, entry_obj in prepared_entries:
        shard_key = resolve_shard_key(letters)
        shards[shard_key]["entries"].append(entry_obj)

    for shard_payload in shards.values():
        shard_payload["entries"].sort(
            key=lambda e: (e["sk"], e["fof"], -e["freq"], e["id"])
        )

    form_count = 0
    for letters, eid, form, skey, tags in raw_forms:
        hw, pos, first_gloss, ko_gloss, grammar_obj, freq_score = entry_meta[eid]
        shard_key = resolve_shard_key(letters)

        dedup = (form, tags, hw)
        if dedup in seen_per_shard[shard_key]:
            continue
        seen_per_shard[shard_key].add(dedup)

        lid_key = str(eid)
        if lid_key not in shards[shard_key]["lemmas"]:
            g_summary = ""
            if grammar_obj:
                parts = []
                if grammar_obj.get("gender"):
                    parts.append(grammar_obj["gender"])
                if grammar_obj.get("decl"):
                    parts.append(grammar_obj["decl"])
                if grammar_obj.get("genitive"):
                    parts.append(f"gen. {grammar_obj['genitive']}")
                g_summary = " · ".join(parts)
            shards[shard_key]["lemmas"][lid_key] = [
                hw,
                pos,
                first_gloss,
                ko_gloss,
                g_summary,
                freq_score,
            ]

        if tags:
            t_map = tag_index_per_shard[shard_key]
            if tags not in t_map:
                t_map[tags] = len(shards[shard_key]["tags"])
                shards[shard_key]["tags"].append(tags)
            tag_idx = t_map[tags]
        else:
            tag_idx = -1

        if skey == form:
            shards[shard_key]["forms"].append([form, eid, tag_idx])
        else:
            shards[shard_key]["forms"].append([form, eid, tag_idx, skey])

        form_count += 1

    for shard_payload in shards.values():
        shard_payload["forms"].sort(
            key=lambda item: (item[3] if len(item) > 3 else item[0], item[0], item[1])
        )

    total_files = len(shards) + len(rom_buckets)
    print(f"4/4. JSON 파일 기록 중 (사전 샤드 {len(shards)}개 + 로마자 색인 {len(rom_buckets)}개 = 총 {total_files}개)...")
    file_sizes: list[tuple[float, str]] = []

    for shard_key, payload in shards.items():
        target = out_dir / f"{shard_key}.json"
        with target.open("w", encoding="utf-8") as f:
            json.dump(payload, f, ensure_ascii=False, separators=(",", ":"))
        size_mb = target.stat().st_size / (1024 * 1024)
        file_sizes.append((size_mb, target.name))

    for rom_key_name, rom_map in rom_buckets.items():
        target = out_dir / f"{rom_key_name}.json"
        with target.open("w", encoding="utf-8") as f:
            json.dump(rom_map, f, ensure_ascii=False, separators=(",", ":"))
        size_mb = target.stat().st_size / (1024 * 1024)
        file_sizes.append((size_mb, target.name))

    file_sizes.sort(reverse=True)

    overrides_path = out_dir / "ko_overrides.json"
    if not overrides_path.exists():
        sample_overrides = {
            "_comment": "표제어(NFC 유니코드)를 키로 하여 한국어 뜻풀이(ko), LSJ 1:1 대역(ko_lsj), 주석(note)을 추가·교정할 수 있습니다.",
            "διαλέγομαι": {
                "ko": "대화하다, 문답하다, 논변하다",
                "note": "중간·탈태 표제어; 능동태 διαλέγω(선별하다)와 구분",
            },
        }
        with overrides_path.open("w", encoding="utf-8") as f:
            json.dump(sample_overrides, f, ensure_ascii=False, indent=2)

    ordered_shard_names: list[str] = []
    if "_len1" in shards:
        ordered_shard_names.append("_len1")
    if "_len2" in shards:
        ordered_shard_names.append("_len2")
    ordered_shard_names.extend(name for _, _, name in merged_ranges if name in shards)
    if "_misc" in shards:
        ordered_shard_names.append("_misc")

    manifest_ranges = [
        {"name": name, "min": st, "max": end}
        for st, end, name in merged_ranges
        if name in shards
    ]

    build_ts = datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    entry_count = len(prepared_entries)
    manifest = {
        "version": build_ts,
        "updated_at": build_ts,
        "entries": entry_count,
        "forms": form_count,
        "shards": ordered_shard_names,
        "ranges": manifest_ranges,
        "rom_shards": sorted(rom_buckets.keys()),
    }
    with (out_dir / "manifest.json").open("w", encoding="utf-8") as f:
        json.dump(manifest, f, ensure_ascii=False, indent=2)

    total_mb = sum(s for s, _ in file_sizes)
    top5 = ", ".join(f"{name} ({size:.2f}MB)" for size, name in file_sizes[:5])
    bottom3 = ", ".join(f"{name} ({size:.2f}MB)" for size, name in file_sizes[-3:])
    print(f"내보내기 완료! 표제어 {entry_count:,}개, 굴절형 {form_count:,}개 -> {out_dir}")
    print(f"총 {total_files}개 파일 (합계 {total_mb:.1f} MB)")
    print(f"상위 5개: {top5}")
    print(f"하위 3개: {bottom3}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(
        description="ancient_greek.db를 1·2글자 전용 샤드, 3글자 이상 1MB 범위 분할 JSON 및 ALA-LC 로마자 역인덱스로 내보냅니다."
    )
    parser.add_argument(
        "-d", "--db", type=Path, default=Path("ancient_greek.db"), help="입력 SQLite DB"
    )
    parser.add_argument(
        "-o", "--out", type=Path, default=Path("data"), help="출력 JSON 디렉터리"
    )
    parser.add_argument(
        "-m", "--max-mb", type=float, default=DEFAULT_MAX_MB, help="3글자 이상 샤드 목표 최대 크기(MB, 기본 1.0)"
    )
    args = parser.parse_args()

    if not args.db.exists():
        raise FileNotFoundError(f"DB 파일을 찾을 수 없습니다: {args.db}")

    export_shards(args.db, args.out, max_mb=args.max_mb)