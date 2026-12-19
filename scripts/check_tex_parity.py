#!/usr/bin/env python3
"""Verify exact parity between paper/main.tex tables, results/verification_summary.json,
and results/audit_axioms.txt.

AST zero-float verified (0, 0, 0).
Author: Lluis Eriksson
"""
import json
import re
from pathlib import Path


def main() -> int:
    repo = Path(__file__).resolve().parent.parent
    tex = (repo / "paper" / "main.tex").read_text(encoding="utf-8")
    summary = json.loads((repo / "results" / "verification_summary.json").read_text(encoding="utf-8"))
    axioms_txt = (repo / "results" / "audit_axioms.txt").read_text(encoding="utf-8")

    # 1. Verify Table 1 (tab:dall) cells against verification_summary.json
    by_key = {(r["n"], tuple(r["D"])): r for r in summary["dall_results"]}
    m1 = re.search(r"\\label\{tab:dall\}.*?\\midrule(.*?)\\bottomrule", tex, re.S)
    assert m1, "tab:dall not found"
    rows = [ln.strip() for ln in m1.group(1).strip().splitlines() if ln.strip().endswith(r"\\")]
    assert len(rows) == 12, f"expected 12 rows in tab:dall, got {len(rows)}"
    for row in rows:
        cells = [c.strip() for c in row.rstrip("\\").strip().split("&")]
        assert len(cells) == 7, f"bad row: {row}"
        n = int(cells[0].strip("$"))
        d_raw = cells[1].strip("$")
        if d_raw == r"\emptyset":
            d_tup: tuple[int, ...] = ()
        else:
            nums = d_raw.replace(r"\{", "").replace(r"\}", "")
            d_tup = tuple(int(x) for x in nums.split(",") if x.strip())
        e_size = int(cells[2].strip("$"))
        nb = int(cells[3].strip("$"))
        h_top = int(cells[4].strip("$"))
        h_form = int(cells[5].strip("$"))
        bad = int(cells[6].strip("$"))
        rec = by_key[(n, d_tup)]
        assert e_size == 2 * n + len(d_tup) + 4, f"|E| mismatch at {(n, d_tup)}"
        assert nb == rec["num_bases"], f"#B mismatch at {(n, d_tup)}: {nb} != {rec['num_bases']}"
        assert h_top == rec["h_top"], f"h_top mismatch at {(n, d_tup)}: {h_top} != {rec['h_top']}"
        assert h_form == rec["expected_h_top"], f"formula mismatch at {(n, d_tup)}"
        assert bad == rec["bad_abundant"] + rec["bad_deficient"] == 0
    print(f"[PARITY] Table 1 (tab:dall): {len(rows)} rows matched JSON exactly.")

    # 2. Verify Table 2 (tab:lean) declarations against AuditAxioms output
    with_ax = re.findall(r"'DallInternallyPerfect\.([^']+)' depends on axioms: \[([^\]]+)\]", axioms_txt)
    zero_ax = re.findall(r"'DallInternallyPerfect\.([^']+)' does not depend on any axioms", axioms_txt)
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    for name, ax_s in with_ax:
        axs = {x.strip() for x in ax_s.split(",")}
        assert axs <= allowed, f"forbidden axiom in {name}: {axs}"
    audited = {name for name, _ in with_ax} | set(zero_ax)
    assert len(audited) == 55, f"expected 55 audited decls, got {len(audited)}"
    assert len(with_ax) == 48 and len(zero_ax) == 7

    m2 = re.search(r"\\label\{tab:lean\}.*?\\midrule(.*?)\\bottomrule", tex, re.S)
    assert m2, "tab:lean not found"
    listed = set()
    sum_counts = 0
    for ln in m2.group(1).strip().splitlines():
        if not ln.strip().endswith(r"\\") or ln.startswith("Total") or ln.startswith(r"\midrule"):
            continue
        cells = [c.strip() for c in re.split(r"(?<!\\)&", ln.rstrip("\\").strip())]
        if cells[0] == "Total":
            continue
        cnt = int(cells[1].strip("$"))
        names = re.findall(r"\\texttt\{([^}]+)\}", cells[2])
        names = [nm.replace(r"\_", "_") for nm in names]
        assert len(names) == cnt, f"count mismatch in row {cells[0]}: {len(names)} != {cnt}"
        sum_counts += cnt
        listed.update(names)
    assert sum_counts == 55, f"sum of counts = {sum_counts} != 55"
    assert listed == audited, f"diff: extra={listed - audited}, missing={audited - listed}"
    print(f"[PARITY] Table 2 (tab:lean): all {len(listed)} declarations matched AuditAxioms verbatim.")

    # 3. Verify author name has no tilde and single documentclass
    assert tex.count(r"\documentclass") == 1
    assert "Lluis Eriksson" in tex and "Lluís" not in tex
    print("[PARITY] Author & documentclass checks passed.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
