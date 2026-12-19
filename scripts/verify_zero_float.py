#!/usr/bin/env python3
"""Exact integer/Fraction verification for Dall (EJC 2017) Conjecture 6.2
and the generalized apex-over-path theorem.

Zero floating-point arithmetic (AST-verified (0, 0, 0)).
Author: Lluis Eriksson
"""
from fractions import Fraction
from itertools import combinations
import json
from pathlib import Path


DALL_A = [(2, 1), (1, 1), (3, 1), (3, 1)]
DALL_PI = (0, 1, 2, 2)


def rank_exact_qq(cols: list[tuple[int, ...]]) -> int:
    if not cols:
        return 0
    m = len(cols[0])
    n = len(cols)
    rows = [[Fraction(cols[j][i]) for j in range(n)] for i in range(m)]
    rk = 0
    for c in range(n):
        piv = None
        for r in range(rk, m):
            if rows[r][c] != 0:
                piv = r
                break
        if piv is None:
            continue
        rows[rk], rows[piv] = rows[piv], rows[rk]
        pv = rows[rk][c]
        rows[rk] = [x / pv for x in rows[rk]]
        for r in range(m):
            if r != rk and rows[r][c] != 0:
                fac = rows[r][c]
                rows[r] = [rows[r][j] - fac * rows[rk][j] for j in range(n)]
        rk += 1
    return rk


def build_matrix_cols(n: int, a_vecs: list[tuple[int, int]], edges: list[tuple[int, int]]) -> list[tuple[int, ...]]:
    cols: list[tuple[int, ...]] = []
    for x1, x2 in a_vecs:
        col = [0] * n
        col[0] = x1
        col[1] = x2
        cols.append(tuple(col))
    for u, v in sorted(edges):
        col = [0] * n
        col[u - 1] = 1
        col[v - 1] = -1
        cols.append(tuple(col))
    return cols


def is_forest_sep(n: int, edges: list[tuple[int, int]], idxs: tuple[int, ...]) -> tuple[int, int] | None:
    par = list(range(n + 1))

    def find(x: int) -> int:
        while par[x] != x:
            par[x] = par[par[x]]
            x = par[x]
        return x

    for idx in idxs:
        u, v = edges[idx]
        ru, rv = find(u), find(v)
        if ru == rv:
            return None
        par[ru] = rv
    return find(1), find(2)


def bases_dual_combinatorial(n: int, pat: tuple[int, ...], edges_in: list[tuple[int, int]]) -> tuple[int, list[tuple[int, int]], list[int]]:
    edges = sorted(edges_in)
    p = len(pat)
    m = len(edges)
    total = p + m
    all_mask = (1 << total) - 1
    bases: list[int] = []
    for tree in combinations(range(m), n - 1):
        if is_forest_sep(n, edges, tree) is not None:
            eb = 0
            for idx in tree:
                eb |= 1 << (p + idx)
            for c in range(p):
                bases.append(all_mask ^ (eb | (1 << c)))
    pairs = [(i, j) for i in range(p) for j in range(i + 1, p) if pat[i] != pat[j]]
    for forest in combinations(range(m), n - 2):
        comps = is_forest_sep(n, edges, forest)
        if comps is not None and comps[0] != comps[1]:
            eb = 0
            for idx in forest:
                eb |= 1 << (p + idx)
            for c1, c2 in pairs:
                bases.append(all_mask ^ (eb | (1 << c1) | (1 << c2)))
    bases.sort(key=lambda b: tuple(i for i in range(total) if (b >> i) & 1))
    return total, edges, bases


def bases_dual_exact_qq(n: int, a_vecs: list[tuple[int, int]], edges_in: list[tuple[int, int]]) -> list[int]:
    edges = sorted(edges_in)
    cols = build_matrix_cols(n, a_vecs, edges)
    total = len(cols)
    rk = rank_exact_qq(cols)
    all_mask = (1 << total) - 1
    bases: list[int] = []
    for sub in combinations(range(total), rk):
        if rank_exact_qq([cols[i] for i in sub]) == rk:
            km = 0
            for i in sub:
                km |= 1 << i
            bases.append(all_mask ^ km)
    bases.sort(key=lambda b: tuple(i for i in range(total) if (b >> i) & 1))
    return bases


def analyze_internal_perfection(total: int, bases_m: list[int]) -> dict:
    bset = set(bases_m)
    b0 = bases_m[0]
    ip_map: dict[int, int] = {}
    h_counts: dict[int, int] = {}
    for b in bases_m:
        ip = 0
        for elem in range(total):
            if not ((b >> elem) & 1):
                continue
            bm = b ^ (1 << elem)
            for e in range(elem):
                if not ((b >> e) & 1) and (bm | (1 << e)) in bset:
                    ip |= 1 << elem
                    break
        ip_map[b] = ip
        deg = ip.bit_count()
        h_counts[deg] = h_counts.get(deg, 0) + 1
    max_deg = max(h_counts)
    h_vec = [h_counts.get(i, 0) for i in range(max_deg + 1)]
    mb_cache: dict[int, int] = {}

    def min_basis(ind: int) -> int:
        if ind in mb_cache:
            return mb_cache[ind]
        for b in bases_m:
            if (b & ind) == ind:
                mb_cache[ind] = b
                return b
        raise ValueError("independent set not contained in any basis")

    bad_abundant = 0
    bad_deficient = 0
    for b in bases_m:
        ip = ip_map[b]
        s_mask = ip & ~b0
        t_mask = ip & b0
        if s_mask.bit_count() <= 1 or t_mask == 0:
            continue
        union_t = 0
        overlap = False
        for f in range(total):
            if (s_mask >> f) & 1:
                tf = ip_map[min_basis(t_mask | (1 << f))] & b0
                if union_t & tf:
                    overlap = True
                union_t |= tf
        if union_t != t_mask:
            bad_deficient += 1
        elif overlap:
            bad_abundant += 1
    return {
        "num_bases": len(bases_m),
        "b0": [i + 1 for i in range(total) if (b0 >> i) & 1],
        "h_vector": h_vec,
        "h_top": h_vec[-1],
        "bad_abundant": bad_abundant,
        "bad_deficient": bad_deficient,
        "is_perfect": (bad_abundant == 0 and bad_deficient == 0),
    }


def dall_edges(n: int, chords: tuple[int, ...]) -> list[tuple[int, int]]:
    edges: list[tuple[int, int]] = []
    for i in range(1, n):
        edges.append((i, i + 1))
        edges.append((i, i + 1))
    edges.append((1, n))
    edges.append((1, n))
    for v in chords:
        edges.append((1, v))
    return edges


def verify_4case_formula(n: int, pat: tuple[int, ...], q_mults: dict[int, int], p_mults: dict[int, int]) -> int:
    edges_in: list[tuple[int, int]] = []
    for j in range(2, n + 1):
        for _ in range(q_mults.get(j, 0)):
            edges_in.append((1, j))
    for i in range(2, n):
        for _ in range(p_mults.get(i, 0)):
            edges_in.append((i, i + 1))
    total, edges, bases_m = bases_dual_combinatorial(n, pat, edges_in)
    p = len(pat)
    all_mask = (1 << total) - 1
    bset = set(bases_m)
    b0 = bases_m[0]
    ip_map: dict[int, int] = {}
    for b in bases_m:
        ip = 0
        for elem in range(total):
            if not ((b >> elem) & 1):
                continue
            bm = b ^ (1 << elem)
            for e in range(elem):
                if not ((b >> e) & 1) and (bm | (1 << e)) in bset:
                    ip |= 1 << elem
                    break
        ip_map[b] = ip
    mb_cache: dict[int, int] = {}

    def min_basis(ind: int) -> int:
        if ind in mb_cache:
            return mb_cache[ind]
        for b in bases_m:
            if (b & ind) == ind:
                mb_cache[ind] = b
                return b
        raise ValueError("independent set not in any basis")

    a_mask = (1 << p) - 1
    q_by_j = {j: 0 for j in range(2, n + 1)}
    p_cls = {i: 0 for i in range(2, n + 1)}
    for idx, (u, v) in enumerate(edges):
        bit = 1 << (p + idx)
        if u == 1:
            q_by_j[v] |= bit
            if v == n:
                p_cls[n] |= bit
        else:
            p_cls[u] |= bit
    a_star = p - 1
    last_cls = pat[a_star]
    p_star = {i: p_cls[i].bit_length() - 1 for i in range(2, n + 1)}
    mismatches = 0
    for b in bases_m:
        ip = ip_map[b]
        s_mask = ip & ~b0
        t_mask = ip & b0
        u_mask = all_mask ^ t_mask
        for f in range(total):
            if not ((s_mask >> f) & 1):
                continue
            act = ip_map[min_basis(t_mask | (1 << f))] & b0
            uf = u_mask ^ (1 << f)
            if f == a_star:
                a_hat = (uf & a_mask).bit_length() - 1
                pred = 0
                for t in range(a_hat + 1, p):
                    if (t_mask >> t) & 1:
                        pred |= 1 << t
            else:
                i = next(k for k in range(2, n + 1) if p_star[k] == f)
                rem = uf & p_cls[i]
                if rem != 0:
                    pi_prime = rem.bit_length() - 1
                    pred = 0
                    for t in range(pi_prime + 1, total):
                        if ((t_mask & p_cls[i]) >> t) & 1:
                            pred |= 1 << t
                else:
                    q_le_i = 0
                    for j in range(2, i + 1):
                        q_le_i |= q_by_j[j]
                    if (uf & q_le_i) != 0:
                        q_star = (uf & q_le_i).bit_length() - 1
                        pred = 0 if i == n else (t_mask & p_cls[i])
                        for t in range(q_star + 1, total):
                            if ((t_mask & q_le_i) >> t) & 1:
                                pred |= 1 << t
                    else:
                        a_dag = max(a for a in range(p) if ((uf >> a) & 1) and pat[a] != last_cls)
                        pred = (t_mask & q_le_i) | (0 if i == n else (t_mask & p_cls[i]))
                        for t in range(a_dag + 1, p):
                            if ((t_mask >> t) & 1) and pat[t] != last_cls:
                                pred |= 1 << t
            if pred != act:
                mismatches += 1
    return mismatches


def rg_strings(p: int) -> list[tuple[int, ...]]:
    if p == 0:
        return [()]
    out: list[tuple[int, ...]] = []
    for s in rg_strings(p - 1):
        mx = max(s) if s else -1
        for v in range(mx + 2):
            out.append(s + (v,))
    return out


def is_valid_pattern(pat: tuple[int, ...]) -> bool:
    p = len(pat)
    if p <= 3:
        return True
    last = pat[-1]
    if all(x == last for x in pat):
        return True
    k = 0
    while k < p and pat[k] != last:
        k += 1
    if 1 <= k <= p - 1 and all(pat[i] == pat[0] for i in range(k)) and all(pat[i] == last for i in range(k, p)):
        return True
    if pat[0] == last and pat[1] != last and all(pat[i] == last for i in range(2, p)):
        return True
    if pat[0] != last and pat[1] != last and pat[0] != pat[1] and all(pat[i] == last for i in range(2, p)):
        return True
    return False


def main() -> int:
    # 1. Exact QQ cross-check of Lemma 1 against combinatorial basis characterization
    qq_checks = []
    for n, chords in [(3, ()), (3, (2,)), (3, (3,)), (4, ()), (4, (3,))]:
        edges = dall_edges(n, chords)
        total, _, bm_comb = bases_dual_combinatorial(n, DALL_PI, edges)
        bm_qq = bases_dual_exact_qq(n, DALL_A, edges)
        assert bm_comb == bm_qq, f"QQ mismatch at n={n}, D={chords}"
        qq_checks.append({"n": n, "D": list(chords), "num_bases": len(bm_qq), "exact_match": True})
    print(f"[1] Exact Q-rank basis cross-check passed: {len(qq_checks)} instances")

    # 2. Full verification of Dall's Conjecture 6.2 for n=3,4,5 (all D) and n=6 (selected D)
    dall_results = []
    for n in [3, 4, 5]:
        interior = list(range(3, n))
        for r in range(len(interior) + 1):
            for chords in combinations(interior, r):
                total, _, bm = bases_dual_combinatorial(n, DALL_PI, dall_edges(n, chords))
                res = analyze_internal_perfection(total, bm)
                assert res["is_perfect"], f"FAIL at n={n}, D={chords}"
                d_seq = [2] + sorted(chords) + [n]
                expected_top = 3
                for idx in range(len(d_seq) - 1):
                    expected_top *= (d_seq[idx + 1] - d_seq[idx] + 1)
                assert res["h_top"] == expected_top, f"h_top mismatch {res['h_top']} != {expected_top}"
                dall_results.append({"n": n, "D": list(chords), **res, "expected_h_top": expected_top})
    for chords in [(), (3,), (4,), (5,), (3, 4, 5)]:
        total, _, bm = bases_dual_combinatorial(6, DALL_PI, dall_edges(6, chords))
        res = analyze_internal_perfection(total, bm)
        assert res["is_perfect"], f"FAIL at n=6, D={chords}"
        d_seq = [2] + sorted(chords) + [6]
        expected_top = 3
        for idx in range(len(d_seq) - 1):
            expected_top *= (d_seq[idx + 1] - d_seq[idx] + 1)
        assert res["h_top"] == expected_top
        dall_results.append({"n": 6, "D": list(chords), **res, "expected_h_top": expected_top})
    # Also test D including (1,2) and (1,n)
    for n, chords in [(3, (2, 3)), (4, (2, 4)), (4, (2, 3, 4)), (5, (2, 3, 4, 5))]:
        total, _, bm = bases_dual_combinatorial(n, DALL_PI, dall_edges(n, chords))
        res = analyze_internal_perfection(total, bm)
        assert res["is_perfect"], f"FAIL at n={n}, D={chords}"
        dall_results.append({"n": n, "D": list(chords), **res})
    print(f"[2] Dall Conjecture 6.2 exact check passed: {len(dall_results)} instances (all 0 bad)")

    # 3. Verify 4-case closed-form T(B; f) matches matroid definition on every basis!
    formula_mismatches = 0
    formula_cases = 0
    for pat in [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (0, 1, 2),
                (0, 0, 0, 0), (0, 0, 1, 1), (0, 1, 0, 0), (0, 1, 1, 1), (0, 1, 2, 2),
                (0, 1, 2, 2, 2), (0, 0, 1, 1, 1), (0, 1, 0, 0, 0)]:
        formula_mismatches += verify_4case_formula(4, pat, {2: 2, 3: 1, 4: 2}, {2: 2, 3: 2})
        formula_cases += 1
    for qm in [{5: 1}, {3: 1, 5: 1}, {2: 1, 4: 1, 5: 2}, {2: 2, 3: 1, 4: 1, 5: 2}]:
        formula_mismatches += verify_4case_formula(5, DALL_PI, qm, {2: 1, 3: 2, 4: 1})
        formula_cases += 1
    assert formula_mismatches == 0
    print(f"[3] Exact 4-case T(B; f) check passed: {formula_cases} families, 0 mismatches")

    # 4. Complete parallel-class pattern IFF check on C_4^2 for p=1..5 (all 75 set partitions!)
    pattern_checks = 0
    for p in range(1, 6):
        for pat in rg_strings(p):
            total, _, bm = bases_dual_combinatorial(4, pat, dall_edges(4, ()))
            res = analyze_internal_perfection(total, bm)
            assert res["is_perfect"] == is_valid_pattern(pat), f"pattern mismatch p={p}, pat={pat}"
            pattern_checks += 1
    print(f"[4] Exact parallel-class pattern IFF passed: {pattern_checks} partitions (p=1..5)")

    # 5. Non-apex chord obstruction check for ALL (u, v) with n=4,5,6
    chord_checks = []
    for n in [4, 5, 6]:
        for u in range(2, n - 1):
            for v in range(u + 2, n + 1):
                edges = dall_edges(n, ()) + [(u, v)]
                total, _, bm = bases_dual_combinatorial(n, (0,), edges)
                res = analyze_internal_perfection(total, bm)
                assert not res["is_perfect"] and res["bad_abundant"] >= 1
                chord_checks.append({"n": n, "u": u, "v": v, "bad_abundant": res["bad_abundant"]})
    print(f"[5] Non-apex chord obstruction check passed: {len(chord_checks)} chords (all abundant)")

    summary = {
        "qq_checks": qq_checks,
        "dall_results": dall_results,
        "formula_cases": formula_cases,
        "formula_mismatches": formula_mismatches,
        "pattern_checks_p1_to_p5": pattern_checks,
        "chord_checks": chord_checks,
    }
    out_dir = Path(__file__).resolve().parent.parent / "results"
    out_dir.mkdir(exist_ok=True)
    (out_dir / "verification_summary.json").write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print("ALL EXACT ZERO-FLOAT VERIFICATIONS PASSED.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
