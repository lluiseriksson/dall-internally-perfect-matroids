"""Pytest suite for Dall (EJC 2017) Conjecture 6.2 and generalizations.

Run with: pytest -W error
Author: Lluis Eriksson
"""
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "scripts"))
import verify_zero_float as vzf  # noqa: E402


def test_dall_example_n3_empty_exact_match():
    edges = vzf.dall_edges(3, ())
    bm_qq = vzf.bases_dual_exact_qq(3, vzf.DALL_A, edges)
    total, _, bm_comb = vzf.bases_dual_combinatorial(3, vzf.DALL_PI, edges)
    assert bm_qq == bm_comb
    res = vzf.analyze_internal_perfection(total, bm_qq)
    assert res["num_bases"] == 68
    assert res["b0"] == [1, 2, 3, 5, 6, 7, 9]
    assert res["h_vector"] == [1, 3, 6, 10, 13, 15, 14, 6]
    assert res["is_perfect"]


def test_dall_n4_all_chords_perfect_and_htop():
    for chords, exp_top in [((), 9), ((3,), 12)]:
        total, _, bm = vzf.bases_dual_combinatorial(4, vzf.DALL_PI, vzf.dall_edges(4, chords))
        res = vzf.analyze_internal_perfection(total, bm)
        assert res["is_perfect"]
        assert res["h_top"] == exp_top


def test_dall_n5_all_chords_perfect_and_htop():
    for chords, exp_top in [((), 12), ((3,), 18), ((4,), 18), ((3, 4), 24)]:
        total, _, bm = vzf.bases_dual_combinatorial(5, vzf.DALL_PI, vzf.dall_edges(5, chords))
        res = vzf.analyze_internal_perfection(total, bm)
        assert res["is_perfect"]
        assert res["h_top"] == exp_top


def test_dall_duplicate_edge_chords_2_and_n():
    for n, chords in [(3, (2, 3)), (4, (2, 4)), (4, (2, 3, 4))]:
        total, _, bm = vzf.bases_dual_combinatorial(n, vzf.DALL_PI, vzf.dall_edges(n, chords))
        res = vzf.analyze_internal_perfection(total, bm)
        assert res["is_perfect"]


def test_4case_formula_zero_mismatches():
    for pat in [(0, 0, 0), (0, 0, 1, 1), (0, 1, 0, 0), (0, 1, 2, 2), (0, 1, 2, 2, 2)]:
        assert vzf.verify_4case_formula(4, pat, {2: 2, 3: 1, 4: 2}, {2: 2, 3: 2}) == 0
    assert vzf.verify_4case_formula(5, vzf.DALL_PI, {5: 1}, {2: 1, 3: 2, 4: 1}) == 0
    assert vzf.verify_4case_formula(5, vzf.DALL_PI, {2: 1, 4: 1, 5: 2}, {2: 1, 3: 2, 4: 1}) == 0


def test_pattern_classification_iff_p4():
    oks = []
    fails = []
    for pat in vzf.rg_strings(4):
        total, _, bm = vzf.bases_dual_combinatorial(4, pat, vzf.dall_edges(4, ()))
        res = vzf.analyze_internal_perfection(total, bm)
        assert res["is_perfect"] == vzf.is_valid_pattern(pat)
        if res["is_perfect"]:
            oks.append(pat)
        else:
            fails.append(pat)
    assert len(oks) == 6
    assert len(fails) == 9


def test_non_apex_chord_obstruction_n4_n5():
    for n, u, v in [(4, 2, 4), (5, 2, 4), (5, 2, 5), (5, 3, 5)]:
        edges = vzf.dall_edges(n, ()) + [(u, v)]
        total, _, bm = vzf.bases_dual_combinatorial(n, (0,), edges)
        res = vzf.analyze_internal_perfection(total, bm)
        assert not res["is_perfect"]
        assert res["bad_abundant"] >= 1


def test_boundary_multiplicity_one_chord_c4_passes():
    # Sharpness of m_u >= 2 in Theorem 1.4(b): C_4 (all single edges) + (2,4) with p=1 is perfect.
    edges = [(1, 2), (2, 3), (3, 4), (1, 4), (2, 4)]
    total, _, bm = vzf.bases_dual_combinatorial(4, (0,), edges)
    res = vzf.analyze_internal_perfection(total, bm)
    assert res["num_bases"] == 8
    assert res["is_perfect"]


def test_qq_basis_equivalence_matches_combinatorial():
    for n, chords in [(3, ()), (3, (2,)), (4, ())]:
        edges = vzf.dall_edges(n, chords)
        bm_qq = vzf.bases_dual_exact_qq(n, vzf.DALL_A, edges)
        _, _, bm_comb = vzf.bases_dual_combinatorial(n, vzf.DALL_PI, edges)
        assert bm_qq == bm_comb
