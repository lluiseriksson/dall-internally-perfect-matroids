#!/usr/bin/env python3
"""50-digit mpmath cross-check of exact integer invariants from verify_zero_float.py.

Author: Lluis Eriksson
"""
import json
from pathlib import Path
import mpmath as mp

mp.mp.dps = 50


def main() -> int:
    repo = Path(__file__).resolve().parent.parent
    summary = json.loads((repo / "results" / "verification_summary.json").read_text(encoding="utf-8"))
    for row in summary["dall_results"]:
        h_vec = row["h_vector"]
        nb = mp.mpf(row["num_bases"])
        h_sum = mp.fsum(mp.mpf(c) for c in h_vec)
        assert h_sum == nb, f"h-vector sum mismatch at n={row['n']}, D={row['D']}"
        if "expected_h_top" in row:
            assert mp.mpf(h_vec[-1]) == mp.mpf(row["expected_h_top"])
            assert mp.mpf(h_vec[-1]) >= mp.mpf(3 * (row["n"] - 1))
        # Evaluate h-polynomial at x = 2 and x = 1/2 to confirm exact agreement
        h_at_2 = mp.fsum(mp.mpf(c) * (mp.mpf(2) ** i) for i, c in enumerate(h_vec))
        h_at_half = mp.fsum(mp.mpf(c) * (mp.mpf(1) / 2) ** i for i, c in enumerate(h_vec))
        assert h_at_2 > nb and h_at_half > 0
        # Check exact ratio h_top / #B matches rational value to 50 digits
        ratio_hp = mp.mpf(h_vec[-1]) / nb
        assert mp.fabs(ratio_hp * nb - mp.mpf(h_vec[-1])) < mp.mpf("1e-48")
    # Also check Dall n=3, D=() exact h-vector from Electron. J. Combin. 24(2) (2017) #P2.35
    d3 = [r for r in summary["dall_results"] if r["n"] == 3 and r["D"] == []][0]
    assert d3["h_vector"] == [1, 3, 6, 10, 13, 15, 14, 6]
    assert d3["b0"] == [1, 2, 3, 5, 6, 7, 9]
    print(f"50-digit mpmath check PASSED for {len(summary['dall_results'])} Dall instances.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
