# Dall Internally Perfect Matroids

Complete analytical resolution and Pure-`Init` Lean 4.36.0 combinatorial verification of Aaron Dall's Conjecture 6.2 (*Electron. J. Combin.* **24**(2) (2017), #P2.35, `arXiv:1510.04532v2`) on internally perfect matroids, together with its full arbitrary-multiplicity apex-over-path generalization, exact parallel-class pattern classification, non-apex chord obstruction, and exact top $h$-vector formula.

**Author:** Lluis Eriksson (MIT License)

## Main Results

1. **General Perfection (Theorem 1.1) and Dall's Conjecture 6.2 (Corollary 1.2):** For any field $K$, $n \ge 3$, valid vector block $A = (a_1 < \dots < a_p)$ supported on $\{1,2\}$ with nonzero coordinate sums and parallel-class partition $\pi \in \mathcal{F}_p$, and any apex-over-path multigraph $G(q,m)$ with $q_n \ge 1$ and $m_i \ge 1$ ($2 \le i \le n-1$), the dual $M = \mathcal{N}(A,G)^*$ is internally perfect (and hence satisfies Stanley's pure $\mathcal{O}$-sequence conjecture). Dall's block $N'$ has pattern $(0,1,2,2) \in \mathcal{F}_4$, resolving Conjecture 6.2 for all $n \ge 3$ and all $D \subseteq \{(1,i) : i \in [n]\setminus\{1\}\}$.
2. **Exact Four-Case Partition Formula (Theorem 1.3):** Closed-form reverse-greedy basis $K_f$ and $T(B;f)$ for every basis $B$ and every $f \in S(B)$.
3. **Complete Sharpness (Theorem 1.4):** $M = \mathcal{N}(A,G)^*$ is internally perfect with respect to the canonical order iff $\pi \in \mathcal{F}_p$; adding any non-apex chord $(u,v)$ with $2 \le u, u+2 \le v \le n$ and $m_u \ge 2$ (with $q_2, q_n \ge 1$) breaks internal perfection.
4. **Exact Top $h$-Vector Entry (Corollary 1.5):** $h_{\mathrm{rk}(M)}(M) = 3 \prod_{t=0}^r (d_{t+1} - d_t + 1)$, yielding $h_{\mathrm{rk}(M)}(\mathcal{N}_{n,\emptyset}^*) = 3(n-1) \ge 6$.

## Repository Layout

- `paper/main.tex`, `paper/main.pdf`: Complete self-contained paper with analytical proofs.
- `lean/DallInternallyPerfect.lean`, `lean/AuditAxioms.lean`: Pure-`Init` Lean 4.36.0 formalization (55 audited declarations, zero `sorry`, zero warnings, standard axioms $\subseteq \{\text{propext}, \text{Classical.choice}, \text{Quot.sound}\}$, verified by `leanchecker --fresh`).
- `scripts/verify_zero_float.py`: Exact integer/rational verification (AST zero-float `(0,0,0)`).
- `scripts/hp_check.py`: 50-digit `mpmath` cross-check.
- `scripts/check_ast.py`: AST zero-float gate.
- `scripts/check_tex_parity.py`: Verbatim parity check between LaTeX tables, JSON results, and Lean axiom audit.
- `tests/test_matroids.py`: Regression suite (`pytest -W error`).
- `results/`: Saved exact verification outputs (`verification_summary.json`, `audit_axioms.txt`).
- `SHA256SUMS`: LF-normalized checksum manifest.

## Reproducing All Checks

```bash
cd lean && lake build DallInternallyPerfect AuditAxioms && lake env leanchecker --fresh DallInternallyPerfect && cd ..
python3 scripts/check_ast.py
python3 scripts/verify_zero_float.py
python3 scripts/hp_check.py
pytest -W error tests/test_matroids.py
python3 scripts/check_tex_parity.py
sha256sum -c SHA256SUMS
```
