# Exact Sharp Constants for Wiener Power Sums under Uniform Resolvent Bounds on Hilbert and Banach Spaces

Companion MIT verification repository for **Lluis Eriksson (2026)**, resolving Olavi Nevanlinna's sharp-constant problem (*Studia Mathematica* 145 (2001), Theorem 1; AIM Workshop on Crouzeix's Conjecture, July 2017, Section 10, Problem 2):

> For a bounded linear operator $T$ on a complex Banach space $X$ with $\sigma(T) \subset \mathbb{D}$ and $M := \sup_{|z| \ge 1} \|(zI - T)^{-1}\| < \infty$, what is the best constant $C$ in $\sum_{j=1}^{\infty} \|T^j\| \le C M(M - 1)$? (Previously known: $C = 4$.)

## Main Results

1. **Exact Hilbert Individual Power Bound (Theorem 1):** For every complex Hilbert space $\mathcal{H}$, every $M > 1$, and every $k \ge 1$,
   $$\|T^k\| \le \left(M - \frac{1}{M}\right)\left(1 - \frac{1}{M}\right)^{k-1},$$
   attained for every $(k, M)$ by explicit $(k+1) \times (k+1)$ real weighted nilpotent shifts $T_k(M)$.
2. **Exact Hilbert Wiener Power Sum and Best Constant (Theorem 2):** For every $M > 1$,
   $$\Phi_{\mathrm{Hilb}}(M) := \sup_{M(T) \le M} \sum_{j=1}^{\infty} \|T^j\| = M^2 - 1,$$
   yielding exact global constant **$C_{\mathrm{Hilb}} = 2$** and asymptotic constant **$C_{\mathrm{Hilb}}^{\infty} = 1$**, together with simultaneous exact weighted $\ell_p$ power-sum formulas.
3. **Exact Banach Global Best Constant (Theorem 3):** Across all complex Banach spaces $X$,
   $$C_{\mathrm{Ban}} = e = 2.718281828\ldots,$$
   proved via the $m$-fold resolvent Cauchy bound $\|T^k\| \le \inf_{m \ge 1} M^m / \binom{k + m - 1}{m - 1}$, exact evaluation $G(2) = 2 + \pi$, a complete three-regime proof of $G(M) < e M(M - 1)$ for all $M > 1$ (with large-$M$ limit $C_* = 2.274571474\ldots < e$), and the explicit two-dimensional complex Banach space $(\mathcal{P}_1, \|\cdot\|_{\mathcal{E}})$ carrying $T_t = t D$ ($M(T_t) = e^t$, $\|T_t\| = e t$).
4. **Universal Numerical-Index Lower Bound and Hierarchy (Theorem 4):** $C(X) \ge 1/n(X)$ for every complex Banach space $X$ with $\dim X \ge 2$, explicit $\ell_p^d$ lower bounds $C(\ell_p^d) \ge p/(p-1)^{1-1/p}$, and strict dimensional hierarchy $1 < 2 = C_{\mathrm{Hilb}}(d) < e = C_{\mathrm{Ban}}(d) < 4$ for all $d \ge 2$.

## Verification Layers

- `verify/verify_zero_float.py`: Strict AST `(0, 0, 0)` exact rational verifier (7 checks including the 253-interval exact-Q cover of $[106/100, 8]$ and Regime 3 certification at $M = 8$).
- `verify/hp_check.py`: 50-digit `mpmath` verification (`HP_ALL_PASS`).
- `tests/test_verification.py`: `pytest -W error` test suite including AST audit, 150-matrix random stress tests, and 5 adversarial negative controls.
- `lean/`: Constructive Lean 4.36.0 `Init`-only formalization (`NevanlinnaConstants.lean`, `AuditAxioms.lean`), 27 theorems with `warningAsError = true`, 0 `sorry`/`admit`/`native_decide`/`Classical.choice`, axioms $\subseteq \{\texttt{propext}, \texttt{Quot.sound}\}$.
- `paper/main.tex`: Complete LaTeX manuscript.

## Reproducing Locally

```bash
python verify/verify_zero_float.py
python verify/hp_check.py
PYTHONPATH=. pytest -W error -v
cd lean && lake build && lake env lean -DwarningAsError=true AuditAxioms.lean
```
