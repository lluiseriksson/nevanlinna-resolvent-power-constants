# Exact Sharp Constants for Wiener Power Sums under Uniform Resolvent Bounds on Hilbert and Banach Spaces

Companion open-source verification repository for the manuscript:

> **Lluis Eriksson**, *Exact Sharp Constants for Wiener Power Sums under Uniform Resolvent Bounds on Hilbert and Banach Spaces* (2026).

## Main Results

For a bounded linear operator $T$ on a nonzero complex Banach space $X$ with $\sigma(T) \subset \mathbb{D}$ and $M := \sup_{|z| \ge 1} \|(zI - T)^{-1}\| \in (1, \infty)$, Olavi Nevanlinna proved $\sum_{j=1}^{\infty} \|T^j\| \le 4 M(M - 1)$, and the 2017 AIM Workshop on Crouzeix's Conjecture (Section 8, Problem 8.2) asked for the best constant $C$. We determine the exact sharp global constants in both settings:

1. **Complex Hilbert spaces:**
   - Sharp individual power bound: $\|T^k\| \le (M - 1/M)(1 - 1/M)^{k-1}$ for all $k \ge 1$, $M > 1$, attained for every $(k, M)$ by explicit $(k+1) \times (k+1)$ real weighted nilpotent shifts $T_k(M)$.
   - Exact extremal function: $\Phi_{\mathrm{Hilb}}(M) = M^2 - 1$ for every $M > 1$ (attained on $\bigoplus_{k=1}^{\infty} \ell_2^{k+1}$ by $\bigoplus_{k=1}^{\infty} T_k(M)$), giving $C_{\mathrm{Hilb}} = 2$, $C_{\mathrm{Hilb}}^{\infty} = 1$, and exact weighted $\ell_p$ laws.
2. **General complex Banach spaces:**
   - Exact global best constant: $C_{\mathrm{Ban}} = e = 2.718281828\ldots$ (strictly unattained since $G(M) < e M(M - 1)$ for all $M > 1$, and approached arbitrarily closely as $M \to 1^+$ in every complex dimension $d \ge 2$ on the classical 2D Bohnenblust-Karlin extremal space $\mathcal{E} = (\mathbb{C}^2, \|\cdot\|_{\mathcal{E}})$ of Glickfeld and Crabb-Duncan-McGregor).
   - Exact special value $G(2) = 2 + \pi$ and large-$M$ bound $1 \le C_{\mathrm{Ban}}^{\infty} \le C_* = 2.274571474458\ldots < e$.
3. **Numerical-index geometry:**
   - Universal lower bound $C(X) \ge 1/n(X)$ for $\dim X \ge 2$, explicit $\ell_p^d$ lower bounds $C(\ell_p^d) \ge p/(p-1)^{1-1/p}$, and the dimensional hierarchy $1 = C(X_1) < 2 = C_{\mathrm{Hilb}}(d) < e = C_{\mathrm{Ban}}(d) < 4$ ($d \ge 2$).

## Five-Layer Verification Suite

- **Layer 1 (Exact rational arithmetic, AST `(0, 0, 0)`):** `verify/verify_zero_float.py` and `verify/regime2_certificate.json` (SHA-256 `44508a2c05aa7f61babbc319d92c4fff02a0335acdd5b5f97c5df54d5bab6b74`, 253 contiguous subintervals compressed into 21 uniform rational blocks).
- **Layer 2 (55-digit arbitrary-precision cross-checks):** `verify/hp_check.py` (`mpmath`, 55 decimal digits).
- **Layer 3 (Adversarial test suite):** `tests/test_verification.py` (`pytest -W error`, including 150 random Hilbert stress tests and 5 adversarial negative controls).
- **Layer 4 (Constructive Lean 4.36.0 `Init`-only formalization):** `lean/NevanlinnaConstants.lean` and `lean/AuditAxioms.lean` (27 discrete algebraic and arithmetic core theorems, `warningAsError = true`, axioms inside `{propext, Quot.sound}`; analytic arguments and the 253-interval Regime 2 certificate are verified by the manuscript and Layer 1, not Lean).
- **Layer 5 (Clean LaTeX manuscript & CI):** `paper/main.tex` builds with zero warnings/overfull/underfull boxes, and GitHub Actions CI executes Layers 1 to 4 on every commit.

## Running Locally

```bash
python verify/verify_zero_float.py
python verify/hp_check.py
python -m pytest -W error -v
cd lean && lake build && lake env lean AuditAxioms.lean
```

## License

- Manuscript (`paper/`): CC-BY-4.0
- Code and formal proofs (`verify/`, `tests/`, `lean/`): MIT (see `LICENSE`)
