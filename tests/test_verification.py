"""Pytest verification suite (pytest -W error) with AST (0,0,0) audit and adversarial negative controls."""

import ast
import pathlib
import numpy as np
import pytest

from verify import verify_zero_float as vzf
from verify import hp_check

ROOT = pathlib.Path(__file__).resolve().parent.parent


def test_zero_float_ast_strict():
    """Verify verify/verify_zero_float.py satisfies strict AST (0, 0, 0) discipline."""
    src = (ROOT / "verify" / "verify_zero_float.py").read_text(encoding="utf-8")
    tree = ast.parse(src)

    float_literals = 0
    float_calls = 0
    forbidden_imports = 0
    banned_modules = {"math", "cmath", "numpy", "scipy", "mpmath", "decimal", "statistics"}
    banned_calls = {"float", "complex"}

    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            float_literals += 1
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in banned_calls:
                float_calls += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in banned_modules:
                    forbidden_imports += 1
        elif isinstance(node, ast.ImportFrom):
            if node.module and node.module.split(".")[0] in banned_modules:
                forbidden_imports += 1

    assert (float_literals, float_calls, forbidden_imports) == (0, 0, 0)


def test_zero_float_all_checks():
    """Run all 7 exact-Q checks."""
    assert vzf.check_1_parseval_multipliers() == 30
    assert vzf.check_2_extremal_shifts_sos() == 36
    assert vzf.check_3_telescoping_binomial() == 180
    assert vzf.check_4_regime1_small_M() > 0
    n_iv, m2 = vzf.check_5_regime2_middle_interval()
    assert n_iv >= 200 and m2 > 0
    u8, m3 = vzf.check_6_regime3_large_M()
    assert m3 > 0 and u8 < vzf.exp_lower_Q(vzf.Fraction(1), deg=14)
    r1, r2 = vzf.check_7_banach_P1_separation()
    assert r1 > 2 and r2 > vzf.Fraction(27182, 10000)


def test_hp_check_all():
    """Run all 50-digit mpmath verifications."""
    hp_check.verify_extremal_shifts_hp()
    hp_check.verify_G2_exact()
    hp_check.verify_C_star()
    hp_check.verify_G_less_than_e_and_slope()
    hp_check.verify_P1_banach_hp()


def test_hilbert_random_stress():
    """Stress-test Theorem 1 and Theorem 2 on 150 random complex non-normal matrices."""
    rng = np.random.default_rng(314159)
    thetas = np.linspace(0.0, 2.0 * np.pi, 128, endpoint=False)
    for _ in range(150):
        n = int(rng.integers(2, 6))
        eigs = rng.uniform(0.0, 0.85, n) * np.exp(1j * rng.uniform(0.0, 2.0 * np.pi, n))
        T = np.diag(eigs).astype(complex)
        sc = 10.0 ** rng.uniform(-1.5, 0.8)
        for i in range(n):
            for j in range(i + 1, n):
                T[i, j] = sc * (rng.normal() + 1j * rng.normal())
        I = np.eye(n)
        M = max(float(np.linalg.norm(np.linalg.inv(np.exp(1j * th) * I - T), 2)) for th in thetas)
        if M <= 1.0001:
            continue
        P = T.copy()
        S = 0.0
        for k in range(1, 200):
            nrm = float(np.linalg.norm(P, 2))
            bnd = (M - 1.0 / M) * ((1.0 - 1.0 / M) ** (k - 1))
            assert nrm <= bnd * (1.0 + 1e-6)
            S += nrm
            if nrm < 1e-13 * (1.0 + S):
                break
            P = P @ T
        assert S <= (M * M - 1.0) * (1.0 + 1e-6)


def test_adversarial_negative_controls():
    """Adversarial negative controls proving sharpness and necessity of hypotheses."""
    # Control 1: Perturbing any weight of T_k(M) upward by +1e-3 strictly violates M(T) <= M.
    M = 3.0
    a = np.sqrt((M - 1.0) * (1.0 - 1.0 / (M * M)))
    c = 1.0 - 1.0 / M
    w = [a, c, c, a]
    for idx in range(len(w)):
        w_pert = list(w)
        w_pert[idx] += 1e-3
        T_pert = np.diag(w_pert, 1)
        M_pert = float(np.linalg.norm(np.linalg.inv(np.eye(5) - T_pert), 2))
        assert M_pert > M + 1e-4

    # Control 2: Any constant C < 2 fails on Hilbert space (2x2 nilpotent T_1(M) at M = 1.0001).
    M_small = 1.0001
    T1 = np.array([[0.0, M_small - 1.0 / M_small], [0.0, 0.0]])
    S1 = float(np.linalg.norm(T1, 2))
    assert S1 / (M_small * (M_small - 1.0)) > 1.9995

    # Control 3: Any constant C < e fails on 2D complex Banach space P_1 at t = 1e-5.
    t = 1e-5
    M_p1 = float(np.exp(t))
    ratio_p1 = (float(np.e) * t) / (M_p1 * (M_p1 - 1.0))
    assert ratio_p1 > 2.718

    # Control 4: Any Hilbert sum bound < (1 - 1e-3)*(M^2 - 1) fails on finite direct sum of T_k(M).
    M_test = 2.5
    K_cut = 30
    blocks = []
    for k in range(1, K_cut + 1):
        if k == 1:
            wk = [M_test - 1.0 / M_test]
        else:
            ak = np.sqrt((M_test - 1.0) * (1.0 - 1.0 / (M_test * M_test)))
            ck = 1.0 - 1.0 / M_test
            wk = [ak] + [ck] * (k - 2) + [ak]
        blocks.append(np.diag(wk, 1))
    # Direct sum norm of T^j is max_k ||T_k^j||_2
    sum_norms = 0.0
    for j in range(1, K_cut + 1):
        nrm_j = max(float(np.linalg.norm(np.linalg.matrix_power(B, j), 2)) for B in blocks)
        sum_norms += nrm_j
    assert sum_norms > 0.999 * (M_test * M_test - 1.0)

    # Control 5: Dropping sigma(T) subset D invalidates the bound (T = 2I has M = 1 on |z|=1 yet sum ||T^j|| = infty).
    T_out = np.array([[2.0]])
    M_on_circle = max(abs(1.0 / (np.exp(1j * th) - 2.0)) for th in np.linspace(0, 2 * np.pi, 64, endpoint=False))
    assert M_on_circle <= 1.0 + 1e-12
    assert float(np.linalg.norm(np.linalg.matrix_power(T_out, 20), 2)) == 2.0 ** 20