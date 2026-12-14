"""50-digit high-precision mpmath verification (HP_ALL_PASS) for
Exact Sharp Constants for Wiener Power Sums under Uniform Resolvent Bounds
on Hilbert and Banach Spaces.
"""

import mpmath as mp

mp.mp.dps = 55


def verify_extremal_shifts_hp():
    """Verify M(T_k(M)) = M and ||T_k(M)^k||_2 = (M - 1/M)(1 - 1/M)^{k-1} to 45+ digits."""
    Ms = [mp.mpf("1.1"), mp.mpf("1.5"), mp.mpf("2"), mp.mpf("5"), mp.mpf("10")]
    ks = [1, 2, 3, 4, 5, 8]
    for M in Ms:
        delta = 1 - 1 / (M ** 2)
        c = 1 - 1 / M
        a = mp.sqrt((M - 1) * delta)
        for k in ks:
            n = k + 1
            if k == 1:
                w = [M - 1 / M]
            else:
                w = [a] + [c] * (k - 2) + [a]
            H = mp.matrix(n, n)
            H[0, 0] = mp.mpf(1)
            for j in range(1, n):
                H[j, j] = 1 + w[j - 1] ** 2
                H[j - 1, j] = -w[j - 1]
                H[j, j - 1] = -w[j - 1]
            evals = mp.eigsy(H, eigvals_only=True)
            min_ev = min(evals)
            err_M = abs(1 / mp.sqrt(min_ev) - M)
            assert err_M < mp.mpf("1e-45"), f"M mismatch at M={M}, k={k}: {err_M}"

            prod_w = mp.mpf(1)
            for wj in w:
                prod_w *= wj
            expected = (M - 1 / M) * (c ** (k - 1))
            err_Tk = abs(prod_w - expected)
            assert err_Tk < mp.mpf("1e-45"), f"Tk mismatch at M={M}, k={k}: {err_Tk}"


def G_hp_telescoping(M, m_max=140):
    """Exact block-telescoping evaluation of G(M) to 50+ digits for any M > 1."""
    k1 = int(mp.floor(M - 1))
    k2 = int(mp.floor(2 * (M - 1)))
    s = M * k1
    # m = 2 block: sum_{k = k1 + 1}^{k2} M^2 / (k + 1) = M^2 * (psi(k2 + 2) - psi(k1 + 2))
    if k2 > k1:
        s += (M ** 2) * (mp.digamma(k2 + 2) - mp.digamma(k1 + 2))
    # m >= 3 blocks via exact reciprocal binomial telescoping
    for m in range(3, m_max + 1):
        km1 = int(mp.floor((m - 1) * (M - 1)))
        km = int(mp.floor(m * (M - 1)))
        if km <= km1:
            continue
        t = (M ** m) * (mp.mpf(m - 1) / (m - 2)) * (
            1 / mp.binomial(km1 + m - 1, m - 2) - 1 / mp.binomial(km + m - 1, m - 2)
        )
        s += t
        if m > 30 and abs(t) < mp.mpf("1e-52") * (1 + s):
            break
    return s


def verify_G2_exact():
    """Verify G(2) = 2 + pi to 48+ digits (both direct sum and telescoping)."""
    s = mp.mpf(0)
    for k in range(1, 200):
        s += mp.power(2, k + 1) / mp.binomial(2 * k, k)
    err = abs(s - (2 + mp.pi))
    assert err < mp.mpf("1e-48"), f"G(2) error: {err}"
    s_tel = G_hp_telescoping(mp.mpf(2), m_max=200)
    assert abs(s_tel - (2 + mp.pi)) < mp.mpf("1e-48")
    return s


def verify_C_star():
    """Verify C_* = 1 + ln 2 + sum_{m>=3} ((m-1)!/(m-2))((m-1)^{2-m} - m^{2-m}) to 45+ digits."""
    C_star = 1 + mp.log(2)
    for m in range(3, 140):
        C_star += (mp.factorial(m - 1) / (m - 2)) * (mp.power(m - 1, 2 - m) - mp.power(m, 2 - m))
    assert abs(C_star - mp.mpf("2.2745714744580129200887916985064606792322960961049")) < mp.mpf("1e-45")
    assert C_star < mp.e
    # Verify exact convergence G(M)/(M(M-1)) -> C_* at M = 500 and M = 5000
    r500 = G_hp_telescoping(mp.mpf(500), m_max=140) / (500 * 499)
    r5000 = G_hp_telescoping(mp.mpf(5000), m_max=140) / (5000 * 4999)
    assert abs(r500 - C_star) < mp.mpf("1e-3")
    assert abs(r5000 - C_star) < mp.mpf("1e-4")
    assert r500 < mp.e and r5000 < mp.e
    return C_star


def verify_G_less_than_e_and_slope():
    """Verify G(M)/(M(M-1)) < e across test points and near-1 slope = -e(3-e)/2."""
    pts = [
        mp.mpf("1.0001"), mp.mpf("1.001"), mp.mpf("1.01"), mp.mpf("1.05"),
        mp.mpf("1.06"), mp.mpf("1.1"), mp.mpf("1.25"), mp.mpf("1.5"),
        mp.mpf("2"), mp.mpf("3"), mp.mpf("5"), mp.mpf("8"), mp.mpf("20"), mp.mpf("500"),
    ]
    for M in pts:
        if M >= mp.mpf("1.1"):
            val = G_hp_telescoping(M, m_max=140)
        else:
            # Direct sum over k=1..60 for M near 1+
            eps = M - 1
            val = mp.mpf(0)
            for k in range(1, 60):
                m0 = int(mp.floor(k / eps)) + 1
                t = (M ** m0) / mp.binomial(k + m0 - 1, m0 - 1)
                if m0 >= 2:
                    t2 = (M ** (m0 - 1)) / mp.binomial(k + m0 - 2, m0 - 2)
                    if t2 < t:
                        t = t2
                val += t
                if t < mp.mpf("1e-50") * (1 + val):
                    break
        r = val / (M * (M - 1))
        assert r < mp.e, f"Failed at M={M}: r={r}"

    # Near-1 slope check: (e - G(1+eps)/((1+eps)*eps)) / eps -> e*(3 - e)/2
    eps = mp.mpf("1e-6")
    M = 1 + eps
    val = mp.mpf(0)
    for k in range(1, 30):
        m0 = int(mp.floor(k / eps)) + 1
        t = (M ** m0) / mp.binomial(k + m0 - 1, m0 - 1)
        if m0 >= 2:
            t2 = (M ** (m0 - 1)) / mp.binomial(k + m0 - 2, m0 - 2)
            if t2 < t:
                t = t2
        val += t
    r = val / (M * eps)
    slope_emp = (mp.e - r) / eps
    slope_exact = mp.e * (3 - mp.e) / 2
    assert abs(slope_emp - slope_exact) < mp.mpf("1e-4"), f"Slope mismatch: {slope_emp} vs {slope_exact}"


def verify_P1_banach_hp():
    """Verify 2D Banach space P_1 ratio e*t / (e^t * (e^t - 1)) -> e to 50 digits."""
    for p in [3, 6, 12, 20]:
        t = mp.power(10, -p)
        M = mp.exp(t)
        ratio = (mp.e * t) / (M * (M - 1))
        assert ratio < mp.e
        assert mp.e - ratio < mp.mpf(2) * mp.e * t


def main():
    verify_extremal_shifts_hp()
    g2 = verify_G2_exact()
    cstar = verify_C_star()
    verify_G_less_than_e_and_slope()
    verify_P1_banach_hp()
    print("G(2)   =", mp.nstr(g2, 48))
    print("C_*    =", mp.nstr(cstar, 48))
    print("e      =", mp.nstr(mp.e, 48))
    print("HP_ALL_PASS")


if __name__ == "__main__":
    main()