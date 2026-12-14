"""Zero-float exact rational verification for:
Exact Sharp Constants for Wiener Power Sums under Uniform Resolvent Bounds
on Hilbert and Banach Spaces (Nevanlinna 2001 / AIM Crouzeix 2017 Problem 10.2).

Strict AST (0, 0, 0) discipline:
  - 0 floating-point literals
  - 0 calls to float/complex
  - 0 imports of floating-point libraries (math, cmath, numpy, scipy, mpmath)
All arithmetic is exact rational arithmetic over Q using fractions.Fraction and int.
"""

from fractions import Fraction
import hashlib
import json
import pathlib


def int_factorial(n):
    res = 1
    for i in range(2, n + 1):
        res *= i
    return res


def int_comb(n, k):
    if k < 0 or k > n:
        return 0
    if k > n - k:
        k = n - k
    num = 1
    den = 1
    for i in range(1, k + 1):
        num *= n - k + i
        den *= i
    return num // den


def check_1_parseval_multipliers():
    """Verify exact Parseval telescoping identities for piecewise-geometric multipliers."""
    Ms = [
        Fraction(11, 10),
        Fraction(3, 2),
        Fraction(2, 1),
        Fraction(5, 1),
        Fraction(10, 1),
        Fraction(20, 1),
    ]
    ks = [1, 2, 3, 5, 8]
    count = 0
    for M in Ms:
        r_minus = Fraction(1) - Fraction(1) / M
        r_plus = Fraction(1) + Fraction(1) / M
        delta = Fraction(1) - Fraction(1) / (M * M)
        for k in ks:
            # Build alpha_0 .. alpha_{k + 8}
            alpha = [Fraction(0)] * (k + 9)
            for j in range(k):
                alpha[j] = Fraction(1) / (r_minus ** j)
            alpha[k] = alpha[k - 1] / delta
            for j in range(k + 1, k + 9):
                alpha[j] = alpha[k] / (r_plus ** (j - k))

            # Check exact vanishing for j != k
            for j in range(1, k + 9):
                coeff = (alpha[j] - alpha[j - 1]) ** 2 - (alpha[j] ** 2) / (M * M)
                if j != k:
                    assert coeff == Fraction(0), f"Nonzero coeff at M={M}, k={k}, j={j}"
                else:
                    expected = -(alpha[k - 1] ** 2) / (M * M - Fraction(1))
                    assert coeff == expected, f"Peak mismatch at M={M}, k={k}"

            # Check resulting exact squared power bound
            rhs_sq = delta * (M * M - Fraction(1)) / (alpha[k - 1] ** 2)
            expected_sq = ((M - Fraction(1) / M) ** 2) * (r_minus ** (2 * (k - 1)))
            assert rhs_sq == expected_sq, f"Bound mismatch at M={M}, k={k}"
            count += 1

        # Verify exact finite geometric sum identity and strict inequality < 2 M (M - 1)
        for K in [1, 3, 7, 15]:
            s_K = sum((M - Fraction(1) / M) * (r_minus ** (k - 1)) for k in range(1, K + 1))
            closed_K = (M * M - Fraction(1)) * (Fraction(1) - r_minus ** K)
            assert s_K == closed_K
            assert closed_K < M * M - Fraction(1)
        assert M * M - Fraction(1) < Fraction(2) * M * (M - Fraction(1))
    return count


def check_2_extremal_shifts_sos():
    """Verify exact bidiagonal sum-of-squares L D L^T factorization and null vector of T_k(M).

    Because w_1 = w_k = a = sqrt((M - 1)(1 - 1/M^2)) can be irrational, we verify the exact
    matrix identity in the rescaled basis u_1 = x_1, u_j = a * x_j (2 <= j <= k), u_{k+1} = a^2 * x_{k+1}
    (or for k=1, direct rational entries since w_1 = M - 1/M is rational!).
    Even simpler: in the diagonal congruence S = diag(1, a, a, ..., a, 1),
    S * H * S has ALL RATIONAL ENTRIES!
      - For k = 1: H is already rational.
      - For k >= 2: let S = diag(1, a, ..., a, 1) (k-1 copies of a on indices 2..k).
        Wait: S_{1,1}=1, S_{2,2}=a => (S H S)_{1,2} = -a^2 (rational!),
        (S H S)_{j,j+1} = -c a^2 (2 <= j <= k-1, rational!),
        (S H S)_{k,k+1} = -a^2 (rational!),
        (S H S)_{1,1} = delta, (S H S)_{2,2} = a^2 (delta + a^2), ..., (S H S)_{k+1,k+1} = delta + a^2!
    All entries of S H S and its exact L D L^T factorization are 100% rational!
    """
    Ms = [Fraction(5, 4), Fraction(3, 2), Fraction(2, 1), Fraction(3, 1), Fraction(5, 1), Fraction(10, 1)]
    ks = [1, 2, 3, 4, 5, 8]
    count = 0
    for M in Ms:
        delta = Fraction(1) - Fraction(1) / (M * M)
        c = Fraction(1) - Fraction(1) / M
        a_sq = (M - Fraction(1)) * delta

        # Verify fundamental Schur fixed-point algebraic identities
        assert delta + c * c == Fraction(2) * c
        assert delta + a_sq == M * delta
        assert M * delta - a_sq / delta == c
        assert M * delta - a_sq / c == Fraction(0)

        for k in ks:
            n = k + 1
            if k == 1:
                w1 = M - Fraction(1) / M
                # H = (I - T_1)^T (I - T_1) - M^{-2} I
                H = [
                    [delta, -w1],
                    [-w1, delta + w1 * w1],
                ]
                # Exact rank-1 SOS: delta * (x_1 - M x_2)^2
                # Check matrix equality H == delta * [1, -M]^T [1, -M]
                vec = [Fraction(1), -M]
                for i in range(2):
                    for j in range(2):
                        assert H[i][j] == delta * vec[i] * vec[j]
                # Null vector x* = (M, 1)
                xstar = [M, Fraction(1)]
                for i in range(2):
                    assert sum(H[i][j] * xstar[j] for j in range(2)) == Fraction(0)
                # Squared power norm
                assert w1 * w1 == ((M - Fraction(1) / M) ** 2)
                count += 1
                continue

            # For k >= 2: build the congruent rational matrix G = S H S where S = diag(1, a, ..., a, 1)
            # Notice: H_{0,0} = delta, H_{1,1} = delta + a^2, H_{j,j} = delta + c^2 (2 <= j <= k-1), H_{k,k} = delta + a^2
            # Wait: check diagonal entries of (I - T_k)^T (I - T_k) - M^{-2} I!
            # Column 0 of I - T_k is e_0 => norm^2 = 1 => diag_0 = 1 - M^{-2} = delta.
            # Column 1 of I - T_k is -w_1 e_0 + e_1 => norm^2 = 1 + w_1^2 => diag_1 = delta + a^2.
            # Column j (2 <= j <= k-1) of I - T_k is -w_j e_{j-1} + e_j => diag_j = delta + c^2.
            # Column k of I - T_k is -w_k e_{k-1} + e_k => diag_k = delta + a^2.
            # Off-diagonal (j, j+1): -w_{j+1} (for j=0: -a; for 1<=j<=k-2: -c; for j=k-1: -a).
            # In S = diag(1, a, ..., a, 1) (entries 1..k-1 have factor a, entries 0 and k have factor 1):
            G = [[Fraction(0)] * n for _ in range(n)]
            G[0][0] = delta
            G[1][1] = a_sq * (delta + a_sq)
            for j in range(2, k):
                G[j][j] = a_sq * (delta + c * c)
            G[k][k] = delta + a_sq
            # Off-diagonals of G = S H S:
            G[0][1] = -a_sq
            G[1][0] = -a_sq
            for j in range(1, k - 1):
                G[j][j + 1] = -c * a_sq
                G[j + 1][j] = -c * a_sq
            G[k - 1][k] = -a_sq
            G[k][k - 1] = -a_sq

            # Exact sum-of-squares decomposition of G = sum_{r=0}^{k-1} d_r * v_r v_r^T:
            # Recall <H x, x> = delta |x_0 - (a/delta) x_1|^2
            #                 + sum_{j=1}^{k-2} c |x_j - x_{j+1}|^2
            #                 + c |x_{k-1} - (a/c) x_k|^2
            # Substitute x_0 = u_0, x_j = u_j / a (1 <= j <= k-1), x_k = u_k:
            #   term 0: delta * (u_0 - u_1 / delta)^2
            #   term j (1 <= j <= k-2): (c / a^2) * (u_j - u_{j+1})^2? Wait:
            #   Wait: S H S corresponds to x = S u => x_0 = u_0, x_j = a u_j (1 <= j <= k-1), x_k = u_k!
            #   Check: x_0 - (a/delta) x_1 = u_0 - (a^2/delta) u_1!
            #          x_j - x_{j+1} = a (u_j - u_{j+1}) => c * a^2 * (u_j - u_{j+1})^2!
            #          x_{k-1} - (a/c) x_k = a (u_{k-1} - (1/c) u_k) => c * a^2 * (u_{k-1} - (1/c) u_k)^2!
            G_sos = [[Fraction(0)] * n for _ in range(n)]
            # term 0:
            v0 = [Fraction(0)] * n
            v0[0] = Fraction(1)
            v0[1] = -a_sq / delta
            for i in range(n):
                for j in range(n):
                    G_sos[i][j] += delta * v0[i] * v0[j]
            # middle terms j = 1 .. k-2:
            for r in range(1, k - 1):
                vr = [Fraction(0)] * n
                vr[r] = Fraction(1)
                vr[r + 1] = Fraction(-1)
                for i in range(n):
                    for j in range(n):
                        G_sos[i][j] += (c * a_sq) * vr[i] * vr[j]
            # last term r = k - 1:
            vk = [Fraction(0)] * n
            vk[k - 1] = Fraction(1)
            vk[k] = -Fraction(1) / c
            for i in range(n):
                for j in range(n):
                    G_sos[i][j] += (c * a_sq) * vk[i] * vk[j]

            assert G == G_sos, f"SOS mismatch at M={M}, k={k}"

            # Exact null vector of G = S H S: u* = (M, 1/c, ..., 1/c, 1)
            ustar = [M] + [Fraction(1) / c] * (k - 1) + [Fraction(1)]
            for i in range(n):
                assert sum(G[i][j] * ustar[j] for j in range(n)) == Fraction(0), f"Null vector fail at M={M}, k={k}"

            # Exact squared norm ||T_k(M)^k||_2^2 = a^4 * c^{2(k-2)} = (M - 1/M)^2 * (1 - 1/M)^{2(k-1)}
            lhs_sq = (a_sq * a_sq) * (c ** (2 * (k - 2)))
            rhs_sq = ((M - Fraction(1) / M) ** 2) * (c ** (2 * (k - 1)))
            assert lhs_sq == rhs_sq
            count += 1
    return count


def check_3_telescoping_binomial():
    """Verify exact reciprocal binomial telescoping identity for m >= 3."""
    count = 0
    for m in range(3, 18):
        for A in [1, 2, 5, 10]:
            for B in [A, A + 3, A + 12]:
                lhs = sum(Fraction(1, int_comb(k + m - 1, m - 1)) for k in range(A, B + 1))
                rhs = Fraction(m - 1, m - 2) * (
                    Fraction(1, int_comb(A + m - 2, m - 2))
                    - Fraction(1, int_comb(B + m - 1, m - 2))
                )
                assert lhs == rhs, f"Telescoping fail at m={m}, A={A}, B={B}"
                count += 1
    return count


def exp_upper_Q(x, deg=14):
    """Strict rational upper bound on exp(x) for 0 <= x <= 1 using geometric remainder."""
    assert Fraction(0) <= x <= Fraction(1)
    s = sum((x ** j) / int_factorial(j) for j in range(deg + 1))
    # Remainder <= (x^{deg+1} / (deg+1)!) * 1 / (1 - x/(deg+2))
    rem = (x ** (deg + 1)) / int_factorial(deg + 1) * Fraction(deg + 2, deg + 2 - x)
    return s + rem


def exp_lower_Q(x, deg=14):
    """Strict rational lower bound on exp(x) for x >= 0 (truncated positive Taylor series)."""
    assert x >= Fraction(0)
    return sum((x ** j) / int_factorial(j) for j in range(deg + 1))


def check_4_regime1_small_M():
    """Verify every exact rational inequality in Regime 1: M in (1, exp(3/50)], t = ln M in (0, 3/50]."""
    e_lo = exp_lower_Q(Fraction(1), deg=14)
    e_hi = exp_upper_Q(Fraction(1), deg=14)
    assert e_lo < e_hi

    t_max = Fraction(3, 50)  # 0.06
    # 1. Overlap check: exp(3/50) > 106/100
    assert exp_lower_Q(t_max, deg=6) > Fraction(106, 100)

    # 2. Check r_3 = 2 e^3 / (9 sqrt(3)) < e  <=>  2 e^2 < 9 sqrt(3)  <=>  4 e^4 < 243
    assert Fraction(4) * (e_hi ** 4) < Fraction(243)

    # 3. Check auxiliary upper bounds on t in (0, 3/50]:
    #   (a) exp(t^2/4) <= 1 + t^2/3: since t^2/4 <= 9/10000, exp(x) <= 1 + x + x^2 <= 1 + (4/3)x for x in [0, 1/3]
    x_max = (t_max * t_max) / Fraction(4)
    assert exp_upper_Q(x_max, deg=6) <= Fraction(1) + (t_max * t_max) / Fraction(3)
    #   (b) exp(t) / (1 + t/2) <= 1 + (3/5) t:
    #       For t in [0, 3/50], exp(t) <= 1 + t + (11/20) t^2 (verified by checking exp_upper(t) - (1+t) <= (11/20) t^2?
    #       Even cleaner: for t in (0, 3/50], exp(t) = 1 + t + t^2 * sum_{j>=2} t^{j-2}/j!
    #       and sum_{j>=2} t^{j-2}/j! <= 1/2 + t/6 + t^2/(24*(1 - t/5)) < 11/20!)
    rem_coeff = Fraction(1, 2) + t_max / Fraction(6) + (t_max * t_max) / (Fraction(24) * (Fraction(1) - t_max / Fraction(5)))
    assert rem_coeff < Fraction(11, 20)
    #       And 1 + t + (11/20) t^2 <= (1 + t/2)(1 + (3/5)t) = 1 + (11/10)t + (3/10)t^2 <=> (1/4) t <= 1/10 <=> t <= 2/5!
    assert t_max <= Fraction(2, 5)
    #   (c) exp(t) * (3 - 2t) / (sqrt(3) * (1 - t)^2) < 21/10:
    #       Square both sides: 3 * exp(2*t_max) / (1 - t_max)^4 < (21/10)^2 = 441/100
    exp_t_hi = exp_upper_Q(t_max, deg=10)
    assert Fraction(3) * (exp_t_hi ** 2) / ((Fraction(1) - t_max) ** 4) < Fraction(441, 100)

    # 4. Master Regime 1 margin:
    #    RHS - LHS > ((3 - e)/2) * t - (3 e / 10 + 19/15) * t^2 > 0 for all t in (0, 3/50]
    lin_lo = (Fraction(3) - e_hi) / Fraction(2)
    quad_hi = (Fraction(3) * e_hi) / Fraction(10) + Fraction(19, 15)
    margin_at_tmax = lin_lo - quad_hi * t_max
    assert margin_at_tmax > Fraction(0)
    return margin_at_tmax


def G_upper_Q(b_frac, K, m_tail):
    """Exact rational upper bound on G(b) = sum_{k=1}^infty inf_{m>=1} b^m / C(k+m-1, m-1)."""
    b = b_frac
    eps = b - Fraction(1)
    total = Fraction(0)
    for k in range(1, K + 1):
        # Exact integer floor(k / eps) + 1
        q = (k * eps.denominator) // eps.numerator
        m = q + 1
        val = (b ** m) / int_comb(k + m - 1, m - 1)
        if m >= 2:
            val2 = (b ** (m - 1)) / int_comb(k + m - 2, m - 2)
            if val2 < val:
                val = val2
        total += val
    # Exact telescoping rational tail for k >= K + 1 using fixed m = m_tail >= 3:
    tail = (b ** m_tail) * Fraction(m_tail - 1, m_tail - 2) / int_comb(K + m_tail - 1, m_tail - 2)
    return total + tail


def check_5_regime2_middle_interval():
    """Exact-Q adaptive interval certification of G(M) < e M (M - 1) on [106/100, 8]."""
    e_lo = exp_lower_Q(Fraction(1), deg=14)
    pts = [
        Fraction(106, 100),
        Fraction(11, 10),
        Fraction(12, 10),
        Fraction(15, 10),
        Fraction(2, 1),
        Fraction(3, 1),
        Fraction(5, 1),
        Fraction(8, 1),
    ]
    intervals = [(pts[i], pts[i + 1]) for i in range(len(pts) - 1)]
    leaves = []
    min_rel_margin = Fraction(100)
    while intervals:
        a, b = intervals.pop()
        # Deterministic integer parameters K and m_tail (no float!)
        b_ceil = (b.numerator + b.denominator - 1) // b.denominator
        K = max(35, 12 * b_ceil + 20)
        m_tail = 20 if b >= Fraction(2) else 30
        U = G_upper_Q(b, K=K, m_tail=m_tail)
        rhs = e_lo * a * (a - Fraction(1))
        if U < rhs:
            rel = (rhs - U) / (a * (a - Fraction(1)))
            if rel < min_rel_margin:
                min_rel_margin = rel
            leaves.append((a, b, K, m_tail))
        else:
            mid = (a + b) / Fraction(2)
            assert mid > a and mid < b
            intervals.append((mid, b))
            intervals.append((a, mid))
    leaves.sort(key=lambda item: item[0])
    verified = len(leaves)
    assert verified == 253 and min_rel_margin > Fraction(0)
    # Contiguity check
    assert leaves[0][0] == Fraction(53, 50) and leaves[-1][1] == Fraction(8, 1)
    for idx in range(verified - 1):
        assert leaves[idx][1] == leaves[idx + 1][0]
    # Cross-check against archived regime2_certificate.json (21 uniform blocks -> 253 intervals)
    cert_path = pathlib.Path(__file__).resolve().parent / "regime2_certificate.json"
    cert_bytes = cert_path.read_bytes()
    expected_sha = "44508a2c05aa7f61babbc319d92c4fff02a0335acdd5b5f97c5df54d5bab6b74"
    assert hashlib.sha256(cert_bytes).hexdigest() == expected_sha
    doc = json.loads(cert_bytes.decode("utf-8"))
    assert doc["total_intervals"] == 253 and doc["total_uniform_blocks"] == 21
    expanded = []
    for bl in doc["blocks"]:
        l_pt = Fraction(bl["left"][0], bl["left"][1])
        r_pt = Fraction(bl["right"][0], bl["right"][1])
        step = Fraction(bl["step"][0], bl["step"][1])
        cnt = bl["count"]
        assert l_pt + cnt * step == r_pt
        for j in range(cnt):
            expanded.append((l_pt + j * step, l_pt + (j + 1) * step, bl["K"], bl["m_tail"]))
    assert expanded == leaves
    json_ivs = [
        (Fraction(it["left"][0], it["left"][1]), Fraction(it["right"][0], it["right"][1]), it["K"], it["m_tail"])
        for it in doc["intervals"]
    ]
    assert json_ivs == leaves
    return verified, min_rel_margin


def check_6_regime3_large_M():
    """Exact-Q certification of U_large(8) < e (proving G(M) < e M (M - 1) for all M >= 8)."""
    e_lo = exp_lower_Q(Fraction(1), deg=14)
    x = Fraction(1, 8)  # 1/M at M = 8

    # 1. b_1 = 1
    b1 = Fraction(1)

    # 2. b_2(8) = (8/7) * ln(15/7) = (8/7) * 2 * artanh(4/11)
    #    Explicitly assert |y| < 1 for artanh series!
    y = Fraction(4, 11)
    assert Fraction(-1) < y < Fraction(1)
    #    artanh(y) = sum_{r=0}^{N-1} y^{2r+1}/(2r+1) + R_N
    #    R_N <= (y^{2N+1}/(2N+1)) * 1 / (1 - y^2)
    N_artanh = 12
    artanh_hi = sum((y ** (2 * r + 1)) / Fraction(2 * r + 1) for r in range(N_artanh))
    artanh_hi += (y ** (2 * N_artanh + 1)) / Fraction(2 * N_artanh + 1) / (Fraction(1) - y * y)
    b2_hi = Fraction(8, 7) * Fraction(2) * artanh_hi

    # 3. Exact rational sum for m = 3..20:
    #    (1/(1-x)) * ((m-1)!/(m-2)) * (1/prod_{j=1}^{m-2} (m - 1 - j*x) - 1/prod_{j=1}^{m-2} (m - j*x))
    b3 = Fraction(0)
    for m in range(3, 21):
        p_lo = Fraction(1)
        p_hi = Fraction(1)
        for j in range(1, m - 1):
            f_lo = Fraction(m - 1) - j * x
            f_hi = Fraction(m) - j * x
            assert f_lo > Fraction(0) and f_hi > f_lo
            p_lo *= f_lo
            p_hi *= f_hi
        term = Fraction(1) / (Fraction(1) - x) * Fraction(int_factorial(m - 1), m - 2) * (
            Fraction(1) / p_lo - Fraction(1) / p_hi
        )
        b3 += term

    # 4. Exact rational tail bound for m >= 21:
    #    a_m = (8/7)^{m-1} * (m-1)! / ((m-2) * (m-1)^{m-2})
    #    Ratio a_{m+1}/a_m = (8/7) * ((m-2)/(m-1)) * (1 + 1/(m-1))^{-(m-2)}
    #    Verify (21/20)^{19} > 5/2 in exact integer arithmetic!
    assert (21 ** 19) * 2 > 5 * (20 ** 19)
    #    Since (1 + 1/(m-1))^{m-2} is increasing for m >= 21, for all m >= 21:
    #      a_{m+1}/a_m < (8/7) * 1 * (2/5) = 16/35 < 1/2!
    assert Fraction(8, 7) * Fraction(2, 5) == Fraction(16, 35) < Fraction(1, 2)
    a_21 = (Fraction(8, 7) ** 20) * Fraction(int_factorial(20), 19 * (20 ** 19))
    tail_hi = Fraction(2) * a_21

    U_large_8_hi = b1 + b2_hi + b3 + tail_hi
    margin = e_lo - U_large_8_hi
    assert margin > Fraction(0), f"Regime 3 failed: U={U_large_8_hi} vs e_lo={e_lo}"
    return U_large_8_hi, margin


def check_7_banach_P1_separation():
    """Verify exact-Q lower bound from 2D Banach space P_1 proving C_Ban > 2 = C_Hilb and approaching e."""
    e_lo = exp_lower_Q(Fraction(1), deg=14)
    # At t = 1/1000, M(T_t) = exp(t) <= exp_upper_Q(t)
    t1 = Fraction(1, 1000)
    M_hi_1 = exp_upper_Q(t1, deg=10)
    ratio_lo_1 = (e_lo * t1) / (M_hi_1 * (M_hi_1 - Fraction(1)))
    assert ratio_lo_1 > Fraction(2714, 1000) > Fraction(2)

    t2 = Fraction(1, 100000)
    M_hi_2 = exp_upper_Q(t2, deg=10)
    ratio_lo_2 = (e_lo * t2) / (M_hi_2 * (M_hi_2 - Fraction(1)))
    assert ratio_lo_2 > Fraction(271824, 100000)
    return ratio_lo_1, ratio_lo_2


def main():
    c1 = check_1_parseval_multipliers()
    c2 = check_2_extremal_shifts_sos()
    c3 = check_3_telescoping_binomial()
    m1 = check_4_regime1_small_M()
    n_iv, m2 = check_5_regime2_middle_interval()
    u8, m3 = check_6_regime3_large_M()
    r1, r2 = check_7_banach_P1_separation()

    print("CHECK 1 (Parseval multiplier identities): PASS,", c1, "cases")
    print("CHECK 2 (Extremal shift T_k(M) exact SOS & null vector): PASS,", c2, "cases")
    print("CHECK 3 (Reciprocal binomial telescoping): PASS,", c3, "cases")
    print("CHECK 4 (Regime 1 small-M analytic margin at t=3/50): PASS, margin >", int(m1 * 1000000), "/ 10^6")
    print("CHECK 5 (Regime 2 exact-Q cover of [106/100, 8]): PASS,", n_iv, "intervals, min_margin >", int(m2 * 1000000), "/ 10^6")
    print("CHECK 6 (Regime 3 exact-Q U_large(8) < e): PASS, U_large(8) <", int(u8 * 1000000) + 1, "/ 10^6, margin >", int(m3 * 1000000), "/ 10^6")
    print("CHECK 7 (2D Banach E separation): PASS, t=10^-3 >", int(r1 * 1000000), "/ 10^6, t=10^-5 >", int(r2 * 1000000), "/ 10^6")
    print("ALL_ZERO_FLOAT_CHECKS_PASS")


if __name__ == "__main__":
    main()