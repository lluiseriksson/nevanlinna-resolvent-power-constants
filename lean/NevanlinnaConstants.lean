/-
  NevanlinnaConstants.lean
  Constructive Init-only Lean 4.36.0 formalization of the core algebraic,
  sum-of-squares, telescoping, and exact arithmetic theorems in:
  "Exact Sharp Constants for Wiener Power Sums under Uniform Resolvent Bounds
   on Hilbert and Banach Spaces" (Lluis Eriksson, 2026).

  Pure Init-only constructive proofs, no Mathlib, axioms <= {propext, Quot.sound}.
-/

namespace NevanlinnaConstants

/-! ### Part 1: Parseval Telescoping Multiplier Identities (Theorem 1) -/

/-- Exact factorization of the cleared-denominator Parseval multiplier coefficient:
    ((a - b)^2 * M^2 - a^2) = ((M - 1)*a - M*b) * ((M + 1)*a - M*b). -/
theorem parseval_multiplier_factorization (M a b : Int) :
    (a - b) * (a - b) * (M * M) - a * a =
      ((M - 1) * a - M * b) * ((M + 1) * a - M * b) := by
  let x := (a - b) * M
  have h1 : (a - b) * (a - b) * (M * M) = x * x := by
    change (a - b) * (a - b) * (M * M) = ((a - b) * M) * ((a - b) * M)
    rw [Int.mul_assoc (a - b) (a - b) (M * M)]
    rw [← Int.mul_assoc (a - b) M M, Int.mul_comm (a - b) M]
    rw [Int.mul_assoc M (a - b) M, ← Int.mul_assoc (a - b) M ((a - b) * M)]
    rw [Int.mul_comm M (a - b)]
  have h2 : x * x - a * a = (x - a) * (x + a) := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm a x]
    omega
  have h3 : x - a = (M - 1) * a - M * b := by
    change (a - b) * M - a = (M - 1) * a - M * b
    rw [Int.sub_mul, Int.sub_mul, Int.one_mul, Int.mul_comm a M, Int.mul_comm b M]
    omega
  have h4 : x + a = (M + 1) * a - M * b := by
    change (a - b) * M + a = (M + 1) * a - M * b
    rw [Int.sub_mul, Int.add_mul, Int.one_mul, Int.mul_comm a M, Int.mul_comm b M]
    omega
  rw [h1, h2, h3, h4]

/-- Left-branch interior vanishing (1 <= j <= k - 1): if (M - 1)*a = M*b then coeff = 0. -/
theorem parseval_vanish_left (M a b : Int) (h : (M - 1) * a = M * b) :
    (a - b) * (a - b) * (M * M) - a * a = 0 := by
  rw [parseval_multiplier_factorization, h]
  simp

/-- Right-branch interior vanishing (j >= k + 1): if (M + 1)*a = M*b then coeff = 0. -/
theorem parseval_vanish_right (M a b : Int) (h : (M + 1) * a = M * b) :
    (a - b) * (a - b) * (M * M) - a * a = 0 := by
  rw [parseval_multiplier_factorization, h]
  simp

/-- Exact peak-term identity at j = k:
    if (M^2 - 1)*a = M^2*b, then ((a - b)^2 * M^2 - a^2) * (M^2 - 1) = - M^2 * b^2. -/
theorem parseval_peak_identity (M a b : Int) (h : (M * M - 1) * a = M * M * b) :
    ((a - b) * (a - b) * (M * M) - a * a) * (M * M - 1) = -(M * M * (b * b)) := by
  have h1 : M * M * (a - b) = a := by
    have h' := h
    rw [Int.sub_mul, Int.one_mul] at h'
    rw [Int.mul_sub]
    omega
  have h2 : (a - b) * (a - b) * (M * M) - a * a = (a - b) * a - a * a := by
    have hm : (a - b) * (a - b) * (M * M) = (a - b) * (M * M * (a - b)) := by
      rw [Int.mul_assoc, Int.mul_comm (a - b) (M * M)]
    rw [hm, h1]
  rw [h2]
  have h3 : (a - b) * a - a * a = -(b * a) := by
    rw [Int.sub_mul]
    omega
  rw [h3]
  have h4 : -(b * a) * (M * M - 1) = -(b * ((M * M - 1) * a)) := by
    rw [Int.neg_mul, Int.mul_assoc, Int.mul_comm a (M * M - 1)]
  rw [h4, h]
  have h5 : b * (M * M * b) = M * M * (b * b) := by
    rw [← Int.mul_assoc, Int.mul_comm b (M * M), Int.mul_assoc]
  rw [h5]

/-! ### Part 2: Hilbert Geometric Sum & Constant Inequalities (Theorem 2) -/

/-- Cleared-denominator geometric sum: sum_{j=0}^{K-1} (M - 1)^j * M^{K - 1 - j}. -/
def geomSum (M : Int) : Nat -> Int
  | 0 => 0
  | K + 1 => M * geomSum M K + (M - 1) ^ K

/-- Exact finite geometric sum identity: geomSum M K = M^K - (M - 1)^K. -/
theorem hilbert_geom_sum_cleared (M : Int) :
    ∀ K : Nat, geomSum M K = M ^ K - (M - 1) ^ K := by
  intro K
  induction K with
  | zero =>
    simp [geomSum]
  | succ n ih =>
    simp only [geomSum, ih]
    have hpowM : M ^ (n + 1) = M * M ^ n := by
      rw [Int.pow_succ, Int.mul_comm]
    have hpowM1 : (M - 1) ^ (n + 1) = (M - 1) * (M - 1) ^ n := by
      rw [Int.pow_succ, Int.mul_comm]
    rw [hpowM, hpowM1, Int.mul_sub, Int.sub_mul, Int.one_mul]
    omega

/-- Strict global Hilbert bound: M^2 - 1 < 2 M (M - 1) for all rational M = p/q > 1. -/
theorem hilbert_bound_strict_lt_two (p q : Int) (hpq : q < p) :
    p * p - q * q < 2 * p * (p - q) := by
  have hdiff : 2 * p * (p - q) - (p * p - q * q) = (p - q) * (p - q) := by
    rw [Int.mul_sub, Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have h2 : 2 * p * p = p * p + p * p := by
      rw [Int.mul_assoc, Int.two_mul]
    have h3 : 2 * p * q = p * q + q * p := by
      rw [Int.mul_assoc, Int.two_mul, Int.mul_comm q p]
    omega
  have hpos : 0 < (p - q) * (p - q) := Int.mul_pos (by omega) (by omega)
  omega

/-- Asymptotic lower comparison: M(M - 1) < M^2 - 1 for all M = p/q > 1. -/
theorem hilbert_bound_gt_one (p q : Int) (hq : 0 < q) (hpq : q < p) :
    p * (p - q) < p * p - q * q := by
  have hdiff : (p * p - q * q) - p * (p - q) = q * (p - q) := by
    rw [Int.mul_sub, Int.mul_sub, Int.mul_comm q p]
    omega
  have hpos : 0 < q * (p - q) := Int.mul_pos hq (by omega)
  omega

/-! ### Part 3: Schur-Complement Fixed Point & Bidiagonal SOS of T_k(M) (Theorem 1 Sharpness) -/

/-- Fundamental Schur fixed-point identity: delta + c^2 = 2*c (cleared denominators). -/
theorem schur_fixed_point_identity (p q : Int) :
    (p * p - q * q) + (p - q) * (p - q) = 2 * p * (p - q) := by
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub]
  have hc : q * p = p * q := Int.mul_comm q p
  have h2a : 2 * p * p = p * p + p * p := by rw [Int.mul_assoc, Int.two_mul]
  have h2b : 2 * p * q = p * q + p * q := by rw [Int.mul_assoc, Int.two_mul]
  omega

/-- First Schur pivot identity: M*delta - a^2/delta = c (cleared by p*q^2):
    p*(p^2 - q^2) - (p - q)*p^2 = p*q*(p - q). -/
theorem schur_pivot_step1 (p q : Int) :
    p * (p * p - q * q) - (p - q) * (p * p) = p * q * (p - q) := by
  rw [Int.mul_sub, Int.sub_mul, Int.mul_sub]
  have h1 : p * (p * p) = p * p * p := (Int.mul_assoc p p p).symm
  have h2 : q * (p * p) = p * q * p := by
    rw [← Int.mul_assoc q p p, Int.mul_comm q p]
  have h3 : p * (q * q) = p * q * q := (Int.mul_assoc p q q).symm
  omega

/-- Final Schur cancellation: M*delta - a^2/c = 0 (cleared denominators). -/
theorem schur_final_cancel (p q : Int) :
    p * (p * p - q * q) * (p - q) - (p - q) * (p * p - q * q) * p = 0 := by
  have h1 : p * (p * p - q * q) * (p - q) = (p - q) * (p * p - q * q) * p := by
    rw [Int.mul_comm (p * (p * p - q * q)) (p - q)]
    rw [Int.mul_comm p (p * p - q * q)]
    rw [Int.mul_assoc]
  omega

/-- Exact 2x2 sum-of-squares identity for T_1(M) (cleared denominators). -/
theorem sos_T1_identity (p q x y : Int) :
    (p * p - q * q) * (q * q) * (x * x)
      - 2 * q * p * (p * p - q * q) * x * y
      + (p * p) * (p * p - q * q) * (y * y)
    = (p * p - q * q) * ((q * x - p * y) * (q * x - p * y)) := by
  let d := p * p - q * q
  change d * (q * q) * (x * x) - 2 * q * p * d * x * y + (p * p) * d * (y * y)
       = d * ((q * x - p * y) * (q * x - p * y))
  have hsq : (q * x - p * y) * (q * x - p * y) =
      q * q * (x * x) - 2 * q * p * x * y + p * p * (y * y) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have h1 : q * x * (q * x) = q * q * (x * x) := by
      rw [Int.mul_assoc q x (q * x), ← Int.mul_assoc x q x, Int.mul_comm x q, Int.mul_assoc q x x, ← Int.mul_assoc]
    have h2 : p * y * (p * y) = p * p * (y * y) := by
      rw [Int.mul_assoc p y (p * y), ← Int.mul_assoc y p y, Int.mul_comm y p, Int.mul_assoc p y y, ← Int.mul_assoc]
    have h3 : q * x * (p * y) = q * p * x * y := by
      rw [Int.mul_assoc q x (p * y), ← Int.mul_assoc x p y, Int.mul_comm x p, Int.mul_assoc p x y, ← Int.mul_assoc, ← Int.mul_assoc]
    have h4 : p * y * (q * x) = q * p * x * y := by
      rw [Int.mul_comm (p * y) (q * x), h3]
    have h2m : 2 * q * p * x * y = q * p * x * y + q * p * x * y := by
      rw [Int.mul_assoc 2 q p, Int.mul_assoc 2 (q * p) x, Int.mul_assoc 2 (q * p * x) y, Int.two_mul]
    omega
  rw [hsq]
  rw [Int.mul_add d (q * q * (x * x) - 2 * q * p * x * y) (p * p * (y * y))]
  rw [Int.mul_sub d (q * q * (x * x)) (2 * q * p * x * y)]
  have ha : d * (q * q * (x * x)) = d * (q * q) * (x * x) := (Int.mul_assoc d (q * q) (x * x)).symm
  have hb : d * (2 * q * p * x * y) = 2 * q * p * d * x * y := by
    rw [← Int.mul_assoc d (2 * q * p * x) y, ← Int.mul_assoc d (2 * q * p) x, Int.mul_comm d (2 * q * p)]
  have hc : d * (p * p * (y * y)) = (p * p) * d * (y * y) := by
    rw [← Int.mul_assoc d (p * p) (y * y), Int.mul_comm d (p * p)]
  rw [ha, hb, hc]

/-- Nonnegativity of the T_1(M) quadratic form for all M = p/q > 1 and all x, y. -/
theorem sos_T1_nonneg (p q x y : Int) (hq : 0 < q) (hpq : q < p) :
    0 <= (p * p - q * q) * ((q * x - p * y) * (q * x - p * y)) := by
  have hd : 0 < p * p - q * q := by
    have h : p * p - q * q = (p - q) * (p + q) := by
      rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm q p]
      omega
    rw [h]
    exact Int.mul_pos (by omega) (by omega)
  have hs : 0 <= (q * x - p * y) * (q * x - p * y) := by
    rcases Int.le_total 0 (q * x - p * y) with h1 | h2
    · exact Int.mul_nonneg h1 h1
    · have hn : 0 <= -(q * x - p * y) := by omega
      rw [← Int.neg_mul_neg (q * x - p * y) (q * x - p * y)]
      exact Int.mul_nonneg hn hn
  exact Int.mul_nonneg (Int.le_of_lt hd) hs

/-- Exact null vector of T_1(M): (x, y) = (p, q) gives zero. -/
theorem sos_T1_null (p q : Int) :
    (p * p - q * q) * ((q * p - p * q) * (q * p - p * q)) = 0 := by
  rw [Int.mul_comm q p]
  simp

/-- Clean division-free 3x3 SOS identity for congruent matrix G_2 = S H_2 S. -/
theorem sos_T2_expanded (p q u0 u1 u2 : Int) :
    let d := p * p - q * q
    let e := p - q
    d * e * p * p * (q * q * u0 * u0 - 2 * q * e * u0 * u1 + e * e * u1 * u1)
      + d * e * e * (e * e * u1 * u1 - 2 * e * p * u1 * u2 + p * p * u2 * u2)
    = d * e * (p * (q * u0 - e * u1)) * (p * (q * u0 - e * u1))
      + d * e * e * (e * u1 - p * u2) * (e * u1 - p * u2) := by
  intro d e
  have h1 : (p * (q * u0 - e * u1)) * (p * (q * u0 - e * u1))
      = p * p * (q * q * u0 * u0 - 2 * q * e * u0 * u1 + e * e * u1 * u1) := by
    have hs : (q * u0 - e * u1) * (q * u0 - e * u1)
        = q * q * u0 * u0 - 2 * q * e * u0 * u1 + e * e * u1 * u1 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have a1 : q * u0 * (q * u0) = q * q * u0 * u0 := by
        rw [Int.mul_assoc q u0 (q * u0), ← Int.mul_assoc u0 q u0, Int.mul_comm u0 q, Int.mul_assoc q u0 u0, ← Int.mul_assoc, ← Int.mul_assoc]
      have a2 : e * u1 * (e * u1) = e * e * u1 * u1 := by
        rw [Int.mul_assoc e u1 (e * u1), ← Int.mul_assoc u1 e u1, Int.mul_comm u1 e, Int.mul_assoc e u1 u1, ← Int.mul_assoc, ← Int.mul_assoc]
      have a3 : q * u0 * (e * u1) = q * e * u0 * u1 := by
        rw [Int.mul_assoc q u0 (e * u1), ← Int.mul_assoc u0 e u1, Int.mul_comm u0 e, Int.mul_assoc e u0 u1, ← Int.mul_assoc, ← Int.mul_assoc]
      have a4 : e * u1 * (q * u0) = q * e * u0 * u1 := by
        rw [Int.mul_comm (e * u1) (q * u0), a3]
      have a2m : 2 * q * e * u0 * u1 = q * e * u0 * u1 + q * e * u0 * u1 := by
        rw [Int.mul_assoc 2 q e, Int.mul_assoc 2 (q * e) u0, Int.mul_assoc 2 (q * e * u0) u1, Int.two_mul]
      omega
    have hm : (p * (q * u0 - e * u1)) * (p * (q * u0 - e * u1))
        = (p * p) * ((q * u0 - e * u1) * (q * u0 - e * u1)) := by
      rw [Int.mul_assoc p _ _, ← Int.mul_assoc (q * u0 - e * u1) p _, Int.mul_comm (q * u0 - e * u1) p, Int.mul_assoc p _ _, ← Int.mul_assoc]
    rw [hm, hs]
  have h2 : (e * u1 - p * u2) * (e * u1 - p * u2)
      = e * e * u1 * u1 - 2 * e * p * u1 * u2 + p * p * u2 * u2 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have a1 : e * u1 * (e * u1) = e * e * u1 * u1 := by
      rw [Int.mul_assoc e u1 (e * u1), ← Int.mul_assoc u1 e u1, Int.mul_comm u1 e, Int.mul_assoc e u1 u1, ← Int.mul_assoc, ← Int.mul_assoc]
    have a2 : p * u2 * (p * u2) = p * p * u2 * u2 := by
      rw [Int.mul_assoc p u2 (p * u2), ← Int.mul_assoc u2 p u2, Int.mul_comm u2 p, Int.mul_assoc p u2 u2, ← Int.mul_assoc, ← Int.mul_assoc]
    have a3 : e * u1 * (p * u2) = e * p * u1 * u2 := by
      rw [Int.mul_assoc e u1 (p * u2), ← Int.mul_assoc u1 p u2, Int.mul_comm u1 p, Int.mul_assoc p u1 u2, ← Int.mul_assoc, ← Int.mul_assoc]
    have a4 : p * u2 * (e * u1) = e * p * u1 * u2 := by
      rw [Int.mul_comm (p * u2) (e * u1), a3]
    have a2m : 2 * e * p * u1 * u2 = e * p * u1 * u2 + e * p * u1 * u2 := by
      rw [Int.mul_assoc 2 e p, Int.mul_assoc 2 (e * p) u1, Int.mul_assoc 2 (e * p * u1) u2, Int.two_mul]
    omega
  rw [← h2]
  have r1 : d * e * (p * (q * u0 - e * u1)) * (p * (q * u0 - e * u1))
      = d * e * ((p * (q * u0 - e * u1)) * (p * (q * u0 - e * u1))) := Int.mul_assoc _ _ _
  have r2 : d * e * e * (e * u1 - p * u2) * (e * u1 - p * u2)
      = d * e * e * ((e * u1 - p * u2) * (e * u1 - p * u2)) := Int.mul_assoc _ _ _
  rw [r1, r2, h1]
  have r3 : d * e * (p * p * (q * q * u0 * u0 - 2 * q * e * u0 * u1 + e * e * u1 * u1))
      = d * e * p * p * (q * q * u0 * u0 - 2 * q * e * u0 * u1 + e * e * u1 * u1) := by
    rw [← Int.mul_assoc, ← Int.mul_assoc]
  rw [r3]

/-- Exact diagonal coefficient identity for G_2 at entry (1,1): d*e^2*(p + q) = e*d^2. -/
theorem sos_T2_diag11_match (p q : Int) :
    let d := p * p - q * q
    let e := p - q
    d * e * e * p + d * e * e * q = e * d * d := by
  intro d e
  have hpq : e * (p + q) = d := by
    change (p - q) * (p + q) = p * p - q * q
    rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm q p]
    omega
  calc d * e * e * p + d * e * e * q
      = d * e * e * (p + q) := (Int.mul_add _ p q).symm
    _ = d * e * (e * (p + q)) := Int.mul_assoc _ e (p + q)
    _ = d * e * d := by rw [hpq]
    _ = e * d * d := by rw [Int.mul_comm d e]

/-- Nonnegativity of the 3x3 congruent SOS form for all p > q > 0. -/
theorem sos_T2_nonneg (p q u0 u1 u2 : Int) (hq : 0 < q) (hpq : q < p) :
    let d := p * p - q * q
    let e := p - q
    0 <= d * e * (p * (q * u0 - e * u1)) * (p * (q * u0 - e * u1))
      + d * e * e * (e * u1 - p * u2) * (e * u1 - p * u2) := by
  intro d e
  have he : 0 < e := by omega
  have hd : 0 < d := by
    have h : d = e * (p + q) := by
      change p * p - q * q = (p - q) * (p + q)
      rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm q p]
      omega
    rw [h]
    exact Int.mul_pos he (by omega)
  have sq_nonneg : ∀ z : Int, 0 <= z * z := by
    intro z
    rcases Int.le_total 0 z with h1 | h2
    · exact Int.mul_nonneg h1 h1
    · have hn : 0 <= -z := by omega
      rw [← Int.neg_mul_neg z z]
      exact Int.mul_nonneg hn hn
  have t1 : 0 <= d * e * (p * (q * u0 - e * u1)) * (p * (q * u0 - e * u1)) := by
    rw [Int.mul_assoc (d * e)]
    exact Int.mul_nonneg (Int.mul_nonneg (Int.le_of_lt hd) (Int.le_of_lt he)) (sq_nonneg _)
  have t2 : 0 <= d * e * e * (e * u1 - p * u2) * (e * u1 - p * u2) := by
    rw [Int.mul_assoc (d * e * e)]
    exact Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.le_of_lt hd) (Int.le_of_lt he)) (Int.le_of_lt he)) (sq_nonneg _)
  omega

/-- Exact null vector of G_2: (u0, u1, u2) = (p*(p-q), q*p, q*(p-q)) gives zero. -/
theorem sos_T2_null (p q : Int) :
    let d := p * p - q * q
    let e := p - q
    d * e * (p * (q * (p * e) - e * (q * p))) * (p * (q * (p * e) - e * (q * p)))
      + d * e * e * (e * (q * p) - p * (q * e)) * (e * (q * p) - p * (q * e)) = 0 := by
  intro d e
  have h1 : q * (p * e) - e * (q * p) = 0 := by
    have : q * (p * e) = e * (q * p) := by
      rw [← Int.mul_assoc, Int.mul_comm (q * p) e]
    omega
  have h2 : e * (q * p) - p * (q * e) = 0 := by
    have : e * (q * p) = p * (q * e) := by
      rw [Int.mul_comm q p, ← Int.mul_assoc, Int.mul_comm e p, Int.mul_assoc, Int.mul_comm e q]
    omega
  rw [h1, h2]
  simp

/-! ### Part 4: Reciprocal Binomial Telescoping & Optimality (Theorem 3) -/

/-- Standard binomial coefficient on Nat. -/
def natChoose : Nat -> Nat -> Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => natChoose n k + natChoose n (k + 1)

theorem natChoose_one : ∀ n : Nat, natChoose n 1 = n := by
  intro n
  induction n with
  | zero => rfl
  | succ r ih =>
    change natChoose r 0 + natChoose r 1 = r + 1
    rw [ih]
    have h0 : natChoose r 0 = 1 := by cases r <;> rfl
    rw [h0]
    omega

/-- Absorption identity: (k + 1) * C(n + 1, k + 1) = (n + 1) * C(n, k). -/
theorem natChoose_absorption :
    ∀ n k : Nat, (k + 1) * natChoose (n + 1) (k + 1) = (n + 1) * natChoose n k := by
  intro n
  induction n with
  | zero =>
    intro k
    cases k with
    | zero => rfl
    | succ j => simp [natChoose]
  | succ m ih =>
    intro k
    cases k with
    | zero =>
      rw [Nat.one_mul, natChoose_one (m + 2)]
      change m + 2 = (m + 2) * 1
      rw [Nat.mul_one]
    | succ j =>
      change (j + 2) * (natChoose (m + 1) (j + 1) + natChoose (m + 1) (j + 2))
           = (m + 2) * natChoose (m + 1) (j + 1)
      rw [Nat.mul_add]
      have hA : (j + 1) * natChoose (m + 1) (j + 1) = (m + 1) * natChoose m j := ih j
      have hB : (j + 2) * natChoose (m + 1) (j + 2) = (m + 1) * natChoose m (j + 1) := ih (j + 1)
      have hA' : (j + 2) * natChoose (m + 1) (j + 1) =
          (j + 1) * natChoose (m + 1) (j + 1) + natChoose (m + 1) (j + 1) := by
        rw [Nat.succ_mul]
      rw [hA', hA, hB]
      have hstep : natChoose (m + 1) (j + 1) = natChoose m j + natChoose m (j + 1) := rfl
      have hR : (m + 2) * natChoose (m + 1) (j + 1) =
          (m + 1) * natChoose (m + 1) (j + 1) + natChoose (m + 1) (j + 1) := by
        rw [Nat.succ_mul]
      rw [hR, hstep, Nat.mul_add]
      omega

/-- Exact cleared-denominator reciprocal binomial telescoping step for all m' >= 0 (m = m' + 3) and k >= 0:
    1/C(k+m'+1, m'+1) - 1/C(k+m'+2, m'+1) = ((m'+1)/(m'+2)) / C(k+m'+2, m'+2). -/
theorem telescoping_binomial_step (k m' : Nat) :
    (m' + 2) * natChoose (k + m' + 2) (m' + 2) *
        (natChoose (k + m' + 2) (m' + 1) - natChoose (k + m' + 1) (m' + 1))
      = (m' + 1) * natChoose (k + m' + 1) (m' + 1) * natChoose (k + m' + 2) (m' + 1) := by
  have hpas : natChoose (k + m' + 2) (m' + 1) =
      natChoose (k + m' + 1) m' + natChoose (k + m' + 1) (m' + 1) := rfl
  have hsub : natChoose (k + m' + 2) (m' + 1) - natChoose (k + m' + 1) (m' + 1) =
      natChoose (k + m' + 1) m' := by
    rw [hpas]
    omega
  rw [hsub]
  have habs1 : (m' + 2) * natChoose (k + m' + 2) (m' + 2) =
      (k + m' + 2) * natChoose (k + m' + 1) (m' + 1) :=
    natChoose_absorption (k + m' + 1) (m' + 1)
  have habs2 : (m' + 1) * natChoose (k + m' + 2) (m' + 1) =
      (k + m' + 2) * natChoose (k + m' + 1) m' :=
    natChoose_absorption (k + m' + 1) m'
  rw [habs1]
  calc (k + m' + 2) * natChoose (k + m' + 1) (m' + 1) * natChoose (k + m' + 1) m'
      = natChoose (k + m' + 1) (m' + 1) * ((k + m' + 2) * natChoose (k + m' + 1) m') := by
          rw [Nat.mul_comm (k + m' + 2) _, Nat.mul_assoc]
    _ = natChoose (k + m' + 1) (m' + 1) * ((m' + 1) * natChoose (k + m' + 2) (m' + 1)) := by
          rw [← habs2]
    _ = (m' + 1) * natChoose (k + m' + 1) (m' + 1) * natChoose (k + m' + 2) (m' + 1) := by
          rw [← Nat.mul_assoc, Nat.mul_comm (natChoose _ _) (m' + 1)]

/-- Exact optimality criterion for a_{k,m}(M) = M^m / C(k+m-1, m-1):
    a_{k,m+1}(M) <= a_{k,m}(M)  <=>  m * (M - 1) <= k (cleared for M = p/q >= 1). -/
theorem optimal_m_criterion (p q k m : Nat) (hpq : q <= p) :
    p * m <= q * (k + m) <-> m * (p - q) <= q * k := by
  have h1 : m * (p - q) + q * m = p * m := by
    rw [Nat.mul_sub, Nat.mul_comm q m]
    have hle : m * q <= m * p := Nat.mul_le_mul_left m hpq
    rw [Nat.sub_add_cancel hle, Nat.mul_comm m p]
  have h2 : q * (k + m) = q * k + q * m := Nat.mul_add q k m
  constructor
  · intro h
    rw [← h1, h2] at h
    exact Nat.le_of_add_le_add_right h
  · intro h
    rw [← h1, h2]
    exact Nat.add_le_add_right h (q * m)

/-! ### Part 5: Exact Arithmetic Core Certificates for Regimes 1 & 3 and P_1 Separation -/

/-- Regime 3 geometric tail ratio certificate: (21/20)^19 > 5/2  <=>  5 * 20^19 < 2 * 21^19. -/
theorem regime3_tail_ratio_bound : 5 * (20 ^ 19) < 2 * (21 ^ 19) := by
  decide

/-- Regime 3 ratio bound: (8/7) * (2/5) = 16/35 < 1/2. -/
theorem regime3_ratio_lt_half : 16 * 2 < 35 * 1 := by
  decide

/-- Regime 1 Stirling-free monotonicity cap: r_3 = 2 e^3 / (9 sqrt 3) < e  <=>  4 e^4 < 243,
    certified with strict upper bound e < 27183/10000. -/
theorem regime1_r3_lt_e : 4 * (27183 ^ 4) < 243 * (10000 ^ 4) := by
  decide

/-- Regime 1/2 overlap certificate: 1 + t + t^2/2 + t^3/6 > 106/100 at t = 3/50. -/
theorem regime1_overlap_106 :
    106 * (6 * 50 ^ 3) < 100 * (6 * 50 ^ 3 + 6 * 3 * 50 ^ 2 + 3 * 9 * 50 + 27) := by
  decide

/-- Regime 1 master margin at t = 3/50 with e < 27183/10000:
    (3 - e_hi)/2 > (3*e_hi/10 + 19/15) * (3/50). -/
theorem regime1_master_margin :
    3 * (9 * 27183 + 380000) < 750 * (30000 - 27183) := by
  decide

/-- Strict Hilbert-vs-Banach separation certificate on 2D space E at r = 1/100:
    With e > 2718/1000 and exp(1/100) < 101006/100000 (so exp(1/100) - 1 < 1006/100000):
    (e_lo * r) / (M_hi * (M_hi - 1)) = (2718 * 10^5) / (101006 * 1006) > 26/10 > 2 = C_Hilb
    <=> 26 * 101006 * 1006 < 10 * 2718 * 100000. -/
theorem banach_strictly_exceeds_hilbert :
    26 * 101006 * 1006 < 10 * 2718 * 100000 := by
  decide

end NevanlinnaConstants
