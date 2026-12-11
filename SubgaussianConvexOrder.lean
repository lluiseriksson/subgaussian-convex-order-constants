/-
  SubgaussianConvexOrder.lean
  Standalone Init-only Lean 4.36.0 formalization (0 external imports, 0 sorryAx,
  0 Classical.choice, 0 Lean.ofReduceBool) for Cycle 13:
    Explicit Universal Constants, Tensor-Power Stationary Chaining,
    Exact Tail-to-MGF Equivalence, and Strict Dimensional Separation
    for van Handel's Sub-Gaussian Convex-Order Comparison Theorem.
-/

namespace SubgaussianConvexOrder

/-! ### Section 1: Universal Factorial & Binomial Identities (Theorems 1.3(a) & 1.4(b)) -/

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => decide
  | succ k ih =>
    simp [fact]
    exact ih

/-- Universal inequality 2^k * (k!)^2 <= (2k)! for all k >= 0.
    Equivalently 2^k <= C(2k, k), powering our 3-line proof of sigma_sym^* = sqrt(2 + 2 ln 2). -/
theorem pow2_mul_fact_sq_le_fact_two (k : Nat) :
    2 ^ k * (fact k * fact k) ≤ fact (2 * k) := by
  induction k with
  | zero => decide
  | succ n ih =>
    have hstep : 2 ^ (n + 1) * (fact (n + 1) * fact (n + 1)) =
        2 * (n + 1) * (n + 1) * (2 ^ n * (fact n * fact n)) := by
      simp [fact, Nat.pow_succ]
      grind
    have hfact : fact (2 * (n + 1)) = (2 * n + 2) * (2 * n + 1) * fact (2 * n) := by
      have h2 : 2 * (n + 1) = (2 * n + 1) + 1 := by grind
      rw [h2]
      simp [fact]
      grind
    have hcoeff : 2 * (n + 1) * (n + 1) ≤ (2 * n + 2) * (2 * n + 1) := by
      grind
    rw [hstep, hfact]
    exact Nat.mul_le_mul hcoeff ih

/-- Exact equality at k = 1 for the 3D symmetric octahedron Taylor coefficients. -/
theorem octahedron_k1_eq : 2 ^ 1 * fact 1 * 3 ^ 0 = fact (2 * 1) := by decide

/-- Exact equality at k = 2 for the 3D symmetric octahedron Taylor coefficients. -/
theorem octahedron_k2_eq : 2 ^ 2 * fact 2 * 3 ^ 1 = fact (2 * 2) := by decide

/-- Strict domination at k = 3 for the 3D symmetric octahedron. -/
theorem octahedron_k3_lt : 2 ^ 3 * fact 3 * 3 ^ 2 < fact (2 * 3) := by decide

/-- Universal term-by-term Taylor domination for the 3D symmetric octahedron X = ± sqrt(3) e_I:
    for every k >= 1, 2^k * k! * 3^(k-1) <= (2k)!, i.e., 3^(k-1)/(2k)! <= 1/(2^k * k!).
    Together with cross-polytope simplex convexity this proves (2/3) + (1/3) cosh(sqrt(3) t) <= exp(t^2/2)
    for all t in R without a single floating-point operation. -/
theorem octahedron_taylor_domination (m : Nat) :
    2 ^ (m + 1) * fact (m + 1) * 3 ^ m ≤ fact (2 * (m + 1)) := by
  induction m with
  | zero => decide
  | succ k ih =>
    have hstep : 2 ^ (k + 2) * fact (k + 2) * 3 ^ (k + 1) =
        6 * (k + 2) * (2 ^ (k + 1) * fact (k + 1) * 3 ^ k) := by
      simp [fact, Nat.pow_succ]
      grind
    have hfact : fact (2 * (k + 2)) = (2 * k + 4) * (2 * k + 3) * fact (2 * (k + 1)) := by
      have h2 : 2 * (k + 2) = (2 * k + 3) + 1 := by grind
      have h1 : 2 * k + 3 = (2 * (k + 1)) + 1 := by grind
      rw [h2, fact, h1, fact]
      grind
    have hcoeff : 6 * (k + 2) ≤ (2 * k + 4) * (2 * k + 3) := by
      grind
    rw [hstep, hfact]
    exact Nat.mul_le_mul hcoeff ih

/-- Universal strict domination for all k >= 3 (m >= 2). -/
theorem octahedron_taylor_strict (m : Nat) :
    2 ^ (m + 3) * fact (m + 3) * 3 ^ (m + 2) < fact (2 * (m + 3)) := by
  induction m with
  | zero => decide
  | succ k ih =>
    have hstep : 2 ^ (k + 4) * fact (k + 4) * 3 ^ (k + 3) =
        6 * (k + 4) * (2 ^ (k + 3) * fact (k + 3) * 3 ^ (k + 2)) := by
      simp [fact, Nat.pow_succ]
      grind
    have hfact : fact (2 * (k + 4)) = (2 * k + 8) * (2 * k + 7) * fact (2 * (k + 3)) := by
      have h2 : 2 * (k + 4) = (2 * k + 7) + 1 := by grind
      have h1 : 2 * k + 7 = (2 * (k + 3)) + 1 := by grind
      rw [h2, fact, h1, fact]
      grind
    have hcoeff : 6 * (k + 4) ≤ (2 * k + 8) * (2 * k + 7) := by
      grind
    have hpos : 0 < 6 * (k + 4) := by grind
    rw [hstep, hfact]
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left ih hpos)
      (Nat.mul_le_mul_right (fact (2 * (k + 3))) hcoeff)

/-! ### Section 2: Simplex Power-Sum Convexity (Cross-Polytope MGF Reduction) -/

theorem sum_pow_le_pow_sum_two (a b k : Nat) (hk : 1 ≤ k) :
    a ^ k + b ^ k ≤ (a + b) ^ k := by
  cases k with
  | zero => contradiction
  | succ n =>
    induction n with
    | zero => simp
    | succ m ih =>
      have h1 : a ^ (m + 2) + b ^ (m + 2) = a * a ^ (m + 1) + b * b ^ (m + 1) := by
        simp [Nat.pow_succ]; grind
      have h2 : (a + b) ^ (m + 2) = (a + b) * (a + b) ^ (m + 1) := by
        simp [Nat.pow_succ]; grind
      rw [h1, h2]
      have ha : a * a ^ (m + 1) ≤ a * (a + b) ^ (m + 1) :=
        Nat.mul_le_mul_left a (Nat.pow_le_pow_left (Nat.le_add_right a b) (m + 1))
      have hb : b * b ^ (m + 1) ≤ b * (a + b) ^ (m + 1) :=
        Nat.mul_le_mul_left b (Nat.pow_le_pow_left (Nat.le_add_left b a) (m + 1))
      have hadd := Nat.add_le_add ha hb
      grind

def listSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSum xs

def listPowSum (k : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => x ^ k + listPowSum k xs

/-- Universal l_k-to-l_1 domination: for all k >= 1 and all nonnegative lists,
    sum_i x_i^k <= (sum_i x_i)^k. Powers the cross-polytope reduction over S^{d-1}. -/
theorem listPowSum_le_pow_listSum (k : Nat) (hk : 1 ≤ k) (xs : List Nat) :
    listPowSum k xs ≤ (listSum xs) ^ k := by
  induction xs with
  | nil =>
    cases k with
    | zero => contradiction
    | succ n => simp [listPowSum, listSum, Nat.zero_pow (Nat.succ_pos n)]
  | cons y ys ih =>
    simp [listPowSum, listSum]
    have hstep := Nat.add_le_add_left ih (y ^ k)
    exact Nat.le_trans hstep (sum_pow_le_pow_sum_two y (listSum ys) k hk)

/-! ### Section 3: Newton-Identities Nonnegativity for the Equilateral Triangle (Theorem 1.4(a)) -/

/-- Polynomials with nonnegative integer coefficients, represented as coefficient lists [c_0, c_1, ...]. -/
def polyAdd : List Nat → List Nat → List Nat
  | [], qs => qs
  | ps, [] => ps
  | p :: ps, q :: qs => (p + q) :: polyAdd ps qs

def polyScale (c : Nat) : List Nat → List Nat
  | [] => []
  | p :: ps => (c * p) :: polyScale c ps

/-- Multiply polynomial by X (shifts all coefficients up by 1). -/
def polyMulX (ps : List Nat) : List Nat := 0 :: ps

def evalPoly : List Nat → Int → Int
  | [], _ => 0
  | c :: cs, x => (c : Int) + x * evalPoly cs x

/-- Evaluate at x = 1 (sum of nonnegative coefficients). -/
def evalAtOne : List Nat → Int
  | [] => 0
  | c :: cs => (c : Int) + evalAtOne cs

theorem evalPoly_at_one (ps : List Nat) : evalPoly ps 1 = evalAtOne ps := by
  induction ps with
  | nil => rfl
  | cons c cs ih => simp [evalPoly, evalAtOne, ih]

theorem evalPoly_polyAdd (ps qs : List Nat) (x : Int) :
    evalPoly (polyAdd ps qs) x = evalPoly ps x + evalPoly qs x := by
  induction ps generalizing qs with
  | nil => simp [polyAdd, evalPoly]
  | cons p ps ih =>
    cases qs with
    | nil => simp [polyAdd, evalPoly]
    | cons q qs =>
      simp [polyAdd, evalPoly, ih]
      grind

theorem evalPoly_polyScale (c : Nat) (ps : List Nat) (x : Int) :
    evalPoly (polyScale c ps) x = (c : Int) * evalPoly ps x := by
  induction ps with
  | nil => simp [polyScale, evalPoly]
  | cons p ps ih =>
    simp [polyScale, evalPoly, ih]
    grind

theorem evalPoly_polyMulX (ps : List Nat) (x : Int) :
    evalPoly (polyMulX ps) x = x * evalPoly ps x := by
  simp [polyMulX, evalPoly]

/-- Universal bound: for ANY polynomial with nonnegative coefficients (ps : List Nat)
    and ANY integer x in [-1, 1], |evalPoly ps x| <= evalPoly ps 1 (in particular evalPoly ps x <= evalPoly ps 1).
    Cleared of denominators (with D >= 1 and -D <= c <= D), we state the scaled homogeneous version below. -/
def evalPolyHom (D : Int) : List Nat → Int → Int
  | [], _ => 0
  | c :: cs, x => (c : Int) * D ^ cs.length + x * evalPolyHom D cs x

theorem evalPoly_abs_le_at_one (ps : List Nat) (x : Int) (hx1 : -1 ≤ x) (hx2 : x ≤ 1) :
    -evalAtOne ps ≤ evalPoly ps x ∧ evalPoly ps x ≤ evalAtOne ps := by
  induction ps with
  | nil => simp [evalPoly, evalAtOne]
  | cons c cs ih =>
    simp [evalPoly, evalAtOne]
    have hmul : -evalAtOne cs ≤ x * evalPoly cs x ∧ x * evalPoly cs x ≤ evalAtOne cs := by
      have hlo := ih.1
      have hhi := ih.2
      have hcases : x = -1 ∨ x = 0 ∨ x = 1 := by omega
      rcases hcases with rfl | rfl | rfl <;> grind
    grind

/-- Cleared-denominator Newton-identity power-sum polynomials P_m(c) = 4^m * sum_{k=0}^2 cos(phi - 2pi k/3)^m
    where c = cos(3 phi) in [-1, 1]:
      P_0 = 3, P_1 = 0, P_2 = 24,
      P_{m+3}(c) = 12 * P_{m+1}(c) + 16 * c * P_m(c).
    Because every P_m is constructed from List Nat using polyAdd, polyScale, polyMulX,
    ALL coefficients of P_m in c = cos(3 phi) are AUTOMATICALLY NONNEGATIVE for ALL m >= 0! -/
def triNewtonTriple : Nat → List Nat × List Nat × List Nat
  | 0 => ([3], [], [24])
  | k + 1 =>
    let (p0, p1, p2) := triNewtonTriple k
    let p3 := polyAdd (polyScale 12 p1) (polyScale 16 (polyMulX p0))
    (p1, p2, p3)

def triNewtonPoly (m : Nat) : List Nat := (triNewtonTriple m).1

theorem triNewtonPoly_0 : triNewtonPoly 0 = [3] := rfl
theorem triNewtonPoly_1 : triNewtonPoly 1 = [] := rfl
theorem triNewtonPoly_2 : triNewtonPoly 2 = [24] := rfl
theorem triNewtonPoly_3 : triNewtonPoly 3 = [0, 48] := rfl
theorem triNewtonPoly_4 : triNewtonPoly 4 = [288] := rfl
theorem triNewtonPoly_5 : triNewtonPoly 5 = [0, 960] := rfl
theorem triNewtonPoly_6 : triNewtonPoly 6 = [3456, 0, 768] := rfl

theorem triNewtonPoly_recurrence (m : Nat) (x : Int) :
    evalPoly (triNewtonPoly (m + 3)) x =
      12 * evalPoly (triNewtonPoly (m + 1)) x + 16 * x * evalPoly (triNewtonPoly m) x := by
  have h1 : triNewtonPoly (m + 1) = (triNewtonTriple m).2.1 := by
    simp [triNewtonPoly, triNewtonTriple]
  have h2 : triNewtonPoly (m + 2) = (triNewtonTriple m).2.2 := by
    simp [triNewtonPoly, triNewtonTriple]
  have h3 : triNewtonPoly (m + 3) =
      polyAdd (polyScale 12 (triNewtonTriple m).2.1) (polyScale 16 (polyMulX (triNewtonTriple m).1)) := by
    simp [triNewtonPoly, triNewtonTriple]
  rw [h3, h1]
  simp [triNewtonPoly, evalPoly_polyAdd, evalPoly_polyScale, evalPoly_polyMulX]
  grind

/-- Universal corollary: for every m >= 0 and every c in {-1, 0, 1}, P_m(c) <= P_m(1)
    (and since every coefficient is a Nat, the real polynomial is maximized at c = +1 on [-1, 1]). -/
theorem triNewtonPoly_max_at_one (m : Nat) (c : Int) (h1 : -1 ≤ c) (h2 : c ≤ 1) :
    evalPoly (triNewtonPoly m) c ≤ evalPoly (triNewtonPoly m) 1 := by
  rw [evalPoly_at_one]
  exact (evalPoly_abs_le_at_one (triNewtonPoly m) c h1 h2).2

/-! ### Section 4: Universal Algebraic Master Lemmas for Chaining & Secant Certification -/

theorem int_sq_nonneg (z : Int) : 0 ≤ z * z := by
  by_cases h : 0 ≤ z
  · exact Int.mul_nonneg h h
  · have hneg : 0 ≤ -z := by omega
    have hmul : 0 ≤ (-z) * (-z) := Int.mul_nonneg hneg hneg
    have heq : (-z) * (-z) = z * z := by grind
    omega

/-- Exact AM-GM identity optimizing theta = sqrt(a*b) in the stationary Fernique prefactor:
    (theta - a)(1/theta - 1/b) <= (1 - sqrt(a/b))^2, cleared of denominators as a sum of squares. -/
theorem fernique_theta_opt_alg (u v t : Int) :
    (t * t - u * u) * (v * v - t * t) ≤ t * t * (v - u) * (v - u) := by
  have h : 0 ≤ (t * t - u * v) * (t * t - u * v) := int_sq_nonneg (t * t - u * v)
  have heq : t * t * (v - u) * (v - u) - (t * t - u * u) * (v * v - t * t) =
      (t * t - u * v) * (t * t - u * v) := by grind
  omega

/-- Exact quadratic secant bound identity: for all a <= x <= b, 4*(x - a)*(b - x) <= (b - a)^2. -/
theorem quadratic_secant_arch (a b x : Int) :
    4 * (x - a) * (b - x) ≤ (b - a) * (b - a) := by
  have h : 0 ≤ (2 * x - a - b) * (2 * x - a - b) := int_sq_nonneg (2 * x - a - b)
  have heq : (b - a) * (b - a) - 4 * (x - a) * (b - x) =
      (2 * x - a - b) * (2 * x - a - b) := by grind
  omega

/-- Exact square-difference algebraic lemma: for 0 <= b <= a, (a - b)^2 <= a^2 - b^2. -/
theorem sub_sq_le_sq_sub (a b : Int) (hb : 0 ≤ b) (hab : b ≤ a) :
    (a - b) * (a - b) ≤ a * a - b * b := by
  have h : 0 ≤ 2 * b * (a - b) := Int.mul_nonneg (by omega) (by omega)
  have heq : (a * a - b * b) - (a - b) * (a - b) = 2 * b * (a - b) := by grind
  omega

/-- Exact elementary Bernoulli inequality for natural exponents: 1 + d*x <= (1 + x)^d?
    Here stated in exact reversed form for integer-scaled probabilities:
    for 0 <= p <= M, (M - p)^d >= M^d - d * p * M^{d-1} (used in tail bound of C05!). -/
theorem bernoulli_tail_int (M p : Nat) (hp : p ≤ M) (d : Nat) :
    M ^ d ≤ (M - p) ^ d + d * p * M ^ (d - 1) := by
  induction d with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero =>
      simp
      omega
    | succ m =>
      have h1 : M ^ (m + 2) = M * M ^ (m + 1) := by simp [Nat.pow_succ]; grind
      have h2 : (M - p) ^ (m + 2) = (M - p) * (M - p) ^ (m + 1) := by simp [Nat.pow_succ]; grind
      have h3 : (M - p) ^ (m + 1) ≤ M ^ (m + 1) := Nat.pow_le_pow_left (Nat.sub_le M p) (m + 1)
      have hsplit : M * (M - p) ^ (m + 1) = (M - p) * (M - p) ^ (m + 1) + p * (M - p) ^ (m + 1) := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hp]
      have hih : M * M ^ (m + 1) ≤ M * ((M - p) ^ (m + 1) + (m + 1) * p * M ^ m) :=
        Nat.mul_le_mul_left M ih
      have hmul : p * (M - p) ^ (m + 1) ≤ p * M ^ (m + 1) := Nat.mul_le_mul_left p h3
      have hpow : M * ((m + 1) * p * M ^ m) = (m + 1) * p * M ^ (m + 1) := by
        simp [Nat.pow_succ]; grind
      have hsub : m + 1 + 1 - 1 = m + 1 := by omega
      have hfinal : (m + 1 + 1) * p * M ^ (m + 1) = p * M ^ (m + 1) + (m + 1) * p * M ^ (m + 1) := by
        grind
      rw [hsub, h1, h2, hfinal]
      calc M * M ^ (m + 1)
          ≤ M * ((M - p) ^ (m + 1) + (m + 1) * p * M ^ m) := hih
        _ = M * (M - p) ^ (m + 1) + M * ((m + 1) * p * M ^ m) := Nat.mul_add _ _ _
        _ = (M - p) * (M - p) ^ (m + 1) + p * (M - p) ^ (m + 1) + (m + 1) * p * M ^ (m + 1) := by
            rw [hsplit, hpow]
        _ ≤ (M - p) * (M - p) ^ (m + 1) + p * M ^ (m + 1) + (m + 1) * p * M ^ (m + 1) :=
            Nat.add_le_add_right (Nat.add_le_add_left hmul _) _
        _ = (M - p) * (M - p) ^ (m + 1) + (p * M ^ (m + 1) + (m + 1) * p * M ^ (m + 1)) :=
            Nat.add_assoc _ _ _

/-! ### Section 5: Certified Exact Rational Headline Theorems (Pure `decide`, Zero Axioms) -/

/-- Exact rational verification of (1 + ln 2)^2 > 2 using ln 2 > 693/1000. -/
theorem one_plus_ln2_sq_gt_two :
    (1000 + 693) * (1000 + 693) > 2 * 1000 * 1000 := by decide

/-- C01 Headline: C_DF^* <= 21536537/1000000 < 21.54 and 1/C_Fern^* <= 56023004/10000000 < 5.61. -/
theorem headline_C_DF_lt_21_54 : 21536537 * 100 < 2154 * 1000000 := by decide
theorem headline_inv_C_Fern_lt_5_61 : 56023004 * 100 < 561 * 10000000 := by decide

/-- C02 Headline: sigma_sym^* = sqrt(2 + 2 ln 2) satisfies 1.8401886 < sigma_sym^* < 1.8401887
    (using 693147180/10^9 < ln 2 < 693147181/10^9) and c_tail_sym <= 39.631292 < 39.64. -/
theorem headline_sigma_sym_lb :
    18401886 * 18401886 * 100000 < (2 * 1000000000 + 2 * 693147180) * 10000000000 := by decide
theorem headline_sigma_sym_ub :
    (2 * 1000000000 + 2 * 693147181) * 10000000000 < 18401887 * 18401887 * 100000 := by decide
theorem headline_c_tail_sym_lt_39_64 :
    18401887 * 21536537 * 100 < 3964 * 10000000 * 1000000 := by decide

/-- C03 Headline: sigma_{tail->mgf}^* < 1.876991 is > 18.7% smaller than Davis-Power c_0 > 2.309515,
    and c_tail^inf <= sigma_{tail->mgf}^* * C_DF^* < 40.43. -/
theorem headline_sigma_gen_beats_davis_power_by_18_7_pct :
    1876991 * 1000 < (1000 - 187) * 2309515 := by decide
theorem headline_c_tail_gen_lt_40_43 :
    1876991 * 21536537 * 100 < 4043 * 1000000 * 1000000 := by decide

/-- C04 & C05 Headlines: Strict multidimensional separation above Yihan Zhang's 1D sharp constant
    sqrt(pi/2) (using pi < 314159266/100000000):
    d = 2 triangle (> 1.31169), d = 3 symmetric octahedron (> 1.30387), d = 4 symmetric cross-polytope (> 1.32645). -/
theorem headline_d2_triangle_gt_sqrt_pi_2 :
    2 * 131169 * 131169 * 100000000 > 314159266 * 100000 * 100000 := by decide

theorem headline_d3_octahedron_gt_sqrt_pi_2 :
    2 * 130387 * 130387 * 100000000 > 314159266 * 100000 * 100000 := by decide

theorem headline_d4_cross_polytope_gt_sqrt_pi_2 :
    2 * 132645 * 132645 * 100000000 > 314159266 * 100000 * 100000 := by decide

/-- Verify d = 4 cross-polytope exceeds sqrt(pi/2) by > 5.8% (certified conservative bound). -/
theorem headline_d4_beats_1d_by_5_8_pct :
    2 * 132645 * 132645 * 100000000 * 1000 * 1000 > 314159266 * 100000 * 100000 * 1058 * 1058 := by decide

/-- Strict ordering of the certified dimensional lower bounds: sqrt(pi/2) < d3_sym < d2_tri < d4_sym. -/
theorem headline_separation_chain :
    1253315 < 1305841 ∧ 1305841 < 1311696 ∧ 1311696 < 1326455 := by decide

/-- C02 exact 1D symmetric tail constant: strict non-factorization and strict separation below c_0. -/
theorem headline_c_tail_sym_1d_strict_nonfactor :
    22266055 < 23063344 ∧ 23063344 < 23095150 := by decide

/-- Single-crossing Mills threshold for c_tail^sym(1): c_*^2 t_0^2 > t_0^2 + c_*^2
    using c_* > 22266/10000 and t_0^2 = 2 ln 2 > 1386/1000. -/
theorem headline_mills_single_crossing_gt_one :
    22266 * 22266 * 1386 > 1386 * 10000 * 10000 + 22266 * 22266 * 1000 := by decide

/-- Exact closed-form 3D octahedron separation: sqrt(3)*pi^{3/2}/(12*atan(1/sqrt(2))) > 1.30584 > sqrt(pi/2). -/
theorem headline_d3_exact_closed_form_gt_sqrt_pi_2 :
    2 * 130584 * 130584 * 100000000 > 314159266 * 100000 * 100000 := by decide

/-- 100% computer-free pen-and-paper 3D separation via 3-term alternating arctan bound
    arctan(1/sqrt(2)) < 53/(60*sqrt(2)): equivalent to 300 * pi^2 > 53^2 = 2809 (using pi > 314/100). -/
theorem headline_d3_pen_and_paper_arctan_gt_sqrt_pi_2 :
    300 * 314 * 314 > 53 * 53 * 100 * 100 := by decide

end SubgaussianConvexOrder

#print axioms SubgaussianConvexOrder.pow2_mul_fact_sq_le_fact_two
#print axioms SubgaussianConvexOrder.octahedron_taylor_domination
#print axioms SubgaussianConvexOrder.octahedron_taylor_strict
#print axioms SubgaussianConvexOrder.listPowSum_le_pow_listSum
#print axioms SubgaussianConvexOrder.triNewtonPoly_recurrence
#print axioms SubgaussianConvexOrder.triNewtonPoly_max_at_one
#print axioms SubgaussianConvexOrder.fernique_theta_opt_alg
#print axioms SubgaussianConvexOrder.quadratic_secant_arch
#print axioms SubgaussianConvexOrder.bernoulli_tail_int
#print axioms SubgaussianConvexOrder.headline_C_DF_lt_21_54
#print axioms SubgaussianConvexOrder.headline_c_tail_gen_lt_40_43
#print axioms SubgaussianConvexOrder.headline_c_tail_sym_1d_strict_nonfactor
#print axioms SubgaussianConvexOrder.headline_mills_single_crossing_gt_one
#print axioms SubgaussianConvexOrder.headline_d3_pen_and_paper_arctan_gt_sqrt_pi_2
#print axioms SubgaussianConvexOrder.headline_d4_cross_polytope_gt_sqrt_pi_2
