import DiophantineParanoid.Transcendental.WronskianMultiplicity
import DiophantineParanoid.Transcendental.AperyZeta3Kernel

/-!
# Sprint 24 (`DP-SPRINT24-BAKER-MULTILOG`): Ultrametric `p`-Adic Lifting-the-Exponent, `p`-Adic Power-Unit Lower Bounds & Multi-Logarithm Baker–Wüstholz Wronskian Descent

Paranoid-grade, zero-`sorry`, zero-Mathlib Lean 4 formalization of:
1. **Ultrametric `p`-Adic Lifting-the-Exponent Lemma (LTE) over `ℤ`
   (`padic_lte_coprime_exp`, `padic_lte_odd_prime`, `padic_lte_two_mod_four`)**:
   - For every prime `p ≥ 2` and coprime exponent `p ∤ b` (`1 ≤ b`), whenever `x ^ b - y ^ b ≠ 0`,
     `p ∤ |y|`, and `p ∣ |x - y|`, `pVal p |x^b - y^b| = pVal p |x - y|`.
   - For every odd prime `p ≥ 3` and **all** exponents `b ≥ 1`, whenever `x ≠ y`, `p ∤ |y|`,
     and `p ∣ |x - y|`, `pVal p |x^b - y^b| = pVal p |x - y| + pVal p b`.
   - For `p = 2` and **all** exponents `b ≥ 1`, whenever `x ≠ y`, `2 ∤ |y|`, and `4 ∣ |x - y|`,
     `pVal 2 |x^b - y^b| = pVal 2 |x - y| + pVal 2 b`.
2. **Linear-in-`B⁻¹` Ultrametric `p`-Adic Power-Unit Lower Bound on `ratPlaceSystem`
   (`padic_unit_power_linear_lower_bound`)**:
   - For any odd prime `p` (`3 ≤ p.1`), non-trivial `1`-unit rational `x / y ≠ 1`
     (`p ∤ y`, `p ∣ |x - y|`), and exponent `1 ≤ b ≤ B`,
     `padicNormRat p ((x / y)^b - 1) ≥ padicNormRat p (x / y - 1) / B`!
3. **Multi-Logarithm Baker–Wüstholz Confluent Wronskian Frequency-Collision Descent
   (`baker_multilog_frequency_collision_of_jet_vanishing`,
   `baker_multilog_bounded_height_relation_of_jet_vanishing`)**:
   - Given `r` frequency slopes `β : Nat → Rat` evaluated on `{0, ..., B}^r` with jet multiplicity
     `T` per grid point (total Wronskian order `(B + 1)^r * T`), vanishing of a non-zero weighted
     auxiliary exponential polynomial jet forces two distinct grid codes `c₁ < c₂ < (B + 1)^r` to
     collide in frequency, producing a **non-trivial integer linear relation**
     `∑_{j < r} u_j * β_j = 0` of height `|u_j| ≤ B`.
4. **Paranoid Negative Control (`control_padic_lte_two_fails_mod_two`)**:
   - At `p = 2`, `x = 3`, `y = 1`, `b = 2`: `2 ∣ |3 - 1|`, `¬ (4 ∣ |3 - 1|)`, and
     `pVal 2 |3^2 - 1^2| = 3 ≠ pVal 2 |3 - 1| + pVal 2 2 = 2`.
-/

namespace DiophantineParanoid.Transcendental

open DiophantineParanoid.Core
open DiophantineParanoid.Cert

/-! ### 1. Homogeneous Geometric Quotient & Ultrametric `p`-Adic Lifting-the-Exponent (LTE) -/

/-- Homogeneous geometric sum `∑_{j=0}^{b-1} x^j y^{b - 1 - j}` over `Int`. -/
def geomSumInt (x y : Int) : Nat → Int
  | 0 => 0
  | k + 1 => x ^ k + y * geomSumInt x y k

/-- Exact algebraic factorization `(x - y) * geomSumInt x y b = x ^ b - y ^ b`. -/
theorem sub_mul_geomSumInt (x y : Int) :
    ∀ b : Nat, (x - y) * geomSumInt x y b = x ^ b - y ^ b
  | 0 => by simp [geomSumInt]
  | k + 1 => by
    unfold geomSumInt
    have ih := sub_mul_geomSumInt x y k
    have hx : x ^ (k + 1) = x ^ k * x := Int.pow_succ x k
    have hy : y ^ (k + 1) = y ^ k * y := Int.pow_succ y k
    rw [hx, hy]
    calc (x - y) * (x ^ k + y * geomSumInt x y k)
        = (x - y) * (x ^ k) + y * ((x - y) * geomSumInt x y k) := by
          generalize x ^ k = X; generalize geomSumInt x y k = G; grind
      _ = (x - y) * (x ^ k) + y * (x ^ k - y ^ k) := by rw [ih]
      _ = x ^ k * x - y ^ k * y := by
          generalize x ^ k = X; generalize y ^ k = Y; grind

/-- First-order Taylor remainder `R_m` satisfying `(y + d)^{m + 1} = y^{m + 1} + (m + 1) y^m d + d^2 R_m`. -/
def binomQuadRem (y d : Int) : Nat → Int
  | 0 => 0
  | m + 1 => ((m + 1 : Nat) : Int) * (y ^ m) + (y + d) * binomQuadRem y d m

/-- Quadratic binomial Taylor expansion over `ℤ` (zero binomial division):
`(y + d)^{m + 1} = y^{m + 1} + (m + 1) * y^m * d + (d * d) * binomQuadRem y d m`. -/
theorem pow_add_quad_expansion (y d : Int) :
    ∀ m : Nat,
      (y + d) ^ (m + 1) =
        y ^ (m + 1) + ((m + 1 : Nat) : Int) * (y ^ m) * d + (d * d) * binomQuadRem y d m
  | 0 => by
    simp only [binomQuadRem, Int.pow_zero, Int.pow_succ]
    grind
  | m + 1 => by
    have ih := pow_add_quad_expansion y d m
    have h1 : (y + d) ^ (m + 2) = (y + d) ^ (m + 1) * (y + d) := Int.pow_succ (y + d) (m + 1)
    have h2 : y ^ (m + 2) = (y ^ m * y) * y := by
      rw [← Int.pow_succ y m, ← Int.pow_succ y (m + 1)]
    have h3 : y ^ (m + 1) = y ^ m * y := Int.pow_succ y m
    have h4 : ((m + 2 : Nat) : Int) = ((m + 1 : Nat) : Int) + 1 := by omega
    have hrem_succ : binomQuadRem y d (m + 1) =
        ((m + 1 : Nat) : Int) * (y ^ m) + (y + d) * binomQuadRem y d m := rfl
    rw [h1, ih, h2, hrem_succ, h4, h3]
    generalize y ^ m = ym
    generalize ((m + 1 : Nat) : Int) = M
    generalize binomQuadRem y d m = R
    calc (ym * y + M * ym * d + d * d * R) * (y + d)
        = (ym * y) * y + (ym * y) * d + (M * ym * d) * y + (M * ym * d) * d + (d * d * R) * (y + d) := by
          simp only [Int.add_mul, Int.mul_add]; omega
      _ = ym * y * y + (M + 1) * (ym * y) * d + d * d * (M * ym + (y + d) * R) := by
          have h1 : (M * ym * d) * y = M * (ym * y) * d := by
            simp [Int.mul_comm, Int.mul_left_comm]
          have h2 : (ym * y) * d + M * (ym * y) * d = (M + 1) * (ym * y) * d := by
            generalize ym * y = Y1; grind
          have h3 : (M * ym * d) * d + (d * d * R) * (y + d) = d * d * (M * ym + (y + d) * R) := by
            have ha : (M * ym * d) * d = (d * d) * (M * ym) := by
              simp [Int.mul_comm, Int.mul_left_comm]
            have hb : (d * d * R) * (y + d) = (d * d) * ((y + d) * R) := by
              simp [Int.mul_comm, Int.mul_left_comm]
            rw [ha, hb, ← Int.mul_add]
          rw [h1]
          omega

/-- Congruence of `geomSumInt (y + d) y b` modulo `d`:
`∃ Q, geomSumInt (y + d) y b = (b : Int) * y^{b - 1} + d * Q` for `1 ≤ b`. -/
theorem geomSumInt_mod_diff (y d : Int) :
    ∀ b : Nat, 1 ≤ b →
      ∃ Q : Int, geomSumInt (y + d) y b = ((b : Nat) : Int) * (y ^ (b - 1)) + d * Q
  | 0, hb => by omega
  | 1, _ => ⟨0, by simp [geomSumInt]⟩
  | m + 2, _ => by
    rcases geomSumInt_mod_diff y d (m + 1) (by omega) with ⟨Q₁, hQ₁⟩
    let R : Int := binomQuadRem y d m
    have hR : (y + d) ^ (m + 1) =
        y ^ (m + 1) + ((m + 1 : Nat) : Int) * (y ^ m) * d + (d * d) * R :=
      pow_add_quad_expansion y d m
    unfold geomSumInt
    rw [hQ₁, hR]
    refine ⟨((m + 1 : Nat) : Int) * (y ^ m) + d * R + y * Q₁, ?_⟩
    have hy : y ^ (m + 1) = y ^ m * y := Int.pow_succ y m
    have hm : ((m + 2 : Nat) : Int) = ((m + 1 : Nat) : Int) + 1 := by omega
    have hsub1 : m + 2 - 1 = m + 1 := by omega
    have hsub2 : m + 1 - 1 = m := by omega
    rw [hsub1, hsub2, hy, hm]
    generalize y ^ m = ym
    generalize ((m + 1 : Nat) : Int) = M
    grind

/-- Elementary triangular step `(m + 3) * (m + 2) = (m + 2) * (m + 1) + 2 * (m + 2)`. -/
theorem bml_tri_step (m : Nat) :
    (m + 3) * (m + 2) = (m + 2) * (m + 1) + 2 * (m + 2) := by
  have heq : m + 3 = (m + 1) + 2 := by omega
  rw [heq, Nat.add_mul, Nat.mul_comm (m + 1) (m + 2)]

/-- Second-order expansion of `geomSumInt (y + d) y b` for `2 ≤ b`:
`2 * geomSumInt (y + d) y b = 2 * b * y^{b - 1} + b * (b - 1) * y^{b - 2} * d + 2 * d^2 * S`. -/
theorem two_mul_geomSumInt_quad_expansion (y d : Int) :
    ∀ b : Nat, 2 ≤ b →
      ∃ S : Int,
        2 * geomSumInt (y + d) y b =
          2 * ((b : Nat) : Int) * (y ^ (b - 1)) +
            ((b * (b - 1) : Nat) : Int) * (y ^ (b - 2)) * d +
            2 * (d * d) * S
  | 0, hb => by omega
  | 1, hb => by omega
  | 2, _ => by
    refine ⟨0, ?_⟩
    simp only [geomSumInt, Int.pow_zero, Int.pow_succ]
    grind
  | m + 3, _ => by
    rcases two_mul_geomSumInt_quad_expansion y d (m + 2) (by omega) with ⟨S₁, hS₁⟩
    have hR := pow_add_quad_expansion y d (m + 1)
    unfold geomSumInt
    refine ⟨binomQuadRem y d (m + 1) + y * S₁, ?_⟩
    have hmul : 2 * ((y + d) ^ (m + 2) + y * geomSumInt (y + d) y (m + 2)) =
        2 * (y + d) ^ (m + 2) + y * (2 * geomSumInt (y + d) y (m + 2)) := by
      generalize (y + d) ^ (m + 2) = A
      generalize geomSumInt (y + d) y (m + 2) = B
      grind
    rw [hmul, hS₁, hR]
    have hsub1 : m + 3 - 1 = m + 2 := by omega
    have hsub2 : m + 3 - 2 = m + 1 := by omega
    have hsub3 : m + 2 - 1 = m + 1 := by omega
    have hsub4 : m + 2 - 2 = m := by omega
    rw [hsub1, hsub2, hsub3, hsub4]
    have hy1 : y ^ (m + 2) = (y ^ m * y) * y := by
      rw [← Int.pow_succ y m, ← Int.pow_succ y (m + 1)]
    have hy2 : y ^ (m + 1) = y ^ m * y := Int.pow_succ y m
    have htri : (((m + 3) * (m + 2) : Nat) : Int) =
        (((m + 2) * (m + 1) : Nat) : Int) + 2 * ((m + 2 : Nat) : Int) := by
      rw [bml_tri_step m, Int.natCast_add, Int.natCast_mul]
      rfl
    have hm3 : ((m + 3 : Nat) : Int) = ((m + 2 : Nat) : Int) + 1 := by omega
    rw [htri, hm3, hy1, hy2]
    generalize y ^ m = ym
    generalize (((m + 2) * (m + 1) : Nat) : Int) = T2
    generalize ((m + 2 : Nat) : Int) = M2
    generalize binomQuadRem y d (m + 1) = R2
    grind

/-- Non-divisibility of a natural power `y^k` when `p` is prime and `p ∤ |y|`. -/
theorem not_dvd_pow_natAbs {p : Nat} {y : Int} (hp : IsPrimeNat p) (hy : ¬ (p ∣ y.natAbs)) :
    ∀ k : Nat, ¬ (p ∣ (y ^ k).natAbs)
  | 0 => by
    simp only [Int.pow_zero]
    intro hd
    have hle : p ≤ 1 := Nat.le_of_dvd (by decide) hd
    have := hp.two_le
    omega
  | k + 1 => by
    rw [Int.pow_succ, Int.natAbs_mul]
    intro hd
    cases hp.dvd_mul hd with
    | inl h1 => exact not_dvd_pow_natAbs hp hy k h1
    | inr h2 => exact hy h2

/-- Strict monotonicity `u < v → u ^ k < v ^ k` on `Nat` for `1 ≤ k`. -/
theorem bml_nat_pow_lt {u v : Nat} (huv : u < v) :
    ∀ k : Nat, 1 ≤ k → u ^ k < v ^ k
  | 0, hk => by omega
  | 1, _ => by simp [huv]
  | w + 2, _ => by
    have ih := bml_nat_pow_lt huv (w + 1) (by omega)
    rw [Nat.pow_succ u (w + 1), Nat.pow_succ v (w + 1)]
    have hv_pos : 0 < v := by omega
    have h1 : u ^ (w + 1) * u ≤ u ^ (w + 1) * v := Nat.mul_le_mul_left _ (by omega)
    have h2 : u ^ (w + 1) * v < v ^ (w + 1) * v := (Nat.mul_lt_mul_right hv_pos).mpr ih
    exact Nat.lt_of_le_of_lt h1 h2

/-- `(z ^ k).natAbs = (z.natAbs) ^ k` for all `z : Int` and `k : Nat`. -/
theorem bml_int_pow_natAbs (z : Int) :
    ∀ k : Nat, (z ^ k).natAbs = (z.natAbs) ^ k
  | 0 => by simp [Int.pow_zero, Nat.pow_zero]
  | r + 1 => by rw [Int.pow_succ, Nat.pow_succ, Int.natAbs_mul, bml_int_pow_natAbs z r]

/-- Under `p`-adic `1`-unit congruence hypotheses, `x ≠ y` forces `x ^ b - y ^ b ≠ 0` for all `b ≥ 1`. -/
theorem pow_sub_pow_ne_zero_of_p_congr
    {p b : Nat} {x y : Int} (hp : IsPrimeNat p) (hb : 1 ≤ b)
    (hxy : x ≠ y) (hy : ¬ (p ∣ y.natAbs))
    (hmod : (3 ≤ p ∧ p ∣ (x - y).natAbs) ∨ (p = 2 ∧ 4 ∣ (x - y).natAbs)) :
    x ^ b - y ^ b ≠ 0 := by
  intro h0
  have heq_pow : x ^ b = y ^ b := by omega
  have habs_pow_eq : (x.natAbs) ^ b = (y.natAbs) ^ b := by
    rw [← bml_int_pow_natAbs x b, ← bml_int_pow_natAbs y b, heq_pow]
  have habs_eq : x.natAbs = y.natAbs := by
    by_cases hlt : x.natAbs < y.natAbs
    · exfalso
      have := bml_nat_pow_lt hlt b hb
      omega
    · by_cases hgt : y.natAbs < x.natAbs
      · exfalso
        have := bml_nat_pow_lt hgt b hb
        omega
      · omega
  have hneg : x = -y := by omega
  subst hneg
  have hdiff : (-y - y).natAbs = 2 * y.natAbs := by
    have hs : -y - y = (-2 : Int) * y := by omega
    rw [hs, Int.natAbs_mul]
    rfl
  cases hmod with
  | inl hodd =>
    rcases hodd with ⟨hp3, hdvd⟩
    rw [hdiff] at hdvd
    cases hp.dvd_mul hdvd with
    | inl hp2 =>
      have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hp2
      omega
    | inr hpy => exact hy hpy
  | inr heven =>
    rcases heven with ⟨hp2_eq, hdvd4⟩
    rw [hdiff] at hdvd4
    rcases hdvd4 with ⟨k, hk⟩
    have h2y : 2 ∣ y.natAbs := ⟨k, by omega⟩
    rw [hp2_eq] at hy
    exact hy h2y

/-- **Coprime-Exponent Lifting-the-Exponent (`padic_lte_coprime_exp`)**:
For every prime `p ≥ 2`, `1 ≤ b` with `¬ (p ∣ b)`, `x ^ b - y ^ b ≠ 0`, `¬ (p ∣ y.natAbs)`, and
`p ∣ (x - y).natAbs`, `pVal p (x ^ b - y ^ b).natAbs = pVal p (x - y).natAbs`. -/
theorem padic_lte_coprime_exp
    {p b : Nat} {x y : Int} (hp : IsPrimeNat p) (hb : 1 ≤ b)
    (hpb : ¬ (p ∣ b)) (hnz : x ^ b - y ^ b ≠ 0)
    (hy : ¬ (p ∣ y.natAbs)) (hdvd : p ∣ (x - y).natAbs) :
    pVal p (x ^ b - y ^ b).natAbs = pVal p (x - y).natAbs := by
  let d : Int := x - y
  have hx_eq : x = y + d := by unfold d; omega
  have hfac := sub_mul_geomSumInt x y b
  have hfac_abs : (x ^ b - y ^ b).natAbs = (x - y).natAbs * (geomSumInt x y b).natAbs := by
    rw [← hfac, Int.natAbs_mul]
  have hprod_pos : 0 < (x ^ b - y ^ b).natAbs := Int.natAbs_pos.mpr hnz
  rw [hfac_abs] at hprod_pos ⊢
  have hd_pos : 0 < (x - y).natAbs := by
    cases h0 : (x - y).natAbs with
    | zero => rw [h0, Nat.zero_mul] at hprod_pos; omega
    | succ _ => omega
  have hg_pos : 0 < (geomSumInt x y b).natAbs := by
    cases h0 : (geomSumInt x y b).natAbs with
    | zero => rw [h0, Nat.mul_zero] at hprod_pos; omega
    | succ _ => omega
  rw [pVal_mul hp hd_pos hg_pos]
  have hg_ndvd : ¬ (p ∣ (geomSumInt x y b).natAbs) := by
    rw [hx_eq]
    rcases geomSumInt_mod_diff y d b hb with ⟨Q, hQ⟩
    intro hpg
    rw [← int_natCast_dvd_iff p] at hpg hdvd
    have hpdQ : ((p : Nat) : Int) ∣ d * Q := by
      rcases hdvd with ⟨u, hu⟩
      exact ⟨u * Q, by change d = _ at hu; rw [hu]; grind⟩
    have hsub : ((b : Nat) : Int) * (y ^ (b - 1)) = geomSumInt (y + d) y b - d * Q := by omega
    have hp_lhs : ((p : Nat) : Int) ∣ ((b : Nat) : Int) * (y ^ (b - 1)) := by
      rw [hsub]; exact Int.dvd_sub hpg hpdQ
    rw [int_natCast_dvd_iff p, Int.natAbs_mul] at hp_lhs
    have hb_abs : (((b : Nat) : Int)).natAbs = b := rfl
    rw [hb_abs] at hp_lhs
    cases hp.dvd_mul hp_lhs with
    | inl h1 => exact hpb h1
    | inr h2 => exact not_dvd_pow_natAbs hp hy (b - 1) h2
  rw [pVal_of_not_dvd hp.two_le hg_ndvd, Nat.add_zero]

/-- **Single Prime-Power Step (`b = p`) for Odd Primes `p ≥ 3` (`padic_lte_prime_step_odd`)**:
For any odd prime `p ≥ 3`, `x ≠ y`, `¬ (p ∣ y.natAbs)`, and `p ∣ (x - y).natAbs`,
`pVal p (x ^ p - y ^ p).natAbs = pVal p (x - y).natAbs + 1`. -/
theorem padic_lte_prime_step_odd
    {p : Nat} {x y : Int} (hp : IsPrimeNat p) (hp3 : 3 ≤ p)
    (hxy : x ≠ y) (hy : ¬ (p ∣ y.natAbs)) (hdvd : p ∣ (x - y).natAbs) :
    pVal p (x ^ p - y ^ p).natAbs = pVal p (x - y).natAbs + 1 := by
  have hnz : x ^ p - y ^ p ≠ 0 :=
    pow_sub_pow_ne_zero_of_p_congr hp (by omega) hxy hy (Or.inl ⟨hp3, hdvd⟩)
  let d : Int := x - y
  have hx_eq : x = y + d := by unfold d; omega
  have hfac := sub_mul_geomSumInt x y p
  have hfac_abs : (x ^ p - y ^ p).natAbs = (x - y).natAbs * (geomSumInt x y p).natAbs := by
    rw [← hfac, Int.natAbs_mul]
  have hprod_pos : 0 < (x ^ p - y ^ p).natAbs := Int.natAbs_pos.mpr hnz
  rw [hfac_abs] at hprod_pos ⊢
  have hd_pos : 0 < (x - y).natAbs := Int.natAbs_pos.mpr (by omega)
  have hg_pos : 0 < (geomSumInt x y p).natAbs := by
    cases h0 : (geomSumInt x y p).natAbs with
    | zero => rw [h0, Nat.mul_zero] at hprod_pos; omega
    | succ _ => omega
  rw [pVal_mul hp hd_pos hg_pos]
  rcases two_mul_geomSumInt_quad_expansion y d p (by omega) with ⟨S, hS⟩
  have hp_not_2 : ¬ (p ∣ 2) := by
    intro hd2
    have hle := Nat.le_of_dvd (by decide) hd2
    omega
  have hp_odd : 2 ∣ (p - 1) := by
    have hnot2p : ¬ (2 ∣ p) := by
      intro h2p
      cases hp.2 2 h2p with
      | inl h1 => omega
      | inr h2 => omega
    exact ⟨(p - 1) / 2, by omega⟩
  rcases hp_odd with ⟨half_p, hhalf_p⟩
  have hd_int_dvd : ((p : Nat) : Int) ∣ d := (int_natCast_dvd_iff p d).mpr hdvd
  rcases hd_int_dvd with ⟨d', hd'⟩
  have h2G_mod_p2 :
      ∃ T : Int, 2 * geomSumInt (y + d) y p =
        2 * ((p : Nat) : Int) * (y ^ (p - 1)) + (((p * p : Nat) : Int)) * T := by
    rw [hS, hd']
    have hpp1 : ((p * (p - 1) : Nat) : Int) = ((p : Nat) : Int) * ((2 * half_p : Nat) : Int) := by
      rw [← Int.natCast_mul, ← hhalf_p]
    rw [hpp1, Int.natCast_mul, Int.natCast_mul]
    refine ⟨2 * (half_p : Int) * (y ^ (p - 2)) * d' + 2 * (d' * d') * S, ?_⟩
    generalize y ^ (p - 1) = Y1
    generalize y ^ (p - 2) = Y2
    generalize ((p : Nat) : Int) = P
    generalize (half_p : Int) = H
    grind
  rcases h2G_mod_p2 with ⟨T, hT⟩
  have hp_dvd_G : p ∣ (geomSumInt x y p).natAbs := by
    have hp_dvd_2G : ((p : Nat) : Int) ∣ 2 * geomSumInt (y + d) y p := by
      rw [hT, Int.natCast_mul]
      refine ⟨2 * (y ^ (p - 1)) + ((p : Nat) : Int) * T, ?_⟩
      generalize y ^ (p - 1) = Y1
      generalize ((p : Nat) : Int) = P
      grind
    rw [← hx_eq, int_natCast_dvd_iff p, Int.natAbs_mul] at hp_dvd_2G
    have h2abs : ((2 : Int)).natAbs = 2 := rfl
    rw [h2abs] at hp_dvd_2G
    cases hp.dvd_mul hp_dvd_2G with
    | inl hp2 => exact absurd hp2 hp_not_2
    | inr hpG => exact hpG
  have hp2_ndvd_G : ¬ (p * p ∣ (geomSumInt x y p).natAbs) := by
    intro hp2G
    rw [← int_natCast_dvd_iff (p * p)] at hp2G
    have hp2_2G : (((p * p : Nat) : Int)) ∣ 2 * geomSumInt (y + d) y p := by
      rw [← hx_eq]
      rcases hp2G with ⟨w, hw⟩
      exact ⟨2 * w, by rw [hw]; grind⟩
    have hsub : 2 * ((p : Nat) : Int) * (y ^ (p - 1)) =
        2 * geomSumInt (y + d) y p - (((p * p : Nat) : Int)) * T := by omega
    have hp2_term : (((p * p : Nat) : Int)) ∣ 2 * ((p : Nat) : Int) * (y ^ (p - 1)) := by
      rw [hsub]; exact Int.dvd_sub hp2_2G (Int.dvd_mul_right _ T)
    rcases hp2_term with ⟨U, hU⟩
    rw [Int.natCast_mul] at hU
    have hp_ine : ((p : Nat) : Int) ≠ 0 := by have := hp.pos; omega
    have hcancel_p : 2 * (y ^ (p - 1)) = ((p : Nat) : Int) * U := by
      apply Int.eq_of_mul_eq_mul_left hp_ine
      have hcomm1 : ((p : Nat) : Int) * (2 * (y ^ (p - 1))) =
          2 * ((p : Nat) : Int) * (y ^ (p - 1)) := by
        generalize y ^ (p - 1) = Y1
        generalize ((p : Nat) : Int) = P
        grind
      have hcomm2 : (((p : Nat) : Int) * ((p : Nat) : Int)) * U =
          ((p : Nat) : Int) * (((p : Nat) : Int) * U) := Int.mul_assoc _ _ _
      rw [hcomm1, hU, hcomm2]
    have hp_dvd_2y : p ∣ (2 * (y ^ (p - 1))).natAbs :=
      (int_natCast_dvd_iff p _).mp ⟨U, hcancel_p⟩
    rw [Int.natAbs_mul] at hp_dvd_2y
    have h2abs : ((2 : Int)).natAbs = 2 := rfl
    rw [h2abs] at hp_dvd_2y
    cases hp.dvd_mul hp_dvd_2y with
    | inl hp2 => exact hp_not_2 hp2
    | inr hpy => exact not_dvd_pow_natAbs hp hy (p - 1) hpy
  have hv_ge1 : 1 ≤ pVal p (geomSumInt x y p).natAbs := by
    have hv := pVal_le_of_dvd hp hg_pos hp_dvd_G
    rw [pVal_self hp] at hv
    exact hv
  have hv_lt2 : ¬ (2 ≤ pVal p (geomSumInt x y p).natAbs) := by
    intro hv2
    apply hp2_ndvd_G
    have hd_pp : pPartNat p (geomSumInt x y p).natAbs ∣ (geomSumInt x y p).natAbs :=
      pPartNat_dvd p hg_pos
    rw [pPartNat_eq_pow_pVal] at hd_pp
    have hp2_dvd_pv : p * p ∣ p ^ pVal p (geomSumInt x y p).natAbs := by
      refine ⟨p ^ (pVal p (geomSumInt x y p).natAbs - 2), ?_⟩
      have he : 2 + (pVal p (geomSumInt x y p).natAbs - 2) = pVal p (geomSumInt x y p).natAbs := by
        omega
      have hp2 : p * p = p ^ 2 := by simp [Nat.pow_succ]
      rw [hp2, ← Nat.pow_add, he]
    exact Nat.dvd_trans hp2_dvd_pv hd_pp
  have hv_eq1 : pVal p (geomSumInt x y p).natAbs = 1 := by omega
  rw [hv_eq1]

/-- Integer power-of-power law `z ^ (u * v) = (z ^ u) ^ v`. -/
theorem bml_int_pow_mul (z : Int) (u : Nat) :
    ∀ v : Nat, z ^ (u * v) = (z ^ u) ^ v
  | 0 => by simp [Int.pow_zero]
  | r + 1 => by
    have hadd : ∀ (w : Int) (a c : Nat), w ^ (a + c) = w ^ a * w ^ c := by
      intro w a c; induction c with
      | zero => simp [Int.pow_zero]
      | succ t iht => rw [Nat.add_succ, Int.pow_succ, Int.pow_succ, iht, Int.mul_assoc]
    rw [Nat.mul_succ, hadd z (u * r) u, bml_int_pow_mul z u r, Int.pow_succ]

/-- **Full Odd-Prime Lifting-the-Exponent Theorem (`padic_lte_odd_prime`)**:
For every odd prime `p ≥ 3`, every `x, y : Int` with `x ≠ y`, `¬ (p ∣ y.natAbs)`, and
`p ∣ (x - y).natAbs`, and every exponent `b ≥ 1`:
`pVal p (x ^ b - y ^ b).natAbs = pVal p (x - y).natAbs + pVal p b`. -/
theorem padic_lte_odd_prime
    {p : Nat} (hp : IsPrimeNat p) (hp3 : 3 ≤ p) :
    ∀ (b : Nat), 1 ≤ b → ∀ (x y : Int),
      x ≠ y → ¬ (p ∣ y.natAbs) → p ∣ (x - y).natAbs →
      pVal p (x ^ b - y ^ b).natAbs = pVal p (x - y).natAbs + pVal p b := by
  intro b
  induction b using Nat.strongRecOn with
  | ind m ih =>
    intro hm1 x y hxy hy hdvd
    by_cases hpm : p ∣ m
    · rcases hpm with ⟨m', rfl⟩
      have hm'_pos : 1 ≤ m' := by cases m' <;> simp_all
      have hm'_lt : m' < p * m' := by
        calc m' = 1 * m' := (Nat.one_mul m').symm
          _ < p * m' := (Nat.mul_lt_mul_right (by omega)).mpr (by omega)
      have hxp_ne_yp : x ^ p ≠ y ^ p := by
        have hnz := pow_sub_pow_ne_zero_of_p_congr hp (show 1 ≤ p by omega) hxy hy (Or.inl ⟨hp3, hdvd⟩)
        intro heq; apply hnz; rw [heq]; omega
      have hyp_ndvd : ¬ (p ∣ (y ^ p).natAbs) := not_dvd_pow_natAbs hp hy p
      have hp_dvd_xp_sub : p ∣ (x ^ p - y ^ p).natAbs := by
        have hfac := sub_mul_geomSumInt x y p
        have habs : (x ^ p - y ^ p).natAbs = (x - y).natAbs * (geomSumInt x y p).natAbs := by
          rw [← hfac, Int.natAbs_mul]
        rw [habs]
        exact Nat.dvd_mul_right_of_dvd hdvd _
      rw [bml_int_pow_mul x p m', bml_int_pow_mul y p m',
          ih m' hm'_lt hm'_pos (x ^ p) (y ^ p) hxp_ne_yp hyp_ndvd hp_dvd_xp_sub,
          padic_lte_prime_step_odd hp hp3 hxy hy hdvd,
          pVal_mul hp hp.pos (by omega), pVal_self hp]
      omega
    · have hnz := pow_sub_pow_ne_zero_of_p_congr hp hm1 hxy hy (Or.inl ⟨hp3, hdvd⟩)
      rw [padic_lte_coprime_exp hp hm1 hpm hnz hy hdvd,
          pVal_of_not_dvd hp.two_le hpm, Nat.add_zero]

/-- Primality of `2` (`isPrimeNat_two`). -/
theorem isPrimeNat_two : IsPrimeNat 2 := by decide

/-- **Full `2`-Adic `mod 4` Lifting-the-Exponent Theorem (`padic_lte_two_mod_four`)**:
For every `b ≥ 1` and odd integers `x ≠ y` (`¬ (2 ∣ y.natAbs)`) satisfying `4 ∣ (x - y).natAbs`:
`pVal 2 (x ^ b - y ^ b).natAbs = pVal 2 (x - y).natAbs + pVal 2 b`. -/
theorem padic_lte_two_mod_four :
    ∀ (b : Nat), 1 ≤ b → ∀ (x y : Int),
      x ≠ y → ¬ (2 ∣ y.natAbs) → 4 ∣ (x - y).natAbs →
      pVal 2 (x ^ b - y ^ b).natAbs = pVal 2 (x - y).natAbs + pVal 2 b := by
  intro b
  induction b using Nat.strongRecOn with
  | ind m ih =>
    intro hm1 x y hxy hy hdvd4
    have hp2 : IsPrimeNat 2 := isPrimeNat_two
    have hdvd2 : 2 ∣ (x - y).natAbs := by rcases hdvd4 with ⟨k, hk⟩; exact ⟨2 * k, by omega⟩
    by_cases h2m : 2 ∣ m
    · rcases h2m with ⟨m', rfl⟩
      have hm'_pos : 1 ≤ m' := by cases m' <;> simp_all
      have hm'_lt : m' < 2 * m' := by omega
      have hsq_eq : x ^ 2 - y ^ 2 = (x - y) * (x + y) := by
        simp only [Int.pow_succ, Int.pow_zero]; grind
      have hx2_ne : x ^ 2 ≠ y ^ 2 := by
        have hnz := pow_sub_pow_ne_zero_of_p_congr hp2 (by decide : 1 ≤ 2) hxy hy (Or.inr ⟨rfl, hdvd4⟩)
        intro heq; apply hnz; rw [heq]; omega
      have hd_pos : 0 < (x - y).natAbs := Int.natAbs_pos.mpr (by omega)
      have hsum_nz : x + y ≠ 0 := by
        intro hs0
        have hsq0 : x ^ 2 - y ^ 2 = 0 := by rw [hsq_eq, hs0]; simp
        apply hx2_ne; omega
      have hs_pos : 0 < (x + y).natAbs := Int.natAbs_pos.mpr hsum_nz
      have h2_dvd_sum : 2 ∣ (x + y).natAbs := by
        rcases (int_natCast_dvd_iff 4 (x - y)).mpr hdvd4 with ⟨k, hk⟩
        have hsum : x + y = ((2 : Nat) : Int) * (y + 2 * k) := by omega
        exact (int_natCast_dvd_iff 2 (x + y)).mp ⟨y + 2 * k, hsum⟩
      have h4_ndvd_sum : ¬ (4 ∣ (x + y).natAbs) := by
        intro h4s
        rcases (int_natCast_dvd_iff 4 (x + y)).mpr h4s with ⟨u, hu⟩
        rcases (int_natCast_dvd_iff 4 (x - y)).mpr hdvd4 with ⟨v, hv⟩
        have hy_even : (2 : Int) ∣ y := ⟨2 * (u - v), by omega⟩
        exact hy ((int_natCast_dvd_iff 2 y).mp hy_even)
      have hv_sum_ge1 : 1 ≤ pVal 2 (x + y).natAbs := by
        have hv := pVal_le_of_dvd hp2 hs_pos h2_dvd_sum
        rw [pVal_self hp2] at hv; exact hv
      have hv_sum_lt2 : ¬ (2 ≤ pVal 2 (x + y).natAbs) := by
        intro hv2
        apply h4_ndvd_sum
        have hd_pp := pPartNat_dvd 2 hs_pos
        rw [pPartNat_eq_pow_pVal] at hd_pp
        have h4_dvd_pv : 4 ∣ 2 ^ pVal 2 (x + y).natAbs := by
          refine ⟨2 ^ (pVal 2 (x + y).natAbs - 2), ?_⟩
          have he : 2 + (pVal 2 (x + y).natAbs - 2) = pVal 2 (x + y).natAbs := by omega
          have h4 : 4 = 2 ^ 2 := rfl
          rw [h4, ← Nat.pow_add, he]
        exact Nat.dvd_trans h4_dvd_pv hd_pp
      have hv_sum_eq1 : pVal 2 (x + y).natAbs = 1 := by omega
      have hstep2 : pVal 2 (x ^ 2 - y ^ 2).natAbs = pVal 2 (x - y).natAbs + 1 := by
        rw [hsq_eq, Int.natAbs_mul, pVal_mul hp2 hd_pos hs_pos, hv_sum_eq1]
      have h4_dvd_sq : 4 ∣ (x ^ 2 - y ^ 2).natAbs := by
        rw [hsq_eq, Int.natAbs_mul]
        exact Nat.dvd_mul_right_of_dvd hdvd4 _
      have hy2_odd : ¬ (2 ∣ (y ^ 2).natAbs) := not_dvd_pow_natAbs hp2 hy 2
      rw [bml_int_pow_mul x 2 m', bml_int_pow_mul y 2 m',
          ih m' hm'_lt hm'_pos (x ^ 2) (y ^ 2) hx2_ne hy2_odd h4_dvd_sq,
          hstep2, pVal_mul hp2 (by decide) (by omega), pVal_self hp2]
      omega
    · have hnz := pow_sub_pow_ne_zero_of_p_congr hp2 hm1 hxy hy (Or.inr ⟨rfl, hdvd4⟩)
      rw [padic_lte_coprime_exp hp2 hm1 h2m hnz hy hdvd2,
          pVal_of_not_dvd (by decide) h2m, Nat.add_zero]

/-! ### 2. Linear-in-`B⁻¹` Ultrametric `p`-Adic Power-Unit Lower Bound on `ratPlaceSystem` -/

/-- Cast of `(x : Int) ^ b` to `Rat` equals `ratPow (x : Rat) b`. -/
theorem intCast_pow_eq_ratPow (x : Int) :
    ∀ b : Nat, (((x ^ b : Int) : Rat)) = ratPow (x : Rat) b
  | 0 => by simp [Int.pow_zero, ratPow_zero]
  | k + 1 => by
    rw [Int.pow_succ, Rat.intCast_mul, intCast_pow_eq_ratPow x k, ratPow_succ]
    grind

/-- Unreduced fraction invariance of `padicNormRat` (`padicNormRat p (a / d) = pPartNat p d / pPartNat p |a|`). -/
theorem padicNormRat_divInt (p : PrimeNat) {a : Int} {d : Nat} (ha : a ≠ 0) (hd : 0 < d) :
    padicNormRat p ((a : Rat) / ((d : Nat) : Rat)) =
      ((pPartNat p.1 d : Nat) : Rat) / ((pPartNat p.1 a.natAbs : Nat) : Rat) := by
  let r : Rat := (a : Rat) / ((d : Nat) : Rat)
  have hd_rpos : (0 : Rat) < ((d : Nat) : Rat) := rat_natCast_pos hd
  have hr_nz : r ≠ 0 := by
    unfold r
    rw [Rat.div_def]
    intro h0
    have ha_rnz : (a : Rat) ≠ 0 := fun ha0 => ha (Rat.intCast_eq_zero_iff.mp ha0)
    have hd_inv_pos : (0 : Rat) < (((d : Nat) : Rat))⁻¹ := rat_inv_pos hd_rpos
    have hp := rat_mul_pos (ratAbs_pos_of_ne_zero ha_rnz) hd_inv_pos
    have hd_inv_nn : (0 : Rat) ≤ (((d : Nat) : Rat))⁻¹ := by grind
    have habs : ratAbs ((a : Rat) * (((d : Nat) : Rat))⁻¹) =
        ratAbs (a : Rat) * (((d : Nat) : Rat))⁻¹ := by
      rw [ratAbs_mul, ratAbs_of_nonneg hd_inv_nn]
    rw [← habs, h0] at hp
    have ha0 : ratAbs 0 = 0 := by unfold ratAbs; split <;> grind
    rw [ha0] at hp; grind
  unfold padicNormRat
  change (if r = 0 then 0 else ((pPartNat p.1 r.den : Nat) : Rat) /
      ((pPartNat p.1 r.num.natAbs : Nat) : Rat)) = _
  simp only [hr_nz, ↓reduceIte]
  have hr_rep : r = (r.num : Rat) / ((r.den : Nat) : Rat) := rat_eq_num_div_den r
  have hrden_pos : 0 < r.den := Nat.pos_of_ne_zero r.den_nz
  have hrden_rpos : (0 : Rat) < ((r.den : Nat) : Rat) := rat_natCast_pos hrden_pos
  have hcross_rat : (r.num : Rat) * ((d : Nat) : Rat) = (a : Rat) * ((r.den : Nat) : Rat) := by
    have heq : (r.num : Rat) / ((r.den : Nat) : Rat) = (a : Rat) / ((d : Nat) : Rat) := hr_rep.symm
    have hc1 := Rat.mul_inv_cancel ((r.den : Nat) : Rat) (rat_ne_zero_of_pos hrden_rpos)
    have hc2 := Rat.mul_inv_cancel ((d : Nat) : Rat) (rat_ne_zero_of_pos hd_rpos)
    have hm := congrArg (fun z : Rat => z * (((r.den : Nat) : Rat) * ((d : Nat) : Rat))) heq
    simp only [Rat.div_def] at hm
    have hlhs : ((r.num : Rat) * (((r.den : Nat) : Rat))⁻¹) *
        (((r.den : Nat) : Rat) * ((d : Nat) : Rat)) =
        (r.num : Rat) * ((d : Nat) : Rat) := by
      have hc1' : (((r.den : Nat) : Rat))⁻¹ * ((r.den : Nat) : Rat) = 1 := by rw [← hc1]; grind
      calc ((r.num : Rat) * (((r.den : Nat) : Rat))⁻¹) *
            (((r.den : Nat) : Rat) * ((d : Nat) : Rat))
          = (r.num : Rat) * ((((r.den : Nat) : Rat))⁻¹ * ((r.den : Nat) : Rat)) *
              ((d : Nat) : Rat) := by grind
        _ = (r.num : Rat) * ((d : Nat) : Rat) := by rw [hc1']; grind
    have hrhs : ((a : Rat) * (((d : Nat) : Rat))⁻¹) *
        (((r.den : Nat) : Rat) * ((d : Nat) : Rat)) =
        (a : Rat) * ((r.den : Nat) : Rat) := by
      have hc2' : (((d : Nat) : Rat))⁻¹ * ((d : Nat) : Rat) = 1 := by rw [← hc2]; grind
      calc ((a : Rat) * (((d : Nat) : Rat))⁻¹) *
            (((r.den : Nat) : Rat) * ((d : Nat) : Rat))
          = (a : Rat) * ((((d : Nat) : Rat))⁻¹ * ((d : Nat) : Rat)) *
              ((r.den : Nat) : Rat) := by grind
        _ = (a : Rat) * ((r.den : Nat) : Rat) := by rw [hc2']; grind
    rw [hlhs, hrhs] at hm
    exact hm
  have hcross_int : r.num * (d : Int) = a * (r.den : Int) := by
    have hc : (((r.num * (d : Int) : Int)) : Rat) = (((a * (r.den : Int) : Int)) : Rat) := by
      rw [Rat.intCast_mul, Rat.intCast_mul]
      exact hcross_rat
    have hdiff0 : (((r.num * (d : Int) - a * (r.den : Int) : Int)) : Rat) = 0 := by
      rw [Rat.intCast_sub, hc]; grind
    have hz := Rat.intCast_eq_zero_iff.mp hdiff0
    omega
  have hcross_nat : r.num.natAbs * d = a.natAbs * r.den := by
    have h1 := congrArg Int.natAbs hcross_int
    rw [Int.natAbs_mul, Int.natAbs_mul] at h1
    exact h1
  have hrnum_pos : 0 < r.num.natAbs := Int.natAbs_pos.mpr (rat_num_ne_zero hr_nz)
  have ha_pos : 0 < a.natAbs := Int.natAbs_pos.mpr ha
  have hpp_cross :
      pPartNat p.1 r.num.natAbs * pPartNat p.1 d = pPartNat p.1 a.natAbs * pPartNat p.1 r.den := by
    rw [← pPartNat_mul p.2 hrnum_pos hd, ← pPartNat_mul p.2 ha_pos hrden_pos, hcross_nat]
  have hpp_rnum_pos : (0 : Rat) < ((pPartNat p.1 r.num.natAbs : Nat) : Rat) :=
    rat_natCast_pos (pPartNat_pos p.1 r.num.natAbs)
  have hpp_a_pos : (0 : Rat) < ((pPartNat p.1 a.natAbs : Nat) : Rat) :=
    rat_natCast_pos (pPartNat_pos p.1 a.natAbs)
  have hc1 := Rat.mul_inv_cancel ((pPartNat p.1 r.num.natAbs : Nat) : Rat)
    (rat_ne_zero_of_pos hpp_rnum_pos)
  have hc2 := Rat.mul_inv_cancel ((pPartNat p.1 a.natAbs : Nat) : Rat)
    (rat_ne_zero_of_pos hpp_a_pos)
  have hpp_rat :
      ((pPartNat p.1 r.den : Nat) : Rat) * ((pPartNat p.1 a.natAbs : Nat) : Rat) =
      ((pPartNat p.1 d : Nat) : Rat) * ((pPartNat p.1 r.num.natAbs : Nat) : Rat) := by
    have hc := congrArg (fun n : Nat => (n : Rat)) hpp_cross.symm
    rw [Rat.natCast_mul, Rat.natCast_mul] at hc
    grind
  simp only [Rat.div_def]
  apply rat_eq_of_mul_eq_mul_right (rat_mul_pos hpp_rnum_pos hpp_a_pos)
  calc (((pPartNat p.1 r.den : Nat) : Rat) * (((pPartNat p.1 r.num.natAbs : Nat) : Rat))⁻¹) *
        (((pPartNat p.1 r.num.natAbs : Nat) : Rat) * ((pPartNat p.1 a.natAbs : Nat) : Rat))
      = (((pPartNat p.1 r.den : Nat) : Rat) * ((pPartNat p.1 a.natAbs : Nat) : Rat)) *
          ((((pPartNat p.1 r.num.natAbs : Nat) : Rat))⁻¹ * ((pPartNat p.1 r.num.natAbs : Nat) : Rat)) := by grind
    _ = ((pPartNat p.1 r.den : Nat) : Rat) * ((pPartNat p.1 a.natAbs : Nat) : Rat) := by
        have hc1' : (((pPartNat p.1 r.num.natAbs : Nat) : Rat))⁻¹ *
            ((pPartNat p.1 r.num.natAbs : Nat) : Rat) = 1 := by rw [← hc1]; grind
        rw [hc1']; grind
    _ = ((pPartNat p.1 d : Nat) : Rat) * ((pPartNat p.1 r.num.natAbs : Nat) : Rat) := hpp_rat
    _ = (((pPartNat p.1 d : Nat) : Rat) * (((pPartNat p.1 a.natAbs : Nat) : Rat))⁻¹) *
          (((pPartNat p.1 r.num.natAbs : Nat) : Rat) * ((pPartNat p.1 a.natAbs : Nat) : Rat)) := by
        have hc2' : (((pPartNat p.1 a.natAbs : Nat) : Rat))⁻¹ *
            ((pPartNat p.1 a.natAbs : Nat) : Rat) = 1 := by rw [← hc2]; grind
        calc ((pPartNat p.1 d : Nat) : Rat) * ((pPartNat p.1 r.num.natAbs : Nat) : Rat)
            = (((pPartNat p.1 d : Nat) : Rat) * ((pPartNat p.1 r.num.natAbs : Nat) : Rat)) *
                ((((pPartNat p.1 a.natAbs : Nat) : Rat))⁻¹ * ((pPartNat p.1 a.natAbs : Nat) : Rat)) := by
                rw [hc2']; grind
          _ = (((pPartNat p.1 d : Nat) : Rat) * (((pPartNat p.1 a.natAbs : Nat) : Rat))⁻¹) *
                (((pPartNat p.1 r.num.natAbs : Nat) : Rat) * ((pPartNat p.1 a.natAbs : Nat) : Rat)) := by grind

/-- **Linear-in-`B⁻¹` Ultrametric `p`-Adic Power-Unit Lower Bound
(`padic_unit_power_linear_lower_bound`)**:
Let `p` be an odd prime (`3 ≤ p.1`), and let `x : Int`, `y : Nat` (`1 ≤ y`, `x ≠ (y : Int)`)
satisfy `¬ (p.1 ∣ y)` and `p.1 ∣ (x - (y : Int)).natAbs`.
Then for every exponent `b` with `1 ≤ b ≤ B`:
`padicNormRat p ((x / y) - 1) / B ≤ padicNormRat p (ratPow (x / y) b - 1)`. -/
theorem padic_unit_power_linear_lower_bound
    (p : PrimeNat) (hp3 : 3 ≤ p.1)
    (x : Int) (y b B : Nat)
    (hy1 : 1 ≤ y) (hxy : x ≠ (y : Int))
    (hy_ndvd : ¬ (p.1 ∣ y)) (hdvd : p.1 ∣ (x - (y : Int)).natAbs)
    (hb1 : 1 ≤ b) (hbB : b ≤ B) :
    padicNormRat p ((x : Rat) / ((y : Nat) : Rat) - 1) / ((B : Nat) : Rat) ≤
      padicNormRat p (ratPow ((x : Rat) / ((y : Nat) : Rat)) b - 1) := by
  have hy_abs : ((y : Int)).natAbs = y := rfl
  have hy_ndvd' : ¬ (p.1 ∣ ((y : Int)).natAbs) := by rw [hy_abs]; exact hy_ndvd
  have hnz_b : x ^ b - (y : Int) ^ b ≠ 0 :=
    pow_sub_pow_ne_zero_of_p_congr p.2 hb1 hxy hy_ndvd' (Or.inl ⟨hp3, hdvd⟩)
  have hnz_1 : x - (y : Int) ≠ 0 := by omega
  have hlte := padic_lte_odd_prime p.2 hp3 b hb1 x (y : Int) hxy hy_ndvd' hdvd
  have hy_rpos : (0 : Rat) < ((y : Nat) : Rat) := rat_natCast_pos hy1
  have hcy := Rat.inv_mul_cancel ((y : Nat) : Rat) (rat_ne_zero_of_pos hy_rpos)
  have hsub1 : (x : Rat) / ((y : Nat) : Rat) - 1 = ((x - (y : Int) : Int) : Rat) / ((y : Nat) : Rat) := by
    rw [Rat.intCast_sub]
    have hyc : (((y : Int) : Rat)) = ((y : Nat) : Rat) := rfl
    rw [hyc]
    simp only [Rat.div_def]
    have hc' : ((y : Nat) : Rat) * (((y : Nat) : Rat))⁻¹ = 1 := by rw [← hcy]; grind
    calc (x : Rat) * (((y : Nat) : Rat))⁻¹ - 1
        = (x : Rat) * (((y : Nat) : Rat))⁻¹ - ((y : Nat) : Rat) * (((y : Nat) : Rat))⁻¹ := by
          rw [hc']
      _ = ((x : Rat) - ((y : Nat) : Rat)) * (((y : Nat) : Rat))⁻¹ := by grind
  have hpow_div : ∀ k : Nat,
      ratPow ((x : Rat) / ((y : Nat) : Rat)) k =
        (((x ^ k : Int) : Rat)) / (((y ^ k : Nat) : Rat)) := by
    intro k; induction k with
    | zero =>
      simp only [ratPow_zero, Int.pow_zero, Nat.pow_zero, Rat.div_def]
      have h1 : ((1 : Nat) : Rat) = 1 := rfl
      have h1i : ((1 : Int) : Rat) = 1 := rfl
      rw [h1, h1i]
      have hc := Rat.mul_inv_cancel (1 : Rat) (by decide)
      grind
    | succ r ihr =>
      rw [ratPow_succ, ihr, Int.pow_succ, Nat.pow_succ, Rat.intCast_mul, Rat.natCast_mul]
      simp only [Rat.div_def]
      have hyr_pos : (0 : Rat) < ((y ^ r : Nat) : Rat) := rat_natCast_pos (Nat.pow_pos (by omega))
      have hinv_mul : (((y ^ r : Nat) : Rat) * ((y : Nat) : Rat))⁻¹ =
          (((y ^ r : Nat) : Rat))⁻¹ * (((y : Nat) : Rat))⁻¹ := by
        have hprod_pos := rat_mul_pos hyr_pos hy_rpos
        apply rat_eq_of_mul_eq_mul_left hprod_pos
        have hc_prod := Rat.mul_inv_cancel (((y ^ r : Nat) : Rat) * ((y : Nat) : Rat))
          (rat_ne_zero_of_pos hprod_pos)
        have hc_r := Rat.mul_inv_cancel ((y ^ r : Nat) : Rat) (rat_ne_zero_of_pos hyr_pos)
        have hc_1 := Rat.mul_inv_cancel ((y : Nat) : Rat) (rat_ne_zero_of_pos hy_rpos)
        calc (((y ^ r : Nat) : Rat) * ((y : Nat) : Rat)) *
              (((y ^ r : Nat) : Rat) * ((y : Nat) : Rat))⁻¹
            = 1 := hc_prod
          _ = (((y ^ r : Nat) : Rat) * (((y ^ r : Nat) : Rat))⁻¹) *
                (((y : Nat) : Rat) * (((y : Nat) : Rat))⁻¹) := by rw [hc_r, hc_1]; grind
          _ = (((y ^ r : Nat) : Rat) * ((y : Nat) : Rat)) *
                ((((y ^ r : Nat) : Rat))⁻¹ * (((y : Nat) : Rat))⁻¹) := by
              generalize (((y ^ r : Nat) : Rat))⁻¹ = Ai
              generalize (((y : Nat) : Rat))⁻¹ = Bi
              generalize ((y ^ r : Nat) : Rat) = A
              generalize ((y : Nat) : Rat) = B
              grind
      rw [hinv_mul]
      grind
  have hyb_pos : 0 < y ^ b := Nat.pow_pos (by omega)
  have hyb_rpos : (0 : Rat) < ((y ^ b : Nat) : Rat) := rat_natCast_pos hyb_pos
  have hcyb := Rat.mul_inv_cancel ((y ^ b : Nat) : Rat) (rat_ne_zero_of_pos hyb_rpos)
  have hsub_b :
      ratPow ((x : Rat) / ((y : Nat) : Rat)) b - 1 =
        (((x ^ b - (y : Int) ^ b : Int) : Rat)) / (((y ^ b : Nat) : Rat)) := by
    rw [hpow_div b, Rat.intCast_sub]
    have hybc : ((((y : Int) ^ b : Int) : Rat)) = ((y ^ b : Nat) : Rat) := by
      rw [intCast_pow_eq_ratPow (y : Int) b, natCast_pow_eq_ratPow y b]
      rfl
    rw [hybc]
    simp only [Rat.div_def]
    calc (((x ^ b : Int) : Rat)) * (((y ^ b : Nat) : Rat))⁻¹ - 1
        = (((x ^ b : Int) : Rat)) * (((y ^ b : Nat) : Rat))⁻¹ -
            ((y ^ b : Nat) : Rat) * (((y ^ b : Nat) : Rat))⁻¹ := by rw [hcyb]
      _ = ((((x ^ b : Int) : Rat)) - ((y ^ b : Nat) : Rat)) * (((y ^ b : Nat) : Rat))⁻¹ := by grind
  rw [hsub1, hsub_b,
      padicNormRat_divInt p hnz_1 (by omega),
      padicNormRat_divInt p hnz_b hyb_pos]
  have hpp_y : pPartNat p.1 y = 1 := pPartNat_of_not_dvd hy_ndvd
  have hyb_ndvd : ¬ (p.1 ∣ y ^ b) := by
    have h := not_dvd_pow_natAbs p.2 hy_ndvd' b
    rw [bml_int_pow_natAbs (y : Int) b, hy_abs] at h
    exact h
  have hpp_yb : pPartNat p.1 (y ^ b) = 1 := pPartNat_of_not_dvd hyb_ndvd
  rw [hpp_y, hpp_yb, pPartNat_eq_pow_pVal p.1 (x ^ b - (y : Int) ^ b).natAbs,
      hlte, Nat.pow_add, ← pPartNat_eq_pow_pVal p.1 (x - (y : Int)).natAbs,
      ← pPartNat_eq_pow_pVal p.1 b]
  have hppb_le_B : pPartNat p.1 b ≤ B := by
    have hdvd_b : pPartNat p.1 b ∣ b := pPartNat_dvd p.1 (by omega)
    exact Nat.le_trans (Nat.le_of_dvd (by omega) hdvd_b) hbB
  let P₀ : Nat := pPartNat p.1 (x - (y : Int)).natAbs
  let Pb : Nat := pPartNat p.1 b
  have hP₀_pos : 0 < P₀ := pPartNat_pos p.1 _
  have hPb_pos : 0 < Pb := pPartNat_pos p.1 b
  have hB_pos : 0 < B := by omega
  have hden_le : P₀ * Pb ≤ P₀ * B := Nat.mul_le_mul_left P₀ hppb_le_B
  have hden_rat_le : ((P₀ * Pb : Nat) : Rat) ≤ ((P₀ * B : Nat) : Rat) :=
    Rat.natCast_le_natCast.mpr hden_le
  have h1_pos : (0 : Rat) < ((P₀ * Pb : Nat) : Rat) := rat_natCast_pos (Nat.mul_pos hP₀_pos hPb_pos)
  have h2_pos : (0 : Rat) < ((P₀ * B : Nat) : Rat) := rat_natCast_pos (Nat.mul_pos hP₀_pos hB_pos)
  have hlhs_eq : (((1 : Nat) : Rat) / ((P₀ : Nat) : Rat)) / ((B : Nat) : Rat) =
      ((1 : Nat) : Rat) / ((P₀ * B : Nat) : Rat) := by
    rw [Rat.natCast_mul]
    simp only [Rat.div_def]
    have hP₀_rpos : (0 : Rat) < ((P₀ : Nat) : Rat) := rat_natCast_pos hP₀_pos
    have hB_rpos : (0 : Rat) < ((B : Nat) : Rat) := rat_natCast_pos hB_pos
    have hinv_mul : (((P₀ : Nat) : Rat) * ((B : Nat) : Rat))⁻¹ =
        (((P₀ : Nat) : Rat))⁻¹ * (((B : Nat) : Rat))⁻¹ := by
      have hprod_pos : (0 : Rat) < ((P₀ : Nat) : Rat) * ((B : Nat) : Rat) :=
        rat_mul_pos hP₀_rpos hB_rpos
      apply rat_eq_of_mul_eq_mul_left hprod_pos
      have hc_prod := Rat.mul_inv_cancel (((P₀ : Nat) : Rat) * ((B : Nat) : Rat))
        (rat_ne_zero_of_pos hprod_pos)
      have hc1 := Rat.mul_inv_cancel ((P₀ : Nat) : Rat) (rat_ne_zero_of_pos hP₀_rpos)
      have hc2 := Rat.mul_inv_cancel ((B : Nat) : Rat) (rat_ne_zero_of_pos hB_rpos)
      calc (((P₀ : Nat) : Rat) * ((B : Nat) : Rat)) *
            (((P₀ : Nat) : Rat) * ((B : Nat) : Rat))⁻¹
          = 1 := hc_prod
        _ = (((P₀ : Nat) : Rat) * (((P₀ : Nat) : Rat))⁻¹) *
              (((B : Nat) : Rat) * (((B : Nat) : Rat))⁻¹) := by rw [hc1, hc2]; grind
        _ = (((P₀ : Nat) : Rat) * ((B : Nat) : Rat)) *
              ((((P₀ : Nat) : Rat))⁻¹ * (((B : Nat) : Rat))⁻¹) := by
            generalize (((P₀ : Nat) : Rat))⁻¹ = Ai
            generalize (((B : Nat) : Rat))⁻¹ = Bi
            generalize ((P₀ : Nat) : Rat) = A
            generalize ((B : Nat) : Rat) = B
            grind
    rw [hinv_mul]; grind
  change (((1 : Nat) : Rat) / ((P₀ : Nat) : Rat)) / ((B : Nat) : Rat) ≤
    ((1 : Nat) : Rat) / ((P₀ * Pb : Nat) : Rat)
  rw [hlhs_eq]
  simp only [Rat.div_def]
  have hm := rat_mul_le_mul_of_nonneg_right hden_rat_le
    (show (0 : Rat) ≤ (((P₀ * Pb : Nat) : Rat))⁻¹ * (((P₀ * B : Nat) : Rat))⁻¹ by
      have := rat_mul_pos (rat_inv_pos h1_pos) (rat_inv_pos h2_pos); grind)
  have hc1 := Rat.mul_inv_cancel ((P₀ * Pb : Nat) : Rat) (rat_ne_zero_of_pos h1_pos)
  have hc2 := Rat.mul_inv_cancel ((P₀ * B : Nat) : Rat) (rat_ne_zero_of_pos h2_pos)
  have hl : ((P₀ * Pb : Nat) : Rat) *
      ((((P₀ * Pb : Nat) : Rat))⁻¹ * (((P₀ * B : Nat) : Rat))⁻¹) =
      (((P₀ * B : Nat) : Rat))⁻¹ := by
    calc ((P₀ * Pb : Nat) : Rat) *
          ((((P₀ * Pb : Nat) : Rat))⁻¹ * (((P₀ * B : Nat) : Rat))⁻¹)
        = (((P₀ * Pb : Nat) : Rat) * (((P₀ * Pb : Nat) : Rat))⁻¹) *
            (((P₀ * B : Nat) : Rat))⁻¹ := by grind
      _ = (((P₀ * B : Nat) : Rat))⁻¹ := by rw [hc1]; grind
  have hr : ((P₀ * B : Nat) : Rat) *
      ((((P₀ * Pb : Nat) : Rat))⁻¹ * (((P₀ * B : Nat) : Rat))⁻¹) =
      (((P₀ * Pb : Nat) : Rat))⁻¹ := by
    calc ((P₀ * B : Nat) : Rat) *
          ((((P₀ * Pb : Nat) : Rat))⁻¹ * (((P₀ * B : Nat) : Rat))⁻¹)
        = (((P₀ * B : Nat) : Rat) * (((P₀ * B : Nat) : Rat))⁻¹) *
            (((P₀ * Pb : Nat) : Rat))⁻¹ := by grind
      _ = (((P₀ * Pb : Nat) : Rat))⁻¹ := by rw [hc2]; grind
  rw [hl, hr] at hm
  have h1c : ((1 : Nat) : Rat) = 1 := rfl
  rw [h1c]
  grind

/-! ### 3. Multi-Logarithm Baker–Wüstholz Confluent Wronskian Frequency-Collision Descent -/

/-- Linearity of `finSum` over subtraction. -/
theorem bml_finSum_sub :
    ∀ (n : Nat) (f g : Nat → Rat),
      finSum n (fun j => f j - g j) = finSum n f - finSum n g
  | 0, _, _ => by simp only [finSum_zero]; grind
  | m + 1, f, g => by
    simp only [finSum_succ, bml_finSum_sub m f g]
    grind

/-- Frequency `(c_0 β_0 + ... + c_{r-1} β_{r-1})` associated to a base-`L` grid code `code < L^r`
(`L = B + 1`). -/
def multiLogGridFreq (r B : Nat) (β : Nat → Rat) (code : Nat) : Rat :=
  finSum r (fun j => ((decodeBoxVec B code j : Nat) : Rat) * β j)

/-- Block specification `[(β(0), T), (β(1), T), ..., (β(G - 1), T)]` of length `G` with uniform
multiplicity `T`. -/
def buildGridBlocks (f : Nat → Rat) (T : Nat) : Nat → List (Rat × Nat)
  | 0 => []
  | k + 1 => buildGridBlocks f T k ++ [(f k, T)]

/-- Total multiplicity of `buildGridBlocks f T G` is `G * T`. -/
theorem totalBlockMult_buildGridBlocks (f : Nat → Rat) (T : Nat) :
    ∀ G : Nat, totalBlockMult (buildGridBlocks f T G) = G * T
  | 0 => by simp [buildGridBlocks, totalBlockMult]
  | k + 1 => by
    unfold buildGridBlocks
    have happ : ∀ (l₁ l₂ : List (Rat × Nat)),
        totalBlockMult (l₁ ++ l₂) = totalBlockMult l₁ + totalBlockMult l₂ := by
      intro l₁ l₂; induction l₁ with
      | nil => simp [totalBlockMult]
      | cons hd tl ih => simp only [List.cons_append, totalBlockMult, ih]; omega
    rw [happ, totalBlockMult_buildGridBlocks f T k]
    change k * T + (T + 0) = (k + 1) * T
    rw [Nat.succ_mul]
    omega

/-- Pairwise distinctness on `{0, ..., G - 1}` implies `(buildGridBlocks f T G).map Prod.fst` is `Nodup`. -/
theorem nodup_buildGridBlocks_of_pairwise_ne (f : Nat → Rat) (T : Nat) :
    ∀ G : Nat,
      (∀ u v : Nat, u < v → v < G → f u ≠ f v) →
      ((buildGridBlocks f T G).map Prod.fst).Nodup
  | 0, _ => by simp [buildGridBlocks]
  | k + 1, hne => by
    have hmem_fst : ∀ (m : Nat) (x : Rat),
        x ∈ (buildGridBlocks f T m).map Prod.fst → ∃ u < m, x = f u := by
      intro m; induction m with
      | zero => intro _ hx; cases hx
      | succ u ihu =>
        intro x hx
        unfold buildGridBlocks at hx
        rw [List.map_append] at hx
        cases List.mem_append.mp hx with
        | inl hleft =>
          rcases ihu x hleft with ⟨v, hvu, hxv⟩
          exact ⟨v, Nat.lt_succ_of_lt hvu, hxv⟩
        | inr hright =>
          simp only [List.map_cons, List.map_nil, List.mem_singleton] at hright
          exact ⟨u, Nat.lt_succ_self u, hright⟩
    have ih := nodup_buildGridBlocks_of_pairwise_ne f T k
      (fun u v huv hvk => hne u v huv (Nat.lt_succ_of_lt hvk))
    unfold buildGridBlocks
    rw [List.map_append]
    simp only [List.map_cons, List.map_nil]
    rw [List.nodup_append]
    refine ⟨ih, by simp, ?_⟩
    intro x hx y hy hxy
    simp only [List.mem_singleton] at hy
    subst hy; subst hxy
    rcases hmem_fst k (f k) hx with ⟨u, huk, heq⟩
    exact hne u k huk (Nat.lt_succ_self k) heq.symm

/-- **Baker–Wüstholz Multi-Logarithm Frequency-Collision Theorem
(`baker_multilog_frequency_collision_of_jet_vanishing`)**:
Let `blocks = buildGridBlocks f T G` have total Wronskian order `N = G * T`.
Suppose `coeffs : Nat → Rat` is non-zero (`∃ col < G * T, coeffs col ≠ 0`), every node weight
`w col ≠ 0`, and the weighted Wronskian jet vanishes to order `G * T`.
Then **there exist two distinct indices `u < v < G` whose frequencies collide (`f u = f v`)**! -/
theorem baker_multilog_frequency_collision_of_jet_vanishing
    (f : Nat → Rat) (T G : Nat) (w coeffs : Nat → Rat)
    (hnz : ∃ col < G * T, coeffs col ≠ 0)
    (hw : ∀ col < G * T, w col ≠ 0)
    (hjet : ∀ t < G * T,
      expPolyJetAtZero (buildGridBlocks f T G) (fun c => w c * coeffs c) t = 0) :
    ∃ u v : Nat, u < v ∧ v < G ∧ f u = f v := by
  apply Classical.byContradiction
  intro hno_coll
  have hnd : ((buildGridBlocks f T G).map Prod.fst).Nodup := by
    refine nodup_buildGridBlocks_of_pairwise_ne f T G ?_
    intro u v huv hvG heq
    exact hno_coll ⟨u, v, huv, hvG, heq⟩
  have htot : totalBlockMult (buildGridBlocks f T G) = G * T :=
    totalBlockMult_buildGridBlocks f T G
  have hw' : ∀ col < totalBlockMult (buildGridBlocks f T G), w col ≠ 0 := by
    rw [htot]; exact hw
  have hjet' : ∀ t < totalBlockMult (buildGridBlocks f T G),
      expPolyJetAtZero (buildGridBlocks f T G) (fun c => w c * coeffs c) t = 0 := by
    rw [htot]; exact hjet
  have hall0 := expPoly_weighted_node_zero_estimate (buildGridBlocks f T G) hnd w coeffs hw' hjet'
  rw [htot] at hall0
  rcases hnz with ⟨col, hcol, hc_nz⟩
  exact hc_nz (hall0 col hcol)

/-- **Multi-Logarithm Bounded-Height Integer Relation Extraction
(`baker_multilog_bounded_height_relation_of_jet_vanishing`)**:
On `{0, ..., B}^r` (`G = (B + 1)^r`, `f = multiLogGridFreq r B β`), vanishing of a non-zero
weighted exponential polynomial jet of order `(B + 1)^r * T` produces a **non-trivial integer vector**
`u : Nat → Int` of bounded height `(u j).natAbs ≤ B` annihilating `β`:
`∑_{j < r} (u j : Rat) * β j = 0`. -/
theorem baker_multilog_bounded_height_relation_of_jet_vanishing
    (r B T : Nat) (β : Nat → Rat) (w coeffs : Nat → Rat)
    (hnz : ∃ col < (B + 1) ^ r * T, coeffs col ≠ 0)
    (hw : ∀ col < (B + 1) ^ r * T, w col ≠ 0)
    (hjet : ∀ t < (B + 1) ^ r * T,
      expPolyJetAtZero (buildGridBlocks (multiLogGridFreq r B β) T ((B + 1) ^ r))
        (fun c => w c * coeffs c) t = 0) :
    ∃ u : Nat → Int,
      (∃ j < r, u j ≠ 0) ∧
      (∀ j < r, (u j).natAbs ≤ B) ∧
      finSum r (fun j => (u j : Rat) * β j) = 0 := by
  rcases baker_multilog_frequency_collision_of_jet_vanishing
    (multiLogGridFreq r B β) T ((B + 1) ^ r) w coeffs hnz hw hjet with ⟨c₁, c₂, hlt, hc₂_lt, hfeq⟩
  have hc₁_lt : c₁ < (B + 1) ^ r := Nat.lt_trans hlt hc₂_lt
  let u : Nat → Int := fun j =>
    if j < r then (decodeBoxVec B c₂ j : Int) - (decodeBoxVec B c₁ j : Int) else 0
  refine ⟨u, ?_, ?_, ?_⟩
  · apply Classical.byContradiction
    intro hall0
    have hdig : ∀ j < r, decodeBoxVec B c₁ j = decodeBoxVec B c₂ j := by
      intro j hj
      apply Classical.byContradiction
      intro hne
      apply hall0
      refine ⟨j, hj, ?_⟩
      unfold u
      simp only [hj, ↓reduceIte]
      omega
    have heq := decodeBoxVec_inj B r c₁ c₂ hc₁_lt hc₂_lt hdig
    omega
  · intro j hj
    unfold u
    simp only [hj, ↓reduceIte]
    have h1 := decodeBoxVec_le B c₁ j
    have h2 := decodeBoxVec_le B c₂ j
    omega
  · have hdiff0 : multiLogGridFreq r B β c₂ - multiLogGridFreq r B β c₁ = 0 := by
      rw [hfeq]; grind
    unfold multiLogGridFreq at hdiff0
    rw [← bml_finSum_sub] at hdiff0
    have hsame :
        finSum r (fun j => (u j : Rat) * β j) =
        finSum r (fun j =>
          ((decodeBoxVec B c₂ j : Nat) : Rat) * β j -
            ((decodeBoxVec B c₁ j : Nat) : Rat) * β j) := by
      refine finSum_congr r ?_
      intro j hj
      unfold u
      simp only [hj, ↓reduceIte, Rat.intCast_sub]
      change (((decodeBoxVec B c₂ j : Nat) : Rat) - ((decodeBoxVec B c₁ j : Nat) : Rat)) * β j = _
      grind
    rw [hsame, hdiff0]

/-! ### 4. Paranoid Negative Control -/

/-- **Negative Control 24A (`control_padic_lte_two_fails_mod_two`)**:
At `p = 2`, `x = 3`, `y = 1`, `b = 2`: `2 ∣ (3 - 1).natAbs`, `¬ (4 ∣ (3 - 1).natAbs)`, and
`pVal 2 |3^2 - 1^2| = pVal 2 8 = 3 ≠ pVal 2 |3 - 1| + pVal 2 2 = 2`. -/
theorem control_padic_lte_two_fails_mod_two :
    2 ∣ ((3 : Int) - 1).natAbs ∧
    ¬ (4 ∣ ((3 : Int) - 1).natAbs) ∧
    pVal 2 (((3 : Int) ^ 2 - (1 : Int) ^ 2).natAbs) = 3 ∧
    pVal 2 (((3 : Int) - 1).natAbs) + pVal 2 2 = 2 := by
  decide

end DiophantineParanoid.Transcendental
