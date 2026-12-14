import DiophantineParanoid.Transcendental.BombieriVaaler
import DiophantineParanoid.Transcendental.MahlerKoksma

/-!
# Sprint 12 (`DP-SPRINT12-LEVEQUE-U2`): Quadratic Field `ℚ(√2)`, Rational Repulsion & LeVeque's `U₂` Theorem

Paranoid-grade, zero-`sorry` formalization of:
1. **Irrationality of `√2` & Exact Quadratic Field `ℚ(√2)` (`two_mul_sq_ne_sq`, `QSqrt2`)**:
   - `two_mul_sq_ne_sq`: `a^2 ≠ 2 b^2` for all `b ≥ 1`, hence `|p^2 - 2 q^2| ≥ 1` for all `q ≥ 1`.
   - `QSqrt2`: Exact representation `a + b √2` (`a, b ∈ ℚ`) with Galois conjugation, norm
     `a^2 - 2 b^2`, non-vanishing norm theorem `qsqrt2_norm_ne_zero`, and exact multiplicative
     inverse `qsqrt2_mul_inv` (`α * α⁻¹ = 1` for all `α ≠ 0`).
2. **Constructive `√2` Sequence & Rationalized Quadratic Repulsion (`sqrt2Approx`, `sqrt2_linear_repulsion`)**:
   - `sqrt2Approx k = ⌊√(2 D_k^2)⌋ / D_k` (`D_k = 2(k+1)`), satisfying `0 ≤ 2 - r_k^2 ≤ 5 / D_k`
     and `|r_m - r_n| ≤ 1/D_m + 1/D_n`.
   - `sqrt2_linear_repulsion`: For every `Q' ≥ 1`, `P' ∈ ℤ`, and `D_M ≥ 10 Q'^2`,
     `|Q' r_M - P'| ≥ 1 / (10 Q')`.
3. **LeVeque's (1953) Theorem for Mahler Class `U₂` (`levequeU2Cauchy`, `leveque_U2_exists`)**:
   For `ξ₂ = √2 + ∑_{j=1}^∞ 2^{-j!}` (`r_k + liouvilleSeq 2 (k + 1)`):
   - **Full Transcendence (`levequeU2_transcendental`)**: Galois norm reduction in `ℤ[X][Y]/(Y^2 - 2)`
     maps any non-zero `P ∈ ℤ[X]` of exact degree `d` to `N_P(X) = U_P(X)^2 - 2 V_P(X)^2 ∈ ℤ[X]`
     of exact degree `2d` (`p_d^2 ≠ 0`), reducing `¬ IsAlgebraicCauchy ξ₂` to Sprint 9's
     `liouvilleCauchy_transcendental`.
   - **Uniform Degree-1 Mahler Repulsion (`levequeU2_mahler_deg1_upper_bound`)**: Via LeVeque's
     factorial window selection (`40 H^2 ≤ B_K^{K-1}` with `K / (K - 2) ≤ 2` for `K ≥ 4`),
     `MahlerUpperBound levequeU2Cauchy 1 9` holds unconditionally across all `P ∈ ℤ[X]` of `deg ≤ 1`.
   - **Degree-2 Super-Approximation (`levequeU2_not_mahler_deg2_bounded`)**: Quadratic annihilators
     `Q_K(X) = (B_K X - A_K)^2 - 2 B_K^2` achieve `0 < |Q_K(ξ₂)| ≪ B_K^2 / B_{K+1}`, refuting
     `MahlerUpperBound levequeU2Cauchy 2 w` for every `w ∈ ℕ`.
   - **Conclusion (`leveque_U2_exists`)**: `IsMahlerUm levequeU2Cauchy 2 ∧ ¬ IsMahlerUm levequeU2Cauchy 1`,
     proving `U_2 ≠ ∅` and strict separation `U_1 ∩ U_2 = ∅`.
4. **Paranoid Negative Control (`control_square_discriminant_collapses_repulsion`)**:
   Replacing non-square `d = 2` by square `d = 4` (`2^2 - 4 · 1^2 = 0`) annihilates `2 + s_K`
   linearly at every stage `K`, collapsing `2 + L` out of `U₂`.
-/

namespace DiophantineParanoid.Transcendental

open DiophantineParanoid.Core
open DiophantineParanoid.Cert

/-! ### 1. 2-Adic Irrationality of `√2` & Exact Quadratic Field `ℚ(√2)` -/

/-- Monotonicity of `Nat` powers in the exponent for `1 ≤ b`: `m ≤ n → b ^ m ≤ b ^ n`. -/
theorem nat_pow_mono_exp {b m n : Nat} (hb : 1 ≤ b) (hmn : m ≤ n) :
    b ^ m ≤ b ^ n := by
  have hs : n = m + (n - m) := by omega
  rw [hs, Nat.pow_add]
  have hp : 1 ≤ b ^ (n - m) := Nat.pow_pos hb
  have hm := Nat.mul_le_mul_left (b ^ m) hp
  rw [Nat.mul_one] at hm
  exact hm

/-- Half-sum identity `(1 : Rat) / 2 + (1 : Rat) / 2 = 1` (proved without `decide` on `Rat`). -/
theorem rat_half_add_half : (1 : Rat) / 2 + (1 : Rat) / 2 = 1 := by
  simp only [Rat.div_def]
  have hc : (2 : Rat) * (2 : Rat)⁻¹ = 1 := Rat.mul_inv_cancel 2 (by decide)
  calc 1 * (2 : Rat)⁻¹ + 1 * (2 : Rat)⁻¹ = (2 : Rat) * (2 : Rat)⁻¹ := by grind
    _ = 1 := hc

/-- Half-double identity `((1 : Rat) / 2) * 2 = 1`. -/
theorem rat_half_mul_two : ((1 : Rat) / 2) * 2 = 1 := by
  rw [Rat.div_def]
  have hc : (2 : Rat)⁻¹ * (2 : Rat) = 1 := Rat.inv_mul_cancel 2 (by decide)
  grind

/-- Positivity `0 < (1 : Rat) / 2`. -/
theorem rat_half_pos : (0 : Rat) < (1 : Rat) / 2 := by
  rw [Rat.div_def]
  have hi := rat_inv_pos (by decide : (0 : Rat) < 2)
  grind

/-- Clearing the reduced denominator of any `r : Rat`: `r * (r.den : Rat) = (r.num : Rat)`. -/
theorem rat_mul_den_eq_num (r : Rat) : r * ((r.den : Nat) : Rat) = (r.num : Rat) := by
  let rnum : Int := r.num
  let rden : Nat := r.den
  have hr : r = (rnum : Rat) / ((rden : Nat) : Rat) := rat_eq_num_div_den r
  have hd_pos : (0 : Rat) < ((rden : Nat) : Rat) :=
    rat_natCast_pos (Nat.pos_of_ne_zero r.den_nz)
  change r * ((rden : Nat) : Rat) = (rnum : Rat)
  rw [hr, Rat.div_def]
  have hc := Rat.inv_mul_cancel ((rden : Nat) : Rat) (by grind)
  calc ((rnum : Rat) * (((rden : Nat) : Rat))⁻¹) * ((rden : Nat) : Rat)
      = (rnum : Rat) * ((((rden : Nat) : Rat))⁻¹ * ((rden : Nat) : Rat)) := by grind
    _ = (rnum : Rat) := by rw [hc]; grind

/-- If `a * a` is even, then `a` is even (`2 ∣ a`). -/
theorem even_of_sq_even (a : Nat) (h : (a * a) % 2 = 0) : a % 2 = 0 := by
  by_cases ha : a % 2 = 0
  · exact ha
  · have ha1 : a % 2 = 1 := by omega
    have hdecomp : a = 2 * (a / 2) + 1 := by
      have hd := Nat.div_add_mod a 2
      omega
    have hsq : a * a = 2 * (2 * ((a / 2) * (a / 2)) + 2 * (a / 2)) + 1 := by
      calc a * a = (2 * (a / 2) + 1) * (2 * (a / 2) + 1) := by rw [← hdecomp]
        _ = 2 * (2 * ((a / 2) * (a / 2)) + 2 * (a / 2)) + 1 := by grind
    omega

/-- **2-Adic Infinite Descent Irrationality of `√2` (`two_mul_sq_ne_sq`)**:
For every `b ≥ 1` and every `a : Nat`, `a * a ≠ 2 * (b * b)`. -/
theorem two_mul_sq_ne_sq :
    ∀ (b : Nat), 1 ≤ b → ∀ (a : Nat), a * a ≠ 2 * (b * b) := by
  intro b
  induction b using Nat.strongRecOn with
  | ind b ih =>
    intro hb1 a heq
    have hev_sq : (a * a) % 2 = 0 := by omega
    have hev_a : a % 2 = 0 := even_of_sq_even a hev_sq
    let a₁ := a / 2
    have ha_eq : a = 2 * a₁ := by
      have hd := Nat.div_add_mod a 2
      omega
    have h4 : a * a = 4 * (a₁ * a₁) := by
      rw [ha_eq]
      grind
    have hb_sq : b * b = 2 * (a₁ * a₁) := by omega
    have ha₁_pos : 1 ≤ a₁ := by
      have hb_pos : 1 ≤ b * b := Nat.mul_pos hb1 hb1
      by_cases ha0 : a₁ = 0
      · rw [ha0] at hb_sq; omega
      · omega
    have ha₁_sq_pos : 1 ≤ a₁ * a₁ := Nat.mul_pos ha₁_pos ha₁_pos
    have ha₁_lt_b : a₁ < b := by
      by_cases hge : b ≤ a₁
      · have hsq_ge : b * b ≤ a₁ * a₁ := Nat.mul_le_mul hge hge
        omega
      · omega
    exact ih a₁ ha₁_lt_b ha₁_pos b hb_sq

/-- Integer quadratic norm non-vanishing: `p^2 - 2 q^2 ≠ 0` whenever `q ≥ 1`. -/
theorem int_sq_sub_two_sq_ne_zero (p : Int) {q : Nat} (hq : 1 ≤ q) :
    p * p - 2 * (q : Int) * (q : Int) ≠ 0 := by
  intro h0
  have hp_sq : ((p.natAbs * p.natAbs : Nat) : Int) = p * p := natCast_natAbs_sq p
  have hq_sq : (((2 * (q * q) : Nat) : Int)) = 2 * (q : Int) * (q : Int) := by
    simp only [Int.natCast_mul]
    grind
  have heq_int : ((p.natAbs * p.natAbs : Nat) : Int) = (((2 * (q * q) : Nat) : Int)) := by
    rw [hp_sq, hq_sq]
    omega
  have heq_nat : p.natAbs * p.natAbs = 2 * (q * q) := Int.ofNat.inj heq_int
  exact two_mul_sq_ne_sq q hq p.natAbs heq_nat

/-- Element `a + b √2` of the real quadratic number field `ℚ(√2)`. -/
structure QSqrt2 where
  /-- Rational part `a`. -/
  re : Rat
  /-- `√2` coefficient `b`. -/
  im : Rat
  deriving DecidableEq

/-- Zero in `ℚ(√2)`. -/
def QSqrt2.zero : QSqrt2 := ⟨0, 0⟩

/-- One in `ℚ(√2)`. -/
def QSqrt2.one : QSqrt2 := ⟨1, 0⟩

/-- Addition in `ℚ(√2)`. -/
def QSqrt2.add (x y : QSqrt2) : QSqrt2 := ⟨x.re + y.re, x.im + y.im⟩

/-- Multiplication `(a + b√2)(c + d√2) = (ac + 2bd) + (ad + bc)√2` in `ℚ(√2)`. -/
def QSqrt2.mul (x y : QSqrt2) : QSqrt2 :=
  ⟨x.re * y.re + 2 * x.im * y.im, x.re * y.im + x.im * y.re⟩

/-- Galois conjugate `a - b √2` in `ℚ(√2)`. -/
def QSqrt2.conj (x : QSqrt2) : QSqrt2 := ⟨x.re, -x.im⟩

/-- Field norm `N_{ℚ(√2)/ℚ}(a + b √2) = a^2 - 2 b^2 ∈ ℚ`. -/
def QSqrt2.norm (x : QSqrt2) : Rat := x.re * x.re - 2 * x.im * x.im

/-- Multiplicative inverse `(a - b √2) / (a^2 - 2 b^2)` in `ℚ(√2)`. -/
def QSqrt2.inv (x : QSqrt2) : QSqrt2 :=
  ⟨x.re / x.norm, (-x.im) / x.norm⟩

/-- **Anisotropic Norm Theorem on `ℚ(√2)` (`qsqrt2_norm_ne_zero`)**:
For every non-zero `x ∈ ℚ(√2)`, `x.norm = x.re^2 - 2 x.im^2 ≠ 0`. -/
theorem qsqrt2_norm_ne_zero {x : QSqrt2} (hx : x ≠ QSqrt2.zero) :
    x.norm ≠ 0 := by
  by_cases him0 : x.im = 0
  · have hre_ne : x.re ≠ 0 := by
      intro hre0
      apply hx
      cases x
      simp only at hre0 him0
      subst hre0; subst him0
      rfl
    unfold QSqrt2.norm
    rw [him0]
    intro h0
    have hsq0 : x.re * x.re = 0 := by grind
    have hp := rat_mul_pos (ratAbs_pos_of_ne_zero hre_ne) (ratAbs_pos_of_ne_zero hre_ne)
    rw [← ratAbs_mul, hsq0] at hp
    have ha0 : ratAbs 0 = 0 := by unfold ratAbs; split <;> grind
    rw [ha0] at hp
    grind
  · intro hnorm0
    unfold QSqrt2.norm at hnorm0
    let P : Int := x.re.num * (x.im.den : Int)
    let Q : Nat := x.im.num.natAbs * x.re.den
    have hQ_pos : 1 ≤ Q :=
      Nat.mul_pos (Int.natAbs_pos.mpr (rat_num_ne_zero him0)) (Nat.pos_of_ne_zero x.re.den_nz)
    have ha_mul : x.re * ((x.re.den : Nat) : Rat) = (x.re.num : Rat) := rat_mul_den_eq_num x.re
    have hb_mul : x.im * ((x.im.den : Nat) : Rat) = (x.im.num : Rat) := rat_mul_den_eq_num x.im
    have hclear : (P * P - 2 * (Q : Int) * (Q : Int) : Int) = 0 := by
      have hP_rat : ((P : Int) : Rat) =
          x.re * ((x.re.den : Nat) : Rat) * ((x.im.den : Nat) : Rat) := by
        unfold P
        rw [Rat.intCast_mul, ← ha_mul]
        rfl
      have hQ_sq_int : (Q : Int) * (Q : Int) =
          (x.im.num * x.im.num) * ((x.re.den : Int) * (x.re.den : Int)) := by
        have hbn_sq : ((x.im.num.natAbs * x.im.num.natAbs : Nat) : Int) = x.im.num * x.im.num :=
          natCast_natAbs_sq x.im.num
        have hQc : (Q : Int) = ((x.im.num.natAbs : Nat) : Int) * (x.re.den : Int) := by
          unfold Q; rw [Int.natCast_mul]
        rw [hQc, ← hbn_sq, Int.natCast_mul]
        grind
      have hQ_sq_rat : (((Q : Int) * (Q : Int) : Int) : Rat) =
          (x.im * ((x.im.den : Nat) : Rat)) * (x.im * ((x.im.den : Nat) : Rat)) *
            (((x.re.den : Nat) : Rat) * ((x.re.den : Nat) : Rat)) := by
        rw [hQ_sq_int, Rat.intCast_mul, Rat.intCast_mul, Rat.intCast_mul, ← hb_mul]
        rfl
      have hrat_zero : (((P * P - 2 * (Q : Int) * (Q : Int) : Int) : Rat)) = 0 := by
        rw [Rat.intCast_sub, Rat.intCast_mul, hP_rat]
        have h2Q : (((2 * (Q : Int) * (Q : Int) : Int) : Rat)) =
            (2 : Rat) * (((Q : Int) * (Q : Int) : Int) : Rat) := by
          rw [Int.mul_assoc, Rat.intCast_mul]
          rfl
        rw [h2Q, hQ_sq_rat]
        have hfactor :
            (x.re * ((x.re.den : Nat) : Rat) * ((x.im.den : Nat) : Rat)) *
              (x.re * ((x.re.den : Nat) : Rat) * ((x.im.den : Nat) : Rat)) -
            (2 : Rat) * ((x.im * ((x.im.den : Nat) : Rat)) * (x.im * ((x.im.den : Nat) : Rat)) *
              (((x.re.den : Nat) : Rat) * ((x.re.den : Nat) : Rat))) =
            (x.re * x.re - 2 * x.im * x.im) *
              (((x.re.den : Nat) : Rat) * ((x.re.den : Nat) : Rat) *
                ((x.im.den : Nat) : Rat) * ((x.im.den : Nat) : Rat)) := by grind
        rw [hfactor, hnorm0]
        grind
      have hnum : (((P * P - 2 * (Q : Int) * (Q : Int) : Int) : Rat)).num =
          P * P - 2 * (Q : Int) * (Q : Int) := rfl
      rw [← hnum, hrat_zero]
      rfl
    exact int_sq_sub_two_sq_ne_zero P hQ_pos hclear

/-- **Exact Division Field Law on `ℚ(√2)` (`qsqrt2_mul_inv`)**:
For every non-zero `x ∈ ℚ(√2)`, `QSqrt2.mul x x.inv = QSqrt2.one`. -/
theorem qsqrt2_mul_inv {x : QSqrt2} (hx : x ≠ QSqrt2.zero) :
    QSqrt2.mul x x.inv = QSqrt2.one := by
  have hne : x.norm ≠ 0 := qsqrt2_norm_ne_zero hx
  have hinv := Rat.mul_inv_cancel x.norm hne
  unfold QSqrt2.mul QSqrt2.inv QSqrt2.one
  simp only [Rat.div_def]
  have hre : x.re * (x.re * x.norm⁻¹) + 2 * x.im * (-x.im * x.norm⁻¹) = 1 := by
    calc x.re * (x.re * x.norm⁻¹) + 2 * x.im * (-x.im * x.norm⁻¹)
        = (x.re * x.re - 2 * x.im * x.im) * x.norm⁻¹ := by grind
      _ = x.norm * x.norm⁻¹ := rfl
      _ = 1 := hinv
  have him : x.re * (-x.im * x.norm⁻¹) + x.im * (x.re * x.norm⁻¹) = 0 := by grind
  rw [hre, him]

/-! ### 2. Constructive `√2` Sequence & Rationalized Quadratic Repulsion -/

/-- Denominator `D_k = 2 * (k + 1)` of the `k`-th rational `√2` approximant. -/
def sqrt2Den (k : Nat) : Nat := 2 * (k + 1)

/-- Numerator `u_k = ⌊√(2 D_k^2)⌋` of the `k`-th rational `√2` approximant. -/
def sqrt2Num (k : Nat) : Nat := isqrtNat (2 * sqrt2Den k * sqrt2Den k)

/-- `k`-th constructive rational approximant `r_k = u_k / D_k` to `√2`. -/
def sqrt2Approx (k : Nat) : Rat :=
  ((sqrt2Num k : Nat) : Rat) / ((sqrt2Den k : Nat) : Rat)

/-- Integer interval bounds `D_k ≤ u_k < 2 * D_k` and `0 ≤ 2 D_k^2 - u_k^2 ≤ 5 D_k`. -/
theorem sqrt2Num_bounds (k : Nat) :
    sqrt2Den k ≤ sqrt2Num k ∧
    sqrt2Num k < 2 * sqrt2Den k ∧
    sqrt2Num k * sqrt2Num k ≤ 2 * sqrt2Den k * sqrt2Den k ∧
    2 * sqrt2Den k * sqrt2Den k ≤ sqrt2Num k * sqrt2Num k + 5 * sqrt2Den k := by
  have hD_pos : 2 ≤ sqrt2Den k := by unfold sqrt2Den; omega
  have hlo_sq : sqrt2Den k * sqrt2Den k ≤ 2 * sqrt2Den k * sqrt2Den k := by
    have h2 : 2 * sqrt2Den k * sqrt2Den k =
        sqrt2Den k * sqrt2Den k + sqrt2Den k * sqrt2Den k := by grind
    omega
  have hlo : sqrt2Den k ≤ sqrt2Num k := le_isqrtNat_of_sq_le hlo_sq
  have hsq_le : sqrt2Num k * sqrt2Num k ≤ 2 * sqrt2Den k * sqrt2Den k :=
    isqrtNat_sq_le (2 * sqrt2Den k * sqrt2Den k)
  have hlt_2D : sqrt2Num k < 2 * sqrt2Den k := by
    by_cases hge : 2 * sqrt2Den k ≤ sqrt2Num k
    · have h4 : (2 * sqrt2Den k) * (2 * sqrt2Den k) ≤ sqrt2Num k * sqrt2Num k :=
        Nat.mul_le_mul hge hge
      have h4_eq : (2 * sqrt2Den k) * (2 * sqrt2Den k) =
          2 * (2 * sqrt2Den k * sqrt2Den k) := by grind
      have hpos_DD : 0 < sqrt2Den k * sqrt2Den k := Nat.mul_pos (by omega) (by omega)
      omega
    · omega
  have hup_sq : 2 * sqrt2Den k * sqrt2Den k < (sqrt2Num k + 1) * (sqrt2Num k + 1) :=
    lt_succ_isqrtNat_sq (2 * sqrt2Den k * sqrt2Den k)
  have hexp : (sqrt2Num k + 1) * (sqrt2Num k + 1) =
      sqrt2Num k * sqrt2Num k + 2 * sqrt2Num k + 1 := by grind
  have hgap : 2 * sqrt2Num k + 1 ≤ 5 * sqrt2Den k := by omega
  exact ⟨hlo, hlt_2D, hsq_le, by omega⟩

/-- Rational enclosure `1 ≤ r_k ≤ 2` and `0 ≤ 2 - r_k^2 ≤ 5 / D_k`. -/
theorem sqrt2Approx_sq_enclosure (k : Nat) :
    (1 : Rat) ≤ sqrt2Approx k ∧
    sqrt2Approx k ≤ 2 ∧
    (0 : Rat) ≤ (2 : Rat) - sqrt2Approx k * sqrt2Approx k ∧
    (2 : Rat) - sqrt2Approx k * sqrt2Approx k ≤ (5 : Rat) / ((sqrt2Den k : Nat) : Rat) := by
  rcases sqrt2Num_bounds k with ⟨hlo, hlt, hsq_le, hsq_hi⟩
  let D := sqrt2Den k
  let u := sqrt2Num k
  have hD_pos : (0 : Rat) < ((D : Nat) : Rat) := rat_natCast_pos (by unfold D sqrt2Den; omega)
  have hDD_pos : (0 : Rat) < ((D : Nat) : Rat) * ((D : Nat) : Rat) := rat_mul_pos hD_pos hD_pos
  have hinvD := Rat.mul_inv_cancel ((D : Nat) : Rat) (by grind)
  have hr_ge1 : (1 : Rat) ≤ sqrt2Approx k := by
    unfold sqrt2Approx
    have hu_ge : ((D : Nat) : Rat) ≤ ((u : Nat) : Rat) := Rat.natCast_le_natCast.mpr hlo
    rw [Rat.div_def]
    have hm := rat_mul_le_mul_of_nonneg_right hu_ge
      (show (0 : Rat) ≤ (((D : Nat) : Rat))⁻¹ by have := rat_inv_pos hD_pos; grind)
    rw [hinvD] at hm
    exact hm
  have hr_le2 : sqrt2Approx k ≤ 2 := by
    unfold sqrt2Approx
    apply rat_div_le_of_le_mul hD_pos
    have hu_le : ((u : Nat) : Rat) ≤ ((2 * D : Nat) : Rat) :=
      Rat.natCast_le_natCast.mpr (Nat.le_of_lt hlt)
    rw [Rat.natCast_mul] at hu_le
    exact hu_le
  have hsq_rat : sqrt2Approx k * sqrt2Approx k =
      (((u * u : Nat) : Rat)) / (((D * D : Nat) : Rat)) := by
    unfold sqrt2Approx
    rw [Rat.natCast_mul, Rat.natCast_mul]
    simp only [Rat.div_def]
    rw [rat_inv_mul_distrib (by grind) (by grind) (by grind)]
    grind
  have hdiff_nn : (0 : Rat) ≤ (2 : Rat) - sqrt2Approx k * sqrt2Approx k := by
    have hle2 : sqrt2Approx k * sqrt2Approx k ≤ 2 := by
      rw [hsq_rat]
      have hDD_cast_pos : (0 : Rat) < ((D * D : Nat) : Rat) := by
        rw [Rat.natCast_mul]; exact hDD_pos
      apply rat_div_le_of_le_mul hDD_cast_pos
      have hc : (((2 * D * D : Nat) : Rat)) = (2 : Rat) * (((D * D : Nat) : Rat)) := by
        rw [Nat.mul_assoc 2 D D, Rat.natCast_mul]; rfl
      rw [← hc]
      exact Rat.natCast_le_natCast.mpr hsq_le
    grind
  have hdiff_hi : (2 : Rat) - sqrt2Approx k * sqrt2Approx k ≤
      (5 : Rat) / ((D : Nat) : Rat) := by
    have hnat_rat : ((2 * (D * D) : Nat) : Rat) ≤ ((u * u + 5 * D : Nat) : Rat) := by
      have ha : 2 * (D * D) = 2 * D * D := (Nat.mul_assoc 2 D D).symm
      rw [ha]
      exact Rat.natCast_le_natCast.mpr hsq_hi
    rw [Rat.natCast_mul 2 (D * D), Rat.natCast_add (u * u) (5 * D), Rat.natCast_mul 5 D] at hnat_rat
    have hDD_cast_pos : (0 : Rat) < ((D * D : Nat) : Rat) := by
      rw [Rat.natCast_mul]; exact hDD_pos
    have hmul_inv := rat_mul_le_mul_of_nonneg_right hnat_rat
      (show (0 : Rat) ≤ (((D * D : Nat) : Rat))⁻¹ by
        have := rat_inv_pos hDD_cast_pos; grind)
    have hl : ((2 : Nat) : Rat) * ((D * D : Nat) : Rat) * (((D * D : Nat) : Rat))⁻¹ = 2 := by
      rw [Rat.mul_assoc, Rat.mul_inv_cancel _ (by grind)]
      grind
    have hr : (((u * u : Nat) : Rat) + ((5 : Nat) : Rat) * ((D : Nat) : Rat)) *
        (((D * D : Nat) : Rat))⁻¹ =
        sqrt2Approx k * sqrt2Approx k + (5 : Rat) / ((D : Nat) : Rat) := by
      rw [hsq_rat]
      simp only [Rat.div_def]
      have h5 : (((5 : Nat) : Rat)) = 5 := rfl
      rw [h5, Rat.natCast_mul D D, rat_inv_mul_distrib (by grind) (by grind) (by grind)]
      calc (((u * u : Nat) : Rat) + 5 * ((D : Nat) : Rat)) *
            ((((D : Nat) : Rat))⁻¹ * (((D : Nat) : Rat))⁻¹)
          = ((u * u : Nat) : Rat) * ((((D : Nat) : Rat))⁻¹ * (((D : Nat) : Rat))⁻¹) +
            5 * (((D : Nat) : Rat) * (((D : Nat) : Rat))⁻¹) * (((D : Nat) : Rat))⁻¹ := by grind
        _ = ((u * u : Nat) : Rat) * ((((D : Nat) : Rat))⁻¹ * (((D : Nat) : Rat))⁻¹) +
            5 * (((D : Nat) : Rat))⁻¹ := by rw [hinvD]; grind
    rw [hl, hr] at hmul_inv
    grind
  exact ⟨hr_ge1, hr_le2, hdiff_nn, hdiff_hi⟩

/-- Cauchy modulus for `sqrt2Approx`:
`|sqrt2Approx m - sqrt2Approx n| ≤ 1 / sqrt2Den m + 1 / sqrt2Den n`. -/
theorem sqrt2Approx_cauchy_bound (m n : Nat) :
    ratAbs (sqrt2Approx m - sqrt2Approx n) ≤
      (1 : Rat) / ((sqrt2Den m : Nat) : Rat) + (1 : Rat) / ((sqrt2Den n : Nat) : Rat) := by
  have hone_side : ∀ a b : Nat,
      sqrt2Approx a - sqrt2Approx b ≤ (1 : Rat) / ((sqrt2Den b : Nat) : Rat) := by
    intro a b
    let Da := sqrt2Den a
    let Db := sqrt2Den b
    let ua := sqrt2Num a
    let ub := sqrt2Num b
    have hDa_pos : 1 ≤ Da := by unfold Da sqrt2Den; omega
    have hDb_pos : 1 ≤ Db := by unfold Db sqrt2Den; omega
    have hcross : ua * Db ≤ (ub + 1) * Da := by
      apply Classical.byContradiction
      intro hnot
      have hgt : (ub + 1) * Da < ua * Db := by omega
      have hsq_lt : ((ub + 1) * Da) * ((ub + 1) * Da) < (ua * Db) * (ua * Db) :=
        Nat.mul_lt_mul_of_lt_of_le (by omega) (by omega) (by omega)
      have hua_sq : ua * ua ≤ 2 * Da * Da := isqrtNat_sq_le (2 * Da * Da)
      have hub_sq : 2 * Db * Db < (ub + 1) * (ub + 1) := lt_succ_isqrtNat_sq (2 * Db * Db)
      have hrhs : (ua * Db) * (ua * Db) ≤ (2 * Da * Da) * (Db * Db) := by
        have h1 : (ua * Db) * (ua * Db) = (ua * ua) * (Db * Db) := by grind
        rw [h1]
        exact Nat.mul_le_mul_right (Db * Db) hua_sq
      have hlhs : (2 * Da * Da) * (Db * Db) < ((ub + 1) * Da) * ((ub + 1) * Da) := by
        have h1 : ((ub + 1) * Da) * ((ub + 1) * Da) = ((ub + 1) * (ub + 1)) * (Da * Da) := by grind
        have h2 : (2 * Da * Da) * (Db * Db) = (2 * Db * Db) * (Da * Da) := by grind
        rw [h1, h2]
        have hDa2_pos : 0 < Da * Da := Nat.mul_pos hDa_pos hDa_pos
        exact (Nat.mul_lt_mul_right hDa2_pos).mpr hub_sq
      omega
    have hDa_rpos : (0 : Rat) < ((Da : Nat) : Rat) := rat_natCast_pos hDa_pos
    have hDb_rpos : (0 : Rat) < ((Db : Nat) : Rat) := rat_natCast_pos hDb_pos
    have hrat_cross : ((ua : Nat) : Rat) * ((Db : Nat) : Rat) ≤
        (((ub : Nat) : Rat) + 1) * ((Da : Nat) : Rat) := by
      have hc : (((ua * Db : Nat) : Rat)) ≤ ((((ub + 1) * Da : Nat) : Rat)) :=
        Rat.natCast_le_natCast.mpr hcross
      rw [Rat.natCast_mul, Rat.natCast_mul, Rat.natCast_add] at hc
      exact hc
    have hinv_prod_nn : (0 : Rat) ≤ (((Da : Nat) : Rat))⁻¹ * (((Db : Nat) : Rat))⁻¹ :=
      Rat.mul_nonneg (by have := rat_inv_pos hDa_rpos; grind)
        (by have := rat_inv_pos hDb_rpos; grind)
    have hm := rat_mul_le_mul_of_nonneg_right hrat_cross hinv_prod_nn
    have hcan_a := Rat.mul_inv_cancel ((Da : Nat) : Rat) (by grind)
    have hcan_b := Rat.mul_inv_cancel ((Db : Nat) : Rat) (by grind)
    have hl : ((ua : Nat) : Rat) * ((Db : Nat) : Rat) *
        ((((Da : Nat) : Rat))⁻¹ * (((Db : Nat) : Rat))⁻¹) = sqrt2Approx a := by
      unfold sqrt2Approx
      rw [Rat.div_def]
      calc ((ua : Nat) : Rat) * ((Db : Nat) : Rat) *
            ((((Da : Nat) : Rat))⁻¹ * (((Db : Nat) : Rat))⁻¹)
          = (((ua : Nat) : Rat) * (((Da : Nat) : Rat))⁻¹) *
            (((Db : Nat) : Rat) * (((Db : Nat) : Rat))⁻¹) := by grind
        _ = ((ua : Nat) : Rat) * (((Da : Nat) : Rat))⁻¹ := by rw [hcan_b]; grind
    have hr : (((ub : Nat) : Rat) + 1) * ((Da : Nat) : Rat) *
        ((((Da : Nat) : Rat))⁻¹ * (((Db : Nat) : Rat))⁻¹) =
        sqrt2Approx b + (1 : Rat) / ((Db : Nat) : Rat) := by
      unfold sqrt2Approx
      simp only [Rat.div_def]
      calc (((ub : Nat) : Rat) + 1) * ((Da : Nat) : Rat) *
            ((((Da : Nat) : Rat))⁻¹ * (((Db : Nat) : Rat))⁻¹)
          = ((((ub : Nat) : Rat) + 1) * (((Db : Nat) : Rat))⁻¹) *
            (((Da : Nat) : Rat) * (((Da : Nat) : Rat))⁻¹) := by grind
        _ = ((ub : Nat) : Rat) * (((Db : Nat) : Rat))⁻¹ + 1 * (((Db : Nat) : Rat))⁻¹ := by
          rw [hcan_a]; grind
    rw [hl, hr] at hm
    grind
  have h1 := hone_side m n
  have h2 := hone_side n m
  have hp_m : (0 : Rat) < (1 : Rat) / ((sqrt2Den m : Nat) : Rat) := by
    rw [Rat.div_def]
    have := rat_inv_pos (rat_natCast_pos (show 0 < sqrt2Den m by unfold sqrt2Den; omega))
    grind
  have hp_n : (0 : Rat) < (1 : Rat) / ((sqrt2Den n : Nat) : Rat) := by
    rw [Rat.div_def]
    have := rat_inv_pos (rat_natCast_pos (show 0 < sqrt2Den n by unfold sqrt2Den; omega))
    grind
  unfold ratAbs
  split <;> grind

/-- **Rationalized Quadratic Repulsion Lemma (`sqrt2_linear_repulsion`)**:
For every integer pair `(P', Q')` with `1 ≤ Q'` and every stage `M` with
`10 * Q' * Q' ≤ sqrt2Den M`,
`(1 : Rat) / ((10 * Q' : Nat) : Rat) ≤ |Q' * sqrt2Approx M - P'|`. -/
theorem sqrt2_linear_repulsion (P' : Int) {Q' M : Nat} (hQ' : 1 ≤ Q')
    (hM : 10 * Q' * Q' ≤ sqrt2Den M) :
    (1 : Rat) / ((10 * Q' : Nat) : Rat) ≤
      ratAbs (((Q' : Nat) : Rat) * sqrt2Approx M - (P' : Rat)) := by
  rcases sqrt2Approx_sq_enclosure M with ⟨hr1, hr2, hdiff_nn, hdiff_hi⟩
  let r := sqrt2Approx M
  let D := sqrt2Den M
  let δ : Rat := ((Q' : Nat) : Rat) * r - (P' : Rat)
  let σ : Rat := ((Q' : Nat) : Rat) * r + (P' : Rat)
  have hQ_rpos : (0 : Rat) < ((Q' : Nat) : Rat) := rat_natCast_pos hQ'
  have hQ_ge1 : (1 : Rat) ≤ ((Q' : Nat) : Rat) := Rat.natCast_le_natCast.mpr hQ'
  have h10Q_pos : (0 : Rat) < ((10 * Q' : Nat) : Rat) := rat_natCast_pos (by omega)
  have hD_pos : (0 : Rat) < ((D : Nat) : Rat) :=
    rat_natCast_pos (by unfold D sqrt2Den; omega)
  let N_int : Int := P' * P' - 2 * (Q' : Int) * (Q' : Int)
  have hN_ne : N_int ≠ 0 := int_sq_sub_two_sq_ne_zero P' hQ'
  have hN_ge1 : (1 : Rat) ≤ ratAbs (N_int : Rat) := by
    rw [ratAbs_intCast N_int]
    exact Rat.natCast_le_natCast.mpr (Int.natAbs_pos.mpr hN_ne)
  have herr_le_half :
      ((Q' : Nat) : Rat) * ((Q' : Nat) : Rat) * ((2 : Rat) - r * r) ≤ (1 : Rat) / 2 := by
    have hm1 : ((Q' : Nat) : Rat) * ((Q' : Nat) : Rat) * ((2 : Rat) - r * r) ≤
        ((Q' : Nat) : Rat) * ((Q' : Nat) : Rat) * ((5 : Rat) / ((D : Nat) : Rat)) :=
      Rat.mul_le_mul_of_nonneg_left hdiff_hi (Rat.mul_nonneg (by grind) (by grind))
    have hD_ge : (10 : Rat) * ((Q' : Nat) : Rat) * ((Q' : Nat) : Rat) ≤ ((D : Nat) : Rat) := by
      have hc : (((10 * Q' * Q' : Nat) : Rat)) =
          (10 : Rat) * ((Q' : Nat) : Rat) * ((Q' : Nat) : Rat) := by
        rw [Rat.natCast_mul, Rat.natCast_mul]; rfl
      rw [← hc]
      exact Rat.natCast_le_natCast.mpr hM
    have hm2 : ((Q' : Nat) : Rat) * ((Q' : Nat) : Rat) * ((5 : Rat) / ((D : Nat) : Rat)) ≤
        (1 : Rat) / 2 := by
      have heq_div : ((Q' : Nat) : Rat) * ((Q' : Nat) : Rat) * ((5 : Rat) / ((D : Nat) : Rat)) =
          ((5 : Rat) * ((Q' : Nat) : Rat) * ((Q' : Nat) : Rat)) / ((D : Nat) : Rat) := by
        simp only [Rat.div_def]; grind
      rw [heq_div]
      apply rat_div_le_of_le_mul hD_pos
      have hhalf_nn : (0 : Rat) ≤ (1 : Rat) / 2 := by have := rat_half_pos; grind
      have hm := Rat.mul_le_mul_of_nonneg_left hD_ge hhalf_nn
      have hhalf : ((1 : Rat) / 2) *
          ((10 : Rat) * ((Q' : Nat) : Rat) * ((Q' : Nat) : Rat)) =
          (5 : Rat) * ((Q' : Nat) : Rat) * ((Q' : Nat) : Rat) := by
        have h10 : (10 : Rat) = (2 : Rat) * 5 := by grind
        have h5 : ((1 : Rat) / 2) * (10 : Rat) = 5 := by
          rw [h10]
          calc ((1 : Rat) / 2) * ((2 : Rat) * 5) = (((1 : Rat) / 2) * 2) * 5 := by grind
            _ = 5 := by rw [rat_half_mul_two]; grind
        calc ((1 : Rat) / 2) * ((10 : Rat) * ((Q' : Nat) : Rat) * ((Q' : Nat) : Rat))
            = (((1 : Rat) / 2) * (10 : Rat)) *
              (((Q' : Nat) : Rat) * ((Q' : Nat) : Rat)) := by grind
          _ = (5 : Rat) * ((Q' : Nat) : Rat) * ((Q' : Nat) : Rat) := by rw [h5]; grind
      rw [hhalf] at hm
      exact hm
    exact Rat.le_trans hm1 hm2
  have hprod_ge_half : (1 : Rat) / 2 ≤ ratAbs δ * ratAbs σ := by
    have hN_cast : (N_int : Rat) =
        (P' : Rat) * (P' : Rat) - (2 : Rat) * ((Q' : Nat) : Rat) * ((Q' : Nat) : Rat) := by
      unfold N_int
      rw [Rat.intCast_sub, Rat.intCast_mul, Rat.intCast_mul, Rat.intCast_mul]
      rfl
    have hdecomp : (N_int : Rat) =
        -(δ * σ) - ((Q' : Nat) : Rat) * ((Q' : Nat) : Rat) * ((2 : Rat) - r * r) := by
      rw [hN_cast]
      unfold δ σ
      grind
    have htri : ratAbs (N_int : Rat) ≤
        ratAbs (-(δ * σ)) +
          ratAbs (((Q' : Nat) : Rat) * ((Q' : Nat) : Rat) * ((2 : Rat) - r * r)) := by
      have hs : (N_int : Rat) =
          -(δ * σ) + (-(((Q' : Nat) : Rat) * ((Q' : Nat) : Rat) * ((2 : Rat) - r * r))) := by
        rw [hdecomp]; grind
      have ht := ratAbs_add (-(δ * σ))
        (-(((Q' : Nat) : Rat) * ((Q' : Nat) : Rat) * ((2 : Rat) - r * r)))
      rw [← hs, ratAbs_neg ((((Q' : Nat) : Rat) * ((Q' : Nat) : Rat) * ((2 : Rat) - r * r)))] at ht
      exact ht
    rw [ratAbs_neg, ratAbs_mul] at htri
    have herr_nn : (0 : Rat) ≤ ((Q' : Nat) : Rat) * ((Q' : Nat) : Rat) * ((2 : Rat) - r * r) :=
      Rat.mul_nonneg (Rat.mul_nonneg (by grind) (by grind)) hdiff_nn
    rw [ratAbs_of_nonneg herr_nn] at htri
    have hhalf_sum := rat_half_add_half
    grind
  by_cases hδ1 : (1 : Rat) ≤ ratAbs δ
  · have h10Q_nat : 1 ≤ 10 * Q' := by omega
    have h10Q_ge1 : (1 : Rat) ≤ ((10 * Q' : Nat) : Rat) :=
      Rat.natCast_le_natCast.mpr h10Q_nat
    have hdiv_le1 : (1 : Rat) / ((10 * Q' : Nat) : Rat) ≤ 1 := by
      apply rat_div_le_of_le_mul h10Q_pos
      grind
    exact Rat.le_trans hdiv_le1 hδ1
  · have hσ_le : ratAbs σ ≤ (5 : Rat) * ((Q' : Nat) : Rat) := by
      have hσ_eq : σ = (2 : Rat) * ((Q' : Nat) : Rat) * r + (-δ) := by
        unfold σ δ; grind
      have ht := ratAbs_add ((2 : Rat) * ((Q' : Nat) : Rat) * r) (-δ)
      rw [← hσ_eq, ratAbs_neg] at ht
      have h2Qr_nn : (0 : Rat) ≤ (2 : Rat) * ((Q' : Nat) : Rat) * r :=
        Rat.mul_nonneg (Rat.mul_nonneg (by decide) (by grind)) (by grind)
      rw [ratAbs_of_nonneg h2Qr_nn] at ht
      have h2Qr_le : (2 : Rat) * ((Q' : Nat) : Rat) * r ≤ (4 : Rat) * ((Q' : Nat) : Rat) := by
        have hm := Rat.mul_le_mul_of_nonneg_left hr2
          (show (0 : Rat) ≤ (2 : Rat) * ((Q' : Nat) : Rat) by grind)
        grind
      grind
    have hprod_le : ratAbs δ * ratAbs σ ≤ ratAbs δ * ((5 : Rat) * ((Q' : Nat) : Rat)) :=
      Rat.mul_le_mul_of_nonneg_left hσ_le (ratAbs_nonneg δ)
    have hhalf_le : (1 : Rat) / 2 ≤ ratAbs δ * ((5 : Rat) * ((Q' : Nat) : Rat)) :=
      Rat.le_trans hprod_ge_half hprod_le
    apply rat_div_le_of_le_mul h10Q_pos
    have h10_cast : ((10 * Q' : Nat) : Rat) = (10 : Rat) * ((Q' : Nat) : Rat) := by
      rw [Rat.natCast_mul]; rfl
    rw [h10_cast]
    have hm := rat_mul_le_mul_of_nonneg_right hhalf_le (by decide : (0 : Rat) ≤ 2)
    rw [rat_half_mul_two] at hm
    grind

/-! ### 3. Constructive LeVeque `U₂` `CauchyReal` & Full Galois-Norm Transcendence -/

/-- Growth bound `4 * (m + 1) ≤ 2 ^ factNat (m + 2)` for all `m : Nat`. -/
theorem four_mul_succ_le_two_pow_fact_add_two :
    ∀ m : Nat, 4 * (m + 1) ≤ 2 ^ factNat (m + 2)
  | 0 => by decide
  | m + 1 => by
    have ih := four_mul_succ_le_two_pow_fact_add_two m
    have hm3 : m + 1 + 2 = m + 3 := rfl
    rw [hm3]
    have hgap : factNat (m + 2) + 1 ≤ factNat (m + 3) :=
      factNat_succ_ge_add_one (by omega)
    have hp1 : 2 ^ (factNat (m + 2) + 1) ≤ 2 ^ factNat (m + 3) :=
      nat_pow_mono_exp (by decide) hgap
    rw [Nat.pow_succ] at hp1
    omega

/-- Underlying rational sequence `ξ₂,k = r_k + ∑_{j=1}^{k+1} 2^{-j!}` of LeVeque's `U₂`-number. -/
def levequeU2Seq (k : Nat) : Rat :=
  sqrt2Approx k + liouvilleSeq 2 (k + 1)

/-- Constructive `CauchyReal` for LeVeque's `U₂`-number `ξ₂ = √2 + ∑_{j=1}^∞ 2^{-j!}`. -/
def levequeU2Cauchy : CauchyReal where
  seq := levequeU2Seq
  is_cauchy := fun m n => by
    unfold levequeU2Seq
    have hsplit : (sqrt2Approx m + liouvilleSeq 2 (m + 1)) -
        (sqrt2Approx n + liouvilleSeq 2 (n + 1)) =
        (sqrt2Approx m - sqrt2Approx n) +
          (liouvilleSeq 2 (m + 1) - liouvilleSeq 2 (n + 1)) := by grind
    rw [hsplit]
    have htri := ratAbs_add (sqrt2Approx m - sqrt2Approx n)
      (liouvilleSeq 2 (m + 1) - liouvilleSeq 2 (n + 1))
    have hsqrt_mod := sqrt2Approx_cauchy_bound m n
    have hliouv_one : ∀ a c : Nat, a < c →
        ratAbs (liouvilleSeq 2 (c + 1) - liouvilleSeq 2 (a + 1)) ≤
          (1 : Rat) / ((sqrt2Den a : Nat) : Rat) := by
      intro a c hac
      rcases liouvilleSeq_tail_bounds (b := 2) (by decide) (Nat.succ_lt_succ hac) with ⟨hlo, hhi⟩
      have hp : (0 : Rat) < ((2 ^ factNat (a + 2) : Nat) : Rat) :=
        rat_natCast_pos (Nat.pow_pos (by decide))
      have hnn : (0 : Rat) ≤ liouvilleSeq 2 (c + 1) - liouvilleSeq 2 (a + 1) := by
        have hpos : (0 : Rat) < (1 : Rat) / ((2 ^ factNat (a + 2) : Nat) : Rat) := by
          rw [Rat.div_def]; have := rat_inv_pos hp; grind
        grind
      rw [ratAbs_of_nonneg hnn]
      have hDa_pos : (0 : Rat) < ((sqrt2Den a : Nat) : Rat) :=
        rat_natCast_pos (by unfold sqrt2Den; omega)
      have hgrow : (2 : Rat) * ((sqrt2Den a : Nat) : Rat) ≤
          ((2 ^ factNat (a + 2) : Nat) : Rat) := by
        have hnat : 2 * sqrt2Den a ≤ 2 ^ factNat (a + 2) := by
          unfold sqrt2Den
          have h4 := four_mul_succ_le_two_pow_fact_add_two a
          omega
        have hc : (((2 * sqrt2Den a : Nat) : Rat)) = (2 : Rat) * ((sqrt2Den a : Nat) : Rat) := by
          rw [Rat.natCast_mul]; rfl
        rw [← hc]
        exact Rat.natCast_le_natCast.mpr hnat
      have hdiv : (2 : Rat) / ((2 ^ factNat (a + 2) : Nat) : Rat) ≤
          (1 : Rat) / ((sqrt2Den a : Nat) : Rat) := by
        apply rat_div_le_of_le_mul hp
        rw [Rat.div_def]
        have hm := Rat.mul_le_mul_of_nonneg_left hgrow
          (show (0 : Rat) ≤ (1 : Rat) * (((sqrt2Den a : Nat) : Rat))⁻¹ by
            have := rat_inv_pos hDa_pos; grind)
        have hcan : (1 : Rat) * (((sqrt2Den a : Nat) : Rat))⁻¹ *
            ((2 : Rat) * ((sqrt2Den a : Nat) : Rat)) = 2 := by
          have hc := Rat.inv_mul_cancel ((sqrt2Den a : Nat) : Rat) (by grind)
          calc (1 : Rat) * (((sqrt2Den a : Nat) : Rat))⁻¹ *
                ((2 : Rat) * ((sqrt2Den a : Nat) : Rat))
              = (2 : Rat) * ((((sqrt2Den a : Nat) : Rat))⁻¹ *
                ((sqrt2Den a : Nat) : Rat)) := by grind
            _ = 2 := by rw [hc]; grind
        rw [hcan] at hm
        exact hm
      exact Rat.le_trans hhi hdiv
    have hDm_pos : (0 : Rat) < (1 : Rat) / ((sqrt2Den m : Nat) : Rat) := by
      rw [Rat.div_def]
      have := rat_inv_pos (rat_natCast_pos (show 0 < sqrt2Den m by unfold sqrt2Den; omega))
      grind
    have hDn_pos : (0 : Rat) < (1 : Rat) / ((sqrt2Den n : Nat) : Rat) := by
      rw [Rat.div_def]
      have := rat_inv_pos (rat_natCast_pos (show 0 < sqrt2Den n by unfold sqrt2Den; omega))
      grind
    have hliouv_mod : ratAbs (liouvilleSeq 2 (m + 1) - liouvilleSeq 2 (n + 1)) ≤
        (1 : Rat) / ((sqrt2Den m : Nat) : Rat) + (1 : Rat) / ((sqrt2Den n : Nat) : Rat) := by
      by_cases hlt : m < n
      · have h1 := hliouv_one m n hlt
        have hneg : liouvilleSeq 2 (m + 1) - liouvilleSeq 2 (n + 1) =
            -(liouvilleSeq 2 (n + 1) - liouvilleSeq 2 (m + 1)) := by grind
        rw [hneg, ratAbs_neg]
        grind
      · by_cases hgt : n < m
        · have h1 := hliouv_one n m hgt
          grind
        · have heq : m = n := by omega
          subst heq
          have h0 : liouvilleSeq 2 (m + 1) - liouvilleSeq 2 (m + 1) = 0 := by grind
          have ha0 : ratAbs 0 = 0 := by unfold ratAbs; split <;> grind
          rw [h0, ha0]
          grind
    have hhalf_sum : ∀ k : Nat,
        (1 : Rat) / ((sqrt2Den k : Nat) : Rat) + (1 : Rat) / ((sqrt2Den k : Nat) : Rat) =
          (1 : Rat) / ((k + 1 : Nat) : Rat) := by
      intro k
      unfold sqrt2Den
      rw [Rat.natCast_mul]
      have h2 : (((2 : Nat) : Rat)) = 2 := rfl
      rw [h2]
      have hk_pos : (0 : Rat) < ((k + 1 : Nat) : Rat) := rat_natCast_pos (Nat.succ_pos k)
      simp only [Rat.div_def]
      rw [rat_inv_mul_distrib (by decide) (by grind) (by grind)]
      have h2inv : (2 : Rat) * (2 : Rat)⁻¹ = 1 := Rat.mul_inv_cancel 2 (by decide)
      calc 1 * ((2 : Rat)⁻¹ * (((k + 1 : Nat) : Rat))⁻¹) +
            1 * ((2 : Rat)⁻¹ * (((k + 1 : Nat) : Rat))⁻¹)
          = ((2 : Rat) * (2 : Rat)⁻¹) * (((k + 1 : Nat) : Rat))⁻¹ := by grind
        _ = 1 * (((k + 1 : Nat) : Rat))⁻¹ := by rw [h2inv]
    have h1 := hhalf_sum m
    have h2 := hhalf_sum n
    grind

/-- Pointwise addition of integer polynomials `List Int`. -/
def intPolyAdd : List Int → List Int → List Int
  | [], qs => qs
  | ps, [] => ps
  | p :: ps, q :: qs => (p + q) :: intPolyAdd ps qs

/-- Scalar multiplication of an integer polynomial `List Int`. -/
def intPolyScale (c : Int) (P : List Int) : List Int :=
  P.map (fun a => c * a)

/-- Convolution product of integer polynomials `List Int`. -/
def intPolyMul : List Int → List Int → List Int
  | [], _ => []
  | c :: cs, Q => intPolyAdd (intPolyScale c Q) (0 :: intPolyMul cs Q)

/-- `intPolyToRat (intPolyAdd P Q) = polyAdd (intPolyToRat P) (intPolyToRat Q)`. -/
theorem intPolyToRat_add :
    ∀ (P Q : List Int),
      intPolyToRat (intPolyAdd P Q) = polyAdd (intPolyToRat P) (intPolyToRat Q)
  | [], _ => rfl
  | p :: ps, [] => by cases ps <;> rfl
  | p :: ps, q :: qs => by
    simp only [intPolyAdd, intPolyToRat, polyAdd, Rat.intCast_add]
    rw [intPolyToRat_add ps qs]

/-- `intPolyToRat (intPolyScale c P) = polyScale (c : Rat) (intPolyToRat P)`. -/
theorem intPolyToRat_scale :
    ∀ (c : Int) (P : List Int),
      intPolyToRat (intPolyScale c P) = polyScale (c : Rat) (intPolyToRat P)
  | _, [] => rfl
  | c, p :: ps => by
    change ((c * p : Int) : Rat) :: intPolyToRat (intPolyScale c ps) =
      ((c : Rat) * (p : Rat)) :: polyScale (c : Rat) (intPolyToRat ps)
    rw [Rat.intCast_mul, intPolyToRat_scale c ps]

/-- `intPolyToRat (intPolyMul P Q) = polyMul (intPolyToRat P) (intPolyToRat Q)`. -/
theorem intPolyToRat_mul :
    ∀ (P Q : List Int),
      intPolyToRat (intPolyMul P Q) = polyMul (intPolyToRat P) (intPolyToRat Q)
  | [], _ => rfl
  | c :: cs, Q => by
    unfold intPolyMul
    rw [intPolyToRat_add, intPolyToRat_scale]
    change polyAdd (polyScale (c : Rat) (intPolyToRat Q))
        ((0 : Rat) :: intPolyToRat (intPolyMul cs Q)) =
      polyAdd (polyScale (c : Rat) (intPolyToRat Q))
        ((0 : Rat) :: polyMul (intPolyToRat cs) (intPolyToRat Q))
    rw [intPolyToRat_mul cs Q]

/-- Horner decomposition `P(X + Y) ≡ U_P(X) + Y V_P(X) (mod Y^2 - 2)` over `ℤ[X]`. -/
def quadSplit : List Int → List Int × List Int
  | [] => ([], [])
  | c :: cs =>
    let uv := quadSplit cs
    (intPolyAdd [c] (intPolyAdd (0 :: uv.1) (intPolyScale 2 uv.2)),
     intPolyAdd uv.1 (0 :: uv.2))

/-- Exact remainder quotient `(P(s + r) - (U_P(s) + r V_P(s))) / (r^2 - 2)`. -/
def quadErr : List Int → Rat → Rat → Rat
  | [], _, _ => 0
  | _ :: cs, s, r =>
    evalIntPoly (quadSplit cs).2 s + (s + r) * quadErr cs s r

/-- Galois norm polynomial `N_P(X) = U_P(X)^2 - 2 V_P(X)^2 ∈ ℤ[X]`. -/
def quadNormPoly (P : List Int) : List Int :=
  let uv := quadSplit P
  intPolyAdd (intPolyMul uv.1 uv.1) (intPolyScale (-2) (intPolyMul uv.2 uv.2))

/-- Exact evaluation identity:
`evalIntPoly P (s + r) = evalIntPoly U s + r * evalIntPoly V s + (r^2 - 2) * quadErr P s r`. -/
theorem evalIntPoly_quadSplit :
    ∀ (P : List Int) (s r : Rat),
      evalIntPoly P (s + r) =
        evalIntPoly (quadSplit P).1 s +
        r * evalIntPoly (quadSplit P).2 s +
        (r * r - 2) * quadErr P s r
  | [], _, _ => by
    simp only [evalIntPoly, quadSplit, quadErr]
    grind
  | c :: cs, s, r => by
    have ih := evalIntPoly_quadSplit cs s r
    have hU : evalIntPoly (quadSplit (c :: cs)).1 s =
        (c : Rat) + s * evalIntPoly (quadSplit cs).1 s + 2 * evalIntPoly (quadSplit cs).2 s := by
      rw [← polyEval_intPolyToRat]
      simp only [quadSplit, intPolyToRat_add, intPolyToRat_scale, polyEval_add, polyEval_scale]
      change ((c : Rat) + s * 0) +
        (((0 : Rat) + s * polyEval (intPolyToRat (quadSplit cs).1) s) +
          ((2 : Int) : Rat) * polyEval (intPolyToRat (quadSplit cs).2) s) = _
      rw [polyEval_intPolyToRat, polyEval_intPolyToRat]
      have h2 : (((2 : Int) : Rat)) = 2 := rfl
      rw [h2]
      grind
    have hV : evalIntPoly (quadSplit (c :: cs)).2 s =
        evalIntPoly (quadSplit cs).1 s + s * evalIntPoly (quadSplit cs).2 s := by
      rw [← polyEval_intPolyToRat]
      simp only [quadSplit, intPolyToRat_add, polyEval_add]
      change polyEval (intPolyToRat (quadSplit cs).1) s +
        ((0 : Rat) + s * polyEval (intPolyToRat (quadSplit cs).2) s) = _
      rw [polyEval_intPolyToRat, polyEval_intPolyToRat]
      grind
    have hP : evalIntPoly (c :: cs) (s + r) = (c : Rat) + (s + r) * evalIntPoly cs (s + r) := rfl
    have hE : quadErr (c :: cs) s r =
        evalIntPoly (quadSplit cs).2 s + (s + r) * quadErr cs s r := rfl
    rw [hP, ih, hU, hV, hE]
    grind

/-- Uniform upper bound on `|quadErr P s r|` when `0 ≤ s ≤ 1` and `0 ≤ r ≤ 2`. -/
def quadErrBound : List Int → Nat
  | [] => 0
  | _ :: cs => intPolyL1 (quadSplit cs).2 + 3 * quadErrBound cs

/-- `|quadErr P s r| ≤ quadErrBound P` whenever `0 ≤ s ≤ 1` and `0 ≤ r ≤ 2`. -/
theorem quadErr_abs_le_on_box :
    ∀ (P : List Int) {s r : Rat},
      (0 : Rat) ≤ s → s ≤ 1 → (0 : Rat) ≤ r → r ≤ 2 →
      ratAbs (quadErr P s r) ≤ ((quadErrBound P : Nat) : Rat)
  | [], _, _, _, _, _, _ => by
    simp only [quadErr, quadErrBound]
    have ha0 : ratAbs 0 = 0 := by unfold ratAbs; split <;> grind
    rw [ha0]
    exact Rat.le_refl
  | _ :: cs, s, r, hs0, hs1, hr0, hr2 => by
    simp only [quadErr, quadErrBound]
    have hV := evalIntPoly_abs_le_on_unit (quadSplit cs).2 hs0 hs1
    have ih := quadErr_abs_le_on_box cs hs0 hs1 hr0 hr2
    have htri := ratAbs_add (evalIntPoly (quadSplit cs).2 s) ((s + r) * quadErr cs s r)
    have hsr_nn : (0 : Rat) ≤ s + r := by grind
    have hsr_le3 : s + r ≤ 3 := by grind
    rw [ratAbs_mul, ratAbs_of_nonneg hsr_nn] at htri
    have hmul : (s + r) * ratAbs (quadErr cs s r) ≤ (3 : Rat) * ((quadErrBound cs : Nat) : Rat) :=
      rat_mul_le_mul hsr_le3 ih hsr_nn (Rat.natCast_le_natCast.mpr (Nat.zero_le _))
    rw [Rat.natCast_add, Rat.natCast_mul]
    have h3 : (((3 : Nat) : Rat)) = 3 := rfl
    rw [h3]
    grind

/-- Zero polynomial maps to zero components under `quadSplit`. -/
theorem quadSplit_zero_of_isZero :
    ∀ (P : List Int),
      PolyIsZero (intPolyToRat P) →
      PolyIsZero (intPolyToRat (quadSplit P).1) ∧
      PolyIsZero (intPolyToRat (quadSplit P).2)
  | [], _ => ⟨fun _ => rfl, fun _ => rfl⟩
  | c :: cs, hz => by
    have hc0 : (c : Rat) = 0 := hz 0
    have hcs : PolyIsZero (intPolyToRat cs) := fun k => hz (k + 1)
    rcases quadSplit_zero_of_isZero cs hcs with ⟨hU, hV⟩
    refine ⟨?_, ?_⟩
    · intro k
      simp only [quadSplit, intPolyToRat_add, intPolyToRat_scale, polyCoeff_add, polyCoeff_scale]
      cases k with
      | zero =>
        simp only [intPolyToRat, polyCoeff_cons_zero, hc0, hV 0]
        grind
      | succ m =>
        simp only [intPolyToRat, polyCoeff_cons_succ, polyCoeff_nil, hU m, hV (m + 1)]
        grind
    · intro k
      simp only [quadSplit, intPolyToRat_add, polyCoeff_add]
      cases k with
      | zero =>
        change polyCoeff (intPolyToRat (quadSplit cs).1) 0 + 0 = 0
        rw [hU 0]; grind
      | succ m =>
        change polyCoeff (intPolyToRat (quadSplit cs).1) (m + 1) +
          polyCoeff (intPolyToRat (quadSplit cs).2) m = 0
        rw [hU (m + 1), hV m]; grind

/-- Exact leading-term preservation under `quadSplit`. -/
theorem quadSplit_hasExactDeg :
    ∀ (P : List Int) (d : Nat),
      HasExactDeg (intPolyToRat P) d →
      HasExactDeg (intPolyToRat (quadSplit P).1) d ∧
      polyCoeff (intPolyToRat (quadSplit P).1) d = polyCoeff (intPolyToRat P) d ∧
      (∀ k : Nat, d ≤ k → polyCoeff (intPolyToRat (quadSplit P).2) k = 0)
  | [], d, hd => absurd (polyCoeff_nil d) hd.1
  | c :: cs, 0, hd => by
    have hcs0 : PolyIsZero (intPolyToRat cs) := fun k => hd.2 (k + 1) (Nat.succ_pos k)
    rcases quadSplit_zero_of_isZero cs hcs0 with ⟨hU0, hV0⟩
    have hU_eq0 : polyCoeff (intPolyToRat (quadSplit (c :: cs)).1) 0 = (c : Rat) := by
      simp only [quadSplit, intPolyToRat_add, intPolyToRat_scale, polyCoeff_add, polyCoeff_scale]
      change (c : Rat) + ((0 : Rat) + ((2 : Int) : Rat) * polyCoeff (intPolyToRat (quadSplit cs).2) 0) = _
      rw [hV0 0]
      grind
    have hU_bd : PolyBoundedDeg (intPolyToRat (quadSplit (c :: cs)).1) 0 := by
      intro k hk
      cases k with
      | zero => omega
      | succ m =>
        simp only [quadSplit, intPolyToRat_add, intPolyToRat_scale, polyCoeff_add, polyCoeff_scale]
        change (0 : Rat) + (polyCoeff (intPolyToRat (quadSplit cs).1) m +
          ((2 : Int) : Rat) * polyCoeff (intPolyToRat (quadSplit cs).2) (m + 1)) = 0
        rw [hU0 m, hV0 (m + 1)]
        grind
    have hV_bd : ∀ k : Nat, 0 ≤ k → polyCoeff (intPolyToRat (quadSplit (c :: cs)).2) k = 0 := by
      intro k _
      simp only [quadSplit, intPolyToRat_add, polyCoeff_add]
      cases k with
      | zero =>
        change polyCoeff (intPolyToRat (quadSplit cs).1) 0 + 0 = 0
        rw [hU0 0]; grind
      | succ m =>
        change polyCoeff (intPolyToRat (quadSplit cs).1) (m + 1) +
          polyCoeff (intPolyToRat (quadSplit cs).2) m = 0
        rw [hU0 (m + 1), hV0 m]; grind
    have hc_ne : (c : Rat) ≠ 0 := hd.1
    refine ⟨⟨by rw [hU_eq0]; exact hc_ne, hU_bd⟩, hU_eq0, hV_bd⟩
  | c :: cs, d + 1, hd => by
    have hcs_deg : HasExactDeg (intPolyToRat cs) d := by
      refine ⟨hd.1, ?_⟩
      intro k hk
      exact hd.2 (k + 1) (Nat.succ_lt_succ hk)
    rcases quadSplit_hasExactDeg cs d hcs_deg with ⟨hU_deg, hU_lead, hV_van⟩
    have hU'_lead : polyCoeff (intPolyToRat (quadSplit (c :: cs)).1) (d + 1) =
        polyCoeff (intPolyToRat (c :: cs)) (d + 1) := by
      simp only [quadSplit, intPolyToRat_add, intPolyToRat_scale, polyCoeff_add, polyCoeff_scale]
      change (0 : Rat) + (polyCoeff (intPolyToRat (quadSplit cs).1) d +
        ((2 : Int) : Rat) * polyCoeff (intPolyToRat (quadSplit cs).2) (d + 1)) =
        polyCoeff (intPolyToRat cs) d
      rw [hU_lead, hV_van (d + 1) (by omega)]
      grind
    have hU'_bd : PolyBoundedDeg (intPolyToRat (quadSplit (c :: cs)).1) (d + 1) := by
      intro k hk
      cases k with
      | zero => omega
      | succ m =>
        simp only [quadSplit, intPolyToRat_add, intPolyToRat_scale, polyCoeff_add, polyCoeff_scale]
        change (0 : Rat) + (polyCoeff (intPolyToRat (quadSplit cs).1) m +
          ((2 : Int) : Rat) * polyCoeff (intPolyToRat (quadSplit cs).2) (m + 1)) = 0
        rw [hU_deg.2 m (by omega), hV_van (m + 1) (by omega)]
        grind
    have hV'_van : ∀ k : Nat, d + 1 ≤ k →
        polyCoeff (intPolyToRat (quadSplit (c :: cs)).2) k = 0 := by
      intro k hk
      cases k with
      | zero => omega
      | succ m =>
        simp only [quadSplit, intPolyToRat_add, polyCoeff_add]
        change polyCoeff (intPolyToRat (quadSplit cs).1) (m + 1) +
          polyCoeff (intPolyToRat (quadSplit cs).2) m = 0
        rw [hU_deg.2 (m + 1) (by omega), hV_van m (by omega)]
        grind
    refine ⟨⟨by rw [hU'_lead]; exact hd.1, hU'_bd⟩, hU'_lead, hV'_van⟩

/-- For every non-zero `P : List Int`, its Galois norm polynomial `quadNormPoly P` is non-zero! -/
theorem quadNormPoly_nonZero {P : List Int} (hP : IntPolyNonZero P) :
    IntPolyNonZero (quadNormPoly P) := by
  have hbd : PolyBoundedDeg (intPolyToRat P) P.length := by
    intro k hk
    apply polyCoeff_eq_zero_of_length_le
    rw [length_intPolyToRat]
    omega
  have hex : ∃ k ≤ P.length, polyCoeff (intPolyToRat P) k ≠ 0 := by
    apply Classical.byContradiction
    intro hall
    apply hP
    intro k
    by_cases hle : k ≤ P.length
    · apply Classical.byContradiction
      intro hne
      exact hall ⟨k, hle, hne⟩
    · exact hbd k (by omega)
  rcases exists_hasExactDeg_of_bounded P.length (intPolyToRat P) hbd hex with ⟨d, _, hPdeg⟩
  rcases quadSplit_hasExactDeg P d hPdeg with ⟨hUdeg, _, hVvan⟩
  have hU2_deg : HasExactDeg (polyMul (intPolyToRat (quadSplit P).1) (intPolyToRat (quadSplit P).1))
      (d + d) := hasExactDeg_mul hUdeg hUdeg
  have hV2_zero_at_2d :
      polyCoeff (polyMul (intPolyToRat (quadSplit P).2) (intPolyToRat (quadSplit P).2)) (d + d) = 0 := by
    rw [polyCoeff_mul]
    have hc : finSum (d + d + 1) (fun i =>
        polyCoeff (intPolyToRat (quadSplit P).2) i *
          polyCoeff (intPolyToRat (quadSplit P).2) (d + d - i)) =
        finSum (d + d + 1) (fun _ => 0) := by
      refine finSum_congr (d + d + 1) ?_
      intro i _
      by_cases hi : d ≤ i
      · rw [hVvan i hi]; grind
      · rw [hVvan (d + d - i) (by omega)]; grind
    rw [hc, finSum_const_zero]
  intro hnorm_zero
  have hcoeff_2d := hnorm_zero (d + d)
  unfold quadNormPoly at hcoeff_2d
  rw [intPolyToRat_add, intPolyToRat_scale, intPolyToRat_mul, intPolyToRat_mul,
      polyCoeff_add, polyCoeff_scale, hV2_zero_at_2d] at hcoeff_2d
  have hU2_0 : polyCoeff (polyMul (intPolyToRat (quadSplit P).1) (intPolyToRat (quadSplit P).1))
      (d + d) = 0 := by grind
  exact hU2_deg.1 hU2_0

/-- **Full Transcendence of LeVeque's `ξ₂` (`levequeU2_transcendental`)**:
`levequeU2Cauchy` (`√2 + ∑_{j=1}^∞ 2^{-j!}`) is not an algebraic Cauchy root of **any** non-zero
integer polynomial `P ∈ ℤ[X]` of **any** degree. -/
theorem levequeU2_transcendental : ¬ IsAlgebraicCauchy levequeU2Cauchy := by
  rintro ⟨P, hP_nz, htends⟩
  apply liouvilleCauchy_transcendental (b := 2) (by decide)
  refine ⟨quadNormPoly P, quadNormPoly_nonZero hP_nz, ?_⟩
  let U := (quadSplit P).1
  let V := (quadSplit P).2
  let CU : Nat := intPolyL1 U
  let CV : Nat := intPolyL1 V
  let CE : Nat := quadErrBound P
  let C_conj : Nat := CU + 2 * CV + 1
  let C_rem : Nat := CE * C_conj + CV * CV + 1
  intro ε hε
  have h2_pos : (0 : Rat) < 2 := by decide
  have hhalf_pos : (0 : Rat) < ε / 2 := by
    rw [Rat.div_def]; exact rat_mul_pos hε (rat_inv_pos h2_pos)
  have hCconj_pos : (0 : Rat) < ((C_conj : Nat) : Rat) := rat_natCast_pos (by unfold C_conj; omega)
  have hCrem_pos : (0 : Rat) < ((C_rem : Nat) : Rat) := rat_natCast_pos (by unfold C_rem; omega)
  have hε1_pos : (0 : Rat) < (ε / 2) / ((C_conj : Nat) : Rat) := by
    rw [Rat.div_def]; exact rat_mul_pos hhalf_pos (rat_inv_pos hCconj_pos)
  rcases htends ((ε / 2) / ((C_conj : Nat) : Rat)) hε1_pos with ⟨N₁, hN₁⟩
  let D_target : Nat := (((5 : Rat) * ((C_rem : Nat) : Rat)) / (ε / 2)).num.natAbs + 2
  refine ⟨Nat.max (N₁ + 1) (D_target + 1), fun K hK => ?_⟩
  have hK_ge1 : 1 ≤ K :=
    Nat.le_trans (Nat.succ_pos N₁) (Nat.le_trans (Nat.le_max_left _ _) hK)
  cases K with
  | zero => omega
  | succ M =>
    have hM_ge_N₁ : N₁ ≤ M := by
      have h1 : N₁ + 1 ≤ M + 1 := Nat.le_trans (Nat.le_max_left _ _) hK
      omega
    have hM_ge_Dt : D_target ≤ M := by
      have h1 : D_target + 1 ≤ M + 1 := Nat.le_trans (Nat.le_max_right _ _) hK
      omega
    let s := liouvilleSeq 2 (M + 1)
    let r := sqrt2Approx M
    rcases liouvilleSeq_in_unit (b := 2) (by decide) (M + 1) with ⟨hs0, hs1⟩
    rcases sqrt2Approx_sq_enclosure M with ⟨hr1, hr2, hrd_nn, hrd_hi⟩
    have hr0 : (0 : Rat) ≤ r := by grind
    have hnorm_eval : evalIntPoly (quadNormPoly P) s =
        evalIntPoly P (levequeU2Cauchy.seq M) * (evalIntPoly U s - r * evalIntPoly V s) +
        ((2 : Rat) - r * r) *
          (quadErr P s r * (evalIntPoly U s - r * evalIntPoly V s) -
            evalIntPoly V s * evalIntPoly V s) := by
      have hNP : evalIntPoly (quadNormPoly P) s =
          evalIntPoly U s * evalIntPoly U s - 2 * (evalIntPoly V s * evalIntPoly V s) := by
        rw [← polyEval_intPolyToRat]
        unfold quadNormPoly
        simp only [intPolyToRat_add, intPolyToRat_scale, intPolyToRat_mul,
                   polyEval_add, polyEval_scale, polyEval_mul]
        rw [polyEval_intPolyToRat, polyEval_intPolyToRat]
        have hm2 : (((-2 : Int) : Rat)) = -2 := rfl
        rw [hm2]
        grind
      have hseq0 : levequeU2Cauchy.seq M = r + s := rfl
      have hseq : levequeU2Cauchy.seq M = s + r := by rw [hseq0]; grind
      rw [hNP, hseq, evalIntPoly_quadSplit P s r]
      grind
    change ratAbs (evalIntPoly (quadNormPoly P) s) ≤ ε
    rw [hnorm_eval]
    have htri := ratAbs_add
      (evalIntPoly P (levequeU2Cauchy.seq M) * (evalIntPoly U s - r * evalIntPoly V s))
      (((2 : Rat) - r * r) *
        (quadErr P s r * (evalIntPoly U s - r * evalIntPoly V s) -
          evalIntPoly V s * evalIntPoly V s))
    have hU_le := evalIntPoly_abs_le_on_unit U hs0 hs1
    have hV_le := evalIntPoly_abs_le_on_unit V hs0 hs1
    have hE_le := quadErr_abs_le_on_box P hs0 hs1 hr0 hr2
    have hconj_le : ratAbs (evalIntPoly U s - r * evalIntPoly V s) ≤ ((C_conj : Nat) : Rat) := by
      have hs_eq : evalIntPoly U s - r * evalIntPoly V s =
          evalIntPoly U s + (-(r * evalIntPoly V s)) := by grind
      have ht := ratAbs_add (evalIntPoly U s) (-(r * evalIntPoly V s))
      rw [← hs_eq, ratAbs_neg, ratAbs_mul, ratAbs_of_nonneg hr0] at ht
      have hrV : r * ratAbs (evalIntPoly V s) ≤ 2 * ((CV : Nat) : Rat) :=
        rat_mul_le_mul hr2 hV_le hr0 (Rat.natCast_le_natCast.mpr (Nat.zero_le _))
      unfold C_conj
      rw [Rat.natCast_add, Rat.natCast_add, Rat.natCast_mul]
      have h2 : (((2 : Nat) : Rat)) = 2 := rfl
      have h1 : (((1 : Nat) : Rat)) = 1 := rfl
      rw [h2, h1]
      grind
    have hrem_le : ratAbs (quadErr P s r * (evalIntPoly U s - r * evalIntPoly V s) -
        evalIntPoly V s * evalIntPoly V s) ≤ ((C_rem : Nat) : Rat) := by
      have hs_eq : quadErr P s r * (evalIntPoly U s - r * evalIntPoly V s) -
          evalIntPoly V s * evalIntPoly V s =
          quadErr P s r * (evalIntPoly U s - r * evalIntPoly V s) +
            (-(evalIntPoly V s * evalIntPoly V s)) := by grind
      have ht := ratAbs_add (quadErr P s r * (evalIntPoly U s - r * evalIntPoly V s))
        (-(evalIntPoly V s * evalIntPoly V s))
      rw [← hs_eq, ratAbs_neg, ratAbs_mul, ratAbs_mul] at ht
      have hm1 : ratAbs (quadErr P s r) * ratAbs (evalIntPoly U s - r * evalIntPoly V s) ≤
          ((CE : Nat) : Rat) * ((C_conj : Nat) : Rat) :=
        rat_mul_le_mul hE_le hconj_le (ratAbs_nonneg _) (by grind)
      have hm2 : ratAbs (evalIntPoly V s) * ratAbs (evalIntPoly V s) ≤
          ((CV : Nat) : Rat) * ((CV : Nat) : Rat) :=
        rat_mul_le_mul hV_le hV_le (ratAbs_nonneg _) (Rat.natCast_le_natCast.mpr (Nat.zero_le _))
      unfold C_rem
      rw [Rat.natCast_add, Rat.natCast_add, Rat.natCast_mul, Rat.natCast_mul]
      have h1 : (((1 : Nat) : Rat)) = 1 := rfl
      rw [h1]
      grind
    have hterm1 : ratAbs (evalIntPoly P (levequeU2Cauchy.seq M) *
        (evalIntPoly U s - r * evalIntPoly V s)) ≤ ε / 2 := by
      rw [ratAbs_mul]
      have hP_le := hN₁ M hM_ge_N₁
      have hm := rat_mul_le_mul hP_le hconj_le (ratAbs_nonneg _) (by grind)
      have hcan : ((ε / 2) / ((C_conj : Nat) : Rat)) * ((C_conj : Nat) : Rat) = ε / 2 := by
        rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ (by grind)]
        grind
      rw [hcan] at hm
      exact hm
    have hterm2 : ratAbs (((2 : Rat) - r * r) *
        (quadErr P s r * (evalIntPoly U s - r * evalIntPoly V s) -
          evalIntPoly V s * evalIntPoly V s)) ≤ ε / 2 := by
      rw [ratAbs_mul, ratAbs_of_nonneg hrd_nn]
      have hm := rat_mul_le_mul hrd_hi hrem_le hrd_nn (by grind)
      have hDM_ge : (((5 : Rat) * ((C_rem : Nat) : Rat)) / (ε / 2)) ≤
          ((sqrt2Den M : Nat) : Rat) := by
        have hceil := rat_le_num_natAbs (((5 : Rat) * ((C_rem : Nat) : Rat)) / (ε / 2))
        have hnat : D_target ≤ sqrt2Den M := by unfold sqrt2Den; omega
        have hstep : (((((5 : Rat) * ((C_rem : Nat) : Rat)) / (ε / 2)).num.natAbs : Nat) : Rat) ≤
            ((D_target : Nat) : Rat) := Rat.natCast_le_natCast.mpr (by unfold D_target; omega)
        exact Rat.le_trans hceil (Rat.le_trans hstep (Rat.natCast_le_natCast.mpr hnat))
      have hDM_pos : (0 : Rat) < ((sqrt2Den M : Nat) : Rat) :=
        rat_natCast_pos (by unfold sqrt2Den; omega)
      have hrhs : ((5 : Rat) / ((sqrt2Den M : Nat) : Rat)) * ((C_rem : Nat) : Rat) ≤ ε / 2 := by
        have heq_div : ((5 : Rat) / ((sqrt2Den M : Nat) : Rat)) * ((C_rem : Nat) : Rat) =
            ((5 : Rat) * ((C_rem : Nat) : Rat)) / ((sqrt2Den M : Nat) : Rat) := by
          simp only [Rat.div_def]; grind
        rw [heq_div]
        apply rat_div_le_of_le_mul hDM_pos
        have hm2 := Rat.mul_le_mul_of_nonneg_left hDM_ge (by grind : (0 : Rat) ≤ ε / 2)
        have hcan : (ε / 2) * (((5 : Rat) * ((C_rem : Nat) : Rat)) / (ε / 2)) =
            (5 : Rat) * ((C_rem : Nat) : Rat) := by
          rw [Rat.div_def]
          have hc := Rat.mul_inv_cancel (ε / 2) (by grind)
          calc (ε / 2) * (((5 : Rat) * ((C_rem : Nat) : Rat)) * (ε / 2)⁻¹)
              = ((5 : Rat) * ((C_rem : Nat) : Rat)) * ((ε / 2) * (ε / 2)⁻¹) := by grind
            _ = (5 : Rat) * ((C_rem : Nat) : Rat) := by rw [hc]; grind
        rw [hcan] at hm2
        exact hm2
      exact Rat.le_trans hm hrhs
    have hsum_eps : ε / 2 + ε / 2 = ε := by
      simp only [Rat.div_def]
      have hc := Rat.mul_inv_cancel (2 : Rat) (by decide)
      calc ε * (2 : Rat)⁻¹ + ε * (2 : Rat)⁻¹ = ε * ((2 : Rat) * (2 : Rat)⁻¹) := by grind
        _ = ε := by rw [hc]; grind
    grind

/-! ### 4. LeVeque's Factorial Window Selection, Degree-1 Repulsion & Degree-2 Super-Approximation -/

/-- Upward search for the smallest `K ≥ cur` satisfying `target ≤ (2 ^ (K!)) ^ (K - 1)`. -/
def findLeVequeKAux (target cur : Nat) : Nat → Nat
  | 0 => cur
  | fuel + 1 =>
    if target ≤ (2 ^ factNat cur) ^ (cur - 1) then cur
    else findLeVequeKAux target (cur + 1) fuel

/-- Canonical LeVeque factorial index `K(H) ≥ 4` for linear polynomial height `H ≥ 1`. -/
def findLeVequeK (H : Nat) : Nat :=
  findLeVequeKAux (40 * H * H) 4 (40 * H * H)

/-- **LeVeque's Factorial Window Lemma (`findLeVequeK_spec`)**:
For every `H ≥ 1`, `K := findLeVequeK H` satisfies `4 ≤ K`,
`40 * H^2 * (2^(K!))^2 ≤ 2^((K+1)!)`, and `2^(K!) ≤ 16777216 * H^4`. -/
theorem findLeVequeK_spec {H : Nat} (hH : 1 ≤ H) :
    let K := findLeVequeK H
    4 ≤ K ∧
    40 * H * H * (2 ^ factNat K * 2 ^ factNat K) ≤ 2 ^ factNat (K + 1) ∧
    2 ^ factNat K ≤ 16777216 * (H * H * H * H) := by
  let target := 40 * H * H
  have haux : ∀ (fuel cur : Nat),
      4 ≤ cur →
      target ≤ (2 ^ factNat (cur + fuel)) ^ (cur + fuel - 1) →
      (4 < cur → (2 ^ factNat (cur - 1)) ^ (cur - 2) < target) →
      4 ≤ findLeVequeKAux target cur fuel ∧
      target ≤ (2 ^ factNat (findLeVequeKAux target cur fuel)) ^
        (findLeVequeKAux target cur fuel - 1) ∧
      (findLeVequeKAux target cur fuel = 4 ∨
        (4 < findLeVequeKAux target cur fuel ∧
          (2 ^ factNat (findLeVequeKAux target cur fuel - 1)) ^
            (findLeVequeKAux target cur fuel - 2) < target)) := by
    intro fuel
    induction fuel with
    | zero =>
      intro cur hcur4 hend hprev
      simp only [Nat.add_zero, findLeVequeKAux] at hend ⊢
      refine ⟨hcur4, hend, ?_⟩
      by_cases heq4 : cur = 4
      · exact Or.inl heq4
      · have hgt4 : 4 < cur := by omega
        exact Or.inr ⟨hgt4, hprev hgt4⟩
    | succ f ih =>
      intro cur hcur4 hend hprev
      by_cases hok : target ≤ (2 ^ factNat cur) ^ (cur - 1)
      · have hstep : findLeVequeKAux target cur (f + 1) = cur := by
          change (if target ≤ (2 ^ factNat cur) ^ (cur - 1) then cur else findLeVequeKAux target (cur + 1) f) = cur
          simp only [hok, ↓reduceIte]
        rw [hstep]
        refine ⟨hcur4, hok, ?_⟩
        by_cases heq4 : cur = 4
        · exact Or.inl heq4
        · have hgt4 : 4 < cur := by omega
          exact Or.inr ⟨hgt4, hprev hgt4⟩
      · have hstep : findLeVequeKAux target cur (f + 1) = findLeVequeKAux target (cur + 1) f := by
          change (if target ≤ (2 ^ factNat cur) ^ (cur - 1) then cur else findLeVequeKAux target (cur + 1) f) =
            findLeVequeKAux target (cur + 1) f
          simp only [hok, ↓reduceIte]
        rw [hstep]
        have hend' : target ≤ (2 ^ factNat (cur + 1 + f)) ^ (cur + 1 + f - 1) := by
          have ha : cur + 1 + f = cur + (f + 1) := by omega
          rw [ha]; exact hend
        refine ih (cur + 1) (by omega) hend' ?_
        intro _
        have hc1 : cur + 1 - 1 = cur := by omega
        have hc2 : cur + 1 - 2 = cur - 1 := by omega
        rw [hc1, hc2]
        omega
  have hend_top : target ≤ (2 ^ factNat (4 + target)) ^ (4 + target - 1) := by
    have h1 : 2 * (4 + target) ≤ 2 ^ factNat (4 + target) := by
      have hrw : 4 + target = (3 + target) + 1 := by omega
      rw [hrw]
      exact two_mul_succ_le_pow_fact (b := 2) (by decide) (3 + target)
    have hbase_ge : target ≤ 2 ^ factNat (4 + target) := by omega
    have hpow_ge : 2 ^ factNat (4 + target) ≤
        (2 ^ factNat (4 + target)) ^ (4 + target - 1) := by
      have hs : 1 ≤ 4 + target - 1 := by omega
      simpa using nat_pow_mono_exp (Nat.pow_pos (by decide)) hs
    exact Nat.le_trans hbase_ge hpow_ge
  rcases haux target 4 (Nat.le_refl 4) hend_top (fun h => by omega) with ⟨hK4, hK_dom, hK_min⟩
  change 4 ≤ findLeVequeK H at hK4
  change target ≤ (2 ^ factNat (findLeVequeK H)) ^ (findLeVequeK H - 1) at hK_dom
  change findLeVequeK H = 4 ∨
    (4 < findLeVequeK H ∧
      (2 ^ factNat (findLeVequeK H - 1)) ^ (findLeVequeK H - 2) < target) at hK_min
  let K := findLeVequeK H
  have hB_next : 40 * H * H * (2 ^ factNat K * 2 ^ factNat K) ≤ 2 ^ factNat (K + 1) := by
    have hm := Nat.mul_le_mul_right (2 ^ factNat K * 2 ^ factNat K) hK_dom
    have hrhs_eq : (2 ^ factNat K) ^ (K - 1) * (2 ^ factNat K * 2 ^ factNat K) =
        2 ^ factNat (K + 1) := by
      have h2 : 2 ^ factNat K * 2 ^ factNat K = (2 ^ factNat K) ^ 2 := by
        rw [Nat.pow_succ, Nat.pow_one]
      rw [h2, ← Nat.pow_add, ← Nat.pow_mul]
      have hexp : factNat K * (K - 1 + 2) = factNat (K + 1) := by
        have hk1 : K - 1 + 2 = K + 1 := by omega
        rw [hk1, factNat_succ_eq, Nat.mul_comm]
      rw [hexp]
    rw [hrhs_eq] at hm
    exact hm
  have hB_upper : 2 ^ factNat K ≤ 16777216 * (H * H * H * H) := by
    cases hK_min with
    | inl h4 =>
      have hK_eq : K = 4 := h4
      rw [hK_eq]
      have hf4 : 2 ^ factNat 4 = 16777216 := by decide
      rw [hf4]
      have hH4_pos : 1 ≤ H * H * H * H :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hH hH) hH) hH
      have hm := Nat.mul_le_mul_left 16777216 hH4_pos
      rw [Nat.mul_one] at hm
      exact hm
    | inr hgt =>
      rcases hgt with ⟨hK_gt4, hprev_lt⟩
      let Bprev := 2 ^ factNat (K - 1)
      have hBK_eq : 2 ^ factNat K = Bprev ^ K := by
        have hK_succ : K = (K - 1) + 1 := by omega
        have hf : factNat K = factNat (K - 1) * K := by
          conv => lhs; rw [hK_succ, factNat_succ_eq]
          rw [← hK_succ, Nat.mul_comm]
        rw [hf, Nat.pow_mul]
      have hK_le_2 : K ≤ (K - 2) * 2 := by omega
      have hBprev_pos : 1 ≤ Bprev := Nat.pow_pos (by decide)
      have hpow_le : Bprev ^ K ≤ Bprev ^ ((K - 2) * 2) :=
        nat_pow_mono_exp hBprev_pos hK_le_2
      rw [Nat.pow_mul] at hpow_le
      have hprev_le : Bprev ^ (K - 2) ≤ target := Nat.le_of_lt hprev_lt
      have hsq_le : (Bprev ^ (K - 2)) ^ 2 ≤ target * target := by
        rw [Nat.pow_succ, Nat.pow_one]
        exact Nat.mul_le_mul hprev_le hprev_le
      have ht_sq : target * target = 1600 * (H * H * H * H) := by
        unfold target
        grind
      have h1600_le : 1600 * (H * H * H * H) ≤ 16777216 * (H * H * H * H) :=
        Nat.mul_le_mul_right _ (by decide)
      rw [hBK_eq]
      exact Nat.le_trans hpow_le (Nat.le_trans hsq_le (by rw [ht_sq]; exact h1600_le))
  exact ⟨hK4, hB_next, hB_upper⟩

/-- `1 ≤ intPolyHeight P` for every `P : List Int`. -/
theorem intPolyHeight_pos : ∀ P : List Int, 1 ≤ intPolyHeight P
  | [] => Nat.le_refl 1
  | c :: cs => Nat.le_trans (intPolyHeight_pos cs) (Nat.le_max_right c.natAbs _)

/-- **Uniform Degree-1 Mahler Upper Bound on `levequeU2Cauchy` (`levequeU2_mahler_deg1_upper_bound`)**:
`MahlerUpperBound levequeU2Cauchy 1 9` holds with explicit constant `c = 1 / (20 * 2^48)`. -/
theorem levequeU2_mahler_deg1_upper_bound :
    MahlerUpperBound levequeU2Cauchy 1 9 := by
  let C_big : Nat := 20 * 16777216 * 16777216
  let c : Rat := (1 : Rat) / ((C_big : Nat) : Rat)
  have hC_pos : (0 : Rat) < ((C_big : Nat) : Rat) := rat_natCast_pos (by unfold C_big; decide)
  have hc_pos : (0 : Rat) < c := by
    unfold c; rw [Rat.div_def]; exact rat_mul_pos (by decide) (rat_inv_pos hC_pos)
  refine ⟨c, hc_pos, ?_⟩
  intro P hdeg hnz _
  let H := intPolyHeight P
  have hH_pos : 1 ≤ H := intPolyHeight_pos P
  have hH_rpos : (0 : Rat) < ((H : Nat) : Rat) := rat_natCast_pos hH_pos
  have hH9_pos : (0 : Rat) < ratPow ((H : Nat) : Rat) 9 := ratPow_pos hH_rpos 9
  have hc_le_one : c / ratPow ((H : Nat) : Rat) 9 ≤ 1 := by
    apply rat_div_le_of_le_mul hH9_pos
    have hH9_ge1 : (1 : Rat) ≤ ratPow ((H : Nat) : Rat) 9 := by
      have hm := ratPow_mono (by decide) (Rat.natCast_le_natCast.mpr hH_pos) 9
      have h1c : (((1 : Nat) : Rat)) = 1 := rfl
      rw [h1c, ratPow_one_base] at hm
      exact hm
    have hc_le1 : c ≤ 1 := by
      unfold c
      apply rat_div_le_of_le_mul hC_pos
      have hC_ge1 : (1 : Rat) ≤ ((C_big : Nat) : Rat) :=
        Rat.natCast_le_natCast.mpr (by unfold C_big; decide)
      grind
    grind
  cases P with
  | nil =>
    exfalso; exact hnz (fun _ => rfl)
  | cons a₀ rest =>
    cases rest with
    | nil =>
      have ha₀_ne : a₀ ≠ 0 := by
        intro h0; subst h0; exact hnz (fun k => by cases k <;> rfl)
      refine ⟨0, fun M _ => ?_⟩
      change c / ratPow ((H : Nat) : Rat) 9 ≤ ratAbs ((a₀ : Rat) + levequeU2Cauchy.seq M * 0)
      have h0 : (a₀ : Rat) + levequeU2Cauchy.seq M * 0 = (a₀ : Rat) := by grind
      rw [h0, ratAbs_intCast]
      have ha1 : (1 : Rat) ≤ ((a₀.natAbs : Nat) : Rat) :=
        Rat.natCast_le_natCast.mpr (Int.natAbs_pos.mpr ha₀_ne)
      exact Rat.le_trans hc_le_one ha1
    | cons a₁ tail =>
      cases tail with
      | cons a₂ tail₂ =>
        change (a₁ :: a₂ :: tail₂).length ≤ 1 at hdeg
        simp at hdeg
      | nil =>
        by_cases ha₁0 : a₁ = 0
        · subst ha₁0
          have ha₀_ne : a₀ ≠ 0 := by
            intro h0; subst h0
            exact hnz (fun k => by cases k with | zero => rfl | succ m => cases m <;> rfl)
          refine ⟨0, fun M _ => ?_⟩
          dsimp only
          rw [evalIntPoly_pair]
          have h0 : (a₀ : Rat) + ((0 : Int) : Rat) * levequeU2Cauchy.seq M = (a₀ : Rat) := by
            change (a₀ : Rat) + 0 * _ = _; grind
          rw [h0, ratAbs_intCast]
          have ha1 : (1 : Rat) ≤ ((a₀.natAbs : Nat) : Rat) :=
            Rat.natCast_le_natCast.mpr (Int.natAbs_pos.mpr ha₀_ne)
          exact Rat.le_trans hc_le_one ha1
        · let q : Nat := a₁.natAbs
          let p : Int := if 0 ≤ a₁ then -a₀ else a₀
          have hq_pos : 1 ≤ q := Int.natAbs_pos.mpr ha₁0
          have hq_le_H : q ≤ H := by
            change a₁.natAbs ≤ Nat.max a₀.natAbs (Nat.max a₁.natAbs 1)
            exact Nat.le_trans (Nat.le_max_left a₁.natAbs 1) (Nat.le_max_right a₀.natAbs _)
          have heval_abs : ∀ x : Rat,
              ratAbs (evalIntPoly [a₀, a₁] x) = ratAbs (((q : Nat) : Rat) * x - (p : Rat)) := by
            intro x
            rw [evalIntPoly_pair]
            cases a₁ with
            | ofNat m =>
              have hp_eq : p = -a₀ := by unfold p; simp
              have hq_eq : ((q : Nat) : Rat) = ((Int.ofNat m : Int) : Rat) := rfl
              rw [hp_eq, hq_eq, Rat.intCast_neg]
              have heq_in : (a₀ : Rat) + ((Int.ofNat m : Int) : Rat) * x =
                  ((Int.ofNat m : Int) : Rat) * x - -(a₀ : Rat) := by grind
              rw [heq_in]
            | negSucc m =>
              have hm_neg : ¬ (0 ≤ Int.negSucc m) := by omega
              have hp_eq : p = a₀ := by unfold p; simp [hm_neg]
              have hq_eq : ((q : Nat) : Rat) = ((m + 1 : Nat) : Rat) := rfl
              have ha1_eq : ((Int.negSucc m : Int) : Rat) = -((m + 1 : Nat) : Rat) := rfl
              rw [hp_eq, hq_eq, ha1_eq]
              have heq_neg : (a₀ : Rat) + (-((m + 1 : Nat) : Rat)) * x =
                  -(((m + 1 : Nat) : Rat) * x - (a₀ : Rat)) := by grind
              rw [heq_neg, ratAbs_neg]
          rcases findLeVequeK_spec hH_pos with ⟨_, hBK_dom, hBK_upper⟩
          let K := findLeVequeK H
          let BK := 2 ^ factNat K
          let AK := liouvilleClearedNat 2 K
          let Q' : Nat := q * BK
          let P' : Int := p * (BK : Int) - (q : Int) * (AK : Int)
          have hBK_pos : 1 ≤ BK := Nat.pow_pos (by decide)
          have hQ'_pos : 1 ≤ Q' := Nat.mul_pos hq_pos hBK_pos
          refine ⟨K + 10 * Q' * Q', fun M hM => ?_⟩
          dsimp only
          rw [heval_abs]
          change c / ratPow ((H : Nat) : Rat) 9 ≤
            ratAbs (((q : Nat) : Rat) * (sqrt2Approx M + liouvilleSeq 2 (M + 1)) - (p : Rat))
          have hDM_ge : 10 * Q' * Q' ≤ sqrt2Den M := by unfold sqrt2Den; omega
          have hrep := sqrt2_linear_repulsion P' hQ'_pos hDM_ge
          have hBK_rpos : (0 : Rat) < ((BK : Nat) : Rat) := rat_natCast_pos hBK_pos
          have hq_rpos : (0 : Rat) < ((q : Nat) : Rat) := rat_natCast_pos hq_pos
          have hsK_eq := liouvilleSeq_eq_div (b := 2) (by decide) K
          have hhead_eq : ((q : Nat) : Rat) * (sqrt2Approx M + liouvilleSeq 2 K) - (p : Rat) =
              (((Q' : Nat) : Rat) * sqrt2Approx M - (P' : Rat)) / ((BK : Nat) : Rat) := by
            rw [hsK_eq]
            have hQ_cast : ((Q' : Nat) : Rat) = ((q : Nat) : Rat) * ((BK : Nat) : Rat) :=
              Rat.natCast_mul q BK
            have hP_cast : (P' : Rat) =
                (p : Rat) * ((BK : Nat) : Rat) - ((q : Nat) : Rat) * ((AK : Nat) : Rat) := by
              unfold P'
              rw [Rat.intCast_sub, Rat.intCast_mul, Rat.intCast_mul]
              rfl
            rw [hQ_cast, hP_cast]
            simp only [Rat.div_def]
            have hcan := Rat.mul_inv_cancel ((BK : Nat) : Rat) (by grind)
            calc ((q : Nat) : Rat) *
                  (sqrt2Approx M + ((AK : Nat) : Rat) * (((BK : Nat) : Rat))⁻¹) - (p : Rat)
                = ((q : Nat) : Rat) * sqrt2Approx M * (((BK : Nat) : Rat) * (((BK : Nat) : Rat))⁻¹) +
                  ((q : Nat) : Rat) * ((AK : Nat) : Rat) * (((BK : Nat) : Rat))⁻¹ -
                  (p : Rat) * (((BK : Nat) : Rat) * (((BK : Nat) : Rat))⁻¹) := by
                  rw [hcan]; grind
              _ = (((q : Nat) : Rat) * ((BK : Nat) : Rat) * sqrt2Approx M -
                    ((p : Rat) * ((BK : Nat) : Rat) - ((q : Nat) : Rat) * ((AK : Nat) : Rat))) *
                  (((BK : Nat) : Rat))⁻¹ := by grind
          have hhead_ge : (1 : Rat) / ((10 * q * (BK * BK) : Nat) : Rat) ≤
              ratAbs (((q : Nat) : Rat) * (sqrt2Approx M + liouvilleSeq 2 K) - (p : Rat)) := by
            rw [hhead_eq]
            have hrhs_div : (((Q' : Nat) : Rat) * sqrt2Approx M - (P' : Rat)) / ((BK : Nat) : Rat) =
                (((Q' : Nat) : Rat) * sqrt2Approx M - (P' : Rat)) * (((BK : Nat) : Rat))⁻¹ :=
              Rat.div_def _ _
            rw [hrhs_div, ratAbs_mul]
            have hinv_pos : (0 : Rat) < (((BK : Nat) : Rat))⁻¹ := rat_inv_pos hBK_rpos
            have hinv_nn : (0 : Rat) ≤ (((BK : Nat) : Rat))⁻¹ := by grind
            rw [ratAbs_of_nonneg hinv_nn]
            have hm := rat_mul_le_mul_of_nonneg_right hrep hinv_nn
            have hl : ((1 : Rat) / ((10 * Q' : Nat) : Rat)) * (((BK : Nat) : Rat))⁻¹ =
                (1 : Rat) / ((10 * q * (BK * BK) : Nat) : Rat) := by
              have hnat : 10 * Q' * BK = 10 * q * (BK * BK) := by unfold Q'; grind
              rw [← hnat, Rat.natCast_mul (10 * Q') BK]
              simp only [Rat.div_def]
              have h10Q_pos : (0 : Rat) < ((10 * Q' : Nat) : Rat) :=
                rat_natCast_pos (by omega)
              rw [rat_inv_mul_distrib (by grind) (by grind) (by grind)]
              grind
            rw [hl] at hm
            exact hm
          rcases liouvilleSeq_tail_bounds (b := 2) (by decide) (K := K) (M := M + 1) (by omega)
            with ⟨ht_lo, ht_hi⟩
          have hp_next : (0 : Rat) < ((2 ^ factNat (K + 1) : Nat) : Rat) :=
            rat_natCast_pos (Nat.pow_pos (by decide))
          have ht_nn : (0 : Rat) ≤ liouvilleSeq 2 (M + 1) - liouvilleSeq 2 K := by
            have := rat_inv_pos hp_next
            rw [Rat.div_def] at ht_lo
            grind
          have htail_le : ratAbs (((q : Nat) : Rat) * (liouvilleSeq 2 (M + 1) - liouvilleSeq 2 K)) ≤
              (1 : Rat) / ((20 * q * (BK * BK) : Nat) : Rat) := by
            rw [ratAbs_mul, ratAbs_of_nonneg (by grind), ratAbs_of_nonneg ht_nn]
            have hm1 : ((q : Nat) : Rat) * (liouvilleSeq 2 (M + 1) - liouvilleSeq 2 K) ≤
                ((2 * q : Nat) : Rat) / ((2 ^ factNat (K + 1) : Nat) : Rat) := by
              have hm := Rat.mul_le_mul_of_nonneg_left ht_hi (by grind : (0 : Rat) ≤ ((q : Nat) : Rat))
              rw [Rat.natCast_mul]
              have h2 : (((2 : Nat) : Rat)) = 2 := rfl
              rw [h2]
              simp only [Rat.div_def] at hm ⊢
              grind
            have hq_dom_nat : (2 * q) * (20 * q * (BK * BK)) ≤ 2 ^ factNat (K + 1) := by
              have hqq : q * q ≤ H * H := Nat.mul_le_mul hq_le_H hq_le_H
              have h40 : (2 * q) * (20 * q * (BK * BK)) = 40 * (q * q) * (BK * BK) := by grind
              rw [h40]
              have h40_le : 40 * (q * q) * (BK * BK) ≤ 40 * H * H * (BK * BK) := by
                have ha : 40 * H * H = 40 * (H * H) := Nat.mul_assoc 40 H H
                rw [ha]
                exact Nat.mul_le_mul_right (BK * BK) (Nat.mul_le_mul_left 40 hqq)
              exact Nat.le_trans h40_le hBK_dom
            have h20_pos : (0 : Rat) < ((20 * q * (BK * BK) : Nat) : Rat) :=
              rat_natCast_pos (Nat.mul_pos (Nat.mul_pos (by decide) hq_pos)
                (Nat.mul_pos hBK_pos hBK_pos))
            have hm2 : ((2 * q : Nat) : Rat) / ((2 ^ factNat (K + 1) : Nat) : Rat) ≤
                (1 : Rat) / ((20 * q * (BK * BK) : Nat) : Rat) := by
              apply rat_div_le_of_le_mul hp_next
              rw [Rat.div_def]
              have hdom_rat : ((2 * q : Nat) : Rat) * ((20 * q * (BK * BK) : Nat) : Rat) ≤
                  ((2 ^ factNat (K + 1) : Nat) : Rat) := by
                rw [← Rat.natCast_mul]
                exact Rat.natCast_le_natCast.mpr hq_dom_nat
              have hm := Rat.mul_le_mul_of_nonneg_left hdom_rat
                (show (0 : Rat) ≤ (1 : Rat) * (((20 * q * (BK * BK) : Nat) : Rat))⁻¹ by
                  have := rat_inv_pos h20_pos; grind)
              have hcan : (1 : Rat) * (((20 * q * (BK * BK) : Nat) : Rat))⁻¹ *
                  (((2 * q : Nat) : Rat) * ((20 * q * (BK * BK) : Nat) : Rat)) =
                  ((2 * q : Nat) : Rat) := by
                have hc := Rat.inv_mul_cancel ((20 * q * (BK * BK) : Nat) : Rat) (by grind)
                calc (1 : Rat) * (((20 * q * (BK * BK) : Nat) : Rat))⁻¹ *
                      (((2 * q : Nat) : Rat) * ((20 * q * (BK * BK) : Nat) : Rat))
                    = ((2 * q : Nat) : Rat) *
                      ((((20 * q * (BK * BK) : Nat) : Rat))⁻¹ *
                        ((20 * q * (BK * BK) : Nat) : Rat)) := by grind
                  _ = ((2 * q : Nat) : Rat) := by rw [hc]; grind
              rw [hcan] at hm
              exact hm
            exact Rat.le_trans hm1 hm2
          have hnet_ge : (1 : Rat) / ((20 * q * (BK * BK) : Nat) : Rat) ≤
              ratAbs (((q : Nat) : Rat) * (sqrt2Approx M + liouvilleSeq 2 (M + 1)) - (p : Rat)) := by
            have hdecomp : ((q : Nat) : Rat) * (sqrt2Approx M + liouvilleSeq 2 K) - (p : Rat) =
                (((q : Nat) : Rat) * (sqrt2Approx M + liouvilleSeq 2 (M + 1)) - (p : Rat)) +
                  (-(((q : Nat) : Rat) * (liouvilleSeq 2 (M + 1) - liouvilleSeq 2 K))) := by grind
            have ht := ratAbs_add
              (((q : Nat) : Rat) * (sqrt2Approx M + liouvilleSeq 2 (M + 1)) - (p : Rat))
              (-(((q : Nat) : Rat) * (liouvilleSeq 2 (M + 1) - liouvilleSeq 2 K)))
            rw [← hdecomp, ratAbs_neg] at ht
            have hdouble : (1 : Rat) / ((20 * q * (BK * BK) : Nat) : Rat) +
                (1 : Rat) / ((20 * q * (BK * BK) : Nat) : Rat) =
                (1 : Rat) / ((10 * q * (BK * BK) : Nat) : Rat) := by
              have h2_20 : 20 * q * (BK * BK) = 2 * (10 * q * (BK * BK)) := by grind
              rw [h2_20, Rat.natCast_mul]
              have h2 : (((2 : Nat) : Rat)) = 2 := rfl
              rw [h2]
              have h10_pos : (0 : Rat) < ((10 * q * (BK * BK) : Nat) : Rat) :=
                rat_natCast_pos (Nat.mul_pos (Nat.mul_pos (by decide) hq_pos)
                  (Nat.mul_pos hBK_pos hBK_pos))
              simp only [Rat.div_def]
              rw [rat_inv_mul_distrib (by decide) (by grind) (by grind)]
              have hc := Rat.mul_inv_cancel (2 : Rat) (by decide)
              calc 1 * ((2 : Rat)⁻¹ * (((10 * q * (BK * BK) : Nat) : Rat))⁻¹) +
                    1 * ((2 : Rat)⁻¹ * (((10 * q * (BK * BK) : Nat) : Rat))⁻¹)
                  = ((2 : Rat) * (2 : Rat)⁻¹) * (((10 * q * (BK * BK) : Nat) : Rat))⁻¹ := by grind
                _ = 1 * (((10 * q * (BK * BK) : Nat) : Rat))⁻¹ := by rw [hc]
            rw [← hdouble] at hhead_ge
            grind
          have hc_le_net : c / ratPow ((H : Nat) : Rat) 9 ≤
              (1 : Rat) / ((20 * q * (BK * BK) : Nat) : Rat) := by
            have h20_pos : (0 : Rat) < ((20 * q * (BK * BK) : Nat) : Rat) :=
              rat_natCast_pos (Nat.mul_pos (Nat.mul_pos (by decide) hq_pos)
                (Nat.mul_pos hBK_pos hBK_pos))
            have hdenom_le_nat : 20 * q * (BK * BK) ≤ C_big * (H ^ 9) := by
              have hBK2 : BK * BK ≤ (16777216 * (H * H * H * H)) * (16777216 * (H * H * H * H)) :=
                Nat.mul_le_mul hBK_upper hBK_upper
              have h1 : 20 * q * (BK * BK) ≤ 20 * H * (BK * BK) :=
                Nat.mul_le_mul_right (BK * BK) (Nat.mul_le_mul_left 20 hq_le_H)
              have h2 : 20 * H * (BK * BK) ≤
                  20 * H * ((16777216 * (H * H * H * H)) * (16777216 * (H * H * H * H))) :=
                Nat.mul_le_mul_left (20 * H) hBK2
              have h9_eq : 20 * H * ((16777216 * (H * H * H * H)) * (16777216 * (H * H * H * H))) =
                  C_big * (H ^ 9) := by
                unfold C_big
                have hp9 : H ^ 9 = H * (H * H * H * H) * (H * H * H * H) := by
                  simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc]
                rw [hp9]
                grind
              rw [← h9_eq]
              exact Nat.le_trans h1 h2
            have hdenom_le_rat : ((20 * q * (BK * BK) : Nat) : Rat) ≤
                ((C_big : Nat) : Rat) * ratPow ((H : Nat) : Rat) 9 := by
              rw [← natCast_pow_eq_ratPow H 9, ← Rat.natCast_mul]
              exact Rat.natCast_le_natCast.mpr hdenom_le_nat
            have heq_lhs : c / ratPow ((H : Nat) : Rat) 9 =
                (1 : Rat) / (((C_big : Nat) : Rat) * ratPow ((H : Nat) : Rat) 9) := by
              unfold c
              simp only [Rat.div_def]
              rw [rat_inv_mul_distrib (by grind) (by grind) (by grind)]
              grind
            rw [heq_lhs]
            apply rat_div_le_of_le_mul (rat_mul_pos hC_pos hH9_pos)
            rw [Rat.div_def]
            have hm := Rat.mul_le_mul_of_nonneg_left hdenom_le_rat
              (show (0 : Rat) ≤ (1 : Rat) * (((20 * q * (BK * BK) : Nat) : Rat))⁻¹ by
                have := rat_inv_pos h20_pos; grind)
            have hcan : (1 : Rat) * (((20 * q * (BK * BK) : Nat) : Rat))⁻¹ *
                ((20 * q * (BK * BK) : Nat) : Rat) = 1 := by
              rw [Rat.mul_assoc, Rat.inv_mul_cancel _ (by grind)]
              grind
            rw [hcan] at hm
            exact hm
          exact Rat.le_trans hc_le_net hnet_ge

/-- Quadratic annihilator `Q_K(X) = (A_K^2 - 2 B_K^2) - 2 A_K B_K X + B_K^2 X^2` at stage `K`. -/
def levequeQuadPoly (K : Nat) : List Int :=
  let AK : Int := (liouvilleClearedNat 2 K : Int)
  let BK : Int := (2 ^ factNat K : Int)
  [AK * AK - 2 * BK * BK, -2 * AK * BK, BK * BK]

/-- **Degree-2 Super-Polynomial Mahler Approximation (`levequeU2_not_mahler_deg2_bounded`)**:
For every exponent `w : Nat`, `¬ MahlerUpperBound levequeU2Cauchy 2 w`. -/
theorem levequeU2_not_mahler_deg2_bounded (w : Nat) :
    ¬ MahlerUpperBound levequeU2Cauchy 2 w := by
  rintro ⟨c, hc_pos, hbound⟩
  let cInvNat : Nat := ((1 : Rat) / c).num.natAbs + 1
  let K : Nat := 2 * w + 12 * (2 ^ w) * cInvNat + 5
  let BK : Nat := 2 ^ factNat K
  let AK : Nat := liouvilleClearedNat 2 K
  let Bnext : Nat := 2 ^ factNat (K + 1)
  let QK : List Int := levequeQuadPoly K
  have hBK_pos : 1 ≤ BK := Nat.pow_pos (by decide)
  have hBK2_pos : 1 ≤ BK * BK := Nat.mul_pos hBK_pos hBK_pos
  have hBK_rpos : (0 : Rat) < ((BK : Nat) : Rat) := rat_natCast_pos hBK_pos
  have hBK_rnn : (0 : Rat) ≤ ((BK : Nat) : Rat) := by grind
  have hBn_rpos : (0 : Rat) < ((Bnext : Nat) : Rat) :=
    rat_natCast_pos (Nat.pow_pos (by decide))
  have hdeg : polyDeg QK ≤ 2 := by
    unfold QK levequeQuadPoly polyDeg
    exact Nat.le_refl 2
  have hQK_nz : IntPolyNonZero QK := by
    intro hz
    have h2 := hz 2
    change ((((BK : Int) * (BK : Int) : Int) : Rat)) = 0 at h2
    rw [Rat.intCast_mul] at h2
    have hBK_cast : (((BK : Int) : Rat)) = ((BK : Nat) : Rat) := rfl
    rw [hBK_cast] at h2
    have hpos := rat_mul_pos hBK_rpos hBK_rpos
    grind
  have heval_QK : ∀ M : Nat,
      evalIntPoly QK (levequeU2Cauchy.seq M) =
        ((BK : Nat) : Rat) * ((BK : Nat) : Rat) *
          ((sqrt2Approx M * sqrt2Approx M - 2) +
            (liouvilleSeq 2 (M + 1) - liouvilleSeq 2 K) *
              (2 * sqrt2Approx M + (liouvilleSeq 2 (M + 1) - liouvilleSeq 2 K))) := by
    intro M
    let xM : Rat := sqrt2Approx M + liouvilleSeq 2 (M + 1)
    change ((((AK : Int) * (AK : Int) - 2 * (BK : Int) * (BK : Int) : Int) : Rat)) +
        xM * (((((-2 : Int) * (AK : Int) * (BK : Int) : Int) : Rat)) +
          xM * (((((BK : Int) * (BK : Int) : Int) : Rat)) + xM * 0)) =
      ((BK : Nat) : Rat) * ((BK : Nat) : Rat) *
        ((sqrt2Approx M * sqrt2Approx M - 2) +
          (liouvilleSeq 2 (M + 1) - liouvilleSeq 2 K) *
            (2 * sqrt2Approx M + (liouvilleSeq 2 (M + 1) - liouvilleSeq 2 K)))
    have hsK := liouvilleSeq_eq_div (b := 2) (by decide) K
    have hmul : ((BK : Nat) : Rat) * liouvilleSeq 2 K = ((AK : Nat) : Rat) := by
      rw [hsK]
      change ((BK : Nat) : Rat) * (((AK : Nat) : Rat) / ((BK : Nat) : Rat)) = _
      rw [Rat.div_def]
      have hc1 := Rat.mul_inv_cancel ((BK : Nat) : Rat) (by grind)
      calc ((BK : Nat) : Rat) * (((AK : Nat) : Rat) * (((BK : Nat) : Rat))⁻¹)
          = (((BK : Nat) : Rat) * (((BK : Nat) : Rat))⁻¹) * ((AK : Nat) : Rat) := by grind
        _ = ((AK : Nat) : Rat) := by rw [hc1]; grind
    simp only [Rat.intCast_sub, Rat.intCast_mul]
    have hAK_c : (((AK : Int) : Rat)) = ((BK : Nat) : Rat) * liouvilleSeq 2 K := hmul.symm
    have hBK_c : (((BK : Int) : Rat)) = ((BK : Nat) : Rat) := rfl
    have hm2 : (((-2 : Int) : Rat)) = -2 := rfl
    have hp2 : (((2 : Int) : Rat)) = 2 := rfl
    rw [hAK_c, hBK_c, hm2, hp2]
    unfold xM
    grind
  have hnot0 : ¬ SeqTendsToZero (fun M => evalIntPoly QK (levequeU2Cauchy.seq M)) := by
    let δ₀ : Rat := (((BK : Nat) : Rat) * ((BK : Nat) : Rat)) / ((Bnext : Nat) : Rat)
    have hδ₀_pos : (0 : Rat) < δ₀ := by
      unfold δ₀; rw [Rat.div_def]
      exact rat_mul_pos (rat_mul_pos hBK_rpos hBK_rpos) (rat_inv_pos hBn_rpos)
    apply not_tendsToZero_of_eventuallyGeAbs hδ₀_pos
    refine ⟨K + 5 * Bnext, fun M hM => ?_⟩
    dsimp only
    rw [heval_QK M]
    rcases sqrt2Approx_sq_enclosure M with ⟨hr1, _, hrd_nn, hrd_hi⟩
    rcases liouvilleSeq_tail_bounds (b := 2) (by decide) (K := K) (M := M + 1) (by omega)
      with ⟨ht_lo, _⟩
    have ht_nn : (0 : Rat) ≤ liouvilleSeq 2 (M + 1) - liouvilleSeq 2 K := by
      have := rat_inv_pos hBn_rpos
      rw [Rat.div_def] at ht_lo
      grind
    have h2r_ge2 : (2 : Rat) ≤ 2 * sqrt2Approx M + (liouvilleSeq 2 (M + 1) - liouvilleSeq 2 K) := by
      grind
    have hpos_part : (2 : Rat) / ((Bnext : Nat) : Rat) ≤
        (liouvilleSeq 2 (M + 1) - liouvilleSeq 2 K) *
          (2 * sqrt2Approx M + (liouvilleSeq 2 (M + 1) - liouvilleSeq 2 K)) := by
      have hm := rat_mul_le_mul ht_lo h2r_ge2
        (by rw [Rat.div_def]; have := rat_inv_pos hBn_rpos; grind) (by grind)
      change ((1 : Rat) / ((Bnext : Nat) : Rat)) * 2 ≤ _ at hm
      have hl : ((1 : Rat) / ((Bnext : Nat) : Rat)) * 2 = (2 : Rat) / ((Bnext : Nat) : Rat) := by
        simp only [Rat.div_def]; grind
      rw [hl] at hm
      exact hm
    have herr_le : (2 : Rat) - sqrt2Approx M * sqrt2Approx M ≤
        (1 : Rat) / ((Bnext : Nat) : Rat) := by
      have hDM_pos : (0 : Rat) < ((sqrt2Den M : Nat) : Rat) :=
        rat_natCast_pos (by unfold sqrt2Den; omega)
      have hDM_ge : (5 : Rat) * ((Bnext : Nat) : Rat) ≤ ((sqrt2Den M : Nat) : Rat) := by
        have hnat : 5 * Bnext ≤ sqrt2Den M := by unfold sqrt2Den; omega
        have hc : (((5 * Bnext : Nat) : Rat)) = (5 : Rat) * ((Bnext : Nat) : Rat) := by
          rw [Rat.natCast_mul]; rfl
        rw [← hc]
        exact Rat.natCast_le_natCast.mpr hnat
      have h5 : (5 : Rat) / ((sqrt2Den M : Nat) : Rat) ≤ (1 : Rat) / ((Bnext : Nat) : Rat) := by
        apply rat_div_le_of_le_mul hDM_pos
        rw [Rat.div_def]
        have hm := Rat.mul_le_mul_of_nonneg_left hDM_ge
          (show (0 : Rat) ≤ (1 : Rat) * (((Bnext : Nat) : Rat))⁻¹ by
            have := rat_inv_pos hBn_rpos; grind)
        have hcan : (1 : Rat) * (((Bnext : Nat) : Rat))⁻¹ * ((5 : Rat) * ((Bnext : Nat) : Rat)) = 5 := by
          have hc := Rat.inv_mul_cancel ((Bnext : Nat) : Rat) (by grind)
          calc (1 : Rat) * (((Bnext : Nat) : Rat))⁻¹ * ((5 : Rat) * ((Bnext : Nat) : Rat))
              = (5 : Rat) * ((((Bnext : Nat) : Rat))⁻¹ * ((Bnext : Nat) : Rat)) := by grind
            _ = 5 := by rw [hc]; grind
        rw [hcan] at hm
        exact hm
      exact Rat.le_trans hrd_hi h5
    have hinner_ge : (1 : Rat) / ((Bnext : Nat) : Rat) ≤
        (sqrt2Approx M * sqrt2Approx M - 2) +
          (liouvilleSeq 2 (M + 1) - liouvilleSeq 2 K) *
            (2 * sqrt2Approx M + (liouvilleSeq 2 (M + 1) - liouvilleSeq 2 K)) := by
      have h11 : (1 : Rat) / ((Bnext : Nat) : Rat) + (1 : Rat) / ((Bnext : Nat) : Rat) =
          (2 : Rat) / ((Bnext : Nat) : Rat) := by
        simp only [Rat.div_def]; grind
      grind
    have hinner_nn : (0 : Rat) ≤
        (sqrt2Approx M * sqrt2Approx M - 2) +
          (liouvilleSeq 2 (M + 1) - liouvilleSeq 2 K) *
            (2 * sqrt2Approx M + (liouvilleSeq 2 (M + 1) - liouvilleSeq 2 K)) := by
      have hp : (0 : Rat) < (1 : Rat) / ((Bnext : Nat) : Rat) := by
        rw [Rat.div_def]; have := rat_inv_pos hBn_rpos; grind
      grind
    have hprod_nn : (0 : Rat) ≤ ((BK : Nat) : Rat) * ((BK : Nat) : Rat) :=
      Rat.mul_nonneg hBK_rnn hBK_rnn
    rw [ratAbs_mul, ratAbs_of_nonneg hprod_nn, ratAbs_of_nonneg hinner_nn]
    have hm := Rat.mul_le_mul_of_nonneg_left hinner_ge hprod_nn
    unfold δ₀
    simp only [Rat.div_def] at hm ⊢
    grind
  rcases hbound QK hdeg hQK_nz hnot0 with ⟨N₀, hN₀⟩
  let M := Nat.max N₀ (K + 5 * Bnext)
  have hlower : c / ratPow ((intPolyHeight QK : Nat) : Rat) w ≤
      ratAbs (evalIntPoly QK (levequeU2Cauchy.seq M)) :=
    hN₀ M (Nat.le_max_left N₀ _)
  have hM_big : K + 5 * Bnext ≤ M := Nat.le_max_right N₀ _
  have hH_le : intPolyHeight QK ≤ 2 * (BK * BK) := by
    have hAK_le : AK ≤ BK := liouvilleClearedNat_le_pow (b := 2) (by decide) K
    change Nat.max (((AK : Int) * (AK : Int) - 2 * (BK : Int) * (BK : Int)).natAbs)
        (Nat.max (((-2 : Int) * (AK : Int) * (BK : Int)).natAbs)
          (Nat.max (((BK : Int) * (BK : Int)).natAbs) 1)) ≤
      2 * (BK * BK)
    have hc0 : ((AK : Int) * (AK : Int) - 2 * (BK : Int) * (BK : Int)).natAbs ≤ 2 * (BK * BK) := by
      have hsq : AK * AK ≤ BK * BK := Nat.mul_le_mul hAK_le hAK_le
      have heq : (AK : Int) * (AK : Int) - 2 * (BK : Int) * (BK : Int) =
          -(((2 * (BK * BK) - AK * AK : Nat) : Int)) := by
        rw [Int.natCast_sub (by omega), Int.natCast_mul, Int.natCast_mul, Int.natCast_mul]
        grind
      rw [heq, Int.natAbs_neg]
      change 2 * (BK * BK) - AK * AK ≤ 2 * (BK * BK)
      omega
    have hc1 : ((-2 : Int) * (AK : Int) * (BK : Int)).natAbs ≤ 2 * (BK * BK) := by
      have hpr : AK * BK ≤ BK * BK := Nat.mul_le_mul_right BK hAK_le
      have heq : (-2 : Int) * (AK : Int) * (BK : Int) = -(((2 * (AK * BK) : Nat) : Int)) := by
        rw [Int.natCast_mul, Int.natCast_mul]
        grind
      rw [heq, Int.natAbs_neg]
      change 2 * (AK * BK) ≤ 2 * (BK * BK)
      omega
    have hc2 : ((BK : Int) * (BK : Int)).natAbs ≤ 2 * (BK * BK) := by
      have heq : (BK : Int) * (BK : Int) = ((BK * BK : Nat) : Int) := (Int.natCast_mul BK BK).symm
      rw [heq]
      change BK * BK ≤ 2 * (BK * BK)
      omega
    have hm_le : ∀ a b t : Nat, a ≤ t → b ≤ t → Nat.max a b ≤ t := by
      intro a b t ha hb
      have hd : Nat.max a b = if a ≤ b then b else a := rfl
      rw [hd]; split <;> omega
    exact hm_le _ _ _ hc0 (hm_le _ _ _ hc1 (hm_le _ _ _ hc2 (by omega)))
  have h2BK2_pos : 0 < 2 * (BK * BK) := by omega
  have hlower2 : c / ratPow ((2 * (BK * BK) : Nat) : Rat) w ≤
      c / ratPow ((intPolyHeight QK : Nat) : Rat) w := by
    have hHq_pos : (0 : Rat) < ((intPolyHeight QK : Nat) : Rat) :=
      rat_natCast_pos (intPolyHeight_pos QK)
    have hHq_nn : (0 : Rat) ≤ ((intPolyHeight QK : Nat) : Rat) :=
      Rat.natCast_le_natCast.mpr (Nat.zero_le _)
    have hpw1_pos : (0 : Rat) < ratPow ((intPolyHeight QK : Nat) : Rat) w :=
      ratPow_pos hHq_pos w
    have hpw2_pos : (0 : Rat) < ratPow ((2 * (BK * BK) : Nat) : Rat) w :=
      ratPow_pos (rat_natCast_pos h2BK2_pos) w
    have hpw_mono : ratPow ((intPolyHeight QK : Nat) : Rat) w ≤
        ratPow ((2 * (BK * BK) : Nat) : Rat) w :=
      ratPow_mono hHq_nn (Rat.natCast_le_natCast.mpr hH_le) w
    apply rat_div_le_of_le_mul hpw2_pos
    rw [Rat.div_def]
    have hc_nn : (0 : Rat) ≤ c := Rat.le_of_lt hc_pos
    have hinv_nn : (0 : Rat) ≤ (ratPow ((intPolyHeight QK : Nat) : Rat) w)⁻¹ :=
      Rat.le_of_lt (rat_inv_pos hpw1_pos)
    have hm := Rat.mul_le_mul_of_nonneg_left hpw_mono (Rat.mul_nonneg hc_nn hinv_nn)
    have hcan : c * (ratPow ((intPolyHeight QK : Nat) : Rat) w)⁻¹ *
        ratPow ((intPolyHeight QK : Nat) : Rat) w = c := by
      rw [Rat.mul_assoc, Rat.inv_mul_cancel _ (by grind)]; grind
    rw [hcan] at hm
    exact hm
  have hupper : ratAbs (evalIntPoly QK (levequeU2Cauchy.seq M)) ≤
      ((12 * (BK * BK) : Nat) : Rat) / ((Bnext : Nat) : Rat) := by
    rw [heval_QK M]
    rcases sqrt2Approx_sq_enclosure M with ⟨hr1, hr2, hrd_nn, hrd_hi⟩
    rcases liouvilleSeq_tail_bounds (b := 2) (by decide) (K := K) (M := M + 1) (by omega)
      with ⟨ht_lo, ht_hi⟩
    have ht_nn : (0 : Rat) ≤ liouvilleSeq 2 (M + 1) - liouvilleSeq 2 K := by
      have := rat_inv_pos hBn_rpos
      rw [Rat.div_def] at ht_lo
      grind
    have ht_le1 : liouvilleSeq 2 (M + 1) - liouvilleSeq 2 K ≤ 1 := by
      rcases liouvilleSeq_in_unit (b := 2) (by decide) (M + 1) with ⟨_, h1⟩
      rcases liouvilleSeq_in_unit (b := 2) (by decide) K with ⟨h0, _⟩
      grind
    have herr_le : (2 : Rat) - sqrt2Approx M * sqrt2Approx M ≤
        (1 : Rat) / ((Bnext : Nat) : Rat) := by
      have hDM_pos : (0 : Rat) < ((sqrt2Den M : Nat) : Rat) :=
        rat_natCast_pos (by unfold sqrt2Den; omega)
      have hDM_ge : (5 : Rat) * ((Bnext : Nat) : Rat) ≤ ((sqrt2Den M : Nat) : Rat) := by
        have hnat : 5 * Bnext ≤ sqrt2Den M := by unfold sqrt2Den; omega
        have hc : (((5 * Bnext : Nat) : Rat)) = (5 : Rat) * ((Bnext : Nat) : Rat) := by
          rw [Rat.natCast_mul]; rfl
        rw [← hc]; exact Rat.natCast_le_natCast.mpr hnat
      have h5 : (5 : Rat) / ((sqrt2Den M : Nat) : Rat) ≤ (1 : Rat) / ((Bnext : Nat) : Rat) := by
        apply rat_div_le_of_le_mul hDM_pos
        rw [Rat.div_def]
        have hm := Rat.mul_le_mul_of_nonneg_left hDM_ge
          (show (0 : Rat) ≤ (1 : Rat) * (((Bnext : Nat) : Rat))⁻¹ by
            have := rat_inv_pos hBn_rpos; grind)
        have hcan : (1 : Rat) * (((Bnext : Nat) : Rat))⁻¹ * ((5 : Rat) * ((Bnext : Nat) : Rat)) = 5 := by
          have hc := Rat.inv_mul_cancel ((Bnext : Nat) : Rat) (by grind)
          calc (1 : Rat) * (((Bnext : Nat) : Rat))⁻¹ * ((5 : Rat) * ((Bnext : Nat) : Rat))
              = (5 : Rat) * ((((Bnext : Nat) : Rat))⁻¹ * ((Bnext : Nat) : Rat)) := by grind
            _ = 5 := by rw [hc]; grind
        rw [hcan] at hm; exact hm
      exact Rat.le_trans hrd_hi h5
    have hinner_abs : ratAbs ((sqrt2Approx M * sqrt2Approx M - 2) +
        (liouvilleSeq 2 (M + 1) - liouvilleSeq 2 K) *
          (2 * sqrt2Approx M + (liouvilleSeq 2 (M + 1) - liouvilleSeq 2 K))) ≤
        (12 : Rat) / ((Bnext : Nat) : Rat) := by
      have ht := ratAbs_add (sqrt2Approx M * sqrt2Approx M - 2)
        ((liouvilleSeq 2 (M + 1) - liouvilleSeq 2 K) *
          (2 * sqrt2Approx M + (liouvilleSeq 2 (M + 1) - liouvilleSeq 2 K)))
      have hneg_eq : sqrt2Approx M * sqrt2Approx M - 2 =
          -((2 : Rat) - sqrt2Approx M * sqrt2Approx M) := by grind
      rw [hneg_eq, ratAbs_neg, ratAbs_of_nonneg hrd_nn] at ht
      have h2r_nn : (0 : Rat) ≤ 2 * sqrt2Approx M + (liouvilleSeq 2 (M + 1) - liouvilleSeq 2 K) := by
        grind
      have h2r_le5 : 2 * sqrt2Approx M + (liouvilleSeq 2 (M + 1) - liouvilleSeq 2 K) ≤ 5 := by grind
      rw [ratAbs_mul, ratAbs_of_nonneg ht_nn, ratAbs_of_nonneg h2r_nn] at ht
      have hm := rat_mul_le_mul ht_hi h2r_le5 ht_nn (by decide)
      have h10 : ((2 : Rat) / ((Bnext : Nat) : Rat)) * 5 = (10 : Rat) / ((Bnext : Nat) : Rat) := by
        simp only [Rat.div_def]; grind
      rw [h10] at hm
      have h1_10 : (1 : Rat) / ((Bnext : Nat) : Rat) + (10 : Rat) / ((Bnext : Nat) : Rat) ≤
          (12 : Rat) / ((Bnext : Nat) : Rat) := by
        simp only [Rat.div_def]
        have hi := rat_inv_pos hBn_rpos
        have hm11 := Rat.mul_le_mul_of_nonneg_right (by decide : (11 : Rat) ≤ 12)
          (by grind : (0 : Rat) ≤ (((Bnext : Nat) : Rat))⁻¹)
        grind
      grind
    have hprod_nn : (0 : Rat) ≤ ((BK : Nat) : Rat) * ((BK : Nat) : Rat) :=
      Rat.mul_nonneg hBK_rnn hBK_rnn
    rw [ratAbs_mul, ratAbs_of_nonneg hprod_nn]
    have hm := Rat.mul_le_mul_of_nonneg_left hinner_abs hprod_nn
    rw [Rat.natCast_mul 12 (BK * BK), Rat.natCast_mul BK BK]
    have h12 : (((12 : Nat) : Rat)) = 12 := rfl
    rw [h12]
    simp only [Rat.div_def] at hm ⊢
    grind
  have hcomb : c / ratPow ((2 * (BK * BK) : Nat) : Rat) w ≤
      ((12 * (BK * BK) : Nat) : Rat) / ((Bnext : Nat) : Rat) :=
    Rat.le_trans hlower2 (Rat.le_trans hlower hupper)
  have hdom_nat : 12 * (BK * BK) * ((2 * (BK * BK)) ^ w) * BK ≤ Bnext := by
    have h2w_split : (2 * (BK * BK)) ^ w = (2 ^ w) * ((BK * BK) ^ w) := Nat.mul_pow 2 (BK * BK) w
    have hBK_gt : 12 * (2 ^ w) ≤ BK := by
      have h1 : 2 * K ≤ 2 ^ factNat K := by
        have hk : K = (K - 1) + 1 := by unfold K; omega
        rw [hk]; exact two_mul_succ_le_pow_fact (b := 2) (by decide) (K - 1)
      have hc1 : 1 ≤ cInvNat := by unfold cInvNat; omega
      have _ := Nat.mul_le_mul_left (12 * (2 ^ w)) hc1
      have h2 : 12 * (2 ^ w) ≤ 2 * K := by unfold K; omega
      exact Nat.le_trans h2 h1
    have hlhs_le : 12 * (BK * BK) * ((2 * (BK * BK)) ^ w) * BK ≤
        BK * (BK * BK) * ((BK * BK) ^ w) * BK := by
      rw [h2w_split]
      have hcomm : 12 * (BK * BK) * ((2 ^ w) * ((BK * BK) ^ w)) * BK =
          (12 * (2 ^ w)) * ((BK * BK) * ((BK * BK) ^ w) * BK) := by grind
      rw [hcomm]
      have hr : BK * (BK * BK) * ((BK * BK) ^ w) * BK =
          BK * ((BK * BK) * ((BK * BK) ^ w) * BK) := by grind
      rw [hr]
      exact Nat.mul_le_mul_right _ hBK_gt
    have hBK_pow : BK * (BK * BK) * ((BK * BK) ^ w) * BK =
        2 ^ (factNat K * (2 * w + 4)) := by
      unfold BK
      have h2 : 2 ^ factNat K * 2 ^ factNat K = 2 ^ (factNat K * 2) := by
        rw [← Nat.pow_add, ← Nat.mul_two]
      rw [h2, ← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]
      have hexp : factNat K + factNat K * 2 + factNat K * 2 * w + factNat K =
          factNat K * (2 * w + 4) := by grind
      rw [hexp]
    rw [hBK_pow] at hlhs_le
    have hK_ge_w4 : 2 * w + 4 ≤ K + 1 := by unfold K; omega
    have hexp_le : factNat K * (2 * w + 4) ≤ factNat (K + 1) := by
      have hf_succ : factNat (K + 1) = factNat K * (K + 1) := by
        rw [factNat_succ_eq K, Nat.mul_comm]
      rw [hf_succ]
      exact Nat.mul_le_mul_left (factNat K) hK_ge_w4
    have hpow_le : 2 ^ (factNat K * (2 * w + 4)) ≤ Bnext :=
      nat_pow_mono_exp (by decide) hexp_le
    exact Nat.le_trans hlhs_le hpow_le
  have hBK_gt_c : cInvNat + 1 ≤ BK := by
    have h1 : 2 * K ≤ BK := by
      unfold BK
      have hk : K = (K - 1) + 1 := by unfold K; omega
      rw [hk]; exact two_mul_succ_le_pow_fact (b := 2) (by decide) (K - 1)
    have hpw_pos : 1 ≤ 2 ^ w := Nat.pow_pos (by decide)
    have _ := Nat.mul_le_mul_right cInvNat (Nat.mul_le_mul_left 12 hpw_pos)
    have h2 : cInvNat + 1 ≤ 2 * K := by unfold K; omega
    exact Nat.le_trans h2 h1
  have hone_lt_cBK : (1 : Rat) < c * ((BK : Nat) : Rat) := by
    have hc1 := rat_le_num_natAbs ((1 : Rat) / c)
    have hc2 : ((((1 : Rat) / c).num.natAbs : Nat) : Rat) ≤ ((cInvNat : Nat) : Rat) :=
      Rat.natCast_le_natCast.mpr (Nat.le_succ _)
    have hmul_c := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans hc1 hc2) (by grind : (0 : Rat) ≤ c)
    have hcan : c * ((1 : Rat) / c) = 1 := by
      rw [Rat.div_def]
      have hc0 := Rat.mul_inv_cancel c (by grind)
      grind
    rw [hcan] at hmul_c
    have hBK_rat : ((cInvNat : Nat) : Rat) + 1 ≤ ((BK : Nat) : Rat) := by
      have hc : (((cInvNat + 1 : Nat) : Rat)) = ((cInvNat : Nat) : Rat) + 1 := by
        rw [Rat.natCast_add]; rfl
      rw [← hc]; exact Rat.natCast_le_natCast.mpr hBK_gt_c
    have hm2 := Rat.mul_le_mul_of_nonneg_left hBK_rat (by grind : (0 : Rat) ≤ c)
    grind
  have hpw2_pos : (0 : Rat) < ratPow ((2 * (BK * BK) : Nat) : Rat) w :=
    ratPow_pos (rat_natCast_pos h2BK2_pos) w
  have hrhs_le : ((12 * (BK * BK) : Nat) : Rat) / ((Bnext : Nat) : Rat) ≤
      ((1 : Rat) / ((BK : Nat) : Rat)) / ratPow ((2 * (BK * BK) : Nat) : Rat) w := by
    apply rat_div_le_of_le_mul hBn_rpos
    have hdom_rat : ((12 * (BK * BK) : Nat) : Rat) *
        ratPow ((2 * (BK * BK) : Nat) : Rat) w * ((BK : Nat) : Rat) ≤ ((Bnext : Nat) : Rat) := by
      rw [← natCast_pow_eq_ratPow (2 * (BK * BK)) w, ← Rat.natCast_mul, ← Rat.natCast_mul]
      exact Rat.natCast_le_natCast.mpr hdom_nat
    simp only [Rat.div_def]
    have hi1 := rat_inv_pos hBK_rpos
    have hi2 := rat_inv_pos hpw2_pos
    have hm := Rat.mul_le_mul_of_nonneg_left hdom_rat
      (show (0 : Rat) ≤ ((1 : Rat) * (((BK : Nat) : Rat))⁻¹) *
          (ratPow ((2 * (BK * BK) : Nat) : Rat) w)⁻¹ by
        exact Rat.mul_nonneg (by grind) (by grind))
    have hcan : (((1 : Rat) * (((BK : Nat) : Rat))⁻¹) *
        (ratPow ((2 * (BK * BK) : Nat) : Rat) w)⁻¹) *
        (((12 * (BK * BK) : Nat) : Rat) * ratPow ((2 * (BK * BK) : Nat) : Rat) w *
          ((BK : Nat) : Rat)) =
        ((12 * (BK * BK) : Nat) : Rat) := by
      have hc1 := Rat.inv_mul_cancel ((BK : Nat) : Rat) (by grind)
      have hc2 := Rat.inv_mul_cancel (ratPow ((2 * (BK * BK) : Nat) : Rat) w) (by grind)
      calc (((1 : Rat) * (((BK : Nat) : Rat))⁻¹) *
            (ratPow ((2 * (BK * BK) : Nat) : Rat) w)⁻¹) *
            (((12 * (BK * BK) : Nat) : Rat) * ratPow ((2 * (BK * BK) : Nat) : Rat) w *
              ((BK : Nat) : Rat))
          = ((12 * (BK * BK) : Nat) : Rat) *
            (((((BK : Nat) : Rat))⁻¹ * ((BK : Nat) : Rat)) *
              ((ratPow ((2 * (BK * BK) : Nat) : Rat) w)⁻¹ *
                ratPow ((2 * (BK * BK) : Nat) : Rat) w)) := by grind
        _ = ((12 * (BK * BK) : Nat) : Rat) := by rw [hc1, hc2]; grind
    rw [hcan] at hm
    exact hm
  have hc_le_inv : c / ratPow ((2 * (BK * BK) : Nat) : Rat) w ≤
      ((1 : Rat) / ((BK : Nat) : Rat)) / ratPow ((2 * (BK * BK) : Nat) : Rat) w :=
    Rat.le_trans hcomb hrhs_le
  have hm_w := rat_mul_le_mul_of_nonneg_right hc_le_inv
    (show (0 : Rat) ≤ ratPow ((2 * (BK * BK) : Nat) : Rat) w by grind)
  have hl1 : (c / ratPow ((2 * (BK * BK) : Nat) : Rat) w) *
      ratPow ((2 * (BK * BK) : Nat) : Rat) w = c := by
    rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ (by grind)]; grind
  have hr1 : (((1 : Rat) / ((BK : Nat) : Rat)) / ratPow ((2 * (BK * BK) : Nat) : Rat) w) *
      ratPow ((2 * (BK * BK) : Nat) : Rat) w = (1 : Rat) / ((BK : Nat) : Rat) := by
    rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ (by grind)]; grind
  rw [hl1, hr1] at hm_w
  have hm_B := rat_mul_le_mul_of_nonneg_right hm_w hBK_rnn
  have hr2 : ((1 : Rat) / ((BK : Nat) : Rat)) * ((BK : Nat) : Rat) = 1 := by
    rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ (by grind)]; grind
  rw [hr2] at hm_B
  grind

/-- **LeVeque's Theorem (1953) for Mahler Class `U₂` (`levequeU2_is_mahler_U2`)**:
`levequeU2Cauchy` belongs to `IsMahlerUm · 2`, belongs to `IsMahlerU`, and does **not** belong to
`IsMahlerUm · 1`. -/
theorem levequeU2_is_mahler_U2 :
    IsMahlerUm levequeU2Cauchy 2 ∧
    ¬ IsMahlerUm levequeU2Cauchy 1 ∧
    IsMahlerU levequeU2Cauchy := by
  have hum2 : IsMahlerUm levequeU2Cauchy 2 := by
    refine ⟨levequeU2_transcendental, by decide, ?_, levequeU2_not_mahler_deg2_bounded⟩
    intro n hn1 hlt
    have hn_eq : n = 1 := by omega
    subst hn_eq
    exact ⟨9, levequeU2_mahler_deg1_upper_bound⟩
  have hnot_u1 : ¬ IsMahlerUm levequeU2Cauchy 1 := by
    intro hu1
    exact hu1.2.2.2 9 levequeU2_mahler_deg1_upper_bound
  exact ⟨hum2, hnot_u1, isMahlerU_of_isMahlerUm hum2⟩

/-- **Unconditional Non-Emptiness of `U₂` & Separation `U₂ ⊈ U₁` (`leveque_U2_exists`)**. -/
theorem leveque_U2_exists :
    ∃ ξ₂ : CauchyReal, IsMahlerUm ξ₂ 2 ∧ ¬ IsMahlerUm ξ₂ 1 ∧ IsMahlerU ξ₂ :=
  ⟨levequeU2Cauchy, levequeU2_is_mahler_U2⟩

/-! ### 5. Paranoid Negative Control -/

/-- **Negative Control (`user:math-conjecture-audit` Witness — Square Discriminant `d = 4` Collapse)**:
Replacing non-square `d = 2` (`√2`) by square `d = 4` (`√4 = 2 ∈ ℚ`) violates norm anisotropy
(`2^2 - 4 * 1^2 = 0`), and at every stage `K ≥ 1` the linear rational `p_K / q_K = (2 B_K + A_K) / B_K`
annihilates `2 + s_K` (`q_K (2 + s_K) - p_K = 0`), collapsing `2 + L` out of `U₂`! -/
theorem control_square_discriminant_collapses_repulsion :
    ((2 : Int) * 2 - 4 * (1 : Int) * 1 = 0) ∧
    (∀ K : Nat,
      ((2 ^ factNat K : Nat) : Rat) * ((2 : Rat) + liouvilleSeq 2 K) -
        ((2 * (2 ^ factNat K) + liouvilleClearedNat 2 K : Nat) : Rat) = 0) := by
  refine ⟨rfl, ?_⟩
  intro K
  rw [liouvilleSeq_eq_div (b := 2) (by decide) K, Rat.natCast_add, Rat.natCast_mul]
  have hp : (0 : Rat) < ((2 ^ factNat K : Nat) : Rat) :=
    rat_natCast_pos (Nat.pow_pos (by decide))
  have h2 : (((2 : Nat) : Rat)) = 2 := rfl
  rw [h2, Rat.div_def]
  have hc := Rat.mul_inv_cancel ((2 ^ factNat K : Nat) : Rat) (by grind)
  calc ((2 ^ factNat K : Nat) : Rat) *
        (2 + ((liouvilleClearedNat 2 K : Nat) : Rat) * (((2 ^ factNat K : Nat) : Rat))⁻¹) -
        (2 * ((2 ^ factNat K : Nat) : Rat) + ((liouvilleClearedNat 2 K : Nat) : Rat))
      = 2 * ((2 ^ factNat K : Nat) : Rat) +
        ((liouvilleClearedNat 2 K : Nat) : Rat) *
          (((2 ^ factNat K : Nat) : Rat) * (((2 ^ factNat K : Nat) : Rat))⁻¹) -
        (2 * ((2 ^ factNat K : Nat) : Rat) + ((liouvilleClearedNat 2 K : Nat) : Rat)) := by grind
    _ = 0 := by rw [hc]; grind

end DiophantineParanoid.Transcendental
