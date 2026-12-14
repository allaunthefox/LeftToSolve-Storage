import DiophantineParanoid.Transcendental.RothWronskianIndex
import DiophantineParanoid.Transcendental.WronskianMultiplicity
import DiophantineParanoid.Transcendental.NesterenkoBallRivoal
import DiophantineParanoid.Transcendental.BakerMultiLog

/-!
# Sprint 21 (`DP-SPRINT21-HERMITE-MAHLER-S`): Hermite–Mahler Simultaneous Padé Engine, Transcendence of `exp(r)` (`r ∈ ℚ \ {0}`) & Kurt Mahler's (1932) Theorem `e ∈ S` (`S ≠ ∅`)

Paranoid-grade, zero-`sorry`, zero-calculus, zero-Mathlib Lean 4 formalization of:
1. **Constructive Exponential `expCauchy (r : Rat)` & Binomial Cauchy-Product Convergence**:
   - `expPartial T x = ∑_{j=0}^T x^j / j!` with explicit geometric-halving Cauchy modulus for all
     `r ∈ ℚ`, defining `expCauchy (r : Rat) : CauchyReal`.
   - `expPartial_pow_sub_mul_tendsToZero`: Pure rational binomial triangular-sum decomposition proving
     `(expPartial T r)^k - expPartial T (k * r) → 0` as `T → ∞` for every `r ∈ ℚ` and `k ∈ ℕ`.
2. **Hermite–Mahler Differential Sum Operator `hmDiffSum` & Zero-Calculus Remainder Identity**:
   - `hmDiffSum N G = ∑_{k=0}^N k! • D^{(k)} G` satisfying the exact Hasse differential equation
     `D^{(w)} F(x) - (w + 1) D^{(w + 1)} F(x) = D^{(w)} G(x)` for all `x ∈ ℚ` and `w ∈ ℕ` whenever
     `PolyBoundedDeg G N`.
   - `hmDiffSum_expPartial_remainder_bound`: Exact finite power-series telescoping identity and upper
     bound on `|F(0) * expPartial T x - F(x)|` when `G` vanishes to order `m` at `0` (`T > N`),
     requiring zero integral calculus or mean-value theorems.
3. **Hermite–Mahler Type II Simultaneous Padé Integer Matrix & Determinant Non-Vanishing
   (`hermite_mahler_pade_det_ne_zero`)**:
   - `hmPadeIntEntry n m r i k : Int` (`0 ≤ i, k ≤ n`), built from
     `G_{m, i}^{(r)}(t) = (d_r t - i u_r)^m ∏_{l ≠ i} (d_r t - l u_r)^{m + 1}` (`N = (n+1)(m+1) - 1`).
   - Proves `ratDet (n + 1) (fun i k => (hmPadeIntEntry n m r i k : Rat)) ≠ 0` for **every** `n ≥ 1`,
     **every** integer order `m ≥ 1` (composite or prime, zero Bertrand-gap assumptions), and **every**
     `r ∈ ℚ \ {0}` via Gaussian pivot kernel extraction + Sprint 7's 1D Multiplicity Zero Estimate.
4. **Transcendence of `exp(r)` (`r ∈ ℚ \ {0}`) & Kurt Mahler's (1932) Theorem `e^r ∈ S`, `S ≠ ∅`**:
   - `expRat_mahlerUpperBound_ten_mul`: For every `r ∈ ℚ \ {0}` and every degree `n ≥ 1`,
     `MahlerUpperBound (expCauchy r) n (10 * n)`.
   - `expRat_transcendental`: `∀ r : Rat, r ≠ 0 → ¬ IsAlgebraicCauchy (expCauchy r)`.
   - `expRat_is_mahler_S`, `expOne_is_mahler_S`, and `mahler_S_nonempty`:
     Unconditionally proves `IsMahlerS (expCauchy 1)` (`e ∈ S`, hence Mahler's class `S` is non-empty,
     completing non-emptiness across classes `A`, `S`, and `U_m ⊆ U`!).
5. **Paranoid Negative Control (`control_expZero_is_mahler_A_not_S`)**:
   - At `r = 0`, `expCauchy 0` evaluates identically to `1`, placing `expCauchy 0` in `IsMahlerA`
     and strictly outside `IsMahlerS`.
-/

namespace DiophantineParanoid.Transcendental

open DiophantineParanoid.Core
open DiophantineParanoid.Cert

/-! ### 1. Elementary Factorial Domination & Constructive `expCauchy (r : Rat)` -/

/-- `0 < factNat n` for all `n : Nat`. -/
theorem hms_factNat_pos : ∀ n : Nat, 0 < factNat n
  | 0 => Nat.zero_lt_one
  | k + 1 => Nat.mul_pos (Nat.succ_pos k) (hms_factNat_pos k)

/-- Universal factorial domination inequality: `R ^ u ≤ R ^ R * factNat u` for `1 ≤ R`. -/
theorem pow_le_self_pow_mul_factNat {R : Nat} (hR : 1 ≤ R) :
    ∀ u : Nat, R ^ u ≤ R ^ R * factNat u
  | 0 => by
    simp only [Nat.pow_zero, factNat_zero_eq, Nat.mul_one]
    exact Nat.pow_pos (by omega)
  | k + 1 => by
    by_cases hle : k + 1 ≤ R
    · have hp : R ^ (k + 1) ≤ R ^ R := nat_pow_mono_exp (by omega) hle
      have hf : 1 ≤ factNat (k + 1) := hms_factNat_pos (k + 1)
      calc R ^ (k + 1) ≤ R ^ R * 1 := by rw [Nat.mul_one]; exact hp
        _ ≤ R ^ R * factNat (k + 1) := Nat.mul_le_mul_left (R ^ R) hf
    · have hgt : R ≤ k + 1 := by omega
      have ih := pow_le_self_pow_mul_factNat hR k
      rw [Nat.pow_succ, Nat.mul_comm (R ^ k) R, factNat_succ_eq]
      calc R * R ^ k ≤ (k + 1) * (R ^ R * factNat k) := Nat.mul_le_mul hgt ih
        _ = R ^ R * ((k + 1) * factNat k) := by
            grind

/-- `n < 2 ^ n` for all `n : Nat`. -/
theorem hms_lt_two_pow : ∀ n : Nat, n < 2 ^ n
  | 0 => Nat.zero_lt_one
  | k + 1 => by
    have ih := hms_lt_two_pow k
    have hp : 1 ≤ 2 ^ k := Nat.pow_pos (by decide)
    rw [Nat.pow_succ]
    omega

/-- `m ≤ 2 * factNat (m - 1)` and `m + 1 ≤ 3 * factNat (m - 1)` for `1 ≤ m`. -/
theorem hms_le_mul_pred_factNat {m : Nat} (hm : 1 ≤ m) :
    m ≤ 2 * factNat (m - 1) ∧ m + 1 ≤ 3 * factNat (m - 1) := by
  cases m with
  | zero => omega
  | succ k =>
    simp only [Nat.add_sub_cancel]
    cases k with
    | zero => decide
    | succ u =>
      simp only [factNat_succ_eq]
      have hf : 1 ≤ factNat u := hms_factNat_pos u
      have hm1 : u + 1 ≤ (u + 1) * factNat u := by
        calc u + 1 = (u + 1) * 1 := (Nat.mul_one _).symm
          _ ≤ (u + 1) * factNat u := Nat.mul_le_mul_left _ hf
      omega

/-- Multinomial factorial step: `factNat ((n + 1) * k) ≤ (n + 1) ^ ((n + 1) * k) * (factNat k) ^ (n + 1)`. -/
theorem factNat_mul_le_pow_mul_factNat_pow (n : Nat) :
    ∀ k : Nat, factNat ((n + 1) * k) ≤ (n + 1) ^ ((n + 1) * k) * (factNat k) ^ (n + 1)
  | 0 => by simp
  | k + 1 => by
    have hblock : ∀ r : Nat, r ≤ n + 1 →
        factNat ((n + 1) * k + r) ≤ ((n + 1) * (k + 1)) ^ r * factNat ((n + 1) * k) := by
      intro r hr
      induction r with
      | zero => simp
      | succ u ihu =>
        have ih1 := ihu (by omega)
        have hstep : (n + 1) * k + (u + 1) ≤ (n + 1) * (k + 1) := by
          rw [Nat.mul_succ]; omega
        rw [Nat.add_succ, factNat_succ_eq, Nat.pow_succ]
        calc ((n + 1) * k + u + 1) * factNat ((n + 1) * k + u)
            ≤ ((n + 1) * (k + 1)) * (((n + 1) * (k + 1)) ^ u * factNat ((n + 1) * k)) :=
              Nat.mul_le_mul hstep ih1
          _ = (((n + 1) * (k + 1)) ^ u * ((n + 1) * (k + 1))) * factNat ((n + 1) * k) := by
              grind
    have hb := hblock (n + 1) (Nat.le_refl _)
    rw [← Nat.mul_succ] at hb
    have ih := factNat_mul_le_pow_mul_factNat_pow n k
    have hmul_pow : ((n + 1) * (k + 1)) ^ (n + 1) = (n + 1) ^ (n + 1) * (k + 1) ^ (n + 1) :=
      nbr_nat_mul_pow (n + 1) (k + 1) (n + 1)
    have hfact_pow : (factNat (k + 1)) ^ (n + 1) = (k + 1) ^ (n + 1) * (factNat k) ^ (n + 1) := by
      rw [factNat_succ_eq, nbr_nat_mul_pow]
    have hpow_add : (n + 1) ^ ((n + 1) * (k + 1)) =
        (n + 1) ^ ((n + 1) * k) * (n + 1) ^ (n + 1) := by
      rw [Nat.mul_succ, Nat.pow_add]
    calc factNat ((n + 1) * (k + 1))
        ≤ ((n + 1) * (k + 1)) ^ (n + 1) * factNat ((n + 1) * k) := hb
      _ ≤ ((n + 1) * (k + 1)) ^ (n + 1) * ((n + 1) ^ ((n + 1) * k) * (factNat k) ^ (n + 1)) :=
          Nat.mul_le_mul_left _ ih
      _ = (n + 1) ^ ((n + 1) * (k + 1)) * (factNat (k + 1)) ^ (n + 1) := by
          rw [hmul_pow, hfact_pow, hpow_add]
          grind

/-- `T`-th truncated exponential power series `E_T(x) = ∑_{j=0}^T x^j / j!`. -/
def expPartial (T : Nat) (x : Rat) : Rat :=
  finSum (T + 1) (fun j => ratPow x j / ((factNat j : Nat) : Rat))

/-- Integer radius upper bound `B_x = |x.num| + 1 ≥ 1` satisfying `|x| ≤ B_x`. -/
def expRadiusNat (x : Rat) : Nat :=
  x.num.natAbs + 1

/-- Every `x : Rat` satisfies `ratAbs x ≤ ((expRadiusNat x : Nat) : Rat)`. -/
theorem ratAbs_le_expRadiusNat (x : Rat) :
    ratAbs x ≤ ((expRadiusNat x : Nat) : Rat) := by
  rw [ratAbs_eq_natAbs_div_den x]
  have hd_pos : (0 : Rat) < ((x.den : Nat) : Rat) :=
    rat_natCast_pos (Nat.pos_of_ne_zero x.den_nz)
  apply rat_div_le_of_le_mul hd_pos
  have hd_ge1 : (1 : Rat) ≤ ((x.den : Nat) : Rat) :=
    Rat.natCast_le_natCast.mpr (Nat.pos_of_ne_zero x.den_nz)
  have hle : ((x.num.natAbs : Nat) : Rat) ≤ ((expRadiusNat x : Nat) : Rat) :=
    Rat.natCast_le_natCast.mpr (by unfold expRadiusNat; omega)
  have hm := rat_mul_le_mul hle hd_ge1
    (Rat.natCast_le_natCast.mpr (Nat.zero_le _)) (by grind)
  grind

/-- Geometric halving domination of each exponential term:
for `R = 2 * expRadiusNat x`, `|x^j / j!| ≤ R^R / 2^j`. -/
theorem expTerm_abs_le_geom_half (x : Rat) (j : Nat) :
    let R : Nat := 2 * expRadiusNat x
    ratAbs (ratPow x j / ((factNat j : Nat) : Rat)) ≤
      ((R ^ R : Nat) : Rat) / ratPow 2 j := by
  intro R
  have hR1 : 1 ≤ R := by unfold R expRadiusNat; omega
  have hf_pos : (0 : Rat) < ((factNat j : Nat) : Rat) := rat_natCast_pos (hms_factNat_pos j)
  have h2j_pos : (0 : Rat) < ratPow 2 j := ratPow_pos (by decide) j
  have habs_pow : ∀ k : Nat, ratAbs (ratPow x k) = ratPow (ratAbs x) k := by
    intro k; induction k with
    | zero => simp only [ratPow_zero]; unfold ratAbs; split <;> grind
    | succ u ihu => rw [ratPow_succ, ratPow_succ, ratAbs_mul, ihu]
  have habs_div : ratAbs (ratPow x j / ((factNat j : Nat) : Rat)) =
      ratPow (ratAbs x) j / ((factNat j : Nat) : Rat) := by
    rw [Rat.div_def, ratAbs_mul, habs_pow j,
        ratAbs_of_nonneg (show (0 : Rat) ≤ (((factNat j : Nat) : Rat))⁻¹ by
          have := rat_inv_pos hf_pos; grind),
        ← Rat.div_def]
  rw [habs_div]
  have hx_le : ratPow (ratAbs x) j ≤ ((expRadiusNat x ^ j : Nat) : Rat) := by
    rw [natCast_pow_eq_ratPow]
    exact ratPow_mono (ratAbs_nonneg x) (ratAbs_le_expRadiusNat x) j
  apply rat_div_le_of_le_mul hf_pos
  have hnat : 2 ^ j * (expRadiusNat x) ^ j ≤ R ^ R * factNat j := by
    rw [← nbr_nat_mul_pow 2 (expRadiusNat x) j]
    exact pow_le_self_pow_mul_factNat hR1 j
  have hrat : ratPow 2 j * ((expRadiusNat x ^ j : Nat) : Rat) ≤
      ((R ^ R : Nat) : Rat) * ((factNat j : Nat) : Rat) := by
    have hc := Rat.natCast_le_natCast.mpr hnat
    rw [Rat.natCast_mul, Rat.natCast_mul, natCast_pow_eq_ratPow 2 j] at hc
    exact hc
  have hm1 := rat_mul_le_mul_of_nonneg_right hx_le (by grind : (0 : Rat) ≤ ratPow 2 j)
  have hc2j := Rat.mul_inv_cancel (ratPow 2 j) (rat_ne_zero_of_pos h2j_pos)
  have hm2 : ratPow 2 j * ratPow (ratAbs x) j ≤ ((R ^ R : Nat) : Rat) * ((factNat j : Nat) : Rat) := by
    have hcomm1 : ratPow 2 j * ratPow (ratAbs x) j = ratPow (ratAbs x) j * ratPow 2 j := by grind
    have hcomm2 : ((expRadiusNat x ^ j : Nat) : Rat) * ratPow 2 j =
        ratPow 2 j * ((expRadiusNat x ^ j : Nat) : Rat) := by grind
    rw [hcomm1]; rw [hcomm2] at hm1
    exact Rat.le_trans hm1 hrat
  have hm3 := Rat.mul_le_mul_of_nonneg_left hm2
    (show (0 : Rat) ≤ (ratPow 2 j)⁻¹ by have := rat_inv_pos h2j_pos; grind)
  have hl : (ratPow 2 j)⁻¹ * (ratPow 2 j * ratPow (ratAbs x) j) = ratPow (ratAbs x) j := by
    have hc' : (ratPow 2 j)⁻¹ * ratPow 2 j = 1 := by rw [← hc2j]; grind
    calc (ratPow 2 j)⁻¹ * (ratPow 2 j * ratPow (ratAbs x) j)
        = ((ratPow 2 j)⁻¹ * ratPow 2 j) * ratPow (ratAbs x) j := by grind
      _ = ratPow (ratAbs x) j := by rw [hc']; grind
  rw [hl] at hm3
  rw [Rat.div_def]
  calc ratPow (ratAbs x) j ≤ (ratPow 2 j)⁻¹ * (((R ^ R : Nat) : Rat) * ((factNat j : Nat) : Rat)) := hm3
    _ = (((R ^ R : Nat) : Rat) * (ratPow 2 j)⁻¹) * ((factNat j : Nat) : Rat) := by grind

/-- Exact geometric halving sum: `∑_{u=0}^{L-1} 1 / 2^{a + u} = 2 / 2^a - 1 / 2^{a + L - 1}` —
or directly `∑_{u < L} 1 / 2^u ≤ 2`! -/
theorem finSum_inv_two_pow_le_two :
    ∀ L : Nat, finSum L (fun u => (1 : Rat) / ratPow 2 u) ≤ 2 := by
  have hexact : ∀ L : Nat,
      finSum L (fun u => (1 : Rat) / ratPow 2 u) = 2 - (2 : Rat) / ratPow 2 L := by
    intro L; induction L with
    | zero =>
      simp only [finSum_zero, ratPow_zero]
      rw [Rat.div_def]
      have hc1 := Rat.mul_inv_cancel (1 : Rat) (by decide)
      grind
    | succ k ih =>
      rw [finSum_succ, ih, ratPow_succ]
      have h2k_pos : (0 : Rat) < ratPow 2 k := ratPow_pos (by decide) k
      have h2_pos : (0 : Rat) < 2 := by decide
      have hprod_pos := rat_mul_pos h2_pos h2k_pos
      apply rat_eq_of_mul_eq_mul_right hprod_pos
      simp only [Rat.div_def]
      have hc_k := Rat.mul_inv_cancel (ratPow 2 k) (rat_ne_zero_of_pos h2k_pos)
      have hc_p := Rat.mul_inv_cancel (2 * ratPow 2 k) (rat_ne_zero_of_pos hprod_pos)
      calc (2 - 2 * (ratPow 2 k)⁻¹ + 1 * (ratPow 2 k)⁻¹) * (2 * ratPow 2 k)
          = 2 * (2 * ratPow 2 k) - 2 * ((ratPow 2 k)⁻¹ * ratPow 2 k) := by
              generalize (ratPow 2 k)⁻¹ = Ki
              generalize ratPow 2 k = K
              grind
        _ = 2 * (2 * ratPow 2 k) - 2 := by
              have hkc' : (ratPow 2 k)⁻¹ * ratPow 2 k = 1 := by rw [← hc_k]; grind
              rw [hkc']; grind
        _ = 2 * (2 * ratPow 2 k) - 2 * ((2 * ratPow 2 k)⁻¹ * (2 * ratPow 2 k)) := by
              have hpc' : (2 * ratPow 2 k)⁻¹ * (2 * ratPow 2 k) = 1 := by rw [← hc_p]; grind
              rw [hpc']; grind
        _ = (2 - 2 * (2 * ratPow 2 k)⁻¹) * (2 * ratPow 2 k) := by
              generalize (2 * ratPow 2 k)⁻¹ = Pi
              generalize ratPow 2 k = K
              grind
  intro L
  rw [hexact L]
  have hpos : (0 : Rat) < (2 : Rat) / ratPow 2 L := by
    rw [Rat.div_def]; exact rat_mul_pos (by decide) (rat_inv_pos (ratPow_pos (by decide) L))
  grind

/-- Uniform upper bound on `expPartial T |x|` across **all** `T : Nat`:
`expPartial T (ratAbs x) ≤ ((2 * R ^ R : Nat) : Rat)` where `R = 2 * expRadiusNat x`. -/
theorem expPartial_abs_uniform_bound (x : Rat) (T : Nat) :
    let R : Nat := 2 * expRadiusNat x
    expPartial T (ratAbs x) ≤ ((2 * (R ^ R) : Nat) : Rat) := by
  intro R
  unfold expPartial
  have h1 :
      finSum (T + 1) (fun j => ratPow (ratAbs x) j / ((factNat j : Nat) : Rat)) ≤
      finSum (T + 1) (fun j => ((R ^ R : Nat) : Rat) * ((1 : Rat) / ratPow 2 j)) := by
    refine finSum_le_finSum (T + 1) ?_
    intro j _
    have hterm := expTerm_abs_le_geom_half x j
    dsimp only at hterm
    have hpos_term : (0 : Rat) ≤ ratPow (ratAbs x) j / ((factNat j : Nat) : Rat) := by
      rw [Rat.div_def]
      exact Rat.mul_nonneg (ratPow_nonneg (ratAbs_nonneg x) j)
        (by have := rat_inv_pos (rat_natCast_pos (hms_factNat_pos j)); grind)
    have habs_pow : ∀ k : Nat, ratAbs (ratPow x k) = ratPow (ratAbs x) k := by
      intro k; induction k with
      | zero => simp only [ratPow_zero]; unfold ratAbs; split <;> grind
      | succ u ihu => rw [ratPow_succ, ratPow_succ, ratAbs_mul, ihu]
    have habs_eq : ratAbs (ratPow x j / ((factNat j : Nat) : Rat)) =
        ratPow (ratAbs x) j / ((factNat j : Nat) : Rat) := by
      have hfi_nn : (0 : Rat) ≤ (((factNat j : Nat) : Rat))⁻¹ := by
        have := rat_inv_pos (rat_natCast_pos (hms_factNat_pos j)); grind
      rw [Rat.div_def, ratAbs_mul, habs_pow j, ratAbs_of_nonneg hfi_nn, ← Rat.div_def]
    rw [habs_eq] at hterm
    have hrhs : ((R ^ R : Nat) : Rat) / ratPow 2 j =
        ((R ^ R : Nat) : Rat) * ((1 : Rat) / ratPow 2 j) := by
      simp only [Rat.div_def]; grind
    rw [← hrhs]
    exact hterm
  rw [finSum_const_mul] at h1
  have h2 := Rat.mul_le_mul_of_nonneg_left (finSum_inv_two_pow_le_two (T + 1))
    (Rat.natCast_le_natCast.mpr (Nat.zero_le (R ^ R)))
  rw [Rat.natCast_mul]
  have h2c : ((2 : Nat) : Rat) = 2 := rfl
  rw [h2c]
  have _ := Rat.le_trans h1 h2
  grind

/-- Tail difference `expPartial (A + L) x - expPartial A x = ∑_{u < L} x^{A + 1 + u} / (A + 1 + u)!`. -/
theorem expPartial_add_sub (x : Rat) (A : Nat) :
    ∀ L : Nat,
      expPartial (A + L) x - expPartial A x =
        finSum L (fun u => ratPow x (A + 1 + u) / ((factNat (A + 1 + u) : Nat) : Rat))
  | 0 => by
    simp only [Nat.add_zero, finSum_zero]
    grind
  | L + 1 => by
    have hidx : A + (L + 1) = (A + L) + 1 := by omega
    rw [hidx]
    have hstep : expPartial ((A + L) + 1) x =
        expPartial (A + L) x +
          ratPow x ((A + L) + 1) / ((factNat ((A + L) + 1) : Nat) : Rat) := rfl
    rw [hstep, finSum_succ, ← expPartial_add_sub x A L]
    have hidx2 : (A + L) + 1 = A + 1 + L := by omega
    rw [hidx2]
    grind

/-- Geometric tail bound on `|expPartial T₂ x - expPartial T₁ x|` for `T₁ ≤ T₂`:
`|expPartial T₂ x - expPartial T₁ x| ≤ ((R ^ R : Nat) : Rat) / ratPow 2 T₁` (`R = 2 * expRadiusNat x`). -/
theorem expPartial_tail_bound (x : Rat) {T₁ T₂ : Nat} (hle : T₁ ≤ T₂) :
    let R : Nat := 2 * expRadiusNat x
    ratAbs (expPartial T₂ x - expPartial T₁ x) ≤
      ((R ^ R : Nat) : Rat) / ratPow 2 T₁ := by
  intro R
  let L : Nat := T₂ - T₁
  have hT₂ : T₂ = T₁ + L := by omega
  rw [hT₂, expPartial_add_sub x T₁ L]
  have h1 := ratAbs_finSum_le L (fun u =>
    ratPow x (T₁ + 1 + u) / ((factNat (T₁ + 1 + u) : Nat) : Rat))
  have h2 :
      finSum L (fun u => ratAbs (ratPow x (T₁ + 1 + u) / ((factNat (T₁ + 1 + u) : Nat) : Rat))) ≤
      finSum L (fun u => (((R ^ R : Nat) : Rat) / ratPow 2 (T₁ + 1)) * ((1 : Rat) / ratPow 2 u)) := by
    refine finSum_le_finSum L ?_
    intro u _
    have hterm := expTerm_abs_le_geom_half x (T₁ + 1 + u)
    dsimp only at hterm
    have hpow_mul : ratPow 2 (T₁ + 1 + u) = ratPow 2 (T₁ + 1) * ratPow 2 u :=
      ratPow_add 2 (T₁ + 1) u
    have ha_pos : (0 : Rat) < ratPow 2 (T₁ + 1) := ratPow_pos (by decide) (T₁ + 1)
    have hb_pos : (0 : Rat) < ratPow 2 u := ratPow_pos (by decide) u
    have hinv_mul : (ratPow 2 (T₁ + 1) * ratPow 2 u)⁻¹ =
        (ratPow 2 (T₁ + 1))⁻¹ * (ratPow 2 u)⁻¹ := by
      have hp := rat_mul_pos ha_pos hb_pos
      apply rat_eq_of_mul_eq_mul_left hp
      have hc_p := Rat.mul_inv_cancel _ (rat_ne_zero_of_pos hp)
      have hc_a := Rat.mul_inv_cancel _ (rat_ne_zero_of_pos ha_pos)
      have hc_b := Rat.mul_inv_cancel _ (rat_ne_zero_of_pos hb_pos)
      calc (ratPow 2 (T₁ + 1) * ratPow 2 u) * (ratPow 2 (T₁ + 1) * ratPow 2 u)⁻¹
          = 1 := hc_p
        _ = (ratPow 2 (T₁ + 1) * (ratPow 2 (T₁ + 1))⁻¹) *
              (ratPow 2 u * (ratPow 2 u)⁻¹) := by rw [hc_a, hc_b]; grind
        _ = (ratPow 2 (T₁ + 1) * ratPow 2 u) *
              ((ratPow 2 (T₁ + 1))⁻¹ * (ratPow 2 u)⁻¹) := by
            generalize (ratPow 2 (T₁ + 1))⁻¹ = Ai
            generalize (ratPow 2 u)⁻¹ = Bi
            generalize ratPow 2 (T₁ + 1) = A
            generalize ratPow 2 u = B
            grind
    have hrw : ((R ^ R : Nat) : Rat) / ratPow 2 (T₁ + 1 + u) =
        (((R ^ R : Nat) : Rat) / ratPow 2 (T₁ + 1)) * ((1 : Rat) / ratPow 2 u) := by
      rw [hpow_mul]
      simp only [Rat.div_def]
      rw [hinv_mul]
      grind
    rw [← hrw]
    exact hterm
  rw [finSum_const_mul] at h2
  have hpref_nn : (0 : Rat) ≤ ((R ^ R : Nat) : Rat) / ratPow 2 (T₁ + 1) := by
    rw [Rat.div_def]
    have hp2 : (0 : Rat) < ratPow 2 (T₁ + 1) := ratPow_pos (show (0 : Rat) < 2 by decide) (T₁ + 1)
    exact Rat.mul_nonneg (Rat.natCast_le_natCast.mpr (Nat.zero_le _))
      (by have := rat_inv_pos hp2; grind)
  have h3 := Rat.mul_le_mul_of_nonneg_left (finSum_inv_two_pow_le_two L) hpref_nn
  have h2_cancel : (((R ^ R : Nat) : Rat) / ratPow 2 (T₁ + 1)) * 2 =
      ((R ^ R : Nat) : Rat) / ratPow 2 T₁ := by
    rw [ratPow_succ]
    have ha_pos : (0 : Rat) < ratPow 2 T₁ := ratPow_pos (by decide) T₁
    have h2_pos : (0 : Rat) < 2 := by decide
    have hp := rat_mul_pos h2_pos ha_pos
    apply rat_eq_of_mul_eq_mul_right hp
    simp only [Rat.div_def]
    have hc_p := Rat.mul_inv_cancel (2 * ratPow 2 T₁) (rat_ne_zero_of_pos hp)
    have hc_a := Rat.mul_inv_cancel (ratPow 2 T₁) (rat_ne_zero_of_pos ha_pos)
    calc ((((R ^ R : Nat) : Rat) * (2 * ratPow 2 T₁)⁻¹) * 2) * (2 * ratPow 2 T₁)
        = (((R ^ R : Nat) : Rat) * 2) * ((2 * ratPow 2 T₁)⁻¹ * (2 * ratPow 2 T₁)) := by
            generalize (2 * ratPow 2 T₁)⁻¹ = Pi
            generalize ratPow 2 T₁ = A
            grind
      _ = ((R ^ R : Nat) : Rat) * 2 := by
            have hcp' : (2 * ratPow 2 T₁)⁻¹ * (2 * ratPow 2 T₁) = 1 := by rw [← hc_p]; grind
            rw [hcp']; grind
      _ = (((R ^ R : Nat) : Rat) * ((ratPow 2 T₁)⁻¹ * ratPow 2 T₁)) * 2 := by
            have hca' : (ratPow 2 T₁)⁻¹ * ratPow 2 T₁ = 1 := by rw [← hc_a]; grind
            rw [hca']; grind
      _ = (((R ^ R : Nat) : Rat) * (ratPow 2 T₁)⁻¹) * (2 * ratPow 2 T₁) := by
            generalize (ratPow 2 T₁)⁻¹ = Ai
            generalize ratPow 2 T₁ = A
            grind
  rw [h2_cancel] at h3
  exact Rat.le_trans h1 (Rat.le_trans h2 h3)

/-- Truncation schedule `T(r, k) = (2 * B_r)^{2 * B_r} + (k + 1)` guaranteeing `1 / (k + 1)` Cauchy modulus. -/
def expTruncIdx (r : Rat) (k : Nat) : Nat :=
  let R : Nat := 2 * expRadiusNat r
  R ^ R + (k + 1)

/-- Constructive exponential `exp(r) ∈ CauchyReal` for every `r : Rat`. -/
def expCauchy (r : Rat) : CauchyReal where
  seq := fun k => expPartial (expTruncIdx r k) r
  is_cauchy := fun m n => by
    let R : Nat := 2 * expRadiusNat r
    have hmod : ∀ a b : Nat, a ≤ b →
        ratAbs (expPartial (expTruncIdx r b) r - expPartial (expTruncIdx r a) r) ≤
          (1 : Rat) / ((a + 1 : Nat) : Rat) := by
      intro a b hab
      have hT_le : expTruncIdx r a ≤ expTruncIdx r b := by unfold expTruncIdx; dsimp only; omega
      have htb := expPartial_tail_bound r hT_le
      dsimp only at htb
      have hnat : R ^ R * (a + 1) ≤ 2 ^ (expTruncIdx r a) := by
        unfold expTruncIdx
        dsimp only
        rw [Nat.pow_add]
        exact Nat.mul_le_mul (Nat.le_of_lt (hms_lt_two_pow (R ^ R)))
          (Nat.le_of_lt (hms_lt_two_pow (a + 1)))
      have h2T_pos : (0 : Rat) < ratPow 2 (expTruncIdx r a) := ratPow_pos (by decide) _
      have ha1_pos : (0 : Rat) < ((a + 1 : Nat) : Rat) := rat_natCast_pos (Nat.succ_pos a)
      have hdiv_le : ((R ^ R : Nat) : Rat) / ratPow 2 (expTruncIdx r a) ≤
          (1 : Rat) / ((a + 1 : Nat) : Rat) := by
        apply rat_div_le_of_le_mul h2T_pos
        have hrat := Rat.natCast_le_natCast.mpr hnat
        rw [Rat.natCast_mul, natCast_pow_eq_ratPow 2] at hrat
        have hm := rat_mul_le_mul_of_nonneg_right hrat
          (show (0 : Rat) ≤ (((a + 1 : Nat) : Rat))⁻¹ by have := rat_inv_pos ha1_pos; grind)
        have hc := Rat.mul_inv_cancel ((a + 1 : Nat) : Rat) (rat_ne_zero_of_pos ha1_pos)
        have hl : (((R ^ R : Nat) : Rat) * ((a + 1 : Nat) : Rat)) *
            (((a + 1 : Nat) : Rat))⁻¹ = ((R ^ R : Nat) : Rat) := by
          calc (((R ^ R : Nat) : Rat) * ((a + 1 : Nat) : Rat)) * (((a + 1 : Nat) : Rat))⁻¹
              = ((R ^ R : Nat) : Rat) * (((a + 1 : Nat) : Rat) * (((a + 1 : Nat) : Rat))⁻¹) := by grind
            _ = ((R ^ R : Nat) : Rat) := by rw [hc]; grind
        rw [hl] at hm
        rw [Rat.div_def]
        calc ((R ^ R : Nat) : Rat) ≤ ratPow 2 (expTruncIdx r a) * (((a + 1 : Nat) : Rat))⁻¹ := hm
          _ = ((1 : Rat) * (((a + 1 : Nat) : Rat))⁻¹) * ratPow 2 (expTruncIdx r a) := by grind
      exact Rat.le_trans htb hdiv_le
    by_cases hmn : m ≤ n
    · have h1 := hmod m n hmn
      have hneg : expPartial (expTruncIdx r m) r - expPartial (expTruncIdx r n) r =
          -(expPartial (expTruncIdx r n) r - expPartial (expTruncIdx r m) r) := by grind
      rw [hneg, ratAbs_neg]
      have hn_pos : (0 : Rat) < (1 : Rat) / ((n + 1 : Nat) : Rat) := by
        rw [Rat.div_def]; exact rat_mul_pos (by decide) (rat_inv_pos (rat_natCast_pos (Nat.succ_pos n)))
      grind
    · have hnm : n ≤ m := by omega
      have h1 := hmod n m hnm
      have hm_pos : (0 : Rat) < (1 : Rat) / ((m + 1 : Nat) : Rat) := by
        rw [Rat.div_def]; exact rat_mul_pos (by decide) (rat_inv_pos (rat_natCast_pos (Nat.succ_pos m)))
      grind

/-- Exact binomial factorial identity: `certBinom m u * factNat u * factNat (m - u) = factNat m` (`u ≤ m`). -/
theorem certBinom_mul_factNat :
    ∀ (m u : Nat), u ≤ m →
      certBinom m u * factNat u * factNat (m - u) = factNat m
  | 0, 0, _ => rfl
  | 0, _ + 1, h => by omega
  | k + 1, 0, _ => by simp [certBinom]
  | k + 1, u + 1, hle => by
    by_cases heq : u = k
    · subst heq
      have hdiag : ∀ a : Nat, certBinom a a = 1 := by
        intro a; induction a with
        | zero => rfl
        | succ w ihw =>
          change certBinom w w + certBinom w (w + 1) = 1
          have hgt : ∀ x y : Nat, x < y → certBinom x y = 0 := by
            intro x; induction x with
            | zero => intro y hy; cases y with | zero => omega | succ _ => rfl
            | succ a₁ iha =>
              intro y hy; cases y with
              | zero => omega
              | succ b₁ =>
                change certBinom a₁ b₁ + certBinom a₁ (b₁ + 1) = 0
                rw [iha b₁ (by omega), iha (b₁ + 1) (by omega)]
          rw [ihw, hgt w (w + 1) (Nat.lt_succ_self w)]
      rw [hdiag (u + 1), Nat.sub_self, factNat_zero_eq, Nat.one_mul, Nat.mul_one]
    · have huk : u + 1 ≤ k := by omega
      have ih1 := certBinom_mul_factNat k u (by omega)
      have ih2 := certBinom_mul_factNat k (u + 1) huk
      change (certBinom k u + certBinom k (u + 1)) * factNat (u + 1) * factNat (k + 1 - (u + 1)) =
        factNat (k + 1)
      have hsub1 : k + 1 - (u + 1) = k - u := by omega
      have hsub2 : k - u = (k - (u + 1)) + 1 := by omega
      rw [hsub1, Nat.add_mul, Nat.add_mul]
      have hterm1 : certBinom k u * factNat (u + 1) * factNat (k - u) =
          (u + 1) * factNat k := by
        rw [factNat_succ_eq u]
        calc certBinom k u * ((u + 1) * factNat u) * factNat (k - u)
            = (u + 1) * (certBinom k u * factNat u * factNat (k - u)) := by
                grind
          _ = (u + 1) * factNat k := by rw [ih1]
      have hterm2 : certBinom k (u + 1) * factNat (u + 1) * factNat (k - u) =
          (k - u) * factNat k := by
        conv => lhs; arg 2; rw [hsub2, factNat_succ_eq]
        rw [← hsub2]
        calc certBinom k (u + 1) * factNat (u + 1) * ((k - u) * factNat (k - (u + 1)))
            = (k - u) * (certBinom k (u + 1) * factNat (u + 1) * factNat (k - (u + 1))) := by
                grind
          _ = (k - u) * factNat k := by rw [ih2]
      rw [hterm1, hterm2, ← Nat.add_mul]
      have hsum : (u + 1) + (k - u) = k + 1 := by omega
      rw [hsum, factNat_succ_eq]

/-- Rational exponential binomial convolution step:
`(r + s)^m / m! = ∑_{u=0}^m (r^u / u!) * (s^{m - u} / (m - u)!)`. -/
theorem ratPow_add_div_factNat :
    ∀ (m : Nat) (r s : Rat),
      ratPow (r + s) m / ((factNat m : Nat) : Rat) =
        finSum (m + 1) (fun u =>
          (ratPow r u / ((factNat u : Nat) : Rat)) *
            (ratPow s (m - u) / ((factNat (m - u) : Nat) : Rat)))
  | 0, r, s => by
    simp only [ratPow_zero, factNat_zero_eq, finSum_succ, finSum_zero, Nat.sub_zero]
    rw [Rat.div_def]
    have h1 : ((1 : Nat) : Rat) = 1 := rfl
    rw [h1]
    have hc1 := Rat.mul_inv_cancel (1 : Rat) (by decide)
    grind
  | k + 1, r, s => by
    have hstep_pow : ratPow (r + s) (k + 1) = ratPow (r + s) k * (r + s) := by rw [ratPow_succ]; grind
    have hfk1_pos : (0 : Rat) < ((factNat (k + 1) : Nat) : Rat) :=
      rat_natCast_pos (hms_factNat_pos (k + 1))
    have hfk_pos : (0 : Rat) < ((factNat k : Nat) : Rat) :=
      rat_natCast_pos (hms_factNat_pos k)
    -- Multiply both sides by `(k + 1)!`!
    apply rat_eq_of_mul_eq_mul_right hfk1_pos
    have hc_fk1 := Rat.mul_inv_cancel ((factNat (k + 1) : Nat) : Rat) (rat_ne_zero_of_pos hfk1_pos)
    have hlhs : (ratPow (r + s) (k + 1) / ((factNat (k + 1) : Nat) : Rat)) *
        ((factNat (k + 1) : Nat) : Rat) = ratPow (r + s) (k + 1) := by
      rw [Rat.div_def]
      calc (ratPow (r + s) (k + 1) * (((factNat (k + 1) : Nat) : Rat))⁻¹) *
            ((factNat (k + 1) : Nat) : Rat)
          = ratPow (r + s) (k + 1) *
              ((((factNat (k + 1) : Nat) : Rat))⁻¹ * ((factNat (k + 1) : Nat) : Rat)) := by grind
        _ = ratPow (r + s) (k + 1) := by
            have hc' : (((factNat (k + 1) : Nat) : Rat))⁻¹ * ((factNat (k + 1) : Nat) : Rat) = 1 := by
              rw [← hc_fk1]; grind
            rw [hc']; grind
    rw [hlhs, hstep_pow]
    have ih := ratPow_add_div_factNat k r s
    have hih_mul : ratPow (r + s) k =
        ((factNat k : Nat) : Rat) *
          finSum (k + 1) (fun u =>
            (ratPow r u / ((factNat u : Nat) : Rat)) *
              (ratPow s (k - u) / ((factNat (k - u) : Nat) : Rat))) := by
      have hm := congrArg (fun z => ((factNat k : Nat) : Rat) * z) ih
      rw [Rat.div_def] at hm
      have hc_fk := Rat.mul_inv_cancel ((factNat k : Nat) : Rat) (rat_ne_zero_of_pos hfk_pos)
      have hl : ((factNat k : Nat) : Rat) * (ratPow (r + s) k * (((factNat k : Nat) : Rat))⁻¹) =
          ratPow (r + s) k := by
        calc ((factNat k : Nat) : Rat) * (ratPow (r + s) k * (((factNat k : Nat) : Rat))⁻¹)
            = ratPow (r + s) k * (((factNat k : Nat) : Rat) * (((factNat k : Nat) : Rat))⁻¹) := by grind
          _ = ratPow (r + s) k := by rw [hc_fk]; grind
      rw [hl] at hm
      exact hm
    -- Convert both sides to binomial sums `∑_{u=0}^{k+1} C(k+1, u) r^u s^{k+1-u}`!
    have hterm_binom : ∀ (m u : Nat), u ≤ m →
        ((factNat m : Nat) : Rat) *
          ((ratPow r u / ((factNat u : Nat) : Rat)) *
            (ratPow s (m - u) / ((factNat (m - u) : Nat) : Rat))) =
        ((certBinom m u : Nat) : Rat) * ratPow r u * ratPow s (m - u) := by
      intro m u hle
      have hfu_pos : (0 : Rat) < ((factNat u : Nat) : Rat) := rat_natCast_pos (hms_factNat_pos u)
      have hfm_pos : (0 : Rat) < ((factNat (m - u) : Nat) : Rat) :=
        rat_natCast_pos (hms_factNat_pos (m - u))
      have hc_u := Rat.mul_inv_cancel ((factNat u : Nat) : Rat) (rat_ne_zero_of_pos hfu_pos)
      have hc_mu := Rat.mul_inv_cancel ((factNat (m - u) : Nat) : Rat) (rat_ne_zero_of_pos hfm_pos)
      have hbf := congrArg (fun n : Nat => (n : Rat)) (certBinom_mul_factNat m u hle).symm
      rw [Rat.natCast_mul, Rat.natCast_mul] at hbf
      rw [hbf]
      simp only [Rat.div_def]
      calc ((((certBinom m u : Nat) : Rat) * ((factNat u : Nat) : Rat)) *
              ((factNat (m - u) : Nat) : Rat)) *
            ((ratPow r u * (((factNat u : Nat) : Rat))⁻¹) *
              (ratPow s (m - u) * (((factNat (m - u) : Nat) : Rat))⁻¹))
          = (((certBinom m u : Nat) : Rat) * ratPow r u * ratPow s (m - u)) *
              (((factNat u : Nat) : Rat) * (((factNat u : Nat) : Rat))⁻¹) *
              (((factNat (m - u) : Nat) : Rat) * (((factNat (m - u) : Nat) : Rat))⁻¹) := by
              generalize (((factNat u : Nat) : Rat))⁻¹ = Ui
              generalize (((factNat (m - u) : Nat) : Rat))⁻¹ = Mi
              generalize ((factNat u : Nat) : Rat) = U
              generalize ((factNat (m - u) : Nat) : Rat) = M
              generalize ((certBinom m u : Nat) : Rat) = C
              grind
        _ = ((certBinom m u : Nat) : Rat) * ratPow r u * ratPow s (m - u) := by
              rw [hc_u, hc_mu]; grind
    have hlhs_binom :
        ratPow (r + s) k * (r + s) =
        finSum (k + 1) (fun u => ((certBinom k u : Nat) : Rat) * ratPow r (u + 1) * ratPow s (k - u)) +
        finSum (k + 1) (fun u => ((certBinom k u : Nat) : Rat) * ratPow r u * ratPow s (k - u + 1)) := by
      rw [hih_mul, ← finSum_const_mul]
      have hc1 :
          finSum (k + 1) (fun u =>
            ((factNat k : Nat) : Rat) *
              ((ratPow r u / ((factNat u : Nat) : Rat)) *
                (ratPow s (k - u) / ((factNat (k - u) : Nat) : Rat)))) =
          finSum (k + 1) (fun u => ((certBinom k u : Nat) : Rat) * ratPow r u * ratPow s (k - u)) :=
        finSum_congr (k + 1) (fun u hu => hterm_binom k u (by omega))
      rw [hc1]
      have hdist :
          finSum (k + 1) (fun u => ((certBinom k u : Nat) : Rat) * ratPow r u * ratPow s (k - u)) * (r + s) =
          finSum (k + 1) (fun u => ((certBinom k u : Nat) : Rat) * ratPow r u * ratPow s (k - u)) * r +
          finSum (k + 1) (fun u => ((certBinom k u : Nat) : Rat) * ratPow r u * ratPow s (k - u)) * s := by
        grind
      rw [hdist, ← finSum_mul_const, ← finSum_mul_const]
      congr 1
      · refine finSum_congr (k + 1) ?_
        intro u _
        rw [ratPow_succ r u]; grind
      · refine finSum_congr (k + 1) ?_
        intro u _
        rw [ratPow_succ s (k - u)]; grind
    have hrhs_binom :
        finSum (k + 2) (fun u =>
          (ratPow r u / ((factNat u : Nat) : Rat)) *
            (ratPow s (k + 1 - u) / ((factNat (k + 1 - u) : Nat) : Rat))) *
          ((factNat (k + 1) : Nat) : Rat) =
        finSum (k + 2) (fun u =>
          ((certBinom (k + 1) u : Nat) : Rat) * ratPow r u * ratPow s (k + 1 - u)) := by
      have hcomm : ∀ A B : Rat, A * B = B * A := fun _ _ => Rat.mul_comm _ _
      rw [hcomm, ← finSum_const_mul]
      exact finSum_congr (k + 2) (fun u hu => hterm_binom (k + 1) u (by omega))
    rw [hlhs_binom, hrhs_binom]
    -- Combine via Pascal's rule!
    rw [finSum_succ k, finSum_succ_left k, finSum_succ_left (k + 1), finSum_succ k]
    have hdiag : ∀ a : Nat, certBinom a a = 1 := by
      intro a; induction a with
      | zero => rfl
      | succ w ihw =>
        change certBinom w w + certBinom w (w + 1) = 1
        have hgt : ∀ x y : Nat, x < y → certBinom x y = 0 := by
          intro x; induction x with
          | zero => intro y hy; cases y with | zero => omega | succ _ => rfl
          | succ a₁ iha =>
            intro y hy; cases y with
            | zero => omega
            | succ b₁ =>
              change certBinom a₁ b₁ + certBinom a₁ (b₁ + 1) = 0
              rw [iha b₁ (by omega), iha (b₁ + 1) (by omega)]
        rw [ihw, hgt w (w + 1) (Nat.lt_succ_self w)]
    have hb0 : certBinom k 0 = 1 := by cases k <;> rfl
    have hb0' : certBinom (k + 1) 0 = 1 := rfl
    have hmid :
        finSum k (fun u => ((certBinom k u : Nat) : Rat) * ratPow r (u + 1) * ratPow s (k - u)) +
        finSum k (fun u => ((certBinom k (u + 1) : Nat) : Rat) * ratPow r (u + 1) * ratPow s (k - (u + 1) + 1)) =
        finSum k (fun u => ((certBinom (k + 1) (u + 1) : Nat) : Rat) * ratPow r (u + 1) *
          ratPow s (k + 1 - (u + 1))) := by
      rw [← finSum_add]
      refine finSum_congr k ?_
      intro u hu
      have hs1 : k - (u + 1) + 1 = k - u := by omega
      have hs2 : k + 1 - (u + 1) = k - u := by omega
      rw [hs1, hs2, nbr_certBinom_succ_succ k u, Rat.natCast_add]
      grind
    have hsub0 : k + 1 - 0 = k + 1 := rfl
    have hsubk : k + 1 - (k + 1) = 0 := Nat.sub_self (k + 1)
    rw [hdiag k, hdiag (k + 1), hb0, hb0', Nat.sub_self, hsubk, Nat.sub_zero, hsub0, ← hmid]
    grind

/-- Triangular double-sum swap:
`∑_{m=0}^T ∑_{u=0}^m F(u, m - u) = ∑_{u=0}^T ∑_{v=0}^{T - u} F(u, v)`. -/
theorem finSum_triangular_swap (F : Nat → Nat → Rat) :
    ∀ T : Nat,
      finSum (T + 1) (fun m => finSum (m + 1) (fun u => F u (m - u))) =
        finSum (T + 1) (fun u => finSum (T - u + 1) (fun v => F u v))
  | 0 => by simp [finSum]
  | k + 1 => by
    rw [finSum_succ (k + 1), finSum_triangular_swap F k]
    rw [finSum_succ (k + 1) (fun u => F u (k + 1 - u))]
    rw [finSum_succ (k + 1) (fun u => finSum (k + 1 - u + 1) (fun v => F u v))]
    have hmerge :
        finSum (k + 1) (fun u => finSum (k - u + 1) (fun v => F u v)) +
          finSum (k + 1) (fun u => F u (k + 1 - u)) =
        finSum (k + 1) (fun u => finSum (k + 1 - u + 1) (fun v => F u v)) := by
      rw [← finSum_add]
      refine finSum_congr (k + 1) ?_
      intro u hu
      have hsub : k + 1 - u = k - u + 1 := by omega
      rw [hsub, finSum_succ (k - u + 1)]
    rw [← hmerge]
    have hss : k + 1 - (k + 1) = 0 := Nat.sub_self (k + 1)
    rw [hss]
    have hf1 : finSum 1 (fun v => F (k + 1) v) = F (k + 1) 0 := by
      simp only [finSum_succ, finSum_zero]; grind
    rw [hf1]
    grind

/-- Exact corner-tail identity for `expPartial T r * expPartial T s - expPartial T (r + s)`. -/
theorem expPartial_mul_sub_add_eq (T : Nat) (r s : Rat) :
    expPartial T r * expPartial T s - expPartial T (r + s) =
      finSum (T + 1) (fun u =>
        (ratPow r u / ((factNat u : Nat) : Rat)) *
          (expPartial T s - expPartial (T - u) s)) := by
  let a : Nat → Rat := fun u => ratPow r u / ((factNat u : Nat) : Rat)
  let b : Nat → Rat := fun v => ratPow s v / ((factNat v : Nat) : Rat)
  have hprod : expPartial T r * expPartial T s =
      finSum (T + 1) (fun u => a u * expPartial T s) := by
    unfold expPartial
    rw [finSum_mul_const]
  have hadd : expPartial T (r + s) =
      finSum (T + 1) (fun u => a u * expPartial (T - u) s) := by
    unfold expPartial
    have h1 : finSum (T + 1) (fun m => ratPow (r + s) m / ((factNat m : Nat) : Rat)) =
        finSum (T + 1) (fun m => finSum (m + 1) (fun u => a u * b (m - u))) :=
      finSum_congr (T + 1) (fun m _ => ratPow_add_div_factNat m r s)
    rw [h1, finSum_triangular_swap (fun u v => a u * b v) T]
    refine finSum_congr (T + 1) ?_
    intro u _
    rw [finSum_const_mul]
  rw [hprod, hadd, ← nbr_finSum_sub]
  refine finSum_congr (T + 1) ?_
  intro u _
  grind

/-- Binomial Cauchy-product convergence: for any `r, s : Rat` and monotone unbounded `idx : Nat → Nat`
(`∀ K, K ≤ idx K`), `expPartial (idx K) r * expPartial (idx K) s - expPartial (idx K) (r + s) → 0`. -/
theorem expPartial_mul_sub_add_tendsToZero (r s : Rat) (idx : Nat → Nat)
    (hidx : ∀ K : Nat, K ≤ idx K) :
    SeqTendsToZero (fun K =>
      expPartial (idx K) r * expPartial (idx K) s - expPartial (idx K) (r + s)) := by
  intro ε hε
  let Rr : Nat := 2 * expRadiusNat r
  let Rs : Nat := 2 * expRadiusNat s
  let Mr : Nat := 2 * (Rr ^ Rr)
  let Ms : Nat := 2 * (Rs ^ Rs)
  let Ctot : Nat := Mr * (Rs ^ Rs) + Ms * (Rr ^ Rr) + 1
  have hC_rpos : (0 : Rat) < ((Ctot : Nat) : Rat) := rat_natCast_pos (by unfold Ctot; omega)
  -- Pick `H_half` so that `Ctot / 2^{H_half} ≤ ε`, i.e. `Ctot * ceil(1/ε) ≤ 2^{H_half}`!
  have hε_inv_pos : (0 : Rat) < ε⁻¹ := rat_inv_pos hε
  let Eceil : Nat := (ε⁻¹).num.natAbs + 1
  have hε_inv_le : ε⁻¹ ≤ ((Eceil : Nat) : Rat) := ratAbs_le_expRadiusNat (ε⁻¹) |> Rat.le_trans (by
    unfold ratAbs; split <;> grind)
  let H_half : Nat := Ctot * Eceil
  refine ⟨2 * H_half + 2, fun K hK => ?_⟩
  let T : Nat := idx K
  have hT_ge : 2 * H_half + 2 ≤ T := Nat.le_trans hK (hidx K)
  have hT_half : H_half + 1 ≤ T / 2 := by omega
  dsimp only
  change ratAbs (expPartial T r * expPartial T s - expPartial T (r + s)) ≤ ε
  rw [expPartial_mul_sub_add_eq T r s]
  have htri := ratAbs_finSum_le (T + 1) (fun u =>
    (ratPow r u / ((factNat u : Nat) : Rat)) * (expPartial T s - expPartial (T - u) s))
  -- Split terms at `u ≤ T / 2` vs `T / 2 < u`!
  have hpt : ∀ u < T + 1,
      ratAbs ((ratPow r u / ((factNat u : Nat) : Rat)) *
        (expPartial T s - expPartial (T - u) s)) ≤
      (if u ≤ T / 2 then
        ratAbs (ratPow r u / ((factNat u : Nat) : Rat)) * (((Rs ^ Rs : Nat) : Rat) / ratPow 2 H_half)
      else
        ratAbs (ratPow r u / ((factNat u : Nat) : Rat)) * ((Ms : Nat) : Rat)) := by
    intro u hu
    rw [ratAbs_mul]
    by_cases hle : u ≤ T / 2
    · simp only [hle, ↓reduceIte]
      have hTu : H_half ≤ T - u := by omega
      have htb1 := expPartial_tail_bound s (show T - u ≤ T by omega)
      dsimp only at htb1
      have hpow_le : ratPow 2 H_half ≤ ratPow 2 (T - u) := by
        change ratPow ((2 : Nat) : Rat) H_half ≤ ratPow ((2 : Nat) : Rat) (T - u)
        rw [← natCast_pow_eq_ratPow 2 H_half, ← natCast_pow_eq_ratPow 2 (T - u)]
        exact Rat.natCast_le_natCast.mpr (nat_pow_mono_exp (by decide) hTu)
      have hp1 : (0 : Rat) < ratPow 2 H_half := ratPow_pos (by decide) H_half
      have hp2 : (0 : Rat) < ratPow 2 (T - u) := ratPow_pos (by decide) (T - u)
      have hdiv_le : ((Rs ^ Rs : Nat) : Rat) / ratPow 2 (T - u) ≤
          ((Rs ^ Rs : Nat) : Rat) / ratPow 2 H_half := by
        apply rat_div_le_of_le_mul hp2
        rw [Rat.div_def]
        have hm := rat_mul_le_mul_of_nonneg_right hpow_le
          (show (0 : Rat) ≤ ((Rs ^ Rs : Nat) : Rat) * (ratPow 2 H_half)⁻¹ by
            exact Rat.mul_nonneg (Rat.natCast_le_natCast.mpr (Nat.zero_le _))
              (by have := rat_inv_pos hp1; grind))
        have hc := Rat.mul_inv_cancel (ratPow 2 H_half) (rat_ne_zero_of_pos hp1)
        have hl : ratPow 2 H_half * (((Rs ^ Rs : Nat) : Rat) * (ratPow 2 H_half)⁻¹) =
            ((Rs ^ Rs : Nat) : Rat) := by
          calc ratPow 2 H_half * (((Rs ^ Rs : Nat) : Rat) * (ratPow 2 H_half)⁻¹)
              = ((Rs ^ Rs : Nat) : Rat) * (ratPow 2 H_half * (ratPow 2 H_half)⁻¹) := by grind
            _ = ((Rs ^ Rs : Nat) : Rat) := by rw [hc]; grind
        rw [hl] at hm
        calc ((Rs ^ Rs : Nat) : Rat) ≤ ratPow 2 (T - u) *
              (((Rs ^ Rs : Nat) : Rat) * (ratPow 2 H_half)⁻¹) := hm
          _ = (((Rs ^ Rs : Nat) : Rat) * (ratPow 2 H_half)⁻¹) * ratPow 2 (T - u) := by grind
      exact Rat.mul_le_mul_of_nonneg_left (Rat.le_trans htb1 hdiv_le) (ratAbs_nonneg _)
    · simp only [hle, ↓reduceIte]
      -- `|expPartial T s - expPartial (T - u) s| ≤ expPartial T |s| ≤ Ms`!
      have hTu_le : T - u ≤ T := by omega
      let L : Nat := T - (T - u)
      have hT_eq : T = (T - u) + L := by omega
      have htail_le_full : ratAbs (expPartial T s - expPartial (T - u) s) ≤ ((Ms : Nat) : Rat) := by
        conv => lhs; arg 1; arg 1; rw [hT_eq]
        rw [expPartial_add_sub s (T - u) L]
        have ha1 := ratAbs_finSum_le L (fun w =>
          ratPow s ((T - u) + 1 + w) / ((factNat ((T - u) + 1 + w) : Nat) : Rat))
        have ha2 :
            finSum L (fun w =>
              ratAbs (ratPow s ((T - u) + 1 + w) / ((factNat ((T - u) + 1 + w) : Nat) : Rat))) ≤
            expPartial ((T - u) + L) (ratAbs s) := by
          have hexp_split := expPartial_add_sub (ratAbs s) (T - u) L
          have hbase_nn : (0 : Rat) ≤ expPartial (T - u) (ratAbs s) := by
            unfold expPartial
            have h0 : (0 : Rat) = finSum ((T - u) + 1) (fun _ => 0) :=
              (finSum_const_zero ((T - u) + 1)).symm
            rw [h0]
            refine finSum_le_finSum ((T - u) + 1) ?_
            intro j _
            rw [Rat.div_def]
            exact Rat.mul_nonneg (ratPow_nonneg (ratAbs_nonneg s) j)
              (by have := rat_inv_pos (rat_natCast_pos (hms_factNat_pos j)); grind)
          have habs_match :
              finSum L (fun w =>
                ratAbs (ratPow s ((T - u) + 1 + w) / ((factNat ((T - u) + 1 + w) : Nat) : Rat))) =
              finSum L (fun w =>
                ratPow (ratAbs s) ((T - u) + 1 + w) / ((factNat ((T - u) + 1 + w) : Nat) : Rat)) := by
            refine finSum_congr L ?_
            intro w _
            have hpow_abs : ∀ m : Nat, ratAbs (ratPow s m) = ratPow (ratAbs s) m := by
              intro m; induction m with
              | zero => simp only [ratPow_zero]; unfold ratAbs; split <;> grind
              | succ v ihv => rw [ratPow_succ, ratPow_succ, ratAbs_mul, ihv]
            have hfi_nn : (0 : Rat) ≤ (((factNat ((T - u) + 1 + w) : Nat) : Rat))⁻¹ := by
              have := rat_inv_pos (rat_natCast_pos (hms_factNat_pos ((T - u) + 1 + w))); grind
            rw [Rat.div_def, ratAbs_mul, hpow_abs, ratAbs_of_nonneg hfi_nn, ← Rat.div_def]
          rw [habs_match, ← hexp_split]
          grind
        exact Rat.le_trans ha1 (Rat.le_trans ha2 (expPartial_abs_uniform_bound s ((T - u) + L)))
      exact Rat.mul_le_mul_of_nonneg_left htail_le_full (ratAbs_nonneg _)
  have hsum_split :
      finSum (T + 1) (fun u =>
        if u ≤ T / 2 then
          ratAbs (ratPow r u / ((factNat u : Nat) : Rat)) * (((Rs ^ Rs : Nat) : Rat) / ratPow 2 H_half)
        else
          ratAbs (ratPow r u / ((factNat u : Nat) : Rat)) * ((Ms : Nat) : Rat)) ≤
      expPartial T (ratAbs r) * (((Rs ^ Rs : Nat) : Rat) / ratPow 2 H_half) +
        (ratAbs (expPartial T (ratAbs r) - expPartial (T / 2) (ratAbs r))) * ((Ms : Nat) : Rat) := by
    have hpow_abs : ∀ m : Nat, ratAbs (ratPow r m) = ratPow (ratAbs r) m := by
      intro m; induction m with
      | zero => simp only [ratPow_zero]; unfold ratAbs; split <;> grind
      | succ v ihv => rw [ratPow_succ, ratPow_succ, ratAbs_mul, ihv]
    have hterm_eq : ∀ u : Nat,
        ratAbs (ratPow r u / ((factNat u : Nat) : Rat)) =
          ratPow (ratAbs r) u / ((factNat u : Nat) : Rat) := by
      intro u
      have hfi_nn : (0 : Rat) ≤ (((factNat u : Nat) : Rat))⁻¹ := by
        have := rat_inv_pos (rat_natCast_pos (hms_factNat_pos u)); grind
      rw [Rat.div_def, ratAbs_mul, hpow_abs u, ratAbs_of_nonneg hfi_nn, ← Rat.div_def]
    -- Bound `if u ≤ T / 2 then A else B` by `A + (if u ≤ T / 2 then 0 else B)`!
    have hle_sum :
        finSum (T + 1) (fun u =>
          if u ≤ T / 2 then
            ratAbs (ratPow r u / ((factNat u : Nat) : Rat)) * (((Rs ^ Rs : Nat) : Rat) / ratPow 2 H_half)
          else
            ratAbs (ratPow r u / ((factNat u : Nat) : Rat)) * ((Ms : Nat) : Rat)) ≤
        finSum (T + 1) (fun u =>
          (ratPow (ratAbs r) u / ((factNat u : Nat) : Rat)) *
            (((Rs ^ Rs : Nat) : Rat) / ratPow 2 H_half) +
          (if u ≤ T / 2 then 0
           else (ratPow (ratAbs r) u / ((factNat u : Nat) : Rat)) * ((Ms : Nat) : Rat))) := by
      refine finSum_le_finSum (T + 1) ?_
      intro u _
      rw [hterm_eq u]
      have hnn1 : (0 : Rat) ≤ (ratPow (ratAbs r) u / ((factNat u : Nat) : Rat)) *
          (((Rs ^ Rs : Nat) : Rat) / ratPow 2 H_half) := by
        rw [Rat.div_def, Rat.div_def]
        exact Rat.mul_nonneg
          (Rat.mul_nonneg (ratPow_nonneg (ratAbs_nonneg r) u)
            (by have := rat_inv_pos (rat_natCast_pos (hms_factNat_pos u)); grind))
          (Rat.mul_nonneg (Rat.natCast_le_natCast.mpr (Nat.zero_le _))
            (by have := rat_inv_pos (ratPow_pos (show (0 : Rat) < 2 by decide) H_half); grind))
      split <;> grind
    rw [finSum_add, finSum_mul_const] at hle_sum
    -- Identify the second sum as `(expPartial T |r| - expPartial (T/2) |r|) * Ms`!
    let Lr : Nat := T - T / 2
    have hT_split : T = T / 2 + Lr := by omega
    have hsecond :
        finSum (T + 1) (fun u =>
          if u ≤ T / 2 then (0 : Rat)
          else (ratPow (ratAbs r) u / ((factNat u : Nat) : Rat)) * ((Ms : Nat) : Rat)) =
        (expPartial T (ratAbs r) - expPartial (T / 2) (ratAbs r)) * ((Ms : Nat) : Rat) := by
      have hpeel : ∀ (A B : Nat) (g : Nat → Rat),
          finSum (A + B + 1) (fun u => if u ≤ A then (0 : Rat) else g u) =
          finSum B (fun w => g (A + 1 + w)) := by
        intro A B g; induction B with
        | zero =>
          simp only [Nat.add_zero, finSum_zero]
          have hz : finSum (A + 1) (fun u => if u ≤ A then (0 : Rat) else g u) =
              finSum (A + 1) (fun _ => 0) := by
            refine finSum_congr (A + 1) ?_
            intro u hu
            have hle : u ≤ A := by omega
            simp [hle]
          rw [hz, finSum_const_zero]
        | succ B' ihB =>
          have hidx : A + (B' + 1) + 1 = (A + B' + 1) + 1 := by omega
          rw [hidx, finSum_succ, ihB, finSum_succ]
          have hidx2 : A + B' + 1 = A + 1 + B' := by omega
          have hnle2 : ¬ (A + 1 + B' ≤ A) := by omega
          simp only [hidx2, hnle2, ↓reduceIte]
      conv => lhs; arg 1; rw [hT_split]
      rw [hpeel (T / 2) Lr, finSum_mul_const]
      conv => rhs; arg 1; arg 1; rw [hT_split]
      rw [expPartial_add_sub (ratAbs r) (T / 2) Lr]
    rw [hsecond] at hle_sum
    have hdiff_nn : (0 : Rat) ≤ expPartial T (ratAbs r) - expPartial (T / 2) (ratAbs r) := by
      conv => rhs; arg 1; rw [hT_split]
      rw [expPartial_add_sub (ratAbs r) (T / 2) Lr]
      have h0 : (0 : Rat) = finSum Lr (fun _ => 0) := (finSum_const_zero Lr).symm
      rw [h0]
      refine finSum_le_finSum Lr ?_
      intro w _
      rw [Rat.div_def]
      exact Rat.mul_nonneg (ratPow_nonneg (ratAbs_nonneg r) (T / 2 + 1 + w))
        (by have := rat_inv_pos (rat_natCast_pos (hms_factNat_pos (T / 2 + 1 + w))); grind)
    rw [ratAbs_of_nonneg hdiff_nn]
    exact hle_sum
  have h1_le : expPartial T (ratAbs r) ≤ ((Mr : Nat) : Rat) := expPartial_abs_uniform_bound r T
  have h2_le : ratAbs (expPartial T (ratAbs r) - expPartial (T / 2) (ratAbs r)) ≤
      ((Rr ^ Rr : Nat) : Rat) / ratPow 2 H_half := by
    have htb := expPartial_tail_bound (ratAbs r) (show T / 2 ≤ T by omega)
    dsimp only at htb
    have hrad_eq : expRadiusNat (ratAbs r) = expRadiusNat r := by
      unfold expRadiusNat
      have habs_num : (ratAbs r).num.natAbs = r.num.natAbs := by
        unfold ratAbs
        split
        · rfl
        · rw [Rat.neg_num, Int.natAbs_neg]
      rw [habs_num]
    rw [hrad_eq] at htb
    have hpow_le : ratPow 2 H_half ≤ ratPow 2 (T / 2) := by
      change ratPow ((2 : Nat) : Rat) H_half ≤ ratPow ((2 : Nat) : Rat) (T / 2)
      rw [← natCast_pow_eq_ratPow 2 H_half, ← natCast_pow_eq_ratPow 2 (T / 2)]
      exact Rat.natCast_le_natCast.mpr (nat_pow_mono_exp (by decide) (by omega))
    have hp1 : (0 : Rat) < ratPow 2 H_half := ratPow_pos (by decide) H_half
    have hp2 : (0 : Rat) < ratPow 2 (T / 2) := ratPow_pos (by decide) (T / 2)
    have hdiv_le : ((Rr ^ Rr : Nat) : Rat) / ratPow 2 (T / 2) ≤
        ((Rr ^ Rr : Nat) : Rat) / ratPow 2 H_half := by
      apply rat_div_le_of_le_mul hp2
      rw [Rat.div_def]
      have hm := rat_mul_le_mul_of_nonneg_right hpow_le
        (show (0 : Rat) ≤ ((Rr ^ Rr : Nat) : Rat) * (ratPow 2 H_half)⁻¹ by
          exact Rat.mul_nonneg (Rat.natCast_le_natCast.mpr (Nat.zero_le _))
            (by have := rat_inv_pos hp1; grind))
      have hc := Rat.mul_inv_cancel (ratPow 2 H_half) (rat_ne_zero_of_pos hp1)
      have hl : ratPow 2 H_half * (((Rr ^ Rr : Nat) : Rat) * (ratPow 2 H_half)⁻¹) =
          ((Rr ^ Rr : Nat) : Rat) := by
        calc ratPow 2 H_half * (((Rr ^ Rr : Nat) : Rat) * (ratPow 2 H_half)⁻¹)
            = ((Rr ^ Rr : Nat) : Rat) * (ratPow 2 H_half * (ratPow 2 H_half)⁻¹) := by grind
          _ = ((Rr ^ Rr : Nat) : Rat) := by rw [hc]; grind
      rw [hl] at hm
      calc ((Rr ^ Rr : Nat) : Rat) ≤ ratPow 2 (T / 2) *
            (((Rr ^ Rr : Nat) : Rat) * (ratPow 2 H_half)⁻¹) := hm
        _ = (((Rr ^ Rr : Nat) : Rat) * (ratPow 2 H_half)⁻¹) * ratPow 2 (T / 2) := by grind
    exact Rat.le_trans htb hdiv_le
  have htot_le :
      expPartial T (ratAbs r) * (((Rs ^ Rs : Nat) : Rat) / ratPow 2 H_half) +
        ratAbs (expPartial T (ratAbs r) - expPartial (T / 2) (ratAbs r)) * ((Ms : Nat) : Rat) ≤
      ((Ctot : Nat) : Rat) / ratPow 2 H_half := by
    have hp1 : (0 : Rat) < ratPow 2 H_half := ratPow_pos (by decide) H_half
    have hm1 := rat_mul_le_mul_of_nonneg_right h1_le
      (show (0 : Rat) ≤ ((Rs ^ Rs : Nat) : Rat) / ratPow 2 H_half by
        rw [Rat.div_def]
        exact Rat.mul_nonneg (Rat.natCast_le_natCast.mpr (Nat.zero_le _))
          (by have := rat_inv_pos hp1; grind))
    have hm2 := rat_mul_le_mul_of_nonneg_right h2_le
      (Rat.natCast_le_natCast.mpr (Nat.zero_le Ms))
    have hC_ge : ((Mr : Nat) : Rat) * ((Rs ^ Rs : Nat) : Rat) +
        ((Rr ^ Rr : Nat) : Rat) * ((Ms : Nat) : Rat) ≤ ((Ctot : Nat) : Rat) := by
      have hn : Mr * (Rs ^ Rs) + (Rr ^ Rr) * Ms ≤ Ctot := by
        unfold Ctot
        rw [Nat.mul_comm (Rr ^ Rr) Ms]
        omega
      have hc := Rat.natCast_le_natCast.mpr hn
      rw [Rat.natCast_add, Rat.natCast_mul Mr, Rat.natCast_mul (Rr ^ Rr)] at hc
      exact hc
    have hm3 := rat_mul_le_mul_of_nonneg_right hC_ge
      (show (0 : Rat) ≤ (ratPow 2 H_half)⁻¹ by have := rat_inv_pos hp1; grind)
    simp only [Rat.div_def] at hm1 hm2 ⊢
    grind
  have hfinal_ε : ((Ctot : Nat) : Rat) / ratPow 2 H_half ≤ ε := by
    have hp1 : (0 : Rat) < ratPow 2 H_half := ratPow_pos (by decide) H_half
    apply rat_div_le_of_le_mul hp1
    have hnat : H_half ≤ 2 ^ H_half := Nat.le_of_lt (hms_lt_two_pow H_half)
    have hrat := Rat.natCast_le_natCast.mpr hnat
    rw [natCast_pow_eq_ratPow 2 H_half] at hrat
    have hH_def : ((H_half : Nat) : Rat) = ((Ctot : Nat) : Rat) * ((Eceil : Nat) : Rat) :=
      Rat.natCast_mul Ctot Eceil
    rw [hH_def] at hrat
    have hm_inv := Rat.mul_le_mul_of_nonneg_left hε_inv_le
      (Rat.natCast_le_natCast.mpr (Nat.zero_le Ctot))
    have hle_2H : ((Ctot : Nat) : Rat) * ε⁻¹ ≤ ratPow 2 H_half := Rat.le_trans hm_inv hrat
    have hm_ε := rat_mul_le_mul_of_nonneg_right hle_2H (show (0 : Rat) ≤ ε by grind)
    have hc_ε := Rat.inv_mul_cancel ε (rat_ne_zero_of_pos hε)
    have hl : (((Ctot : Nat) : Rat) * ε⁻¹) * ε = ((Ctot : Nat) : Rat) := by
      calc (((Ctot : Nat) : Rat) * ε⁻¹) * ε = ((Ctot : Nat) : Rat) * (ε⁻¹ * ε) := by grind
        _ = ((Ctot : Nat) : Rat) := by rw [hc_ε]; grind
    rw [hl] at hm_ε
    have hr : ratPow 2 H_half * ε = ε * ratPow 2 H_half := by grind
    rw [hr] at hm_ε
    exact hm_ε
  exact Rat.le_trans htri
    (Rat.le_trans (finSum_le_finSum (T + 1) hpt) (Rat.le_trans hsum_split (Rat.le_trans htot_le hfinal_ε)))

/-- Power-to-multiplier convergence: for every `r : Rat`, `k : Nat`, and `idx` with `K ≤ idx K`,
`ratPow (expPartial (idx K) r) k - expPartial (idx K) (k * r) → 0`. -/
theorem expPartial_pow_sub_mul_tendsToZero (r : Rat) (idx : Nat → Nat)
    (hidx : ∀ K : Nat, K ≤ idx K) :
    ∀ k : Nat,
      SeqTendsToZero (fun K =>
        ratPow (expPartial (idx K) r) k - expPartial (idx K) (((k : Nat) : Rat) * r))
  | 0 => by
    intro ε hε
    refine ⟨0, fun K _ => ?_⟩
    dsimp only
    have h0 : ((0 : Nat) : Rat) * r = 0 := by
      have hc : ((0 : Nat) : Rat) = 0 := rfl; rw [hc]; grind
    rw [ratPow_zero, h0]
    have hexp0 : ∀ T : Nat, expPartial T 0 = 1 := by
      intro T; induction T with
      | zero =>
        unfold expPartial
        simp only [finSum_succ, finSum_zero, ratPow_zero, factNat_zero_eq, Rat.div_def]
        have h1 : ((1 : Nat) : Rat) = 1 := rfl; rw [h1]
        have hc := Rat.mul_inv_cancel (1 : Rat) (by decide); grind
      | succ m ihm =>
        have hstep : expPartial (m + 1) 0 =
            expPartial m 0 + ratPow 0 (m + 1) / ((factNat (m + 1) : Nat) : Rat) := rfl
        rw [hstep, ihm, ratPow_succ, Rat.div_def]
        grind
    rw [hexp0 (idx K)]
    have hs : (1 : Rat) - 1 = 0 := by grind
    rw [hs]
    have ha0 : ratAbs 0 = 0 := by unfold ratAbs; split <;> grind
    rw [ha0]; grind
  | k + 1 => by
    have ih := expPartial_pow_sub_mul_tendsToZero r idx hidx k
    have hmul_step := expPartial_mul_sub_add_tendsToZero (((k : Nat) : Rat) * r) r idx hidx
    intro ε hε
    let Rr : Nat := 2 * expRadiusNat r
    let B : Rat := ((2 * (Rr ^ Rr) : Nat) : Rat) + 1
    have hB_pos : (0 : Rat) < B := by
      unfold B
      have hnn : (0 : Rat) ≤ ((2 * (Rr ^ Rr) : Nat) : Rat) :=
        Rat.natCast_le_natCast.mpr (Nat.zero_le _)
      grind
    have h2_pos : (0 : Rat) < 2 := by decide
    have hε2_pos : (0 : Rat) < ε / 2 := by
      rw [Rat.div_def]; exact rat_mul_pos hε (rat_inv_pos h2_pos)
    have hδ_pos : (0 : Rat) < (ε / 2) / B := by
      rw [Rat.div_def]; exact rat_mul_pos hε2_pos (rat_inv_pos hB_pos)
    rcases ih ((ε / 2) / B) hδ_pos with ⟨N₁, hN₁⟩
    rcases hmul_step (ε / 2) hε2_pos with ⟨N₂, hN₂⟩
    refine ⟨Nat.max N₁ N₂, fun K hK => ?_⟩
    have h1 := hN₁ K (Nat.le_trans (Nat.le_max_left N₁ N₂) hK)
    have h2 := hN₂ K (Nat.le_trans (Nat.le_max_right N₁ N₂) hK)
    dsimp only at h1 h2 ⊢
    have hk1_cast : ((k + 1 : Nat) : Rat) * r = ((k : Nat) : Rat) * r + r := by
      rw [Rat.natCast_add]; have hc1 : ((1 : Nat) : Rat) = 1 := rfl; rw [hc1]; grind
    have hrp : ratPow (expPartial (idx K) r) (k + 1) = ratPow (expPartial (idx K) r) k * expPartial (idx K) r := by
      rw [ratPow_succ]; grind
    rw [hrp, hk1_cast]
    have hsplit :
        ratPow (expPartial (idx K) r) k * expPartial (idx K) r -
          expPartial (idx K) (((k : Nat) : Rat) * r + r) =
        (ratPow (expPartial (idx K) r) k - expPartial (idx K) (((k : Nat) : Rat) * r)) *
          expPartial (idx K) r +
        (expPartial (idx K) (((k : Nat) : Rat) * r) * expPartial (idx K) r -
          expPartial (idx K) (((k : Nat) : Rat) * r + r)) := by grind
    rw [hsplit]
    have ht := ratAbs_add
      ((ratPow (expPartial (idx K) r) k - expPartial (idx K) (((k : Nat) : Rat) * r)) *
        expPartial (idx K) r)
      (expPartial (idx K) (((k : Nat) : Rat) * r) * expPartial (idx K) r -
        expPartial (idx K) (((k : Nat) : Rat) * r + r))
    have hexp_abs_le : ratAbs (expPartial (idx K) r) ≤ B := by
      unfold expPartial
      have ha := ratAbs_finSum_le (idx K + 1)
        (fun j => ratPow r j / ((factNat j : Nat) : Rat))
      have hmatch :
          finSum (idx K + 1) (fun j => ratAbs (ratPow r j / ((factNat j : Nat) : Rat))) =
          expPartial (idx K) (ratAbs r) := by
        unfold expPartial
        refine finSum_congr (idx K + 1) ?_
        intro j _
        have hp_abs : ∀ m : Nat, ratAbs (ratPow r m) = ratPow (ratAbs r) m := by
          intro m; induction m with
          | zero => simp only [ratPow_zero]; unfold ratAbs; split <;> grind
          | succ v ihv => rw [ratPow_succ, ratPow_succ, ratAbs_mul, ihv]
        have hfi_nn : (0 : Rat) ≤ (((factNat j : Nat) : Rat))⁻¹ := by
          have := rat_inv_pos (rat_natCast_pos (hms_factNat_pos j)); grind
        rw [Rat.div_def, ratAbs_mul, hp_abs j, ratAbs_of_nonneg hfi_nn, ← Rat.div_def]
      rw [hmatch] at ha
      have hub := expPartial_abs_uniform_bound r (idx K)
      dsimp only at hub
      unfold B
      grind
    have hterm1 :
        ratAbs ((ratPow (expPartial (idx K) r) k - expPartial (idx K) (((k : Nat) : Rat) * r)) *
          expPartial (idx K) r) ≤ ε / 2 := by
      rw [ratAbs_mul]
      have hm := rat_mul_le_mul h1 hexp_abs_le (ratAbs_nonneg _) (by grind)
      have hcan : ((ε / 2) / B) * B = ε / 2 := by
        rw [Rat.div_def]
        have hc := Rat.mul_inv_cancel B (rat_ne_zero_of_pos hB_pos)
        calc ((ε / 2) * B⁻¹) * B = (ε / 2) * (B⁻¹ * B) := by grind
          _ = ε / 2 := by
            have hc' : B⁻¹ * B = 1 := by rw [← hc]; grind
            rw [hc']; grind
      rw [hcan] at hm
      exact hm
    have hhalf_sum : ε / 2 + ε / 2 = ε := by
      rw [Rat.div_def]
      have hc2 := Rat.mul_inv_cancel (2 : Rat) (by decide)
      calc ε * (2 : Rat)⁻¹ + ε * (2 : Rat)⁻¹ = ε * ((2 : Rat) * (2 : Rat)⁻¹) := by grind
        _ = ε := by rw [hc2]; grind
    grind

/-! ### 2. Hermite–Mahler Differential Operator `hmDiffSum` & Zero-Calculus Remainder Bound -/

/-- Binomial absorption identity: `(j + 1) * certBinom j w = (w + 1) * certBinom (j + 1) (w + 1)`. -/
theorem certBinom_absorption :
    ∀ (j w : Nat), (j + 1) * certBinom j w = (w + 1) * certBinom (j + 1) (w + 1)
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | m + 1, 0 => by
    have hc1 : ∀ a : Nat, certBinom a 1 = a := by
      intro a; induction a with
      | zero => rfl
      | succ u ihu =>
        change certBinom u 0 + certBinom u 1 = u + 1
        have hc0 : certBinom u 0 = 1 := by cases u <;> rfl
        rw [hc0, ihu]; omega
    have hc0 : certBinom (m + 1) 0 = 1 := rfl
    rw [hc0, hc1 (m + 2)]
    omega
  | m + 1, u + 1 => by
    have ih1 := certBinom_absorption m u
    have ih2 := certBinom_absorption m (u + 1)
    change (m + 2) * (certBinom m u + certBinom m (u + 1)) =
      (u + 2) * (certBinom (m + 1) (u + 1) + certBinom (m + 1) (u + 2))
    have hexp1 : (u + 2) * certBinom (m + 1) (u + 1) =
        (u + 1) * certBinom (m + 1) (u + 1) + certBinom (m + 1) (u + 1) :=
      Nat.succ_mul (u + 1) _
    rw [Nat.mul_add (u + 2), hexp1, ← ih1, ← ih2]
    change (m + 2) * (certBinom m u + certBinom m (u + 1)) =
      (m + 1) * certBinom m u + (certBinom m u + certBinom m (u + 1)) +
        (m + 1) * certBinom m (u + 1)
    rw [Nat.succ_mul (m + 1), Nat.mul_add (m + 1)]
    omega

/-- General Hasse–Schmidt composition identity in `ℚ[X]`:
`D^{(a)}(D^{(b)} f) ≈ C(a + b, a) • D^{(a + b)} f`. -/
theorem polyHasse_comp (f : List Rat) (a b : Nat) :
    PolyEq (polyHasse (polyHasse f b) a)
      (polyScale ((certBinom (a + b) a : Nat) : Rat) (polyHasse f (a + b))) := by
  intro i
  rw [polyCoeff_polyHasse, polyCoeff_polyHasse, polyCoeff_scale, polyCoeff_polyHasse]
  have hidx : i + a + b = i + (a + b) := by omega
  rw [hidx]
  -- Check `C(i + a, a) * C(i + (a + b), b) = C(a + b, a) * C(i + (a + b), a + b)` via `certBinom_mul_factNat`!
  have hf1_pos : 0 < factNat i * factNat a * factNat b :=
    Nat.mul_pos (Nat.mul_pos (hms_factNat_pos i) (hms_factNat_pos a)) (hms_factNat_pos b)
  have hnat_eq :
      certBinom (i + a) a * certBinom (i + (a + b)) b =
        certBinom (a + b) a * certBinom (i + (a + b)) (a + b) := by
    apply Nat.eq_of_mul_eq_mul_right hf1_pos
    have h1 := certBinom_mul_factNat (i + a) a (by omega)
    have h2 := certBinom_mul_factNat (i + (a + b)) b (by omega)
    have h3 := certBinom_mul_factNat (a + b) a (by omega)
    have h4 := certBinom_mul_factNat (i + (a + b)) (a + b) (by omega)
    have hs1 : i + a - a = i := by omega
    have hs2 : i + (a + b) - b = i + a := by omega
    have hs3 : a + b - a = b := by omega
    have hs4 : i + (a + b) - (a + b) = i := by omega
    rw [hs1] at h1; rw [hs2] at h2; rw [hs3] at h3; rw [hs4] at h4
    calc (certBinom (i + a) a * certBinom (i + (a + b)) b) * (factNat i * factNat a * factNat b)
        = (certBinom (i + a) a * factNat a * factNat i) * certBinom (i + (a + b)) b * factNat b := by
            grind
      _ = factNat (i + a) * certBinom (i + (a + b)) b * factNat b := by rw [h1]
      _ = certBinom (i + (a + b)) b * factNat b * factNat (i + a) := by
            grind
      _ = factNat (i + (a + b)) := h2
      _ = certBinom (i + (a + b)) (a + b) * factNat (a + b) * factNat i := h4.symm
      _ = certBinom (i + (a + b)) (a + b) * (certBinom (a + b) a * factNat a * factNat b) * factNat i := by
            rw [← h3]
      _ = (certBinom (a + b) a * certBinom (i + (a + b)) (a + b)) *
            (factNat i * factNat a * factNat b) := by
            grind
  have hrat_eq := congrArg (fun n : Nat => (n : Rat)) hnat_eq
  rw [Rat.natCast_mul, Rat.natCast_mul] at hrat_eq
  calc ((certBinom (i + a) a : Nat) : Rat) *
        (((certBinom (i + (a + b)) b : Nat) : Rat) * polyCoeff f (i + (a + b)))
      = (((certBinom (i + a) a : Nat) : Rat) * ((certBinom (i + (a + b)) b : Nat) : Rat)) *
          polyCoeff f (i + (a + b)) := by grind
    _ = (((certBinom (a + b) a : Nat) : Rat) * ((certBinom (i + (a + b)) (a + b) : Nat) : Rat)) *
          polyCoeff f (i + (a + b)) := by rw [hrat_eq]
    _ = ((certBinom (a + b) a : Nat) : Rat) *
          (((certBinom (i + (a + b)) (a + b) : Nat) : Rat) * polyCoeff f (i + (a + b))) := by grind

/-- Exact binomial sum formula for `hasseEval G x w` when `PolyBoundedDeg G N`:
`hasseEval G x w = ∑_{j=0}^N (if w ≤ j then C(j, w) * G_j * x^{j - w} else 0)`. -/
theorem hasseEval_eq_binom_sum :
    ∀ (G : List Rat) (N : Nat),
      PolyBoundedDeg G N →
      ∀ (x : Rat) (w : Nat),
        hasseEval G x w =
          finSum (N + 1) (fun j =>
            if w ≤ j then ((certBinom j w : Nat) : Rat) * polyCoeff G j * ratPow x (j - w)
            else 0)
  | [], N, _, x, w => by
    unfold hasseEval
    rw [taylorShift_nil, polyCoeff_nil]
    have hz : finSum (N + 1) (fun j =>
        if w ≤ j then ((certBinom j w : Nat) : Rat) * polyCoeff [] j * ratPow x (j - w) else 0) =
        finSum (N + 1) (fun _ => 0) := by
      refine finSum_congr (N + 1) ?_
      intro j _
      simp only [polyCoeff_nil]
      split <;> grind
    rw [hz, finSum_const_zero]
  | c :: cs, 0, hbd, x, w => by
    -- Since `PolyBoundedDeg (c :: cs) 0`, `cs` is zero!
    have hcs0 : PolyIsZero cs := fun k => hbd (k + 1) (Nat.succ_pos k)
    have hshift_eq : PolyEq (c :: cs) [c] := by
      intro k
      cases k with
      | zero => rfl
      | succ m => exact hcs0 m
    have hts := taylorShift_congr (c :: cs) [c] x hshift_eq
    have htc := taylorShift_const c x
    unfold hasseEval
    rw [hts w, htc w]
    simp only [finSum_succ, finSum_zero, polyCoeff_cons_zero]
    cases w with
    | zero =>
      have hb : certBinom 0 0 = 1 := rfl
      simp only [Nat.le_refl, ↓reduceIte, hb, polyCoeff_cons_zero]
      have hr0 : ratPow x (0 - 0) = 1 := rfl
      have h1 : ((1 : Nat) : Rat) = 1 := rfl
      rw [h1, hr0]
      grind
    | succ m =>
      have hnle : ¬ (m + 1 ≤ 0) := by omega
      simp only [hnle, ↓reduceIte, polyCoeff_cons_succ, polyCoeff_nil]; grind
  | c :: cs, M + 1, hbd, x, w => by
    have hbd_cs : PolyBoundedDeg cs M := fun k hk => hbd (k + 1) (Nat.succ_lt_succ hk)
    have ih := hasseEval_eq_binom_sum cs M hbd_cs x
    unfold hasseEval at ih ⊢
    rw [taylorShift_cons, polyCoeff_add]
    rw [finSum_succ_left (M + 1)]
    cases w with
    | zero =>
      rw [polyCoeff_mul_linear_zero, ih 0]
      simp only [polyCoeff_cons_zero, polyCoeff_cons_succ, Nat.zero_le, ↓reduceIte, Nat.sub_zero]
      have hb0 : certBinom 0 0 = 1 := rfl
      rw [hb0, ratPow_zero]
      have h1 : ((1 : Nat) : Rat) = 1 := rfl
      rw [← finSum_const_mul]
      have htail :
          finSum (M + 1) (fun i =>
            x * (((certBinom i 0 : Nat) : Rat) * polyCoeff cs i * ratPow x i)) =
          finSum (M + 1) (fun i =>
            ((certBinom (i + 1) 0 : Nat) : Rat) * polyCoeff cs i * ratPow x (i + 1)) := by
        refine finSum_congr (M + 1) ?_
        intro i _
        have hbi : certBinom i 0 = 1 := by cases i <;> rfl
        have hbi1 : certBinom (i + 1) 0 = 1 := rfl
        rw [hbi, hbi1, ratPow_succ]
        grind
      rw [htail, h1]
      grind
    | succ u =>
      rw [polyCoeff_mul_linear_succ, ih (u + 1), ih u]
      have hnle0 : ¬ (u + 1 ≤ 0) := by omega
      simp only [polyCoeff_cons_succ, polyCoeff_nil, hnle0, ↓reduceIte]
      rw [← finSum_const_mul, ← finSum_add]
      have htail :
          finSum (M + 1) (fun i =>
            x * (if u + 1 ≤ i then
                  ((certBinom i (u + 1) : Nat) : Rat) * polyCoeff cs i * ratPow x (i - (u + 1))
                 else 0) +
            (if u ≤ i then
              ((certBinom i u : Nat) : Rat) * polyCoeff cs i * ratPow x (i - u)
             else 0)) =
          finSum (M + 1) (fun i =>
            if u + 1 ≤ i + 1 then
              ((certBinom (i + 1) (u + 1) : Nat) : Rat) * polyCoeff cs i *
                ratPow x ((i + 1) - (u + 1))
            else 0) := by
        refine finSum_congr (M + 1) ?_
        intro i _
        by_cases hlt : i < u
        · have h1 : ¬ (u + 1 ≤ i) := by omega
          have h2 : ¬ (u ≤ i) := by omega
          have h3 : ¬ (u + 1 ≤ i + 1) := by omega
          simp [h1, h2, h3]; grind
        · by_cases heq : i = u
          · subst heq
            have h1 : ¬ (i + 1 ≤ i) := by omega
            have h2 : i ≤ i := Nat.le_refl i
            have h3 : i + 1 ≤ i + 1 := Nat.le_refl _
            have hb_gt : certBinom i (i + 1) = 0 := by
              have hgt : ∀ a b : Nat, a < b → certBinom a b = 0 := by
                intro a; induction a with
                | zero => intro b hb; cases b with | zero => omega | succ _ => rfl
                | succ a₁ iha =>
                  intro b hb; cases b with
                  | zero => omega
                  | succ b₁ =>
                    change certBinom a₁ b₁ + certBinom a₁ (b₁ + 1) = 0
                    rw [iha b₁ (by omega), iha (b₁ + 1) (by omega)]
              exact hgt i (i + 1) (Nat.lt_succ_self i)
            simp only [h1, h2, h3, ↓reduceIte, Nat.sub_self, ratPow_zero]
            rw [nbr_certBinom_succ_succ i i, hb_gt, Nat.add_zero]
            grind
          · have h1 : u + 1 ≤ i := by omega
            have h2 : u ≤ i := by omega
            have h3 : u + 1 ≤ i + 1 := by omega
            have hsub : i - u = (i - (u + 1)) + 1 := by omega
            have hsub2 : (i + 1) - (u + 1) = i - u := by omega
            simp only [h1, h2, h3, ↓reduceIte, hsub2]
            have hpow_step : x * ratPow x (i - (u + 1)) = ratPow x (i - u) := by
              rw [hsub, ratPow_succ]
            rw [nbr_certBinom_succ_succ i u, Rat.natCast_add]
            calc x * (((certBinom i (u + 1) : Nat) : Rat) * polyCoeff cs i * ratPow x (i - (u + 1))) +
                  ((certBinom i u : Nat) : Rat) * polyCoeff cs i * ratPow x (i - u)
                = ((certBinom i (u + 1) : Nat) : Rat) * polyCoeff cs i * (x * ratPow x (i - (u + 1))) +
                  ((certBinom i u : Nat) : Rat) * polyCoeff cs i * ratPow x (i - u) := by grind
              _ = (((certBinom i u : Nat) : Rat) + ((certBinom i (u + 1) : Nat) : Rat)) *
                    polyCoeff cs i * ratPow x (i - u) := by rw [hpow_step]; grind
      rw [htail]

/-- Evaluation `polyEval G x = ∑_{j=0}^N polyCoeff G j * x^j` whenever `PolyBoundedDeg G N`. -/
theorem polyEval_eq_finSum {G : List Rat} {N : Nat} (hbd : PolyBoundedDeg G N) (x : Rat) :
    polyEval G x = finSum (N + 1) (fun j => polyCoeff G j * ratPow x j) := by
  rw [← hasseEval_zero G x, hasseEval_eq_binom_sum G N hbd x 0]
  refine finSum_congr (N + 1) ?_
  intro j _
  have hb0 : certBinom j 0 = 1 := by cases j <;> rfl
  simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, hb0]
  have h1 : ((1 : Nat) : Rat) = 1 := rfl; rw [h1]; grind

/-- Evaluation of `polyHasse G k` at `x` equals `hasseEval G x k`! -/
theorem polyEval_polyHasse (G : List Rat) (x : Rat) (k : Nat) :
    polyEval (polyHasse G k) x = hasseEval G x k := by
  have hbdG : PolyBoundedDeg G G.length := fun j hj =>
    polyCoeff_eq_zero_of_length_le G (Nat.le_of_lt hj)
  have hbdH : PolyBoundedDeg (polyHasse G k) G.length := by
    intro j hj
    rw [polyCoeff_polyHasse, polyCoeff_eq_zero_of_length_le G (by omega)]
    grind
  rw [polyEval_eq_finSum hbdH x, hasseEval_eq_binom_sum G G.length hbdG x k]
  -- Split the `hasseEval` sum at `k` or check `j < k` vs `k ≤ j`!
  by_cases hkl : G.length < k
  · have hl0 : finSum (G.length + 1) (fun j => polyCoeff (polyHasse G k) j * ratPow x j) =
        finSum (G.length + 1) (fun _ => 0) := by
      refine finSum_congr (G.length + 1) ?_
      intro j _
      rw [polyCoeff_polyHasse, polyCoeff_eq_zero_of_length_le G (by omega)]
      grind
    have hr0 : finSum (G.length + 1) (fun j =>
        if k ≤ j then ((certBinom j k : Nat) : Rat) * polyCoeff G j * ratPow x (j - k) else 0) =
        finSum (G.length + 1) (fun _ => 0) := by
      refine finSum_congr (G.length + 1) ?_
      intro j hj
      have hnle : ¬ (k ≤ j) := by omega
      simp [hnle]
    rw [hl0, hr0]
  · let L : Nat := G.length - k
    have hsplit_len : G.length = k + L := by omega
    have hpeel : ∀ (A B : Nat) (g : Nat → Rat),
        (∀ u < B, g (A + 1 + u) = 0) →
        finSum (A + 1 + B) g = finSum (A + 1) g := by
      intro A B g hg; induction B with
      | zero => rfl
      | succ B' ihB =>
        rw [Nat.add_succ, finSum_succ, hg B' (Nat.lt_succ_self B'),
            ihB (fun u hu => hg u (Nat.lt_succ_of_lt hu))]
        grind
    have hshift_sum : ∀ (A B : Nat) (g : Nat → Rat),
        finSum (A + (B + 1)) (fun j => if A ≤ j then g (j - A) else 0) =
        finSum (B + 1) g := by
      intro A B g; induction B with
      | zero =>
        have hpeel0 : ∀ C : Nat,
            finSum (C + 1) (fun j => if C ≤ j then g (j - C) else 0) = g 0 := by
          intro C; induction C with
          | zero => simp only [finSum_succ, finSum_zero, Nat.le_refl, ↓reduceIte, Nat.sub_self]; grind
          | succ C' _ =>
            rw [finSum_succ]
            have hz : finSum (C' + 1) (fun j => if C' + 1 ≤ j then g (j - (C' + 1)) else 0) =
                finSum (C' + 1) (fun _ => 0) :=
              finSum_congr (C' + 1) (fun j hj => by
                have hn : ¬ (C' + 1 ≤ j) := by omega
                simp only [hn, ↓reduceIte])
            rw [hz, finSum_const_zero]
            simp only [Nat.le_refl, ↓reduceIte, Nat.sub_self]; grind
        rw [hpeel0 A]; simp only [finSum_succ, finSum_zero]; grind
      | succ B' ihB =>
        have hidx : A + (B' + 1 + 1) = (A + (B' + 1)) + 1 := by omega
        rw [hidx, finSum_succ, ihB, finSum_succ]
        have hle : A ≤ A + (B' + 1) := by omega
        have hsub : A + (B' + 1) - A = B' + 1 := by omega
        simp [hle, hsub]
    have hlhs_trim :
        finSum (G.length + 1) (fun j => polyCoeff (polyHasse G k) j * ratPow x j) =
        finSum (L + 1) (fun i =>
          ((certBinom (i + k) k : Nat) : Rat) * polyCoeff G (i + k) * ratPow x i) := by
      have hlen_eq : G.length + 1 = (L + 1) + k := by omega
      rw [hlen_eq, hpeel L k _ (fun u _ => by
        rw [polyCoeff_polyHasse, polyCoeff_eq_zero_of_length_le G (by omega)]; grind)]
      refine finSum_congr (L + 1) ?_
      intro i _
      rw [polyCoeff_polyHasse]
    rw [hlhs_trim]
    have hlen_eq : G.length + 1 = k + (L + 1) := by omega
    rw [hlen_eq]
    have hcongr :
        finSum (k + (L + 1)) (fun j =>
          if k ≤ j then ((certBinom j k : Nat) : Rat) * polyCoeff G j * ratPow x (j - k) else 0) =
        finSum (k + (L + 1)) (fun j =>
          if k ≤ j then
            (fun i => ((certBinom (i + k) k : Nat) : Rat) * polyCoeff G (i + k) * ratPow x i) (j - k)
          else 0) := by
      refine finSum_congr (k + (L + 1)) ?_
      intro j _
      by_cases hkj : k ≤ j
      · have hs : (j - k) + k = j := by omega
        simp only [hkj, ↓reduceIte, hs]
      · simp only [hkj, ↓reduceIte]
    exact (hcongr.trans (hshift_sum k L (fun i =>
      ((certBinom (i + k) k : Nat) : Rat) * polyCoeff G (i + k) * ratPow x i))).symm



/-- Hasse evaluation of `polyHasse G k` at `(x, w)` equals `C(w + k, w) * hasseEval G x (w + k)`. -/
theorem hasseEval_polyHasse (G : List Rat) (k : Nat) (x : Rat) (w : Nat) :
    hasseEval (polyHasse G k) x w =
      ((certBinom (w + k) w : Nat) : Rat) * hasseEval G x (w + k) := by
  rw [← polyEval_polyHasse (polyHasse G k) x w]
  have hpeq := polyHasse_comp G w k
  have heval_congr : ∀ A B : List Rat, PolyEq A B → polyEval A x = polyEval B x := by
    intro A B hAB
    let D := Nat.max A.length B.length
    have hbA : PolyBoundedDeg A D := fun j hj =>
      polyCoeff_eq_zero_of_length_le A (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_of_lt hj))
    have hbB : PolyBoundedDeg B D := fun j hj =>
      polyCoeff_eq_zero_of_length_le B (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_of_lt hj))
    rw [polyEval_eq_finSum hbA x, polyEval_eq_finSum hbB x]
    exact finSum_congr (D + 1) (fun j _ => by rw [hAB j])
  rw [heval_congr _ _ hpeq, polyEval_scale, polyEval_polyHasse]

/-- **Hermite–Mahler Differential Sum Operator `hmDiffSum N G = ∑_{k=0}^N k! • D^{(k)} G`**. -/
def hmDiffSum : Nat → List Rat → List Rat
  | 0, G => polyScale ((factNat 0 : Nat) : Rat) (polyHasse G 0)
  | m + 1, G =>
    polyAdd (hmDiffSum m G) (polyScale ((factNat (m + 1) : Nat) : Rat) (polyHasse G (m + 1)))

/-- Degree preservation: `PolyBoundedDeg G N → PolyBoundedDeg (hmDiffSum M G) N`. -/
theorem polyBoundedDeg_hmDiffSum {G : List Rat} {N : Nat} (hbd : PolyBoundedDeg G N) :
    ∀ M : Nat, PolyBoundedDeg (hmDiffSum M G) N
  | 0 => by
    intro j hj
    unfold hmDiffSum
    rw [polyCoeff_scale, polyCoeff_polyHasse, hbd (j + 0) (by omega)]
    grind
  | m + 1 => by
    intro j hj
    unfold hmDiffSum
    rw [polyCoeff_add, polyBoundedDeg_hmDiffSum hbd m j hj,
        polyCoeff_scale, polyCoeff_polyHasse, hbd (j + (m + 1)) (by omega)]
    grind

/-- Exact evaluation formula for `hasseEval (hmDiffSum M G) x w`:
`w! * hasseEval (hmDiffSum M G) x w = ∑_{k=0}^M (w + k)! * hasseEval G x (w + k)`. -/
theorem factNat_mul_hasseEval_hmDiffSum (G : List Rat) (x : Rat) (w : Nat) :
    ∀ M : Nat,
      ((factNat w : Nat) : Rat) * hasseEval (hmDiffSum M G) x w =
        finSum (M + 1) (fun k =>
          ((factNat (w + k) : Nat) : Rat) * hasseEval G x (w + k))
  | 0 => by
    unfold hmDiffSum
    rw [hasseEval_scale, hasseEval_polyHasse]
    simp only [finSum_succ, finSum_zero, Nat.add_zero, factNat_zero_eq]
    have hb : certBinom w w = 1 := by
      have hbf := certBinom_mul_factNat w w (Nat.le_refl w)
      rw [Nat.sub_self, factNat_zero_eq, Nat.mul_one] at hbf
      exact Nat.eq_of_mul_eq_mul_right (hms_factNat_pos w) (by rw [hbf, Nat.one_mul])
    rw [hb]
    have h1 : ((1 : Nat) : Rat) = 1 := rfl; rw [h1]; grind
  | m + 1 => by
    unfold hmDiffSum
    rw [hasseEval_add, Rat.mul_add, factNat_mul_hasseEval_hmDiffSum G x w m, finSum_succ (m + 1),
        hasseEval_scale, hasseEval_polyHasse]
    have hbf := congrArg (fun n : Nat => (n : Rat))
      (certBinom_mul_factNat (w + (m + 1)) w (by omega))
    have hsub : w + (m + 1) - w = m + 1 := by omega
    rw [hsub, Rat.natCast_mul, Rat.natCast_mul] at hbf
    have hterm :
        ((factNat w : Nat) : Rat) *
          (((factNat (m + 1) : Nat) : Rat) *
            (((certBinom (w + (m + 1)) w : Nat) : Rat) * hasseEval G x (w + (m + 1)))) =
        ((factNat (w + (m + 1)) : Nat) : Rat) * hasseEval G x (w + (m + 1)) := by
      rw [← hbf]; grind
    rw [hterm]

/-- **Fundamental Hermite–Mahler Differential Equation (`hmDiffSum_hasse_ode`)**:
Whenever `PolyBoundedDeg G N`, `F = hmDiffSum N G` satisfies
`D^{(w)} F(x) - (w + 1) * D^{(w + 1)} F(x) = D^{(w)} G(x)` for **every** `x : Rat` and `w : Nat`! -/
theorem hmDiffSum_hasse_ode {G : List Rat} {N : Nat} (hbd : PolyBoundedDeg G N)
    (x : Rat) (w : Nat) :
    hasseEval (hmDiffSum N G) x w -
      ((w + 1 : Nat) : Rat) * hasseEval (hmDiffSum N G) x (w + 1) =
    hasseEval G x w := by
  have hfw_pos : (0 : Rat) < ((factNat w : Nat) : Rat) := rat_natCast_pos (hms_factNat_pos w)
  apply rat_eq_of_mul_eq_mul_left hfw_pos
  have hlhs :
      ((factNat w : Nat) : Rat) *
        (hasseEval (hmDiffSum N G) x w -
          ((w + 1 : Nat) : Rat) * hasseEval (hmDiffSum N G) x (w + 1)) =
      ((factNat w : Nat) : Rat) * hasseEval (hmDiffSum N G) x w -
        ((factNat (w + 1) : Nat) : Rat) * hasseEval (hmDiffSum N G) x (w + 1) := by
    rw [factNat_succ_eq, Rat.natCast_mul]
    grind
  rw [hlhs,
      factNat_mul_hasseEval_hmDiffSum G x w N,
      factNat_mul_hasseEval_hmDiffSum G x (w + 1) N,
      finSum_succ_left N, finSum_succ N]
  simp only [Nat.add_zero]
  have hmid_eq :
      finSum N (fun i => ((factNat (w + (i + 1)) : Nat) : Rat) * hasseEval G x (w + (i + 1))) =
      finSum N (fun k => ((factNat (w + 1 + k) : Nat) : Rat) * hasseEval G x (w + 1 + k)) := by
    refine finSum_congr N ?_
    intro k _
    have hidx : w + (k + 1) = w + 1 + k := by omega
    rw [hidx]
  rw [hmid_eq]
  have htop0 : hasseEval G x (w + 1 + N) = 0 := by
    rw [hasseEval_eq_binom_sum G N hbd x (w + 1 + N)]
    have hz : finSum (N + 1) (fun j =>
        if w + 1 + N ≤ j then
          ((certBinom j (w + 1 + N) : Nat) : Rat) * polyCoeff G j * ratPow x (j - (w + 1 + N))
        else 0) = finSum (N + 1) (fun _ => 0) :=
      finSum_congr (N + 1) (fun j hj => by have hn : ¬ (w + 1 + N ≤ j) := (by omega); simp only [hn, ↓reduceIte])
    rw [hz, finSum_const_zero]
  rw [htop0]
  grind

/-- Exact evaluation at `0`: `hasseEval P 0 w = polyCoeff P w`. -/
theorem hasseEval_at_zero (P : List Rat) (w : Nat) :
    hasseEval P 0 w = polyCoeff P w :=
  taylorShift_zero P w

/-- Exact zero-calculus power-series remainder identity for `F = hmDiffSum N G`:
whenever `PolyBoundedDeg G N` and `N < T`,
`F(0) * expPartial T x - F(x) = ∑_{s=0}^N s! * polyCoeff G s * (expPartial T x - expPartial s x)`. -/
theorem hmDiffSum_expPartial_error_eq {G : List Rat} {N T : Nat}
    (hbd : PolyBoundedDeg G N) (hNT : N < T) (x : Rat) :
    polyEval (hmDiffSum N G) 0 * expPartial T x - polyEval (hmDiffSum N G) x =
      finSum (N + 1) (fun s =>
        ((factNat s : Nat) : Rat) * polyCoeff G s * (expPartial T x - expPartial s x)) := by
  let F := hmDiffSum N G
  have hbdF : PolyBoundedDeg F N := polyBoundedDeg_hmDiffSum hbd N
  have hbdF_T : PolyBoundedDeg F T := fun j hj => hbdF j (by omega)
  let f : Nat → Rat := fun j => ((factNat j : Nat) : Rat) * polyCoeff F j
  let g : Nat → Rat := fun s => ((factNat s : Nat) : Rat) * polyCoeff G s
  have hf_rec : ∀ s : Nat, f s - f (s + 1) = g s := by
    intro s
    have hode := hmDiffSum_hasse_ode hbd 0 s
    rw [hasseEval_at_zero, hasseEval_at_zero, hasseEval_at_zero] at hode
    unfold f g F
    rw [factNat_succ_eq, Rat.natCast_mul, ← hode]
    grind
  have hf_tele : ∀ j : Nat, f 0 - f j = finSum j g := by
    intro j; induction j with
    | zero => simp only [finSum_zero]; grind
    | succ u ihu =>
      rw [finSum_succ, ← ihu, ← hf_rec u]
      grind
  have hF0 : polyEval F 0 = f 0 := by
    rw [← hasseEval_zero F 0, hasseEval_at_zero]
    unfold f; simp [factNat_zero_eq]
  change polyEval F 0 * expPartial T x - polyEval F x = _
  rw [hF0, polyEval_eq_finSum hbdF_T x]
  unfold expPartial
  rw [← finSum_const_mul, ← nbr_finSum_sub]
  have hterm_tele :
      finSum (T + 1) (fun j =>
        f 0 * (ratPow x j / ((factNat j : Nat) : Rat)) - polyCoeff F j * ratPow x j) =
      finSum (T + 1) (fun j =>
        finSum j g * (ratPow x j / ((factNat j : Nat) : Rat))) := by
    refine finSum_congr (T + 1) ?_
    intro j _
    rw [← hf_tele j]
    have hfj_pos : (0 : Rat) < ((factNat j : Nat) : Rat) := rat_natCast_pos (hms_factNat_pos j)
    have hc := Rat.mul_inv_cancel ((factNat j : Nat) : Rat) (rat_ne_zero_of_pos hfj_pos)
    unfold f
    simp only [Rat.div_def]
    symm
    calc ((((factNat 0 : Nat) : Rat) * polyCoeff F 0) -
            (((factNat j : Nat) : Rat) * polyCoeff F j)) *
          (ratPow x j * (((factNat j : Nat) : Rat))⁻¹)
        = (((factNat 0 : Nat) : Rat) * polyCoeff F 0) *
            (ratPow x j * (((factNat j : Nat) : Rat))⁻¹) -
          (polyCoeff F j * ratPow x j) *
            (((factNat j : Nat) : Rat) * (((factNat j : Nat) : Rat))⁻¹) := by grind
      _ = (((factNat 0 : Nat) : Rat) * polyCoeff F 0) *
            (ratPow x j * (((factNat j : Nat) : Rat))⁻¹) -
          polyCoeff F j * ratPow x j := by rw [hc]; grind
  rw [hterm_tele]
  -- Swap `∑_{j=0}^T (∑_{s < j} g s) * a_j = ∑_{s=0}^{T-1} g s * (expPartial T x - expPartial s x)`!
  let a : Nat → Rat := fun j => ratPow x j / ((factNat j : Nat) : Rat)
  have hswap_strict : ∀ M : Nat,
      finSum (M + 1) (fun j => finSum j g * a j) =
      finSum M (fun s => g s * (finSum (M + 1) a - finSum (s + 1) a)) := by
    intro M; induction M with
    | zero => simp only [finSum_succ, finSum_zero]; grind
    | succ U ihU =>
      rw [finSum_succ (U + 1), ihU]
      have hrhs_succ :
          finSum (U + 1) (fun s => g s * (finSum (U + 1 + 1) a - finSum (s + 1) a)) =
          finSum U (fun s => g s * ((finSum (U + 1) a + a (U + 1)) - finSum (s + 1) a)) +
            g U * ((finSum (U + 1) a + a (U + 1)) - finSum (U + 1) a) := rfl
      have hsplit_right :
          finSum U (fun s => g s * ((finSum (U + 1) a + a (U + 1)) - finSum (s + 1) a)) =
          finSum U (fun s => g s * (finSum (U + 1) a - finSum (s + 1) a)) +
            finSum U g * a (U + 1) := by
        rw [← finSum_mul_const, ← finSum_add]
        refine finSum_congr U ?_
        intro s _
        grind
      have hfg_succ : finSum (U + 1) g = finSum U g + g U := rfl
      rw [hrhs_succ, hsplit_right, hfg_succ]
      grind
  change finSum (T + 1) (fun j => finSum j g * a j) =
    finSum (N + 1) (fun s => g s * (finSum (T + 1) a - finSum (s + 1) a))
  have hT_decomp : T = (N + 1) + (T - (N + 1)) := by omega
  rw [hswap_strict T]
  conv => lhs; arg 1; rw [hT_decomp]
  -- Drop `s > N` where `g s = 0`!
  have hdrop : ∀ K : Nat,
      finSum ((N + 1) + K) (fun s => g s * (finSum (T + 1) a - finSum (s + 1) a)) =
      finSum (N + 1) (fun s => g s * (finSum (T + 1) a - finSum (s + 1) a)) := by
    intro K; induction K with
    | zero => rfl
    | succ K' ihK =>
      rw [Nat.add_succ, finSum_succ, ihK]
      have hgs0 : g ((N + 1) + K') = 0 := by
        unfold g
        rw [hbd ((N + 1) + K') (by omega)]
        grind
      rw [hgs0]
      grind
  exact hdrop (T - (N + 1))

/-- Factorial product inequality `factNat s * factNat u ≤ factNat (s + 1 + u)`. -/
theorem factNat_mul_le_factNat_add_succ (s : Nat) :
    ∀ u : Nat, factNat s * factNat u ≤ factNat (s + 1 + u)
  | 0 => by
    simp only [Nat.add_zero, factNat_zero_eq, Nat.mul_one, factNat_succ_eq]
    calc factNat s = 1 * factNat s := (Nat.one_mul _).symm
      _ ≤ (s + 1) * factNat s := Nat.mul_le_mul_right _ (Nat.succ_pos s)
  | v + 1 => by
    have ih := factNat_mul_le_factNat_add_succ s v
    have hidx : s + 1 + (v + 1) = (s + 1 + v) + 1 := by omega
    rw [hidx, factNat_succ_eq (s + 1 + v), factNat_succ_eq v]
    have hcomm : factNat s * ((v + 1) * factNat v) = (v + 1) * (factNat s * factNat v) := by
      rw [← Nat.mul_assoc, Nat.mul_comm (factNat s) (v + 1), Nat.mul_assoc]
    rw [hcomm]
    exact Nat.mul_le_mul (by omega) ih

/-- **Zero-Calculus Power-Series Remainder Upper Bound (`hmDiffSum_expPartial_remainder_bound`)**:
Whenever `PolyBoundedDeg G N`, `N < T`, and `∀ s < m, polyCoeff G s = 0`, `F = hmDiffSum N G`
satisfies:
`ratAbs (F(0) * expPartial T x - F(x)) ≤
  ratPow (1 + ratAbs x) (N + 1) * ((2 * R_x ^ R_x : Nat) : Rat) *
    finSum (N + 1) (fun s => if m ≤ s then ratAbs (polyCoeff G s) else 0)`,
where `R_x = 2 * expRadiusNat x` (completely independent of `T`!). -/
theorem hmDiffSum_expPartial_remainder_bound {G : List Rat} {m N T : Nat}
    (hbd : PolyBoundedDeg G N) (hNT : N < T)
    (hvan0 : ∀ s < m, polyCoeff G s = 0) (x : Rat) :
    let Rx : Nat := 2 * expRadiusNat x
    ratAbs (polyEval (hmDiffSum N G) 0 * expPartial T x - polyEval (hmDiffSum N G) x) ≤
      ratPow (1 + ratAbs x) (N + 1) * ((2 * (Rx ^ Rx) : Nat) : Rat) *
        finSum (N + 1) (fun s => if m ≤ s then ratAbs (polyCoeff G s) else 0) := by
  intro Rx
  rw [hmDiffSum_expPartial_error_eq hbd hNT x]
  have h1 := ratAbs_finSum_le (N + 1) (fun s =>
    ((factNat s : Nat) : Rat) * polyCoeff G s * (expPartial T x - expPartial s x))
  have hpt : ∀ s < N + 1,
      ratAbs (((factNat s : Nat) : Rat) * polyCoeff G s * (expPartial T x - expPartial s x)) ≤
      (ratPow (1 + ratAbs x) (N + 1) * ((2 * (Rx ^ Rx) : Nat) : Rat)) *
        (if m ≤ s then ratAbs (polyCoeff G s) else 0) := by
    intro s hs
    by_cases hms : m ≤ s
    · simp only [hms, ↓reduceIte]
      have hcomm : ((factNat s : Nat) : Rat) * polyCoeff G s * (expPartial T x - expPartial s x) =
          polyCoeff G s * (((factNat s : Nat) : Rat) * (expPartial T x - expPartial s x)) := by grind
      rw [hcomm, ratAbs_mul, Rat.mul_comm (ratAbs (polyCoeff G s))]
      refine rat_mul_le_mul_of_nonneg_right ?_ (ratAbs_nonneg (polyCoeff G s))
      -- Bound `|s! * (expPartial T x - expPartial s x)|`!
      let L : Nat := T - s
      have hT_eq : T = s + L := by omega
      rw [hT_eq, expPartial_add_sub x s L, ← finSum_const_mul]
      have ha1 := ratAbs_finSum_le L (fun u =>
        ((factNat s : Nat) : Rat) *
          (ratPow x (s + 1 + u) / ((factNat (s + 1 + u) : Nat) : Rat)))
      have ha2 :
          finSum L (fun u =>
            ratAbs (((factNat s : Nat) : Rat) *
              (ratPow x (s + 1 + u) / ((factNat (s + 1 + u) : Nat) : Rat)))) ≤
          finSum L (fun u =>
            ratPow (1 + ratAbs x) (N + 1) *
              (ratPow (ratAbs x) u / ((factNat u : Nat) : Rat))) := by
        refine finSum_le_finSum L ?_
        intro u _
        have habs_pow : ∀ k : Nat, ratAbs (ratPow x k) = ratPow (ratAbs x) k := by
          intro k; induction k with
          | zero => simp only [ratPow_zero]; unfold ratAbs; split <;> grind
          | succ v ihv => rw [ratPow_succ, ratPow_succ, ratAbs_mul, ihv]
        have hf_pos1 : (0 : Rat) < ((factNat (s + 1 + u) : Nat) : Rat) :=
          rat_natCast_pos (hms_factNat_pos _)
        have hf_pos2 : (0 : Rat) < ((factNat u : Nat) : Rat) :=
          rat_natCast_pos (hms_factNat_pos u)
        have hfs_nn : (0 : Rat) ≤ ((factNat s : Nat) : Rat) :=
          Rat.natCast_le_natCast.mpr (Nat.zero_le _)
        have hfi_nn : (0 : Rat) ≤ (((factNat (s + 1 + u) : Nat) : Rat))⁻¹ := by
          have := rat_inv_pos hf_pos1; grind
        rw [ratAbs_mul, ratAbs_of_nonneg hfs_nn,
            Rat.div_def, ratAbs_mul, habs_pow (s + 1 + u),
            ratAbs_of_nonneg hfi_nn,
            ratPow_add (ratAbs x) (s + 1) u]
        -- Compare `s! / (s + 1 + u)! ≤ 1 / u!` and `|x|^{s+1} ≤ (1 + |x|)^{N+1}`!
        have hfac_ratio :
            ((factNat s : Nat) : Rat) * (((factNat (s + 1 + u) : Nat) : Rat))⁻¹ ≤
              (((factNat u : Nat) : Rat))⁻¹ := by
          have hnat := factNat_mul_le_factNat_add_succ s u
          have hrat := Rat.natCast_le_natCast.mpr hnat
          rw [Rat.natCast_mul] at hrat
          have hm := rat_mul_le_mul_of_nonneg_right hrat
            (show (0 : Rat) ≤ (((factNat (s + 1 + u) : Nat) : Rat))⁻¹ *
                (((factNat u : Nat) : Rat))⁻¹ by
              have := rat_mul_pos (rat_inv_pos hf_pos1) (rat_inv_pos hf_pos2); grind)
          have hc1 := Rat.mul_inv_cancel ((factNat (s + 1 + u) : Nat) : Rat)
            (rat_ne_zero_of_pos hf_pos1)
          have hc2 := Rat.mul_inv_cancel ((factNat u : Nat) : Rat)
            (rat_ne_zero_of_pos hf_pos2)
          have hl : (((factNat s : Nat) : Rat) * ((factNat u : Nat) : Rat)) *
              ((((factNat (s + 1 + u) : Nat) : Rat))⁻¹ * (((factNat u : Nat) : Rat))⁻¹) =
              ((factNat s : Nat) : Rat) * (((factNat (s + 1 + u) : Nat) : Rat))⁻¹ := by
            calc (((factNat s : Nat) : Rat) * ((factNat u : Nat) : Rat)) *
                  ((((factNat (s + 1 + u) : Nat) : Rat))⁻¹ * (((factNat u : Nat) : Rat))⁻¹)
                = (((factNat s : Nat) : Rat) * (((factNat (s + 1 + u) : Nat) : Rat))⁻¹) *
                    (((factNat u : Nat) : Rat) * (((factNat u : Nat) : Rat))⁻¹) := by grind
              _ = ((factNat s : Nat) : Rat) * (((factNat (s + 1 + u) : Nat) : Rat))⁻¹ := by
                  rw [hc2]; grind
          have hr : ((factNat (s + 1 + u) : Nat) : Rat) *
              ((((factNat (s + 1 + u) : Nat) : Rat))⁻¹ * (((factNat u : Nat) : Rat))⁻¹) =
              (((factNat u : Nat) : Rat))⁻¹ := by
            calc ((factNat (s + 1 + u) : Nat) : Rat) *
                  ((((factNat (s + 1 + u) : Nat) : Rat))⁻¹ * (((factNat u : Nat) : Rat))⁻¹)
                = (((factNat (s + 1 + u) : Nat) : Rat) * (((factNat (s + 1 + u) : Nat) : Rat))⁻¹) *
                    (((factNat u : Nat) : Rat))⁻¹ := by grind
              _ = (((factNat u : Nat) : Rat))⁻¹ := by rw [hc1]; grind
          rw [hl, hr] at hm
          exact hm
        have hpow_le1 : ratPow (ratAbs x) (s + 1) ≤ ratPow (1 + ratAbs x) (s + 1) :=
          ratPow_mono (ratAbs_nonneg x) (by grind) (s + 1)
        have hpow_le2 : ratPow (1 + ratAbs x) (s + 1) ≤ ratPow (1 + ratAbs x) (N + 1) := by
          have h1x_ge1 : (1 : Rat) ≤ 1 + ratAbs x := by have := ratAbs_nonneg x; grind
          have hexp_mono : ∀ a b : Nat, a ≤ b → ratPow (1 + ratAbs x) a ≤ ratPow (1 + ratAbs x) b := by
            intro a b hab
            have hd : b = a + (b - a) := by omega
            rw [hd, ratPow_add]
            have hge1 : ∀ k : Nat, (1 : Rat) ≤ ratPow (1 + ratAbs x) k := by
              intro k; induction k with
              | zero => simp [ratPow_zero]
              | succ r ihr =>
                rw [ratPow_succ]
                have hm := rat_mul_le_mul ihr h1x_ge1 (by decide) (by grind)
                grind
            have h1x_nn : (0 : Rat) ≤ 1 + ratAbs x := by have := ratAbs_nonneg x; grind
            have hm_step := Rat.mul_le_mul_of_nonneg_left (hge1 (b - a)) (ratPow_nonneg h1x_nn a)
            calc ratPow (1 + ratAbs x) a = ratPow (1 + ratAbs x) a * 1 := by grind
              _ ≤ ratPow (1 + ratAbs x) a * ratPow (1 + ratAbs x) (b - a) := hm_step
          exact hexp_mono (s + 1) (N + 1) (by omega)
        have hpow_le := Rat.le_trans hpow_le1 hpow_le2
        have hmul1 := rat_mul_le_mul hpow_le hfac_ratio
          (ratPow_nonneg (ratAbs_nonneg x) (s + 1))
          (by have := rat_inv_pos hf_pos2; grind)
        have hmul2 := Rat.mul_le_mul_of_nonneg_left hmul1 (ratPow_nonneg (ratAbs_nonneg x) u)
        rw [Rat.div_def]
        calc ((factNat s : Nat) : Rat) *
              ((ratPow (ratAbs x) (s + 1) * ratPow (ratAbs x) u) *
                (((factNat (s + 1 + u) : Nat) : Rat))⁻¹)
            = ratPow (ratAbs x) u *
                (ratPow (ratAbs x) (s + 1) *
                  (((factNat s : Nat) : Rat) * (((factNat (s + 1 + u) : Nat) : Rat))⁻¹)) := by grind
          _ ≤ ratPow (ratAbs x) u *
                (ratPow (1 + ratAbs x) (N + 1) * (((factNat u : Nat) : Rat))⁻¹) := hmul2
          _ = ratPow (1 + ratAbs x) (N + 1) *
                (ratPow (ratAbs x) u * (((factNat u : Nat) : Rat))⁻¹) := by grind
      rw [finSum_const_mul] at ha2
      -- Note `∑_{u < L} |x|^u / u! ≤ expPartial L |x| ≤ 2 * Rx^Rx`!
      have hsum_le_exp :
          finSum L (fun u => ratPow (ratAbs x) u / ((factNat u : Nat) : Rat)) ≤
            ((2 * (Rx ^ Rx) : Nat) : Rat) := by
        have hle_expL :
            finSum L (fun u => ratPow (ratAbs x) u / ((factNat u : Nat) : Rat)) ≤
            expPartial L (ratAbs x) := by
          unfold expPartial
          rw [finSum_succ L]
          have hlast_nn : (0 : Rat) ≤ ratPow (ratAbs x) L / ((factNat L : Nat) : Rat) := by
            rw [Rat.div_def]
            exact Rat.mul_nonneg (ratPow_nonneg (ratAbs_nonneg x) L)
              (by have := rat_inv_pos (rat_natCast_pos (hms_factNat_pos L)); grind)
          grind
        have hub := expPartial_abs_uniform_bound x L
        dsimp only at hub
        exact Rat.le_trans hle_expL hub
      have h1x_nn : (0 : Rat) ≤ 1 + ratAbs x := by have := ratAbs_nonneg x; grind
      have ha3 := Rat.mul_le_mul_of_nonneg_left hsum_le_exp (ratPow_nonneg h1x_nn (N + 1))
      exact Rat.le_trans ha1 (Rat.le_trans ha2 ha3)
    · simp only [hms, ↓reduceIte]
      have hz : polyCoeff G s = 0 := hvan0 s (by omega)
      rw [hz]
      have hmul0 : ((factNat s : Nat) : Rat) * 0 * (expPartial T x - expPartial s x) = 0 := by
        generalize ((factNat s : Nat) : Rat) = Fs; grind
      rw [hmul0]
      have ha0 : ratAbs 0 = 0 := by unfold ratAbs; split <;> grind
      rw [ha0]; grind
  have h2 := finSum_le_finSum (N + 1) hpt
  rw [finSum_const_mul] at h2
  exact Rat.le_trans h1 h2

/-! ### 3. Singular-Matrix Kernel Extraction & Hermite–Mahler Simultaneous Padé Determinant -/

/-- Adding `s` times row `0` to row `r + 1` leaves `ratDet (m + 2)` invariant. -/
theorem ratDet_addRow0Mul (m r : Nat) (hr : r < m + 1) (s : Rat) (B : Nat → Nat → Rat) :
    ratDet (m + 2) (fun i j => if i == r + 1 then B (r + 1) j + s * B 0 j else B i j) =
      ratDet (m + 2) B := by
  let B' : Nat → Nat → Rat := fun i j => if i == r + 1 then B (r + 1) j + s * B 0 j else B i j
  let B₀ : Nat → Nat → Rat := fun i j => if i == r + 1 then B 0 j else B i j
  have hexp' := ratDet_expandRow (m + 1) (r + 1) (Nat.succ_lt_succ hr) B'
  have hexp := ratDet_expandRow (m + 1) (r + 1) (Nat.succ_lt_succ hr) B
  have hexp₀ := ratDet_expandRow (m + 1) (r + 1) (Nat.succ_lt_succ hr) B₀
  have hsub' : ∀ c : Nat, ratSubMatrix B' (r + 1) c = ratSubMatrix B (r + 1) c := by
    intro c; funext i j
    unfold ratSubMatrix B' skipIdx
    have hne : ((if i < r + 1 then i else i + 1) == r + 1) = false := by
      cases h : ((if i < r + 1 then i else i + 1) == r + 1)
      · rfl
      · have he := eq_of_beq h; split at he <;> omega
    rw [hne]; rfl
  have hsub₀ : ∀ c : Nat, ratSubMatrix B₀ (r + 1) c = ratSubMatrix B (r + 1) c := by
    intro c; funext i j
    unfold ratSubMatrix B₀ skipIdx
    have hne : ((if i < r + 1 then i else i + 1) == r + 1) = false := by
      cases h : ((if i < r + 1 then i else i + 1) == r + 1)
      · rfl
      · have he := eq_of_beq h; split at he <;> omega
    rw [hne]; rfl
  have hdet₀ : ratDet (m + 2) B₀ = 0 := by
    refine ratDet_zero_of_eq_rows (m + 2) r 0 B₀ (by omega) ?_
    intro j _
    unfold B₀
    have h0 : (0 == r + 1) = false := rfl
    have hr1 : (0 + r + 1 == r + 1) = true := by simp
    rw [h0, hr1]; simp
  have hlin :
      ratDet (m + 2) B' = ratDet (m + 2) B + s * ratDet (m + 2) B₀ := by
    rw [hexp', hexp, hexp₀, ← finSum_const_mul, ← finSum_add]
    refine finSum_congr (m + 2) ?_
    intro c _
    rw [hsub' c, hsub₀ c]
    have hr' : B' (r + 1) c = B (r + 1) c + s * B 0 c := by unfold B'; simp
    have hr₀ : B₀ (r + 1) c = B 0 c := by unfold B₀; simp
    rw [hr', hr₀]
    grind
  rw [hdet₀] at hlin
  change ratDet (m + 2) B' = ratDet (m + 2) B
  grind

/-- Eliminate column `0` in rows `1 .. k` (`k ≤ m + 1`) using pivot `B 0 0`. -/
def elimCol0UpTo (B : Nat → Nat → Rat) : Nat → Nat → Nat → Rat
  | 0 => B
  | k + 1 =>
    let prev := elimCol0UpTo B k
    fun i j => if i == k + 1 then prev (k + 1) j + (-(B (k + 1) 0 / B 0 0)) * prev 0 j else prev i j

/-- Properties of `elimCol0UpTo`: preserves `ratDet (m + 2)`, row `0`, rows `> k`, and zeros `(r + 1, 0)` for `r < k`. -/
theorem elimCol0UpTo_spec (m : Nat) (B : Nat → Nat → Rat) (hpiv : B 0 0 ≠ 0) :
    ∀ k : Nat, k ≤ m + 1 →
      ratDet (m + 2) (elimCol0UpTo B k) = ratDet (m + 2) B ∧
      (∀ j, elimCol0UpTo B k 0 j = B 0 j) ∧
      (∀ i, k < i → ∀ j, elimCol0UpTo B k i j = B i j) ∧
      (∀ r < k, elimCol0UpTo B k (r + 1) 0 = 0) ∧
      (∀ r < m + 1, ∀ j,
        elimCol0UpTo B (m + 1) (r + 1) j = B (r + 1) j - (B (r + 1) 0 / B 0 0) * B 0 j) := by
  have hcore : ∀ k : Nat, k ≤ m + 1 →
      ratDet (m + 2) (elimCol0UpTo B k) = ratDet (m + 2) B ∧
      (∀ j, elimCol0UpTo B k 0 j = B 0 j) ∧
      (∀ i, k < i → ∀ j, elimCol0UpTo B k i j = B i j) ∧
      (∀ r < m + 1, r < k → ∀ j,
        elimCol0UpTo B k (r + 1) j = B (r + 1) j - (B (r + 1) 0 / B 0 0) * B 0 j) := by
    intro k hk; induction k with
    | zero =>
      refine ⟨rfl, fun _ => rfl, fun _ _ _ => rfl, fun _ _ hr _ => by omega⟩
    | succ u ihu =>
      rcases ihu (by omega) with ⟨hdet, hrow0, hgt, hdone⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · unfold elimCol0UpTo
        dsimp only
        rw [ratDet_addRow0Mul m u (by omega) (-(B (u + 1) 0 / B 0 0)) (elimCol0UpTo B u), hdet]
      · intro j; unfold elimCol0UpTo; dsimp only
        have hb : (0 == u + 1) = false := rfl
        rw [hb]; exact hrow0 j
      · intro i hi j; unfold elimCol0UpTo; dsimp only
        have hb : (i == u + 1) = false := by
          cases h : (i == u + 1)
          · rfl
          · have := eq_of_beq h; omega
        rw [hb]; exact hgt i (by omega) j
      · intro r hr hru j; unfold elimCol0UpTo; dsimp only
        by_cases heq : r = u
        · subst heq
          simp only [beq_self_eq_true, ↓reduceIte, hgt (r + 1) (Nat.lt_succ_self r) j, hrow0 j]
          grind
        · have hb : (r + 1 == u + 1) = false := by
            cases h : (r + 1 == u + 1)
            · rfl
            · have := eq_of_beq h; omega
          rw [hb]; exact hdone r hr (by omega) j
  intro k hk
  rcases hcore k hk with ⟨hd, hr0, hgt, hdone_k⟩
  rcases hcore (m + 1) (Nat.le_refl _) with ⟨_, _, _, hdone_full⟩
  refine ⟨hd, hr0, hgt, ?_, fun r hr j => hdone_full r hr hr j⟩
  intro r hrk
  rw [hdone_k r (by omega) hrk 0]
  rw [Rat.div_def]
  have hc := Rat.inv_mul_cancel (B 0 0) hpiv
  calc B (r + 1) 0 - (B (r + 1) 0 * (B 0 0)⁻¹) * B 0 0
      = B (r + 1) 0 - B (r + 1) 0 * ((B 0 0)⁻¹ * B 0 0) := by grind
    _ = 0 := by rw [hc]; grind

/-- **Singular Rational Matrix Kernel Existence (`exists_kernel_of_ratDet_eq_zero`)**:
Every singular `(n + 1) × (n + 1)` rational matrix `B` (`ratDet (n + 1) B = 0`) admits a non-zero
homogeneous kernel vector `v : Nat → Rat` (`∃ j < n + 1, v j ≠ 0` and `B v = 0`). -/
theorem exists_kernel_of_ratDet_eq_zero :
    ∀ (n : Nat) (B : Nat → Nat → Rat),
      ratDet (n + 1) B = 0 →
      ∃ v : Nat → Rat,
        (∃ j < n + 1, v j ≠ 0) ∧
        ∀ i < n + 1, finSum (n + 1) (fun j => B i j * v j) = 0
  | 0, B, hdet => by
    have h00 : B 0 0 = 0 := by
      change finSum 1 (fun c => ratAltSign c * B 0 c * ratDet 0 (ratSubMatrix B 0 c)) = 0 at hdet
      simp only [finSum_succ, finSum_zero, ratDet] at hdet
      have ha0 : ratAltSign 0 = 1 := rfl
      rw [ha0] at hdet; grind
    refine ⟨fun _ => 1, ⟨0, Nat.zero_lt_one, by decide⟩, ?_⟩
    intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    simp only [finSum_succ, finSum_zero, h00]
    grind
  | m + 1, B, hdet => by
    by_cases hall0 : ∀ i < m + 2, B i 0 = 0
    · refine ⟨fun j => if j == 0 then 1 else 0, ⟨0, by omega, by decide⟩, ?_⟩
      intro i hi
      rw [finSum_succ_left (m + 1)]
      have h0 : B i 0 = 0 := hall0 i hi
      have hrest : finSum (m + 1) (fun k => B i (k + 1) * (if k + 1 == 0 then 1 else 0)) =
          finSum (m + 1) (fun _ => 0) :=
        finSum_congr (m + 1) (fun k _ => by have hb : (k + 1 == 0) = false := rfl; rw [hb]; grind)
      rw [h0, hrest, finSum_const_zero]; grind
    · have hex : ∃ r₀ < m + 2, B r₀ 0 ≠ 0 := by
        apply Classical.byContradiction
        intro hno
        exact hall0 (fun i hi => Classical.byContradiction (fun hne => hno ⟨i, hi, hne⟩))
      rcases hex with ⟨r₀, hr₀, hpiv0⟩
      let B₁ := ratMoveRowToTop B r₀
      have hB₁_det : ratDet (m + 2) B₁ = 0 := by
        unfold B₁
        rw [ratDet_moveRowToTop (m + 1) r₀ hr₀ B, hdet]; grind
      have hpiv₁ : B₁ 0 0 ≠ 0 := hpiv0
      let E := elimCol0UpTo B₁ (m + 1)
      rcases elimCol0UpTo_spec m B₁ hpiv₁ (m + 1) (Nat.le_refl _) with
        ⟨hE_det, hE_row0, _, hE_col0, hE_rows⟩
      rw [hB₁_det] at hE_det
      -- Expand `ratDet (m + 2) E` down column `0` via `ratDet_transpose`!
      have hexp_col0 : ratDet (m + 2) E = B₁ 0 0 * ratDet (m + 1) (ratSubMatrix E 0 0) := by
        rw [← ratDet_transpose (m + 2) E]
        change finSum (m + 2) (fun r =>
          ratAltSign r * (ratTranspose E) 0 r * ratDet (m + 1) (ratSubMatrix (ratTranspose E) 0 r)) = _
        rw [finSum_succ_left (m + 1)]
        have ha0 : ratAltSign 0 = 1 := rfl
        have he00 : (ratTranspose E) 0 0 = B₁ 0 0 := hE_row0 0
        have hsub00 : ratSubMatrix (ratTranspose E) 0 0 = ratTranspose (ratSubMatrix E 0 0) := rfl
        rw [ha0, he00, hsub00, ratDet_transpose (m + 1) (ratSubMatrix E 0 0)]
        have htail0 : finSum (m + 1) (fun r =>
            ratAltSign (r + 1) * (ratTranspose E) 0 (r + 1) *
              ratDet (m + 1) (ratSubMatrix (ratTranspose E) 0 (r + 1))) =
            finSum (m + 1) (fun _ => 0) := by
          refine finSum_congr (m + 1) ?_
          intro r hr
          have hz : (ratTranspose E) 0 (r + 1) = 0 := hE_col0 r hr
          rw [hz]; grind
        rw [htail0, finSum_const_zero]; grind
      rw [hE_det] at hexp_col0
      have hminor_det0 : ratDet (m + 1) (ratSubMatrix E 0 0) = 0 := by
        have hc := Rat.inv_mul_cancel (B₁ 0 0) hpiv₁
        calc ratDet (m + 1) (ratSubMatrix E 0 0)
            = ((B₁ 0 0)⁻¹ * B₁ 0 0) * ratDet (m + 1) (ratSubMatrix E 0 0) := by rw [hc]; grind
          _ = (B₁ 0 0)⁻¹ * (B₁ 0 0 * ratDet (m + 1) (ratSubMatrix E 0 0)) := by grind
          _ = 0 := by rw [← hexp_col0]; grind
      rcases exists_kernel_of_ratDet_eq_zero m (ratSubMatrix E 0 0) hminor_det0 with
        ⟨w, ⟨j₀, hj₀, hw_nz⟩, hw_ker⟩
      let v0 : Rat := -(finSum (m + 1) (fun j => B₁ 0 (j + 1) * w j)) / B₁ 0 0
      let v : Nat → Rat := fun j => match j with | 0 => v0 | k + 1 => w k
      refine ⟨v, ⟨j₀ + 1, Nat.succ_lt_succ hj₀, hw_nz⟩, ?_⟩
      -- Show `B₁ v = 0` on all rows `0 .. m + 1`, then deduce `B v = 0`!
      have hB₁_row0 : finSum (m + 2) (fun j => B₁ 0 j * v j) = 0 := by
        rw [finSum_succ_left (m + 1)]
        change B₁ 0 0 * v0 + finSum (m + 1) (fun j => B₁ 0 (j + 1) * w j) = 0
        unfold v0
        rw [Rat.div_def]
        have hc := Rat.mul_inv_cancel (B₁ 0 0) hpiv₁
        calc B₁ 0 0 * (-(finSum (m + 1) (fun j => B₁ 0 (j + 1) * w j)) * (B₁ 0 0)⁻¹) +
              finSum (m + 1) (fun j => B₁ 0 (j + 1) * w j)
            = -(finSum (m + 1) (fun j => B₁ 0 (j + 1) * w j)) * (B₁ 0 0 * (B₁ 0 0)⁻¹) +
              finSum (m + 1) (fun j => B₁ 0 (j + 1) * w j) := by grind
          _ = 0 := by rw [hc]; grind
      have hB₁_all : ∀ k < m + 2, finSum (m + 2) (fun j => B₁ k j * v j) = 0 := by
        intro k hk
        cases k with
        | zero => exact hB₁_row0
        | succ r =>
          have hr_lt : r < m + 1 := by omega
          have hEr0 : finSum (m + 2) (fun j => E (r + 1) j * v j) = 0 := by
            rw [finSum_succ_left (m + 1)]; unfold E; rw [hE_col0 r hr_lt]
            have hsub_eq : finSum (m + 1) (fun j => E (r + 1) (j + 1) * v (j + 1)) =
                finSum (m + 1) (fun j => (ratSubMatrix E 0 0) r j * w j) :=
              finSum_congr (m + 1) (fun _ _ => rfl)
            rw [hsub_eq, hw_ker r hr_lt]; grind
          have hrel :
              finSum (m + 2) (fun j => E (r + 1) j * v j) =
              finSum (m + 2) (fun j => B₁ (r + 1) j * v j) -
                (B₁ (r + 1) 0 / B₁ 0 0) * finSum (m + 2) (fun j => B₁ 0 j * v j) := by
            rw [← finSum_const_mul, ← nbr_finSum_sub]
            refine finSum_congr (m + 2) ?_
            intro j _
            unfold E; rw [hE_rows r hr_lt j]; grind
          rw [hEr0, hB₁_row0] at hrel
          grind
      -- Map rows of `B` back from rows of `B₁ = ratMoveRowToTop B r₀`!
      intro i hi
      by_cases hir : i = r₀
      · subst hir
        exact hB₁_all 0 (by omega)
      · by_cases hilt : i < r₀
        · have hrow : B i = B₁ (i + 1) := by
            funext j; unfold B₁ ratMoveRowToTop skipIdx; simp [hilt]
          rw [hrow]; exact hB₁_all (i + 1) (by omega)
        · have higt : r₀ < i := by omega
          have hrow : B i = B₁ i := by
            cases i with
            | zero => omega
            | succ u =>
              funext j; unfold B₁ ratMoveRowToTop skipIdx
              have hn : ¬ (u < r₀) := by omega
              simp [hn]
          rw [hrow]; exact hB₁_all i hi

/-- Coefficient `j` of an integer polynomial `Q : List Int`. -/
def hms_intPolyCoeff : List Int → Nat → Int
  | [], _ => 0
  | c :: _, 0 => c
  | _ :: cs, j + 1 => hms_intPolyCoeff cs j

/-- `(hms_intPolyCoeff Q j : Rat) = polyCoeff (intPolyToRat Q) j`. -/
theorem hms_hms_intPolyCoeff_cast_eq :
    ∀ (Q : List Int) (j : Nat), (hms_intPolyCoeff Q j : Rat) = polyCoeff (intPolyToRat Q) j
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: cs, j + 1 => hms_hms_intPolyCoeff_cast_eq cs j

/-- Pointwise addition of integer polynomials. -/
def hms_intPolyAdd : List Int → List Int → List Int
  | [], B => B
  | A, [] => A
  | a :: as, b :: bs => (a + b) :: hms_intPolyAdd as bs

/-- Scalar multiplication of an integer polynomial. -/
def hms_intPolyScale (c : Int) (A : List Int) : List Int :=
  A.map (fun x => c * x)

/-- Convolution product of integer polynomials. -/
def hms_intPolyMul : List Int → List Int → List Int
  | [], _ => []
  | a :: as, B => hms_intPolyAdd (hms_intPolyScale a B) (0 :: hms_intPolyMul as B)

/-- Power `A ^ e` of an integer polynomial. -/
def hms_intPolyPow : List Int → Nat → List Int
  | _, 0 => [1]
  | A, e + 1 => hms_intPolyMul A (hms_intPolyPow A e)

/-- `L¹` coefficient norm `∑_{c ∈ A} |c|` of `A : List Int`. -/
def hms_intPolyL1 : List Int → Nat
  | [] => 0
  | c :: cs => c.natAbs + hms_intPolyL1 cs

/-- `intPolyToRat` commutes with `hms_intPolyAdd`, `hms_intPolyScale`, `hms_intPolyMul`, and `hms_intPolyPow`. -/
theorem hms_intPolyToRat_add :
    ∀ A B : List Int, intPolyToRat (hms_intPolyAdd A B) = polyAdd (intPolyToRat A) (intPolyToRat B)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | a :: as, b :: bs => by
    dsimp only [hms_intPolyAdd, intPolyToRat, polyAdd]
    rw [Rat.intCast_add, hms_intPolyToRat_add as bs]

/-- `intPolyToRat` commutes with `hms_intPolyScale`. -/
theorem hms_intPolyToRat_scale (c : Int) :
    ∀ A : List Int, intPolyToRat (hms_intPolyScale c A) = polyScale (c : Rat) (intPolyToRat A)
  | [] => rfl
  | a :: as => by
    change (((c * a : Int) : Rat) :: intPolyToRat (hms_intPolyScale c as)) =
      ((c : Rat) * (a : Rat)) :: polyScale (c : Rat) (intPolyToRat as)
    rw [Rat.intCast_mul, hms_intPolyToRat_scale c as]

/-- `intPolyToRat` commutes with `hms_intPolyMul`. -/
theorem hms_intPolyToRat_mul :
    ∀ A B : List Int, intPolyToRat (hms_intPolyMul A B) = polyMul (intPolyToRat A) (intPolyToRat B)
  | [], _ => rfl
  | a :: as, B => by
    change intPolyToRat (hms_intPolyAdd (hms_intPolyScale a B) (0 :: hms_intPolyMul as B)) =
      polyAdd (polyScale (a : Rat) (intPolyToRat B)) ((0 : Rat) :: polyMul (intPolyToRat as) (intPolyToRat B))
    rw [hms_intPolyToRat_add, hms_intPolyToRat_scale]
    change polyAdd (polyScale (a : Rat) (intPolyToRat B)) ((0 : Rat) :: intPolyToRat (hms_intPolyMul as B)) =
      polyAdd (polyScale (a : Rat) (intPolyToRat B)) ((0 : Rat) :: polyMul (intPolyToRat as) (intPolyToRat B))
    rw [hms_intPolyToRat_mul as B]

/-- `intPolyToRat` commutes with `hms_intPolyPow`. -/
theorem hms_intPolyToRat_pow (A : List Int) :
    ∀ e : Nat, intPolyToRat (hms_intPolyPow A e) = polyPow (intPolyToRat A) e
  | 0 => rfl
  | k + 1 => by
    dsimp only [hms_intPolyPow, polyPow]
    rw [hms_intPolyToRat_mul, hms_intPolyToRat_pow A k]

/-- Triangle inequality for `hms_intPolyL1 (hms_intPolyAdd A B)`. -/
theorem hms_hms_intPolyL1_add :
    ∀ A B : List Int, hms_intPolyL1 (hms_intPolyAdd A B) ≤ hms_intPolyL1 A + hms_intPolyL1 B
  | [], _ => by dsimp [hms_intPolyAdd, hms_intPolyL1]; omega
  | _ :: _, [] => by dsimp [hms_intPolyAdd, hms_intPolyL1]; omega
  | a :: as, b :: bs => by
    dsimp only [hms_intPolyAdd, hms_intPolyL1]
    have ht := Int.natAbs_add_le a b
    have ih := hms_hms_intPolyL1_add as bs
    omega

/-- Multiplicativity of `hms_intPolyL1` under `hms_intPolyScale`. -/
theorem hms_hms_intPolyL1_scale (c : Int) :
    ∀ A : List Int, hms_intPolyL1 (hms_intPolyScale c A) = c.natAbs * hms_intPolyL1 A
  | [] => by simp [hms_intPolyScale, hms_intPolyL1]
  | a :: as => by
    change (c * a).natAbs + hms_intPolyL1 (hms_intPolyScale c as) =
      c.natAbs * (a.natAbs + hms_intPolyL1 as)
    rw [Int.natAbs_mul, hms_hms_intPolyL1_scale c as, Nat.mul_add]

/-- Submultiplicativity of `hms_intPolyL1` under `hms_intPolyMul`. -/
theorem hms_hms_intPolyL1_mul :
    ∀ A B : List Int, hms_intPolyL1 (hms_intPolyMul A B) ≤ hms_intPolyL1 A * hms_intPolyL1 B
  | [], _ => by simp [hms_intPolyMul, hms_intPolyL1]
  | a :: as, B => by
    change hms_intPolyL1 (hms_intPolyAdd (hms_intPolyScale a B) (0 :: hms_intPolyMul as B)) ≤
      (a.natAbs + hms_intPolyL1 as) * hms_intPolyL1 B
    rw [Nat.add_mul]
    have h1 := hms_hms_intPolyL1_add (hms_intPolyScale a B) (0 :: hms_intPolyMul as B)
    have h2 : hms_intPolyL1 (0 :: hms_intPolyMul as B) = hms_intPolyL1 (hms_intPolyMul as B) :=
      Nat.zero_add _
    rw [hms_hms_intPolyL1_scale, h2] at h1
    exact Nat.le_trans h1 (Nat.add_le_add_left (hms_hms_intPolyL1_mul as B) _)

/-- Power bound `hms_intPolyL1 (hms_intPolyPow A e) ≤ (hms_intPolyL1 A) ^ e`. -/
theorem hms_hms_intPolyL1_pow (A : List Int) :
    ∀ e : Nat, hms_intPolyL1 (hms_intPolyPow A e) ≤ (hms_intPolyL1 A) ^ e
  | 0 => by simp [hms_intPolyPow, hms_intPolyL1]
  | k + 1 => by
    dsimp only [hms_intPolyPow]
    have h1 := hms_hms_intPolyL1_mul A (hms_intPolyPow A k)
    have ih := hms_hms_intPolyL1_pow A k
    rw [Nat.pow_succ, Nat.mul_comm ((hms_intPolyL1 A) ^ k)]
    exact Nat.le_trans h1 (Nat.mul_le_mul_left _ ih)

/-- Sum of `|polyCoeff (intPolyToRat Q) s|` up to `N` is bounded by `((hms_intPolyL1 Q : Nat) : Rat)`. -/
theorem finSum_abs_polyCoeff_le_hms_intPolyL1 :
    ∀ (Q : List Int) (N : Nat),
      finSum (N + 1) (fun s => ratAbs (polyCoeff (intPolyToRat Q) s)) ≤
        ((hms_intPolyL1 Q : Nat) : Rat)
  | [], N => by
    have hz : finSum (N + 1) (fun s => ratAbs (polyCoeff ([] : List Rat) s)) =
        finSum (N + 1) (fun _ => 0) :=
      finSum_congr (N + 1) (fun _ _ => by simp only [polyCoeff_nil]; unfold ratAbs; split <;> grind)
    change finSum (N + 1) (fun s => ratAbs (polyCoeff ([] : List Rat) s)) ≤ ((0 : Nat) : Rat)
    rw [hz, finSum_const_zero]
    rfl
  | c :: cs, 0 => by
    simp only [finSum_succ, finSum_zero, intPolyToRat, polyCoeff_cons_zero,
               ratAbs_intCast, hms_intPolyL1, Rat.natCast_add]
    have hnn : (0 : Rat) ≤ ((hms_intPolyL1 cs : Nat) : Rat) :=
      Rat.natCast_le_natCast.mpr (Nat.zero_le _)
    grind
  | c :: cs, M + 1 => by
    rw [finSum_succ_left (M + 1)]
    dsimp only [intPolyToRat, polyCoeff_cons_zero, polyCoeff_cons_succ, hms_intPolyL1]
    rw [ratAbs_intCast, Rat.natCast_add]
    have ih := finSum_abs_polyCoeff_le_hms_intPolyL1 cs M
    grind

/-- Degree additivity of `PolyBoundedDeg` across `polyMul`. -/
theorem polyBoundedDeg_mul {P Q : List Rat} {d₁ d₂ : Nat}
    (hP : PolyBoundedDeg P d₁) (hQ : PolyBoundedDeg Q d₂) :
    PolyBoundedDeg (polyMul P Q) (d₁ + d₂) := by
  intro k hk
  rw [polyCoeff_mul]
  have hz : finSum (k + 1) (fun i => polyCoeff P i * polyCoeff Q (k - i)) =
      finSum (k + 1) (fun _ => 0) := by
    refine finSum_congr (k + 1) ?_
    intro i _
    by_cases hi : d₁ < i
    · rw [hP i hi]; grind
    · rw [hQ (k - i) (by omega)]; grind
  rw [hz, finSum_const_zero]

/-- Degree bound for `polyPow P e` when `PolyBoundedDeg P 1`. -/
theorem polyBoundedDeg_pow_linear {P : List Rat} (hP : PolyBoundedDeg P 1) :
    ∀ e : Nat, PolyBoundedDeg (polyPow P e) e
  | 0 => by
    intro k hk; rw [polyPow_zero]
    cases k with | zero => omega | succ u => simp [polyCoeff]
  | k + 1 => by
    rw [polyPow_succ, Nat.add_comm k 1]
    exact polyBoundedDeg_mul hP (polyBoundedDeg_pow_linear hP k)

/-- Integer linear factor `(d_r t - l u_r)` represented as `[-((l : Int) * u_r), (d_r : Int)]`. -/
def hmIntLinear (l : Nat) (u_r : Int) (d_r : Nat) : List Int :=
  [-((l : Int) * u_r), (d_r : Int)]

/-- Partial product `∏_{l=0}^k (d_r t - l u_r)^{if l == i then m else m + 1}` in `ℤ[t]`. -/
def hmIntPolyAux (m i : Nat) (u_r : Int) (d_r : Nat) : Nat → List Int
  | 0 => hms_intPolyPow (hmIntLinear 0 u_r d_r) (if 0 == i then m else m + 1)
  | k + 1 =>
    hms_intPolyMul (hmIntPolyAux m i u_r d_r k)
      (hms_intPolyPow (hmIntLinear (k + 1) u_r d_r) (if k + 1 == i then m else m + 1))

/-- Full Hermite–Mahler auxiliary integer polynomial `G_{m, i}^{(r)}(t) ∈ ℤ[t]` of degree
`N = (n + 1)(m + 1) - 1`. -/
def hmIntPoly (n m i : Nat) (r : Rat) : List Int :=
  hmIntPolyAux m i r.num r.den n

/-- Sum of multiplicities `∑_{l=0}^k (if l == i then m else m + 1)`. -/
def hmDegUpTo (m i : Nat) : Nat → Nat
  | 0 => if 0 == i then m else m + 1
  | k + 1 => hmDegUpTo m i k + (if k + 1 == i then m else m + 1)

/-- For `i ≤ k` and `1 ≤ m`, `hmDegUpTo m i k = (k + 1) * (m + 1) - 1`. -/
theorem hmDegUpTo_eq {m i : Nat} (hm : 1 ≤ m) :
    ∀ k : Nat, (if i ≤ k then hmDegUpTo m i k = (k + 1) * (m + 1) - 1
                else hmDegUpTo m i k = (k + 1) * (m + 1))
  | 0 => by
    have h0 : hmDegUpTo m i 0 = (if 0 == i then m else m + 1) := rfl
    by_cases hi0 : i = 0
    · subst hi0; simp only [Nat.le_refl, ↓reduceIte, h0, beq_self_eq_true]; omega
    · have hnle : ¬ (i ≤ 0) := by omega
      have hb : (0 == i) = false := by
        cases h : (0 == i)
        · rfl
        · exact absurd (eq_of_beq h).symm hi0
      rw [h0, hb]
      simp [hnle]
  | k + 1 => by
    have ih := hmDegUpTo_eq (i := i) hm k
    have hstep : hmDegUpTo m i (k + 1) = hmDegUpTo m i k + (if k + 1 == i then m else m + 1) := rfl
    by_cases hik : i ≤ k
    · simp only [hik, ↓reduceIte] at ih
      have hik1 : i ≤ k + 1 := by omega
      have hb : (k + 1 == i) = false := by
        cases h : (k + 1 == i)
        · rfl
        · have := eq_of_beq h; omega
      rw [hstep, hb, ih]
      simp only [hik1, ↓reduceIte, Bool.false_eq_true]
      have hpos : 1 ≤ (k + 1) * (m + 1) := Nat.mul_pos (by omega) (by omega)
      rw [Nat.succ_mul (k + 1) (m + 1)]
      omega
    · simp only [hik, ↓reduceIte] at ih
      by_cases heq : i = k + 1
      · subst heq
        rw [hstep, ih]
        simp only [Nat.le_refl, ↓reduceIte, beq_self_eq_true]
        rw [Nat.succ_mul (k + 1) (m + 1)]
        omega
      · have hnle1 : ¬ (i ≤ k + 1) := by omega
        have hb : (k + 1 == i) = false := by
          cases h : (k + 1 == i)
          · rfl
          · exact absurd (eq_of_beq h).symm heq
        rw [hstep, hb, ih]
        simp only [hnle1, ↓reduceIte, Bool.false_eq_true]
        rw [Nat.succ_mul (k + 1) (m + 1)]

/-- `PolyBoundedDeg` and `hms_intPolyL1` bound for `hmIntPolyAux`. -/
theorem hmIntPolyAux_deg_and_L1 (n m i : Nat) (u_r : Int) (d_r : Nat) :
    ∀ k : Nat, k ≤ n →
      PolyBoundedDeg (intPolyToRat (hmIntPolyAux m i u_r d_r k)) (hmDegUpTo m i k) ∧
      hms_intPolyL1 (hmIntPolyAux m i u_r d_r k) ≤ (n * u_r.natAbs + d_r) ^ (hmDegUpTo m i k) := by
  have hlin_deg : ∀ l : Nat, PolyBoundedDeg (intPolyToRat (hmIntLinear l u_r d_r)) 1 := by
    intro l j hj
    unfold hmIntLinear intPolyToRat
    cases j with
    | zero => omega
    | succ j₁ => cases j₁ with | zero => omega | succ _ => rfl
  have hlin_L1 : ∀ l : Nat, l ≤ n → hms_intPolyL1 (hmIntLinear l u_r d_r) ≤ n * u_r.natAbs + d_r := by
    intro l hl
    change (-((l : Int) * u_r)).natAbs + (((d_r : Int)).natAbs + 0) ≤ n * u_r.natAbs + d_r
    rw [Int.natAbs_neg, Int.natAbs_mul]
    have h1 : ((l : Int)).natAbs = l := rfl
    have h2 : ((d_r : Int)).natAbs = d_r := rfl
    rw [h1, h2, Nat.add_zero]
    have hm_le : l * u_r.natAbs ≤ n * u_r.natAbs := Nat.mul_le_mul_right _ hl
    omega
  intro k hkn; induction k with
  | zero =>
    unfold hmIntPolyAux hmDegUpTo
    rw [hms_intPolyToRat_pow]
    refine ⟨polyBoundedDeg_pow_linear (hlin_deg 0) _, ?_⟩
    exact Nat.le_trans (hms_hms_intPolyL1_pow _ _)
      (by
        have hbase := hlin_L1 0 (Nat.zero_le n)
        let E := if 0 == i then m else m + 1
        have hpow_mono : ∀ (a b e : Nat), a ≤ b → a ^ e ≤ b ^ e := by
          intro a b e hab; induction e with
          | zero => exact Nat.le_refl 1
          | succ r ihr => rw [Nat.pow_succ, Nat.pow_succ]; exact Nat.mul_le_mul ihr hab
        exact hpow_mono _ _ E hbase)
  | succ u ihu =>
    rcases ihu (by omega) with ⟨hdeg1, hL1_1⟩
    unfold hmIntPolyAux hmDegUpTo
    rw [hms_intPolyToRat_mul, hms_intPolyToRat_pow]
    refine ⟨polyBoundedDeg_mul hdeg1 (polyBoundedDeg_pow_linear (hlin_deg (u + 1)) _), ?_⟩
    have hm1 := hms_hms_intPolyL1_mul (hmIntPolyAux m i u_r d_r u)
      (hms_intPolyPow (hmIntLinear (u + 1) u_r d_r) (if u + 1 == i then m else m + 1))
    have hpow_mono : ∀ (a b e : Nat), a ≤ b → a ^ e ≤ b ^ e := by
      intro a b e hab; induction e with
      | zero => exact Nat.le_refl 1
      | succ w ihw => rw [Nat.pow_succ, Nat.pow_succ]; exact Nat.mul_le_mul ihw hab
    have hm2 := Nat.le_trans (hms_hms_intPolyL1_pow _ _)
      (hpow_mono _ _ (if u + 1 == i then m else m + 1) (hlin_L1 (u + 1) hkn))
    rw [Nat.pow_add]
    exact Nat.le_trans hm1 (Nat.mul_le_mul hL1_1 hm2)

/-- Origin vanishing of `hmIntPoly n m i r` to order `m`: `∀ s < m, polyCoeff _ s = 0`. -/
theorem hmIntPoly_origin_vanishing (n m i : Nat) (r : Rat) :
    ∀ s < m, polyCoeff (intPolyToRat (hmIntPoly n m i r)) s = 0 := by
  have hmul_pres : ∀ (P Q : List Rat) (e : Nat),
      (∀ s < e, polyCoeff P s = 0) → ∀ s < e, polyCoeff (polyMul P Q) s = 0 := by
    intro P Q e hP s hs
    rw [polyCoeff_mul]
    have hz : finSum (s + 1) (fun j => polyCoeff P j * polyCoeff Q (s - j)) =
        finSum (s + 1) (fun _ => 0) :=
      finSum_congr (s + 1) (fun j hj => by rw [hP j (by omega)]; grind)
    rw [hz, finSum_const_zero]
  have h0_pow : ∀ e : Nat, ∀ s < e,
      polyCoeff (polyPow (intPolyToRat (hmIntLinear 0 r.num r.den)) e) s = 0 := by
    intro e; induction e with
    | zero => intro _ hs; omega
    | succ u ihu =>
      intro s hs
      rw [polyPow_succ]
      have hlin0 : intPolyToRat (hmIntLinear 0 r.num r.den) = [(0 : Rat), ((r.den : Int) : Rat)] := by
        have hc0 : ((0 : Nat) : Int) = 0 := rfl
        unfold hmIntLinear
        rw [hc0, Int.zero_mul]
        rfl
      rw [hlin0]
      rw [polyCoeff_mul]
      cases s with
      | zero =>
        simp only [finSum_succ, finSum_zero, Nat.sub_zero, polyCoeff_cons_zero]
        grind
      | succ w =>
        rw [finSum_succ_left (w + 1), finSum_succ_left w]
        have htail0 :
            finSum w (fun j =>
              polyCoeff [(0 : Rat), ((r.den : Int) : Rat)] (j + 1 + 1) *
                polyCoeff (polyPow [(0 : Rat), ((r.den : Int) : Rat)] u) (w + 1 - (j + 1 + 1))) = 0 := by
          have hz : finSum w (fun j =>
              polyCoeff [(0 : Rat), ((r.den : Int) : Rat)] (j + 1 + 1) *
                polyCoeff (polyPow [(0 : Rat), ((r.den : Int) : Rat)] u) (w + 1 - (j + 1 + 1))) =
              finSum w (fun _ => 0) :=
            finSum_congr w (fun _ _ => by simp only [polyCoeff_cons_succ, polyCoeff_nil]; grind)
          rw [hz, finSum_const_zero]
        change polyCoeff [(0 : Rat), ((r.den : Int) : Rat)] 0 * _ +
            (polyCoeff [(0 : Rat), ((r.den : Int) : Rat)] 1 *
              polyCoeff (polyPow [(0 : Rat), ((r.den : Int) : Rat)] u) (w + 1 - 1) + _) = 0
        rw [htail0]
        have hw1 : w + 1 - 1 = w := by omega
        rw [hw1]
        have hrec : polyCoeff (polyPow (intPolyToRat (hmIntLinear 0 r.num r.den)) u) w = 0 :=
          ihu w (by omega)
        rw [hlin0] at hrec
        rw [hrec]
        simp only [polyCoeff_cons_zero, polyCoeff_cons_succ]
        grind
  unfold hmIntPoly
  have haux : ∀ k : Nat, ∀ s < m,
      polyCoeff (intPolyToRat (hmIntPolyAux m i r.num r.den k)) s = 0 := by
    intro k; induction k with
    | zero =>
      intro s hs
      unfold hmIntPolyAux
      rw [hms_intPolyToRat_pow]
      have hle : m ≤ (if 0 == i then m else m + 1) := by split <;> omega
      exact h0_pow _ s (Nat.lt_of_lt_of_le hs hle)
    | succ u ihu =>
      intro s hs
      unfold hmIntPolyAux
      rw [hms_intPolyToRat_mul]
      exact hmul_pres _ _ m ihu s hs
  exact haux n

/-- Jet vanishing and diagonal `m`-th Hasse non-vanishing of `hmIntPoly n m i r` at `k * r` (`k ≤ n`). -/
theorem hmIntPoly_node_jets {n m i : Nat} {r : Rat} (hr : r ≠ 0) (hi : i ≤ n) :
    (∀ k ≤ n, ∀ w < (if k == i then m else m + 1),
      hasseEval (intPolyToRat (hmIntPoly n m i r)) (((k : Nat) : Rat) * r) w = 0) ∧
    hasseEval (intPolyToRat (hmIntPoly n m i r)) (((i : Nat) : Rat) * r) m ≠ 0 := by
  -- Express `intPolyToRat (hmIntLinear l r.num r.den)` as `polyScale r.den [-(l * r), 1]`!
  have hd_pos : (0 : Rat) < ((r.den : Nat) : Rat) := rat_natCast_pos (Nat.pos_of_ne_zero r.den_nz)
  have hlin_eq : ∀ l : Nat,
      PolyEq (intPolyToRat (hmIntLinear l r.num r.den))
        (polyScale ((r.den : Nat) : Rat) [-(((l : Nat) : Rat) * r), 1]) := by
    intro l j
    unfold hmIntLinear intPolyToRat
    have hr_rep : r = (r.num : Rat) / ((r.den : Nat) : Rat) := rat_eq_num_div_den r
    have hmul_den : ((r.den : Nat) : Rat) * (-(((l : Nat) : Rat) * r)) =
        -((l : Nat) : Rat) * (r.num : Rat) := by
      have hc := Rat.mul_inv_cancel ((r.den : Nat) : Rat) (rat_ne_zero_of_pos hd_pos)
      conv => lhs; arg 2; arg 1; arg 2; rw [hr_rep]
      simp only [Rat.div_def]
      calc ((r.den : Nat) : Rat) * (-(((l : Nat) : Rat) * ((r.num : Rat) * (((r.den : Nat) : Rat))⁻¹)))
          = (-((l : Nat) : Rat) * (r.num : Rat)) *
              (((r.den : Nat) : Rat) * (((r.den : Nat) : Rat))⁻¹) := by grind
        _ = -((l : Nat) : Rat) * (r.num : Rat) := by rw [hc]; grind
    cases j with
    | zero =>
      simp only [polyScale_cons, polyCoeff_cons_zero, Rat.intCast_neg, Rat.intCast_mul]
      have hlc : (((l : Int) : Rat)) = ((l : Nat) : Rat) := rfl
      rw [hlc]; grind
    | succ j₁ =>
      cases j₁ with
      | zero =>
        change (((r.den : Int) : Rat)) = ((r.den : Nat) : Rat) * 1
        have hdc : (((r.den : Int) : Rat)) = ((r.den : Nat) : Rat) := rfl
        rw [hdc]; grind
      | succ _ => rfl
  -- Linear-power Hasse vanishing at its root `α`: `hasseEval (polyPow [-α, 1] e) α w = if w == e then 1 else 0`!
  have hpow_hasse_self : ∀ (α : Rat) (e w : Nat),
      hasseEval (polyPow [-α, 1] e) α w = (if w == e then 1 else 0) := by
    intro α e; induction e with
    | zero =>
      intro w
      rw [polyPow_zero]
      unfold hasseEval
      rw [taylorShift_const 1 α w]
      cases w with
      | zero => rfl
      | succ _ => rfl
    | succ u ihu =>
      intro w
      rw [polyPow_succ, hasseEval_mul]
      have hlin_hasse : ∀ t : Nat, hasseEval [-α, 1] α t = (if t == 1 then 1 else 0) := by
        intro t
        unfold hasseEval
        rw [taylorShift_linear (-α) α t]
        have h0 : -α + α = 0 := by grind
        rw [h0]
        cases t with
        | zero => rfl
        | succ t₁ => cases t₁ with | zero => rfl | succ _ => rfl
      cases w with
      | zero =>
        simp only [finSum_succ, finSum_zero, Nat.sub_zero, hlin_hasse 0]
        have hb : (0 == u + 1) = false := rfl
        rw [hb]; grind
      | succ w' =>
        rw [finSum_succ_left (w' + 1), finSum_succ_left w']
        have hrest0 : finSum w' (fun j =>
            hasseEval [-α, 1] α (j + 1 + 1) *
              hasseEval (polyPow [-α, 1] u) α (w' + 1 - (j + 1 + 1))) = 0 := by
          have hz : finSum w' (fun j =>
              hasseEval [-α, 1] α (j + 1 + 1) *
                hasseEval (polyPow [-α, 1] u) α (w' + 1 - (j + 1 + 1))) =
              finSum w' (fun _ => 0) :=
            finSum_congr w' (fun j _ => by
              rw [hlin_hasse (j + 1 + 1)]
              have hb : (j + 1 + 1 == 1) = false := rfl
              rw [hb]; simp)
          rw [hz, finSum_const_zero]
        change hasseEval [-α, 1] α 0 * _ +
            (hasseEval [-α, 1] α 1 * hasseEval (polyPow [-α, 1] u) α (w' + 1 - 1) + _) = _
        rw [hrest0, hlin_hasse 0, hlin_hasse 1]
        have hw1 : w' + 1 - 1 = w' := by omega
        rw [hw1, ihu w']
        have hb_eq : (w' + 1 == u + 1) = (w' == u) := by
          cases h1 : (w' == u)
          · cases h2 : (w' + 1 == u + 1)
            · rfl
            · have := eq_of_beq h2; exfalso; exact absurd (by omega : w' = u) (by
                intro he; rw [he, beq_self_eq_true] at h1; cases h1)
          · have he := eq_of_beq h1; subst he; simp
        rw [hb_eq]
        simp; grind
  -- Induction on `u ≤ n` for `hmIntPolyAux m i r.num r.den u`!
  have hpow_factor : ∀ (l e : Nat),
      PolyEq (intPolyToRat (hms_intPolyPow (hmIntLinear l r.num r.den) e))
        (polyScale (ratPow ((r.den : Nat) : Rat) e) (polyPow [-(((l : Nat) : Rat) * r), 1] e)) := by
    intro l e; induction e with
    | zero =>
      intro j
      simp only [hms_intPolyToRat_pow, polyPow_zero, ratPow_zero, polyScale_cons, polyScale_nil]
      cases j with
      | zero => simp [polyCoeff]
      | succ _ => rfl
    | succ v ihv =>
      rw [hms_intPolyToRat_pow, polyPow_succ, polyPow_succ, ratPow_succ]
      have hm1 := polyMul_congr (hlin_eq l) ihv
      -- Note `hms_intPolyToRat_pow` already converted LHS to `polyPow (intPolyToRat ...) (v + 1)`!
      -- Wait: `ihv` has LHS `intPolyToRat (hms_intPolyPow ... v) = polyPow (intPolyToRat ...) v`!
      rw [hms_intPolyToRat_pow] at ihv
      have hm2 := polyMul_congr (hlin_eq l) ihv
      have hsc_mul : ∀ (c₁ c₂ : Rat) (A B : List Rat),
          PolyEq (polyMul (polyScale c₁ A) (polyScale c₂ B)) (polyScale (c₁ * c₂) (polyMul A B)) := by
        intro c₁ c₂ A B j
        rw [polyCoeff_mul, polyCoeff_scale, polyCoeff_mul, ← finSum_const_mul]
        refine finSum_congr (j + 1) ?_
        intro w _
        rw [polyCoeff_scale, polyCoeff_scale]; grind
      exact polyEq_trans hm2 (hsc_mul ((r.den : Nat) : Rat) (ratPow ((r.den : Nat) : Rat) v) _ _)
  have hhasse_congr : ∀ {A B : List Rat}, PolyEq A B → ∀ x w, hasseEval A x w = hasseEval B x w :=
    fun hAB x w => taylorShift_congr _ _ x hAB w
  -- Prove by induction on `u : Nat`:
  -- 1. If `k ≤ u`, `hasseEval (Aux u) (k * r) w = 0` for `w < (if k == i then m else m + 1)`.
  -- 2. If `k > u`, `hasseEval (Aux u) (k * r) 0 ≠ 0`.
  -- 3. If `i ≤ u`, `hasseEval (Aux u) (i * r) m ≠ 0`.
  have hind : ∀ u : Nat,
      (∀ k ≤ u, ∀ w < (if k == i then m else m + 1),
        hasseEval (intPolyToRat (hmIntPolyAux m i r.num r.den u)) (((k : Nat) : Rat) * r) w = 0) ∧
      (∀ k : Nat, u < k →
        hasseEval (intPolyToRat (hmIntPolyAux m i r.num r.den u)) (((k : Nat) : Rat) * r) 0 ≠ 0) ∧
      (i ≤ u →
        hasseEval (intPolyToRat (hmIntPolyAux m i r.num r.den u)) (((i : Nat) : Rat) * r) m ≠ 0) := by
    intro u; induction u with
    | zero =>
      unfold hmIntPolyAux
      let e₀ := if 0 == i then m else m + 1
      have hpf := hpow_factor 0 e₀
      refine ⟨?_, ?_, ?_⟩
      · intro k hk0 w hw
        have hk : k = 0 := by omega
        subst hk
        rw [hhasse_congr hpf, hasseEval_scale, hpow_hasse_self]
        have hb : (w == e₀) = false := by
          cases h : (w == e₀)
          · rfl
          · have := eq_of_beq h; unfold e₀ at this; omega
        rw [hb]; grind
      · intro k hkgt
        rw [hhasse_congr hpf, hasseEval_scale, hasseEval_zero, polyEval_linear_pow]
        have h1 : ratPow ((r.den : Nat) : Rat) e₀ ≠ 0 :=
          rat_ne_zero_of_pos (ratPow_pos hd_pos e₀)
        have hdiff_nz : ((k : Nat) : Rat) * r + (-(((0 : Nat) : Rat) * r)) ≠ 0 := by
          have hc0 : ((0 : Nat) : Rat) = 0 := rfl
          rw [hc0]
          have hkr_nz : ((k : Nat) : Rat) * r ≠ 0 := by
            have hk_pos : (0 : Rat) < ((k : Nat) : Rat) := rat_natCast_pos (by omega)
            intro h0
            have hp := rat_mul_pos hk_pos (ratAbs_pos_of_ne_zero hr)
            rw [← ratAbs_of_nonneg (show (0 : Rat) ≤ ((k : Nat) : Rat) by grind), ← ratAbs_mul, h0] at hp
            have ha0 : ratAbs 0 = 0 := by unfold ratAbs; split <;> grind
            rw [ha0] at hp; grind
          grind
        have h2 : ratPow (((k : Nat) : Rat) * r + (-(((0 : Nat) : Rat) * r))) e₀ ≠ 0 := by
          intro h0
          have hp := ratPow_pos (ratAbs_pos_of_ne_zero hdiff_nz) e₀
          have habs_p : ∀ d : Nat,
              ratAbs (ratPow (((k : Nat) : Rat) * r + (-(((0 : Nat) : Rat) * r))) d) =
              ratPow (ratAbs (((k : Nat) : Rat) * r + (-(((0 : Nat) : Rat) * r)))) d := by
            intro d; induction d with
            | zero => simp only [ratPow_zero]; unfold ratAbs; split <;> grind
            | succ d' ihd => rw [ratPow_succ, ratPow_succ, ratAbs_mul, ihd]
          rw [← habs_p, h0] at hp
          have ha0 : ratAbs 0 = 0 := by unfold ratAbs; split <;> grind
          rw [ha0] at hp; grind
        intro hmul0
        have hp := rat_mul_pos (ratAbs_pos_of_ne_zero h1) (ratAbs_pos_of_ne_zero h2)
        rw [← ratAbs_mul, hmul0] at hp
        have ha0 : ratAbs 0 = 0 := by unfold ratAbs; split <;> grind
        rw [ha0] at hp; grind
      · intro hi0
        have hi_eq : i = 0 := by omega
        subst hi_eq
        rw [hhasse_congr hpf, hasseEval_scale, hpow_hasse_self]
        have he₀ : e₀ = m := rfl
        rw [he₀, beq_self_eq_true]
        simp only [↓reduceIte]
        have h1 : ratPow ((r.den : Nat) : Rat) m * 1 = ratPow ((r.den : Nat) : Rat) m := by grind
        rw [h1]
        exact rat_ne_zero_of_pos (ratPow_pos hd_pos m)
    | succ v ihv =>
      rcases ihv with ⟨hvan_v, hnz_gt_v, hdiag_v⟩
      unfold hmIntPolyAux
      rw [hms_intPolyToRat_mul]
      let e₁ := if v + 1 == i then m else m + 1
      let P₁ := intPolyToRat (hmIntPolyAux m i r.num r.den v)
      let Q₁ := intPolyToRat (hms_intPolyPow (hmIntLinear (v + 1) r.num r.den) e₁)
      have hpf₁ := hpow_factor (v + 1) e₁
      have hQ₁_eval_nz : ∀ k : Nat, k ≠ v + 1 →
          hasseEval Q₁ (((k : Nat) : Rat) * r) 0 ≠ 0 := by
        intro k hkne
        unfold Q₁
        rw [hhasse_congr hpf₁, hasseEval_scale, hasseEval_zero, polyEval_linear_pow]
        have h1 : ratPow ((r.den : Nat) : Rat) e₁ ≠ 0 := rat_ne_zero_of_pos (ratPow_pos hd_pos e₁)
        have hdiff_nz : ((k : Nat) : Rat) * r + (-(((v + 1 : Nat) : Rat) * r)) ≠ 0 := by
          have hsub : ((k : Nat) : Rat) * r + (-(((v + 1 : Nat) : Rat) * r)) =
              (((k : Nat) : Rat) - ((v + 1 : Nat) : Rat)) * r := by grind
          rw [hsub]
          have hknz : ((k : Nat) : Rat) - ((v + 1 : Nat) : Rat) ≠ 0 := by
            intro h0
            have hkeq : ((k : Nat) : Rat) = ((v + 1 : Nat) : Rat) := by grind
            have : k = v + 1 := by
              by_cases hlt : k < v + 1
              · have := Rat.natCast_lt_natCast.mpr hlt; grind
              · by_cases hgt : v + 1 < k
                · have := Rat.natCast_lt_natCast.mpr hgt; grind
                · omega
            exact hkne this
          intro hmul0
          have hp := rat_mul_pos (ratAbs_pos_of_ne_zero hknz) (ratAbs_pos_of_ne_zero hr)
          rw [← ratAbs_mul, hmul0] at hp
          have ha0 : ratAbs 0 = 0 := by unfold ratAbs; split <;> grind
          rw [ha0] at hp; grind
        have h2 : ratPow (((k : Nat) : Rat) * r + (-(((v + 1 : Nat) : Rat) * r))) e₁ ≠ 0 := by
          intro h0
          have hp := ratPow_pos (ratAbs_pos_of_ne_zero hdiff_nz) e₁
          have habs_p : ∀ d : Nat,
              ratAbs (ratPow (((k : Nat) : Rat) * r + (-(((v + 1 : Nat) : Rat) * r))) d) =
              ratPow (ratAbs (((k : Nat) : Rat) * r + (-(((v + 1 : Nat) : Rat) * r)))) d := by
            intro d; induction d with
            | zero => simp only [ratPow_zero]; unfold ratAbs; split <;> grind
            | succ d' ihd => rw [ratPow_succ, ratPow_succ, ratAbs_mul, ihd]
          rw [← habs_p, h0] at hp
          have ha0 : ratAbs 0 = 0 := by unfold ratAbs; split <;> grind
          rw [ha0] at hp; grind
        intro hmul0
        have hp := rat_mul_pos (ratAbs_pos_of_ne_zero h1) (ratAbs_pos_of_ne_zero h2)
        rw [← ratAbs_mul, hmul0] at hp
        have ha0 : ratAbs 0 = 0 := by unfold ratAbs; split <;> grind
        rw [ha0] at hp; grind
      refine ⟨?_, ?_, ?_⟩
      · intro k hkv1 w hw
        rw [hasseEval_mul]
        by_cases hkv : k ≤ v
        · have hz : finSum (w + 1) (fun s =>
              hasseEval P₁ (((k : Nat) : Rat) * r) s *
                hasseEval Q₁ (((k : Nat) : Rat) * r) (w - s)) =
              finSum (w + 1) (fun _ => 0) :=
            finSum_congr (w + 1) (fun s hs => by
              rw [hvan_v k hkv s (by omega)]; grind)
          rw [hz, finSum_const_zero]
        · have hkeq : k = v + 1 := by omega
          subst hkeq
          have hz : finSum (w + 1) (fun s =>
              hasseEval P₁ (((v + 1 : Nat) : Rat) * r) s *
                hasseEval Q₁ (((v + 1 : Nat) : Rat) * r) (w - s)) =
              finSum (w + 1) (fun _ => 0) :=
            finSum_congr (w + 1) (fun s _ => by
              have hQ0 : hasseEval Q₁ (((v + 1 : Nat) : Rat) * r) (w - s) = 0 := by
                unfold Q₁
                rw [hhasse_congr hpf₁, hasseEval_scale, hpow_hasse_self]
                have hb : (w - s == e₁) = false := by
                  cases h : (w - s == e₁)
                  · rfl
                  · have := eq_of_beq h; unfold e₁ at this; omega
                rw [hb]; grind
              rw [hQ0]; grind)
          rw [hz, finSum_const_zero]
      · intro k hkgt
        rw [hasseEval_mul]
        simp only [finSum_succ, finSum_zero, Nat.sub_zero]
        have h1 := hnz_gt_v k (by omega)
        have h2 := hQ₁_eval_nz k (by omega)
        intro h0
        have hmul0 : hasseEval P₁ (((k : Nat) : Rat) * r) 0 *
            hasseEval Q₁ (((k : Nat) : Rat) * r) 0 = 0 := by grind
        have hp := rat_mul_pos (ratAbs_pos_of_ne_zero h1) (ratAbs_pos_of_ne_zero h2)
        rw [← ratAbs_mul, hmul0] at hp
        have ha0 : ratAbs 0 = 0 := by unfold ratAbs; split <;> grind
        rw [ha0] at hp; grind
      · intro hiv1
        rw [hasseEval_mul]
        by_cases hiv : i ≤ v
        · -- `P₁` vanishes for `s < m`, so only `s = m` survives!
          rw [finSum_succ m, Nat.sub_self]
          have hlow0 : finSum m (fun s =>
              hasseEval P₁ (((i : Nat) : Rat) * r) s *
                hasseEval Q₁ (((i : Nat) : Rat) * r) (m - s)) = 0 := by
            have hz : finSum m (fun s =>
                hasseEval P₁ (((i : Nat) : Rat) * r) s *
                  hasseEval Q₁ (((i : Nat) : Rat) * r) (m - s)) =
                finSum m (fun _ => 0) :=
              finSum_congr m (fun s hs => by
                have hv0 := hvan_v i hiv s (by simp [hs])
                rw [hv0]; grind)
            rw [hz, finSum_const_zero]
          rw [hlow0]
          have h1 := hdiag_v hiv
          have h2 := hQ₁_eval_nz i (by omega)
          intro h0
          have hmul0 : hasseEval P₁ (((i : Nat) : Rat) * r) m *
              hasseEval Q₁ (((i : Nat) : Rat) * r) 0 = 0 := by grind
          have hp := rat_mul_pos (ratAbs_pos_of_ne_zero h1) (ratAbs_pos_of_ne_zero h2)
          rw [← ratAbs_mul, hmul0] at hp
          have ha0 : ratAbs 0 = 0 := by unfold ratAbs; split <;> grind
          rw [ha0] at hp; grind
        · -- `i = v + 1`: `Q₁` vanishes for `w - s < m`, so only `s = 0` (`m - 0 = m`) survives!
          have hieq : i = v + 1 := by omega
          subst hieq
          rw [finSum_succ_left m, Nat.sub_zero]
          have hhi0 : finSum m (fun s =>
              hasseEval P₁ (((v + 1 : Nat) : Rat) * r) (s + 1) *
                hasseEval Q₁ (((v + 1 : Nat) : Rat) * r) (m - (s + 1))) = 0 := by
            have hz : finSum m (fun s =>
                hasseEval P₁ (((v + 1 : Nat) : Rat) * r) (s + 1) *
                  hasseEval Q₁ (((v + 1 : Nat) : Rat) * r) (m - (s + 1))) =
                finSum m (fun _ => 0) :=
              finSum_congr m (fun s _ => by
                have hQ0 : hasseEval Q₁ (((v + 1 : Nat) : Rat) * r) (m - (s + 1)) = 0 := by
                  unfold Q₁
                  rw [hhasse_congr hpf₁, hasseEval_scale, hpow_hasse_self]
                  have he₁ : e₁ = m := by unfold e₁; simp
                  rw [he₁]
                  have hb : (m - (s + 1) == m) = false := by
                    cases h : (m - (s + 1) == m)
                    · rfl
                    · have := eq_of_beq h
                      -- Wait: if `m = 0`, `finSum 0` has `s < 0` (`False`), so `1 ≤ m` here!
                      have hs_lt : s < m := ‹s < m›
                      omega
                  rw [hb]; grind
                rw [hQ0]; grind)
            rw [hz, finSum_const_zero]
          rw [hhi0]
          have h1 := hnz_gt_v (v + 1) (Nat.lt_succ_self v)
          have h2 : hasseEval Q₁ (((v + 1 : Nat) : Rat) * r) m ≠ 0 := by
            unfold Q₁
            rw [hhasse_congr hpf₁, hasseEval_scale, hpow_hasse_self]
            have he₁ : e₁ = m := by unfold e₁; simp
            rw [he₁, beq_self_eq_true]
            simp only [↓reduceIte]
            have hm1 : ratPow ((r.den : Nat) : Rat) m * 1 = ratPow ((r.den : Nat) : Rat) m := by grind
            rw [hm1]
            exact rat_ne_zero_of_pos (ratPow_pos hd_pos m)
          intro h0
          have hmul0 : hasseEval P₁ (((v + 1 : Nat) : Rat) * r) 0 *
              hasseEval Q₁ (((v + 1 : Nat) : Rat) * r) m = 0 := by grind
          have hp := rat_mul_pos (ratAbs_pos_of_ne_zero h1) (ratAbs_pos_of_ne_zero h2)
          rw [← ratAbs_mul, hmul0] at hp
          have ha0 : ratAbs 0 = 0 := by unfold ratAbs; split <;> grind
          rw [ha0] at hp; grind
  rcases hind n with ⟨h1, _, h3⟩
  exact ⟨h1, h3 hi⟩

/-- Falling factorial quotient `w! / m! = ∏_{t = m + 1}^w t` (`1` when `w ≤ m`). -/
def factQuot (m : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => if m < k + 1 then (k + 1) * factQuot m k else 1

/-- For `m ≤ w`, `factNat m * factQuot m w = factNat w`. -/
theorem factNat_mul_factQuot (m : Nat) :
    ∀ w : Nat, m ≤ w → factNat m * factQuot m w = factNat w
  | 0, hm0 => by
    have hm : m = 0 := by omega
    subst hm; rfl
  | k + 1, hle => by
    by_cases heq : m = k + 1
    · subst heq
      unfold factQuot
      have hnot : ¬ (k + 1 < k + 1) := Nat.lt_irrefl _
      simp [hnot]
    · have hlt : m < k + 1 := by omega
      unfold factQuot
      simp only [hlt, ↓reduceIte, factNat_succ_eq]
      rw [← factNat_mul_factQuot m k (by omega)]
      grind

/-- Upper bound `factQuot m w ≤ factQuot m N` for `m ≤ w ≤ N`. -/
theorem factQuot_mono (m : Nat) :
    ∀ {w N : Nat}, w ≤ N → factQuot m w ≤ factQuot m N := by
  intro w N hwN
  induction N with
  | zero =>
    have hw0 : w = 0 := by omega
    subst hw0; exact Nat.le_refl _
  | succ k ih =>
    by_cases heq : w = k + 1
    · subst heq; exact Nat.le_refl _
    · have hwk : w ≤ k := by omega
      have ih1 := ih hwk
      have hfq_k : factQuot m (k + 1) = if m < k + 1 then (k + 1) * factQuot m k else 1 := rfl
      rw [hfq_k]
      by_cases hlt : m < k + 1
      · simp only [hlt, ↓reduceIte]
        calc factQuot m w ≤ 1 * factQuot m k := by rw [Nat.one_mul]; exact ih1
          _ ≤ (k + 1) * factQuot m k := Nat.mul_le_mul_right _ (Nat.succ_pos k)
      · simp only [hlt, ↓reduceIte]
        have hnot_w : factQuot m w = 1 := by
          cases w with
          | zero => rfl
          | succ u =>
            have hfq_u : factQuot m (u + 1) = if m < u + 1 then (u + 1) * factQuot m u else 1 := rfl
            rw [hfq_u]
            have hn : ¬ (m < u + 1) := by omega
            simp [hn]
        rw [hnot_w]
        exact Nat.le_refl 1

/-- Cleared integer Hasse evaluation `d^N * D^{(w)} Q(a / d) ∈ ℤ` for `Q : List Int` of degree `≤ N`. -/
def clearedHasseInt (Q : List Int) (N : Nat) (a : Int) (d w : Nat) : Int :=
  intFinSum (N + 1) (fun j =>
    if w ≤ j then
      ((certBinom j w : Nat) : Int) * hms_intPolyCoeff Q j *
        (a ^ (j - w)) * ((d : Int) ^ (N - (j - w)))
    else 0)

/-- Exact rational bridge `(clearedHasseInt Q N a d w : Rat) = (d^N : Rat) * hasseEval (intPolyToRat Q) (a / d) w`
whenever `PolyBoundedDeg (intPolyToRat Q) N` and `1 ≤ d`. -/
theorem clearedHasseInt_cast_eq {Q : List Int} {N : Nat}
    (hbd : PolyBoundedDeg (intPolyToRat Q) N) (a : Int) {d : Nat} (hd : 1 ≤ d) (w : Nat) :
    (clearedHasseInt Q N a d w : Rat) =
      ((d ^ N : Nat) : Rat) *
        hasseEval (intPolyToRat Q) ((a : Rat) / ((d : Nat) : Rat)) w := by
  unfold clearedHasseInt
  rw [intFinSum_cast_rat, hasseEval_eq_binom_sum (intPolyToRat Q) N hbd _ w, ← finSum_const_mul]
  refine finSum_congr (N + 1) ?_
  intro j hj
  by_cases hwj : w ≤ j
  · simp only [hwj, ↓reduceIte]
    rw [Rat.intCast_mul, Rat.intCast_mul, Rat.intCast_mul, hms_hms_intPolyCoeff_cast_eq]
    have hpow_div : ∀ k : Nat,
        ratPow ((a : Rat) / ((d : Nat) : Rat)) k =
          (((a ^ k : Int) : Rat)) / (((d ^ k : Nat) : Rat)) := by
      intro k; induction k with
      | zero =>
        simp only [ratPow_zero, Int.pow_zero, Nat.pow_zero, Rat.div_def]
        have h1 : ((1 : Nat) : Rat) = 1 := rfl
        have h1i : ((1 : Int) : Rat) = 1 := rfl
        rw [h1, h1i]
        have hc := Rat.mul_inv_cancel (1 : Rat) (by decide)
        grind
      | succ u ihu =>
        rw [ratPow_succ, ihu, Int.pow_succ, Nat.pow_succ, Rat.intCast_mul, Rat.natCast_mul]
        simp only [Rat.div_def]
        have hdu_pos : (0 : Rat) < ((d ^ u : Nat) : Rat) := rat_natCast_pos (Nat.pow_pos (by omega))
        have hd_rpos : (0 : Rat) < ((d : Nat) : Rat) := rat_natCast_pos hd
        have hp := rat_mul_pos hdu_pos hd_rpos
        have hinv : (((d ^ u : Nat) : Rat) * ((d : Nat) : Rat))⁻¹ =
            (((d ^ u : Nat) : Rat))⁻¹ * (((d : Nat) : Rat))⁻¹ := by
          apply rat_eq_of_mul_eq_mul_left hp
          have hc_p := Rat.mul_inv_cancel _ (rat_ne_zero_of_pos hp)
          have hc_1 := Rat.mul_inv_cancel _ (rat_ne_zero_of_pos hdu_pos)
          have hc_2 := Rat.mul_inv_cancel _ (rat_ne_zero_of_pos hd_rpos)
          calc (((d ^ u : Nat) : Rat) * ((d : Nat) : Rat)) *
                (((d ^ u : Nat) : Rat) * ((d : Nat) : Rat))⁻¹
              = 1 := hc_p
            _ = (((d ^ u : Nat) : Rat) * (((d ^ u : Nat) : Rat))⁻¹) *
                  (((d : Nat) : Rat) * (((d : Nat) : Rat))⁻¹) := by rw [hc_1, hc_2]; grind
            _ = (((d ^ u : Nat) : Rat) * ((d : Nat) : Rat)) *
                  ((((d ^ u : Nat) : Rat))⁻¹ * (((d : Nat) : Rat))⁻¹) := by
                generalize (((d ^ u : Nat) : Rat))⁻¹ = Ai
                generalize (((d : Nat) : Rat))⁻¹ = Bi
                generalize ((d ^ u : Nat) : Rat) = A
                generalize ((d : Nat) : Rat) = B
                grind
        rw [hinv]; grind
    rw [hpow_div (j - w)]
    have hsplit_N : d ^ N = d ^ (j - w) * d ^ (N - (j - w)) := by
      rw [← Nat.pow_add]
      have hs : (j - w) + (N - (j - w)) = N := by omega
      rw [hs]
    have hd_sub_cast : ((((d : Int) ^ (N - (j - w)) : Int) : Rat)) =
        (((d ^ (N - (j - w)) : Nat) : Rat)) := by
      rw [intCast_pow_eq_ratPow (d : Int), natCast_pow_eq_ratPow d]
      rfl
    rw [hd_sub_cast, hsplit_N, Rat.natCast_mul]
    have hdjw_pos : (0 : Rat) < ((d ^ (j - w) : Nat) : Rat) :=
      rat_natCast_pos (Nat.pow_pos (by omega))
    have hc_d := Rat.mul_inv_cancel ((d ^ (j - w) : Nat) : Rat) (rat_ne_zero_of_pos hdjw_pos)
    simp only [Rat.div_def]
    have hbc : ((((certBinom j w : Nat) : Int) : Rat)) = ((certBinom j w : Nat) : Rat) := rfl
    rw [hbc]
    calc ((certBinom j w : Nat) : Rat) * polyCoeff (intPolyToRat Q) j *
          (((a ^ (j - w) : Int) : Rat)) * (((d ^ (N - (j - w)) : Nat) : Rat))
        = ((certBinom j w : Nat) : Rat) * polyCoeff (intPolyToRat Q) j *
            (((a ^ (j - w) : Int) : Rat)) * (((d ^ (N - (j - w)) : Nat) : Rat)) *
            (((d ^ (j - w) : Nat) : Rat) * (((d ^ (j - w) : Nat) : Rat))⁻¹) := by
            rw [hc_d]; grind
      _ = (((d ^ (j - w) : Nat) : Rat) * ((d ^ (N - (j - w)) : Nat) : Rat)) *
            (((certBinom j w : Nat) : Rat) * polyCoeff (intPolyToRat Q) j *
              ((((a ^ (j - w) : Int) : Rat)) * (((d ^ (j - w) : Nat) : Rat))⁻¹)) := by
            generalize (((d ^ (j - w) : Nat) : Rat))⁻¹ = Di
            generalize ((d ^ (j - w) : Nat) : Rat) = D1
            generalize ((d ^ (N - (j - w)) : Nat) : Rat) = D2
            grind
  · simp only [hwj, ↓reduceIte]
    change (0 : Rat) = _
    grind

/-- **Hermite–Mahler Simultaneous Padé Integer Matrix Entry `M_m^{(r)}(i, k) ∈ ℤ`**:
For degree `n`, order `m`, rational `r`, row `i ≤ n`, and column `k ≤ n`,
`hmPadeIntEntry n m r i k = ∑_{w=m}^N (w! / m!) * d_r^N * D^{(w)} G_{m, i}^{(r)}(k * r) ∈ ℤ`. -/
def hmPadeIntEntry (n m : Nat) (r : Rat) (i k : Nat) : Int :=
  let N : Nat := (n + 1) * (m + 1) - 1
  intFinSum (N + 1) (fun w =>
    if m ≤ w then
      ((factQuot m w : Nat) : Int) *
        clearedHasseInt (hmIntPoly n m i r) N ((k : Int) * r.num) r.den w
    else 0)

/-- Exact rational bridge for `hmPadeIntEntry` (`1 ≤ m`, `i ≤ n`, `k ≤ n`):
`(hmPadeIntEntry n m r i k : Rat) = (r.den^N / m!) * polyEval (hmDiffSum N (intPolyToRat (hmIntPoly n m i r))) (k * r)`. -/
theorem hmPadeIntEntry_cast_eq {n m i k : Nat} (hm : 1 ≤ m) (hi : i ≤ n) (hk : k ≤ n) (r : Rat) :
    let N : Nat := (n + 1) * (m + 1) - 1
    (hmPadeIntEntry n m r i k : Rat) =
      (((r.den ^ N : Nat) : Rat) / ((factNat m : Nat) : Rat)) *
        polyEval (hmDiffSum N (intPolyToRat (hmIntPoly n m i r))) (((k : Nat) : Rat) * r) := by
  intro N
  have hdeg_eq : hmDegUpTo m i n = N := by
    have h := hmDegUpTo_eq (m := m) (i := i) hm n
    simp only [hi, ↓reduceIte] at h
    exact h
  have hbd : PolyBoundedDeg (intPolyToRat (hmIntPoly n m i r)) N := by
    unfold hmIntPoly
    rw [← hdeg_eq]
    exact (hmIntPolyAux_deg_and_L1 n m i r.num r.den n (Nat.le_refl n)).1
  have hd1 : 1 ≤ r.den := Nat.pos_of_ne_zero r.den_nz
  have hkr_eq : (((k : Int) * r.num : Int) : Rat) / ((r.den : Nat) : Rat) =
      ((k : Nat) : Rat) * r := by
    rw [Rat.intCast_mul]
    have hkc : (((k : Int) : Rat)) = ((k : Nat) : Rat) := rfl
    rw [hkc]
    conv => rhs; arg 2; rw [rat_eq_num_div_den r]
    simp only [Rat.div_def]; grind
  -- Evaluate `polyEval (hmDiffSum N G) (k * r)` via `factNat_mul_hasseEval_hmDiffSum` at `w = 0`!
  have heval_F :
      polyEval (hmDiffSum N (intPolyToRat (hmIntPoly n m i r))) (((k : Nat) : Rat) * r) =
      finSum (N + 1) (fun w =>
        ((factNat w : Nat) : Rat) *
          hasseEval (intPolyToRat (hmIntPoly n m i r)) (((k : Nat) : Rat) * r) w) := by
    rw [← hasseEval_zero]
    have hf0 := factNat_mul_hasseEval_hmDiffSum (intPolyToRat (hmIntPoly n m i r))
      (((k : Nat) : Rat) * r) 0 N
    simp only [factNat_zero_eq, Nat.zero_add] at hf0
    have h1 : ((1 : Nat) : Rat) = 1 := rfl
    rw [h1] at hf0
    calc hasseEval (hmDiffSum N (intPolyToRat (hmIntPoly n m i r))) (((k : Nat) : Rat) * r) 0
        = 1 * hasseEval (hmDiffSum N (intPolyToRat (hmIntPoly n m i r))) (((k : Nat) : Rat) * r) 0 := by grind
      _ = _ := hf0
  unfold hmPadeIntEntry
  dsimp only
  rw [intFinSum_cast_rat, heval_F, ← finSum_const_mul]
  refine finSum_congr (N + 1) ?_
  intro w _
  by_cases hmw : m ≤ w
  · simp only [hmw, ↓reduceIte]
    rw [Rat.intCast_mul, clearedHasseInt_cast_eq hbd ((k : Int) * r.num) hd1 w, hkr_eq]
    have hfq : ((((factQuot m w : Nat) : Int) : Rat)) = ((factQuot m w : Nat) : Rat) := rfl
    rw [hfq]
    have hfm_pos : (0 : Rat) < ((factNat m : Nat) : Rat) := rat_natCast_pos (hms_factNat_pos m)
    have hc_m := Rat.mul_inv_cancel ((factNat m : Nat) : Rat) (rat_ne_zero_of_pos hfm_pos)
    have hfw_eq := congrArg (fun u : Nat => (u : Rat)) (factNat_mul_factQuot m w hmw).symm
    rw [Rat.natCast_mul] at hfw_eq
    rw [hfw_eq]
    simp only [Rat.div_def]
    calc ((factQuot m w : Nat) : Rat) *
          (((r.den ^ N : Nat) : Rat) *
            hasseEval (intPolyToRat (hmIntPoly n m i r)) (((k : Nat) : Rat) * r) w)
        = ((((r.den ^ N : Nat) : Rat) * ((factQuot m w : Nat) : Rat)) *
            hasseEval (intPolyToRat (hmIntPoly n m i r)) (((k : Nat) : Rat) * r) w) *
            (((factNat m : Nat) : Rat) * (((factNat m : Nat) : Rat))⁻¹) := by
            rw [hc_m]; grind
      _ = (((r.den ^ N : Nat) : Rat) * (((factNat m : Nat) : Rat))⁻¹) *
            ((((factNat m : Nat) : Rat) * ((factQuot m w : Nat) : Rat)) *
              hasseEval (intPolyToRat (hmIntPoly n m i r)) (((k : Nat) : Rat) * r) w) := by
            generalize (((factNat m : Nat) : Rat))⁻¹ = Mi
            generalize ((factNat m : Nat) : Rat) = M
            generalize ((factQuot m w : Nat) : Rat) = Q
            generalize ((r.den ^ N : Nat) : Rat) = D
            grind
  · simp only [hmw, ↓reduceIte]
    change (0 : Rat) = _
    -- When `r = 0`: wait! When `r = 0` and `w < m`: `k * 0 = 0`, and `hmIntPoly_origin_vanishing`
    -- ALREADY proved `hasseEval _ 0 w = polyCoeff _ w = 0` for `w < m`!
    -- And when `r ≠ 0`: `hmIntPoly_node_jets` proved `hasseEval _ (k * r) w = 0` for `w < m`!
    by_cases hr0 : r = 0
    · subst hr0
      have h0 : ((k : Nat) : Rat) * 0 = 0 := by grind
      rw [h0, hasseEval_at_zero, hmIntPoly_origin_vanishing n m i 0 w (by omega)]
      grind
    · rcases hmIntPoly_node_jets (n := n) (m := m) (i := i) hr0 hi with ⟨hvan, _⟩
      have hlt : w < (if k == i then m else m + 1) := by split <;> omega
      rw [hvan k hk w hlt]
      grind

/-- Distinctness of rational nodes `[0 * r, 1 * r, ..., u * r]` when `r ≠ 0`. -/
def hmNodesList (r : Rat) : Nat → List Rat
  | 0 => [((0 : Nat) : Rat) * r]
  | k + 1 => hmNodesList r k ++ [((k + 1 : Nat) : Rat) * r]

/-- Membership, `Nodup`, and uniform multiplicity sum of `hmNodesList r u`. -/
theorem hmNodesList_spec {r : Rat} (hr : r ≠ 0) (mult_val : Nat) :
    ∀ u : Nat,
      (∀ k ≤ u, (((k : Nat) : Rat) * r) ∈ hmNodesList r u) ∧
      (∀ x ∈ hmNodesList r u, ∃ k ≤ u, x = ((k : Nat) : Rat) * r) ∧
      (hmNodesList r u).Nodup ∧
      natListSum ((hmNodesList r u).map (fun _ => mult_val)) = (u + 1) * mult_val
  | 0 => by
    unfold hmNodesList
    refine ⟨?_, ?_, by simp, ?_⟩
    · intro k hk0; have hk : k = 0 := (by omega); subst hk; exact List.mem_singleton.mpr rfl
    · intro x hx; simp only [List.mem_singleton] at hx; exact ⟨0, Nat.le_refl 0, hx⟩
    · simp [natListSum]
  | k + 1 => by
    rcases hmNodesList_spec hr mult_val k with ⟨hmem, hinv, hnd, hsum⟩
    unfold hmNodesList
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro j hj
      by_cases hjk : j ≤ k
      · exact List.mem_append_left _ (hmem j hjk)
      · have hjeq : j = k + 1 := by omega
        subst hjeq
        exact List.mem_append_right _ List.mem_cons_self
    · intro x hx
      cases List.mem_append.mp hx with
      | inl hl =>
        rcases hinv x hl with ⟨j, hjk, hxj⟩
        exact ⟨j, by omega, hxj⟩
      | inr hr_mem =>
        simp only [List.mem_singleton] at hr_mem
        exact ⟨k + 1, Nat.le_refl _, hr_mem⟩
    · rw [List.nodup_append]
      refine ⟨hnd, by simp, ?_⟩
      intro x hx y hy hxy
      simp only [List.mem_singleton] at hy
      subst hy; subst hxy
      rcases hinv (((k + 1 : Nat) : Rat) * r) hx with ⟨j, hjk, heq⟩
      have hdiff0 : (((k + 1 : Nat) : Rat) - ((j : Nat) : Rat)) * r = 0 := by grind
      have hknz : ((k + 1 : Nat) : Rat) - ((j : Nat) : Rat) ≠ 0 := by
        have hlt := Rat.natCast_lt_natCast.mpr (show j < k + 1 by omega)
        grind
      have hp := rat_mul_pos (ratAbs_pos_of_ne_zero hknz) (ratAbs_pos_of_ne_zero hr)
      rw [← ratAbs_mul, hdiff0] at hp
      have ha0 : ratAbs 0 = 0 := by unfold ratAbs; split <;> grind
      rw [ha0] at hp; grind
    · have hsum_app : ∀ A B : List Nat, natListSum (A ++ B) = natListSum A + natListSum B := by
        intro A B; induction A with
        | nil => simp [natListSum]
        | cons a as iha => simp only [List.cons_append, natListSum, iha]; omega
      rw [List.map_append, hsum_app, hsum]
      change (k + 1) * mult_val + (mult_val + 0) = ((k + 1) + 1) * mult_val
      rw [Nat.succ_mul (k + 1) mult_val]
      omega

/-- Linear combination of polynomials `∑_{i < L} c_i • P_i`. -/
def polyLinComb (c : Nat → Rat) (P : Nat → List Rat) : Nat → List Rat
  | 0 => []
  | k + 1 => polyAdd (polyLinComb c P k) (polyScale (c k) (P k))

/-- `hasseEval` distributes linearly across `polyLinComb`. -/
theorem hasseEval_polyLinComb (c : Nat → Rat) (P : Nat → List Rat) (x : Rat) (w : Nat) :
    ∀ L : Nat,
      hasseEval (polyLinComb c P L) x w =
        finSum L (fun i => c i * hasseEval (P i) x w)
  | 0 => by
    unfold polyLinComb hasseEval
    rw [taylorShift_nil, polyCoeff_nil, finSum_zero]
  | k + 1 => by
    unfold polyLinComb
    rw [hasseEval_add, hasseEval_scale, hasseEval_polyLinComb c P x w k, finSum_succ]

/-- Degree bound for `polyLinComb`. -/
theorem polyBoundedDeg_polyLinComb (c : Nat → Rat) (P : Nat → List Rat) (N : Nat) :
    ∀ L : Nat, (∀ i < L, PolyBoundedDeg (P i) N) → PolyBoundedDeg (polyLinComb c P L) N
  | 0, _ => fun _ _ => rfl
  | k + 1, hP => by
    intro j hj
    unfold polyLinComb
    rw [polyCoeff_add,
        polyBoundedDeg_polyLinComb c P N k (fun i hi => hP i (Nat.lt_succ_of_lt hi)) j hj,
        polyCoeff_scale, hP k (Nat.lt_succ_self k) j hj]
    grind

/-- **Zero-Calculus Hermite–Mahler Simultaneous Padé Determinant Non-Vanishing
(`hermite_mahler_pade_det_ne_zero`)**:
For **every** degree `n ≥ 1`, **every** integer order `m ≥ 1` (composite or prime), and **every**
non-zero rational `r ∈ ℚ \ {0}`, the `(n + 1) × (n + 1)` integer Padé matrix `hmPadeIntEntry n m r`
has strictly non-zero determinant! -/
theorem hermite_mahler_pade_det_ne_zero {n m : Nat} {r : Rat}
    (_hn : 1 ≤ n) (hm : 1 ≤ m) (hr : r ≠ 0) :
    ratDet (n + 1) (fun i k => (hmPadeIntEntry n m r i k : Rat)) ≠ 0 := by
  let N : Nat := (n + 1) * (m + 1) - 1
  let G : Nat → List Rat := fun i => intPolyToRat (hmIntPoly n m i r)
  let F : Nat → List Rat := fun i => hmDiffSum N (G i)
  let s : Rat := ((r.den ^ N : Nat) : Rat) / ((factNat m : Nat) : Rat)
  have hs_pos : (0 : Rat) < s := by
    unfold s
    rw [Rat.div_def]
    exact rat_mul_pos (rat_natCast_pos (Nat.pow_pos (Nat.pos_of_ne_zero r.den_nz)))
      (rat_inv_pos (rat_natCast_pos (hms_factNat_pos m)))
  have hs_nz : s ≠ 0 := rat_ne_zero_of_pos hs_pos
  -- Suppose `ratDet (n + 1) M = 0`; then `ratTranspose M` has a non-zero kernel vector `c`!
  intro hdet0
  have htr_det0 : ratDet (n + 1) (ratTranspose (fun i k => (hmPadeIntEntry n m r i k : Rat))) = 0 := by
    rw [ratDet_transpose]; exact hdet0
  rcases exists_kernel_of_ratDet_eq_zero n
    (ratTranspose (fun i k => (hmPadeIntEntry n m r i k : Rat))) htr_det0 with
    ⟨c, ⟨i₀, hi₀, hci₀_nz⟩, hc_ker⟩
  have hbdG : ∀ i < n + 1, PolyBoundedDeg (G i) N := by
    intro i hi
    unfold G hmIntPoly
    have hdeg : hmDegUpTo m i n = N := by
      have h := hmDegUpTo_eq (m := m) (i := i) hm n
      have hle : i ≤ n := by omega
      simp only [hle, ↓reduceIte] at h
      exact h
    rw [← hdeg]
    exact (hmIntPolyAux_deg_and_L1 n m i r.num r.den n (Nat.le_refl n)).1
  have hbdF : ∀ i < n + 1, PolyBoundedDeg (F i) N :=
    fun i hi => polyBoundedDeg_hmDiffSum (hbdG i hi) N
  let F_comb : List Rat := polyLinComb c F (n + 1)
  let G_comb : List Rat := polyLinComb c G (n + 1)
  have hbd_Fc : PolyBoundedDeg F_comb N := polyBoundedDeg_polyLinComb c F N (n + 1) hbdF
  -- 1. `F_comb` satisfies the ODE `D^{(w)} F_comb(x) - (w + 1) D^{(w + 1)} F_comb(x) = D^{(w)} G_comb(x)`!
  have hFc_ode : ∀ (x : Rat) (w : Nat),
      hasseEval F_comb x w - ((w + 1 : Nat) : Rat) * hasseEval F_comb x (w + 1) =
        hasseEval G_comb x w := by
    intro x w
    unfold F_comb G_comb
    rw [hasseEval_polyLinComb, hasseEval_polyLinComb, hasseEval_polyLinComb,
        ← finSum_const_mul, ← nbr_finSum_sub]
    refine finSum_congr (n + 1) ?_
    intro i hi
    have hode_i := hmDiffSum_hasse_ode (hbdG i hi) x w
    unfold F
    rw [← hode_i]
    grind
  -- 2. From `hc_ker`, `F_comb(k * r) = 0` for all `k ≤ n`!
  have hFc_roots : ∀ k ≤ n, hasseEval F_comb (((k : Nat) : Rat) * r) 0 = 0 := by
    intro k hk
    have hrow := hc_ker k (by omega)
    unfold ratTranspose at hrow
    have hbridge :
        finSum (n + 1) (fun i => (hmPadeIntEntry n m r i k : Rat) * c i) =
        s * hasseEval F_comb (((k : Nat) : Rat) * r) 0 := by
      unfold F_comb
      rw [hasseEval_polyLinComb, ← finSum_const_mul]
      refine finSum_congr (n + 1) ?_
      intro i hi
      rw [hmPadeIntEntry_cast_eq hm (by omega) hk r, hasseEval_zero]
      unfold s F G N
      grind
    rw [hbridge] at hrow
    have hc_s := Rat.inv_mul_cancel s hs_nz
    calc hasseEval F_comb (((k : Nat) : Rat) * r) 0
        = (s⁻¹ * s) * hasseEval F_comb (((k : Nat) : Rat) * r) 0 := by rw [hc_s]; grind
      _ = s⁻¹ * (s * hasseEval F_comb (((k : Nat) : Rat) * r) 0) := by grind
      _ = 0 := by rw [hrow]; grind
  -- 3. `G_comb` vanishes to order `m` at every node `k * r` (`k ≤ n`)!
  have hGc_van : ∀ k ≤ n, ∀ w < m, hasseEval G_comb (((k : Nat) : Rat) * r) w = 0 := by
    intro k hk w hw
    unfold G_comb
    rw [hasseEval_polyLinComb]
    have hz : finSum (n + 1) (fun i => c i * hasseEval (G i) (((k : Nat) : Rat) * r) w) =
        finSum (n + 1) (fun _ => 0) :=
      finSum_congr (n + 1) (fun i hi => by
        rcases hmIntPoly_node_jets (n := n) (m := m) (i := i) hr (by omega) with ⟨hvan, _⟩
        have hlt : w < (if k == i then m else m + 1) := by split <;> omega
        unfold G
        rw [hvan k hk w hlt]; grind)
    rw [hz, finSum_const_zero]
  -- 4. Propagate `F_comb` vanishing from order `1` to order `m + 1` at every node `k * r` (`k ≤ n`)!
  have hFc_jet : ∀ k ≤ n, ∀ w < m + 1, hasseEval F_comb (((k : Nat) : Rat) * r) w = 0 := by
    intro k hk w hw
    have hind_w : ∀ t : Nat, t ≤ m → hasseEval F_comb (((k : Nat) : Rat) * r) t = 0 := by
      intro t; induction t with
      | zero => intro _; exact hFc_roots k hk
      | succ u ihu =>
        intro hum
        have hprev0 := ihu (by omega)
        have hG0 := hGc_van k hk u (by omega)
        have hode := hFc_ode (((k : Nat) : Rat) * r) u
        rw [hprev0, hG0] at hode
        have hu1_pos : (0 : Rat) < ((u + 1 : Nat) : Rat) := rat_natCast_pos (Nat.succ_pos u)
        have hc_u1 := Rat.inv_mul_cancel ((u + 1 : Nat) : Rat) (rat_ne_zero_of_pos hu1_pos)
        have hprod0 : ((u + 1 : Nat) : Rat) * hasseEval F_comb (((k : Nat) : Rat) * r) (u + 1) = 0 := by
          grind
        calc hasseEval F_comb (((k : Nat) : Rat) * r) (u + 1)
            = ((((u + 1 : Nat) : Rat))⁻¹ * ((u + 1 : Nat) : Rat)) *
                hasseEval F_comb (((k : Nat) : Rat) * r) (u + 1) := by rw [hc_u1]; grind
          _ = (((u + 1 : Nat) : Rat))⁻¹ *
                (((u + 1 : Nat) : Rat) * hasseEval F_comb (((k : Nat) : Rat) * r) (u + 1)) := by grind
          _ = 0 := by rw [hprod0]; grind
    exact hind_w w (by omega)
  -- 5. Apply Sprint 7's 1D Multiplicity Zero Estimate: total multiplicity `(n + 1)(m + 1) > N`!
  rcases hmNodesList_spec hr (m + 1) n with ⟨_, hinv, hnd_nodes, hsum_nodes⟩
  have hFc_zero : PolyIsZero F_comb := by
    refine zero_of_jet_multiplicity_gt_deg (hmNodesList r n) hnd_nodes
      (fun _ => m + 1) F_comb N hbd_Fc ?_ ?_
    · intro α hα w hw
      rcases hinv α hα with ⟨k, hkn, rfl⟩
      exact hFc_jet k hkn w hw
    · rw [hsum_nodes]
      have hpos : 1 ≤ (n + 1) * (m + 1) := Nat.mul_pos (by omega) (by omega)
      unfold N; omega
  -- 6. Hence `hasseEval G_comb (i₀ * r) m = 0`, contradicting `c i₀ ≠ 0`!
  have hFc_hasse0 : ∀ x w, hasseEval F_comb x w = 0 := by
    intro x w
    unfold hasseEval
    exact taylorShift_of_isZero F_comb x hFc_zero w
  have hGc_i₀ : hasseEval G_comb (((i₀ : Nat) : Rat) * r) m = 0 := by
    rw [← hFc_ode (((i₀ : Nat) : Rat) * r) m, hFc_hasse0, hFc_hasse0]
    grind
  unfold G_comb at hGc_i₀
  rw [hasseEval_polyLinComb] at hGc_i₀
  -- Isolate `i = i₀` in `∑_{i < n + 1} c i * hasseEval (G i) (i₀ * r) m = 0`!
  have hpoint_sum : ∀ L : Nat, L ≤ n + 1 →
      finSum L (fun i => c i * hasseEval (G i) (((i₀ : Nat) : Rat) * r) m) =
        (if i₀ < L then c i₀ * hasseEval (G i₀) (((i₀ : Nat) : Rat) * r) m else 0) := by
    intro L hL; induction L with
    | zero => simp [finSum]
    | succ u ihu =>
      rw [finSum_succ, ihu (by omega)]
      by_cases heq : u = i₀
      · subst heq
        have hnlt : ¬ (u < u) := Nat.lt_irrefl u
        have hlt1 : u < u + 1 := Nat.lt_succ_self u
        simp [hnlt, hlt1]; grind
      · rcases hmIntPoly_node_jets (n := n) (m := m) (i := u) hr (by omega) with ⟨hvan_u, _⟩
        have hb : (i₀ == u) = false := by
          cases h : (i₀ == u)
          · rfl
          · exact absurd (eq_of_beq h).symm heq
        have hGu0 : hasseEval (G u) (((i₀ : Nat) : Rat) * r) m = 0 := by
          unfold G
          exact hvan_u i₀ (by omega) m (by rw [hb]; simp)
        rw [hGu0]
        by_cases hlt : i₀ < u
        · have hlt1 : i₀ < u + 1 := by omega
          simp [hlt, hlt1]; grind
        · have hn1 : ¬ (i₀ < u + 1) := by omega
          simp [hlt, hn1]; grind
  rw [hpoint_sum (n + 1) (Nat.le_refl _)] at hGc_i₀
  simp only [hi₀, ↓reduceIte] at hGc_i₀
  rcases hmIntPoly_node_jets (n := n) (m := m) (i := i₀) hr (by omega) with ⟨_, hdiag_nz⟩
  have hGi₀_nz : hasseEval (G i₀) (((i₀ : Nat) : Rat) * r) m ≠ 0 := hdiag_nz
  have hp := rat_mul_pos (ratAbs_pos_of_ne_zero hci₀_nz) (ratAbs_pos_of_ne_zero hGi₀_nz)
  rw [← ratAbs_mul, hGc_i₀] at hp
  have ha0 : ratAbs 0 = 0 := by unfold ratAbs; split <;> grind
  rw [ha0] at hp; grind

/-! ### 4. Constructive Minimal-Order Cascade, Transcendence of `exp(r)` & Mahler's `e ∈ S` -/

/-- Bounded search starting at `cur` for the first `m` satisfying `K₀ * H * A ^ (m + 1) ≤ factNat m`. -/
def findMahlerOrder (K₀ H A : Nat) : Nat → Nat → Nat
  | cur, 0 => cur
  | cur, fuel + 1 =>
    if K₀ * H * (A ^ (cur + 1)) ≤ factNat cur then cur
    else findMahlerOrder K₀ H A (cur + 1) fuel

/-- Constructive minimal-order selector `chooseMahlerOrder K₀ H A`. -/
def chooseMahlerOrder (K₀ H A : Nat) : Nat :=
  let M : Nat := K₀ * H * A * ((2 * A) ^ (2 * A)) + 1
  findMahlerOrder K₀ H A 1 M

/-- Two-sided factorial sandwich of `chooseMahlerOrder K₀ H A`:
for `1 ≤ K₀`, `1 ≤ H`, `1 ≤ A`, `m = chooseMahlerOrder K₀ H A` satisfies:
`1 ≤ m`, `K₀ * H * A ^ (m + 1) ≤ factNat m`, and `factNat (m - 1) ≤ K₀ * H * A ^ m`! -/
theorem chooseMahlerOrder_spec {K₀ H A : Nat}
    (hK₀ : 1 ≤ K₀) (hH : 1 ≤ H) (hA : 1 ≤ A) :
    let m := chooseMahlerOrder K₀ H A
    1 ≤ m ∧
    K₀ * H * (A ^ (m + 1)) ≤ factNat m ∧
    factNat (m - 1) ≤ K₀ * H * (A ^ m) := by
  let M : Nat := K₀ * H * A * ((2 * A) ^ (2 * A)) + 1
  have hM_good : K₀ * H * (A ^ (M + 1)) ≤ factNat M := by
    have h2A1 : 1 ≤ 2 * A := by omega
    have hdom := pow_le_self_pow_mul_factNat h2A1 M
    rw [nbr_nat_mul_pow 2 A M] at hdom
    have hM_lt : K₀ * H * A * ((2 * A) ^ (2 * A)) ≤ 2 ^ M := by
      have hlt := hms_lt_two_pow (K₀ * H * A * ((2 * A) ^ (2 * A)))
      have hmon := nat_pow_mono_exp (b := 2) (by decide : 1 ≤ 2) (show K₀ * H * A * ((2 * A) ^ (2 * A)) ≤ M by
        unfold M; omega)
      omega
    -- Multiply `K₀ * H * A * (2A)^{2A} ≤ 2^M` by `A^M`!
    have hm1 := Nat.mul_le_mul_right (A ^ M) hM_lt
    have hm2 := Nat.le_trans hm1 hdom
    -- Cancel `(2A)^{2A} > 0`!
    have hpos_2A : 0 < (2 * A) ^ (2 * A) := Nat.pow_pos (by omega)
    apply Nat.le_of_mul_le_mul_left _ hpos_2A
    rw [Nat.pow_succ A M]
    calc ((2 * A) ^ (2 * A)) * (K₀ * H * (A ^ M * A))
        = (K₀ * H * A * ((2 * A) ^ (2 * A))) * (A ^ M) := by
            grind
      _ ≤ ((2 * A) ^ (2 * A)) * factNat M := hm2
  -- Structural induction on `fuel` for `findMahlerOrder`!
  have hloop : ∀ (fuel cur : Nat),
      1 ≤ cur →
      (cur ≤ 1 ∨ factNat (cur - 1) < K₀ * H * (A ^ cur)) →
      cur + fuel = M + 1 →
      let m := findMahlerOrder K₀ H A cur fuel
      1 ≤ m ∧
      K₀ * H * (A ^ (m + 1)) ≤ factNat m ∧
      factNat (m - 1) ≤ K₀ * H * (A ^ m) := by
    intro fuel; induction fuel with
    | zero =>
      intro cur hcur1 hprev hsum
      have hcur_eq : cur = M + 1 := by omega
      unfold findMahlerOrder
      dsimp only
      refine ⟨hcur1, ?_, ?_⟩
      · -- Wait: `cur = M + 1` means `hprev` would say `factNat M < K₀ * H * A^(M+1)`, contradicting `hM_good`!
        cases hprev with
        | inl hle1 =>
          have hM0 : M = 0 := by omega
          unfold M at hM0; omega
        | inr hlt_M =>
          rw [hcur_eq, Nat.add_sub_cancel] at hlt_M
          omega
      · cases hprev with
        | inl hle1 =>
          have hc1 : cur = 1 := by omega
          rw [hc1]; simp [factNat_zero_eq]
          exact Nat.mul_pos (Nat.mul_pos hK₀ hH) hA
        | inr hlt => omega
    | succ f' ihf =>
      intro cur hcur1 hprev hsum
      unfold findMahlerOrder
      by_cases hgood : K₀ * H * (A ^ (cur + 1)) ≤ factNat cur
      · dsimp only
        rw [ite_eq_left_iff.mpr (fun h => absurd hgood h)]
        refine ⟨hcur1, hgood, ?_⟩
        cases hprev with
        | inl hle1 =>
          have hc1 : cur = 1 := by omega
          rw [hc1]; simp [factNat_zero_eq]
          exact Nat.mul_pos (Nat.mul_pos hK₀ hH) hA
        | inr hlt => omega
      · simp only [hgood, ↓reduceIte]
        have hlt_cur : factNat cur < K₀ * H * (A ^ (cur + 1)) := by omega
        exact ihf (cur + 1) (by omega)
          (Or.inr (by simp only [Nat.add_sub_cancel]; exact hlt_cur))
          (by omega)
  exact hloop M 1 (Nat.le_refl 1) (Or.inl (Nat.le_refl 1)) (by omega)

/-- Formal length vs degree: every `P : List Int` satisfies `P.length ≤ polyDeg P + 1`. -/
theorem listInt_length_le_polyDeg_succ :
    ∀ P : List Int, P.length ≤ polyDeg P + 1
  | [] => by simp [polyDeg]
  | [_] => by simp [polyDeg]
  | _ :: c₁ :: rest => by unfold polyDeg; simp

/-- Every coefficient of `P : List Int` has `natAbs ≤ intPolyHeight P`, and `1 ≤ intPolyHeight P`. -/
theorem hms_hms_intPolyCoeff_natAbs_le_height :
    ∀ (P : List Int),
      1 ≤ intPolyHeight P ∧
      ∀ k : Nat, (hms_intPolyCoeff P k).natAbs ≤ intPolyHeight P
  | [] => ⟨Nat.le_refl 1, fun _ => by simp [hms_intPolyCoeff, intPolyHeight]⟩
  | c :: cs => by
    rcases hms_hms_intPolyCoeff_natAbs_le_height cs with ⟨h1, hcoeff⟩
    unfold intPolyHeight
    refine ⟨Nat.le_trans h1 (Nat.le_max_right _ _), ?_⟩
    intro k
    cases k with
    | zero => exact Nat.le_max_left c.natAbs (intPolyHeight cs)
    | succ u => exact Nat.le_trans (hcoeff u) (Nat.le_max_right _ _)

/-- Upper bound on `(hmPadeIntEntry n m r i 0).natAbs` in terms of `m` (`1 ≤ n`, `1 ≤ m`, `i ≤ n`):
`(hmPadeIntEntry n m r i 0).natAbs ≤ B_base ^ (m + 1) * (m + 1) ^ (n + 1) * (factNat m) ^ n`. -/
theorem hmPadeIntEntry_col0_natAbs_bound {n m i : Nat} (_hn : 1 ≤ n) (hm : 1 ≤ m) (hi : i ≤ n) (r : Rat) :
    let B_base : Nat := (8 * r.den * (n * r.num.natAbs + r.den) * (n + 1)) ^ (n + 1)
    (hmPadeIntEntry n m r i 0).natAbs ≤
      (B_base ^ (m + 1)) * ((m + 1) ^ (n + 1)) * ((factNat m) ^ n) := by
  intro B_base
  let N : Nat := (n + 1) * (m + 1) - 1
  have hN_le : N + 1 = (n + 1) * (m + 1) := by
    have hp : 1 ≤ (n + 1) * (m + 1) := Nat.mul_pos (by omega) (by omega)
    unfold N; omega
  have hdeg_eq : hmDegUpTo m i n = N := by
    have h := hmDegUpTo_eq (m := m) (i := i) hm n
    simp only [hi, ↓reduceIte] at h; exact h
  have hL1 : hms_intPolyL1 (hmIntPoly n m i r) ≤ (n * r.num.natAbs + r.den) ^ N := by
    unfold hmIntPoly
    rw [← hdeg_eq]
    exact (hmIntPolyAux_deg_and_L1 n m i r.num r.den n (Nat.le_refl n)).2
  have hbinom_le_2pow : ∀ j w : Nat, certBinom j w ≤ 2 ^ j := by
    intro j; induction j with
    | zero => intro w; cases w with | zero => exact Nat.le_refl 1 | succ _ => exact Nat.zero_le 1
    | succ u ihu =>
      intro w; cases w with
      | zero =>
        have hc0 : certBinom (u + 1) 0 = 1 := rfl
        rw [hc0]; exact Nat.pow_pos (by decide)
      | succ v =>
        change certBinom u v + certBinom u (v + 1) ≤ 2 ^ (u + 1)
        have h1 := ihu v
        have h2 := ihu (v + 1)
        rw [Nat.pow_succ]; omega
  have hcoeff_le_L1 : ∀ (Q : List Int) (j : Nat), (hms_intPolyCoeff Q j).natAbs ≤ hms_intPolyL1 Q := by
    intro Q; induction Q with
    | nil => intro _; simp [hms_intPolyCoeff, hms_intPolyL1]
    | cons c cs ih =>
      intro j; cases j with
      | zero => simp [hms_intPolyCoeff, hms_intPolyL1]
      | succ u => dsimp [hms_intPolyCoeff, hms_intPolyL1]; have := ih u; omega
  have hint_tri : ∀ (L : Nat) (g : Nat → Int),
      (intFinSum L g).natAbs ≤ natFinSum L (fun j => (g j).natAbs) := by
    intro L g; induction L with
    | zero => exact Nat.le_refl 0
    | succ u ihu =>
      simp only [intFinSum_succ, natFinSum_succ]
      have ht := Int.natAbs_add_le (intFinSum u g) (g u)
      omega
  have hnat_const_bound : ∀ (L C : Nat) (f : Nat → Nat),
      (∀ j < L, f j ≤ C) → natFinSum L f ≤ L * C := by
    intro L C f hf; induction L with
    | zero => simp [natFinSum]
    | succ u ihu =>
      simp only [natFinSum_succ, Nat.succ_mul]
      exact Nat.add_le_add (ihu (fun j hj => hf j (Nat.lt_succ_of_lt hj)))
        (hf u (Nat.lt_succ_self u))
  let Q := hmIntPoly n m i r
  have hclear_bound : ∀ w : Nat,
      (clearedHasseInt Q N ((0 : Int) * r.num) r.den w).natAbs ≤
        (N + 1) * ((2 * r.den * (n * r.num.natAbs + r.den)) ^ N) := by
    intro w
    simp only [Int.zero_mul]
    unfold clearedHasseInt
    refine Nat.le_trans (hint_tri (N + 1) _) ?_
    refine hnat_const_bound (N + 1) _ _ ?_
    intro j hj
    split
    · rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul]
      have h0pow : ((0 : Int) ^ (j - w)).natAbs ≤ 1 := by
        cases (j - w) with
        | zero => decide
        | succ _ => simp [Int.pow_succ]
      have hd_pow : (((r.den : Int) ^ (N - (j - w)))).natAbs ≤ r.den ^ N := by
        rw [bml_int_pow_natAbs]
        have hd_abs : ((r.den : Int)).natAbs = r.den := rfl
        rw [hd_abs]
        exact nat_pow_mono_exp (Nat.pos_of_ne_zero r.den_nz) (by omega)
      have hb_pow : (((certBinom j w : Nat) : Int)).natAbs ≤ 2 ^ N := by
        have hba : (((certBinom j w : Nat) : Int)).natAbs = certBinom j w := rfl
        rw [hba]
        exact Nat.le_trans (hbinom_le_2pow j w) (nat_pow_mono_exp (by decide) (by omega))
      have hq_le : (hms_intPolyCoeff Q j).natAbs ≤ (n * r.num.natAbs + r.den) ^ N :=
        Nat.le_trans (hcoeff_le_L1 Q j) hL1
      have hprod4 :
          (((certBinom j w : Nat) : Int)).natAbs * (hms_intPolyCoeff Q j).natAbs *
            ((0 : Int) ^ (j - w)).natAbs * (((r.den : Int) ^ (N - (j - w)))).natAbs ≤
          (2 ^ N) * ((n * r.num.natAbs + r.den) ^ N) * 1 * (r.den ^ N) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hb_pow hq_le) h0pow) hd_pow
      have hcomb : (2 ^ N) * ((n * r.num.natAbs + r.den) ^ N) * 1 * (r.den ^ N) =
          (2 * r.den * (n * r.num.natAbs + r.den)) ^ N := by
        rw [Nat.mul_one, nbr_nat_mul_pow (2 * r.den) _ N, nbr_nat_mul_pow 2 r.den N]
        grind
      rw [hcomb] at hprod4
      exact hprod4
    · exact Nat.zero_le _
  have hfq_bound : factQuot m N ≤
      ((n + 1) ^ ((n + 1) * (m + 1))) * ((m + 1) ^ (n + 1)) * ((factNat m) ^ n) := by
    have hfq_mono : factQuot m N ≤ factQuot m ((n + 1) * (m + 1)) := by
      rw [← hN_le]; exact factQuot_mono m (Nat.le_succ N)
    apply Nat.le_trans hfq_mono
    have hfm_pos : 0 < factNat m := hms_factNat_pos m
    apply Nat.le_of_mul_le_mul_left _ hfm_pos
    have hm_le : m ≤ (n + 1) * (m + 1) := by
      calc m ≤ 1 * (m + 1) := by omega
        _ ≤ (n + 1) * (m + 1) := Nat.mul_le_mul_right _ (by omega)
    rw [factNat_mul_factQuot m _ hm_le]
    have hmult := factNat_mul_le_pow_mul_factNat_pow n (m + 1)
    have hfm1_pow : (factNat (m + 1)) ^ (n + 1) =
        ((m + 1) ^ (n + 1)) * (factNat m) * ((factNat m) ^ n) := by
      rw [factNat_succ_eq, nbr_nat_mul_pow (m + 1) (factNat m) (n + 1), Nat.pow_succ (factNat m) n]
      grind
    rw [hfm1_pow] at hmult
    calc factNat ((n + 1) * (m + 1))
        ≤ (n + 1) ^ ((n + 1) * (m + 1)) * ((m + 1) ^ (n + 1) * factNat m * (factNat m) ^ n) := hmult
      _ = factNat m *
            (((n + 1) ^ ((n + 1) * (m + 1))) * ((m + 1) ^ (n + 1)) * ((factNat m) ^ n)) := by
          grind
  unfold hmPadeIntEntry
  dsimp only
  refine Nat.le_trans (hint_tri (N + 1) _) ?_
  have hterm_le :
      natFinSum (N + 1) (fun w =>
        (if m ≤ w then
          ((factQuot m w : Nat) : Int) * clearedHasseInt Q N ((0 : Int) * r.num) r.den w
         else 0).natAbs) ≤
      (N + 1) * (factQuot m N * ((N + 1) * ((2 * r.den * (n * r.num.natAbs + r.den)) ^ N))) := by
    refine hnat_const_bound (N + 1) _ _ ?_
    intro w hw
    by_cases hmw : m ≤ w
    · simp only [hmw, ↓reduceIte, Int.natAbs_mul]
      have hfqa : (((factQuot m w : Nat) : Int)).natAbs = factQuot m w := rfl
      rw [hfqa]
      exact Nat.mul_le_mul (factQuot_mono m (by omega)) (hclear_bound w)
    · simp [hmw]
  refine Nat.le_trans hterm_le ?_
  -- Absorb `(N + 1) * (N + 1) * (2 * d * L)^N * (n + 1)^{N + 1}` into `B_base ^ (m + 1)`!
  have hpow_mul_exp : ∀ (a u v : Nat), (a ^ u) ^ v = a ^ (u * v) := by
    intro a u v; induction v with
    | zero => simp
    | succ r ihr => rw [Nat.pow_succ, ihr, Nat.mul_succ, Nat.pow_add]
  have hB_pow : B_base ^ (m + 1) =
      (2 ^ (N + 1)) * (2 ^ (N + 1)) *
        ((2 * r.den * (n * r.num.natAbs + r.den)) ^ (N + 1)) *
        ((n + 1) ^ (N + 1)) := by
    unfold B_base
    rw [hpow_mul_exp, ← hN_le]
    have h8 : 8 * r.den * (n * r.num.natAbs + r.den) * (n + 1) =
        2 * 2 * (2 * r.den * (n * r.num.natAbs + r.den)) * (n + 1) := by
      grind
    rw [h8,
        nbr_nat_mul_pow (2 * 2 * (2 * r.den * (n * r.num.natAbs + r.den))) (n + 1) (N + 1),
        nbr_nat_mul_pow (2 * 2) (2 * r.den * (n * r.num.natAbs + r.den)) (N + 1),
        nbr_nat_mul_pow 2 2 (N + 1)]
  have hN_2pow : N + 1 ≤ 2 ^ (N + 1) := Nat.le_of_lt (hms_lt_two_pow (N + 1))
  have hd_pos : 1 ≤ r.den := Nat.pos_of_ne_zero r.den_nz
  have h2dL_pos : 1 ≤ 2 * r.den * (n * r.num.natAbs + r.den) := by
    have hL_pos : 1 ≤ n * r.num.natAbs + r.den := by omega
    exact Nat.mul_pos (by omega) hL_pos
  have h2dL_mono :
      (2 * r.den * (n * r.num.natAbs + r.den)) ^ N ≤
        (2 * r.den * (n * r.num.natAbs + r.den)) ^ (N + 1) :=
    nat_pow_mono_exp h2dL_pos (Nat.le_succ N)
  rw [← hN_le] at hfq_bound
  have hstep1 :
      (N + 1) * (factQuot m N * ((N + 1) * ((2 * r.den * (n * r.num.natAbs + r.den)) ^ N))) ≤
      (N + 1) * ((((n + 1) ^ (N + 1)) * ((m + 1) ^ (n + 1)) * ((factNat m) ^ n)) *
        ((N + 1) * ((2 * r.den * (n * r.num.natAbs + r.den)) ^ N))) :=
    Nat.mul_le_mul_left (N + 1) (Nat.mul_le_mul_right _ hfq_bound)
  refine Nat.le_trans hstep1 ?_
  have hcore_le :
      (N + 1) * (N + 1) * ((2 * r.den * (n * r.num.natAbs + r.den)) ^ N) * ((n + 1) ^ (N + 1)) ≤
      B_base ^ (m + 1) := by
    rw [hB_pow]
    exact Nat.mul_le_mul_right ((n + 1) ^ (N + 1))
      (Nat.mul_le_mul (Nat.mul_le_mul hN_2pow hN_2pow) h2dL_mono)
  calc (N + 1) * ((((n + 1) ^ (N + 1)) * ((m + 1) ^ (n + 1)) * ((factNat m) ^ n)) *
          ((N + 1) * ((2 * r.den * (n * r.num.natAbs + r.den)) ^ N)))
      = ((N + 1) * (N + 1) * ((2 * r.den * (n * r.num.natAbs + r.den)) ^ N) * ((n + 1) ^ (N + 1))) *
          (((m + 1) ^ (n + 1)) * ((factNat m) ^ n)) := by
          grind
    _ ≤ (B_base ^ (m + 1)) * (((m + 1) ^ (n + 1)) * ((factNat m) ^ n)) :=
        Nat.mul_le_mul_right _ hcore_le
    _ = (B_base ^ (m + 1)) * ((m + 1) ^ (n + 1)) * ((factNat m) ^ n) := by
        simp [Nat.mul_assoc]

/-- Polynomial-in-`H` factorial cascade (`mahler_factorial_cascade`):
whenever `1 ≤ n`, `1 ≤ m`, `1 ≤ K₀`, `1 ≤ H`, `1 ≤ A`, `1 ≤ B_base`, and
`factNat (m - 1) ≤ K₀ * H * A ^ m`, there is an explicit `C_den(n, K₀, A, B_base) ≥ 1`
(independent of `H` and `m`!) such that:
`(B_base ^ (m + 1)) * ((m + 1) ^ (n + 1)) * ((factNat m) ^ n) ≤ C_den * (H ^ (10 * n))`! -/
theorem mahler_factorial_cascade
    {n m K₀ H A B_base : Nat}
    (hn : 1 ≤ n) (hm : 1 ≤ m) (hK₀ : 1 ≤ K₀) (hH : 1 ≤ H)
    (hA : 1 ≤ A) (hB : 1 ≤ B_base)
    (hpred : factNat (m - 1) ≤ K₀ * H * (A ^ m)) :
    let R₁ : Nat := A * A
    let C₁ : Nat := K₀ * K₀ * (R₁ ^ (R₁ + 1))
    let C_den : Nat :=
      (B_base ^ (B_base + 2) * C₁) * ((3 * C₁) ^ (n + 1)) * ((2 * C₁ * C₁) ^ n)
    1 ≤ C_den ∧
    (B_base ^ (m + 1)) * ((m + 1) ^ (n + 1)) * ((factNat m) ^ n) ≤
      C_den * (H ^ (10 * n)) := by
  intro R₁ C₁ C_den
  have hR₁ : 1 ≤ R₁ := Nat.mul_pos hA hA
  have hC₁ : 1 ≤ C₁ := Nat.mul_pos (Nat.mul_pos hK₀ hK₀) (Nat.pow_pos hR₁)
  have hC_den : 1 ≤ C_den := by
    unfold C_den
    exact Nat.mul_pos
      (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos hB) hC₁) (Nat.pow_pos (by omega)))
      (Nat.pow_pos (Nat.mul_pos (by omega) hC₁))
  refine ⟨hC_den, ?_⟩
  have hpow_mono_base : ∀ (a b e : Nat), a ≤ b → a ^ e ≤ b ^ e := by
    intro a b e hab; induction e with
    | zero => exact Nat.le_refl 1
    | succ u ihu => rw [Nat.pow_succ, Nat.pow_succ]; exact Nat.mul_le_mul ihu hab
  have hpow_mul_exp : ∀ (a u v : Nat), (a ^ u) ^ v = a ^ (u * v) := by
    intro a u v; induction v with
    | zero => simp
    | succ r ihr => rw [Nat.pow_succ, ihr, Nat.mul_succ, Nat.pow_add]
  -- 1. Bound `factNat (m - 1) ≤ C₁ * H ^ 2` by squaring `hpred`!
  have hAm_sq : (A ^ m) * (A ^ m) ≤ (R₁ ^ (R₁ + 1)) * factNat (m - 1) := by
    rw [← nbr_nat_mul_pow A A m]
    change R₁ ^ m ≤ (R₁ ^ (R₁ + 1)) * factNat (m - 1)
    have hm_split : m = (m - 1) + 1 := by omega
    conv => lhs; rw [hm_split, Nat.pow_succ]
    have hdom := pow_le_self_pow_mul_factNat hR₁ (m - 1)
    calc R₁ ^ (m - 1) * R₁ ≤ (R₁ ^ R₁ * factNat (m - 1)) * R₁ := Nat.mul_le_mul_right R₁ hdom
      _ = (R₁ ^ R₁ * R₁) * factNat (m - 1) := by grind
      _ = (R₁ ^ (R₁ + 1)) * factNat (m - 1) := by rw [← Nat.pow_succ]
  have hfm1_pos : 0 < factNat (m - 1) := hms_factNat_pos (m - 1)
  have hfm1_le : factNat (m - 1) ≤ C₁ * (H ^ 2) := by
    apply Nat.le_of_mul_le_mul_left _ hfm1_pos
    have hsq := Nat.mul_le_mul hpred hpred
    have hrhs : (K₀ * H * (A ^ m)) * (K₀ * H * (A ^ m)) =
        (K₀ * K₀) * (H ^ 2) * ((A ^ m) * (A ^ m)) := by
      have hH2 : H ^ 2 = H * H := by simp [Nat.pow_succ]
      rw [hH2]; grind
    rw [hrhs] at hsq
    have hsq2 := Nat.le_trans hsq (Nat.mul_le_mul_left ((K₀ * K₀) * (H ^ 2)) hAm_sq)
    calc factNat (m - 1) * factNat (m - 1)
        ≤ ((K₀ * K₀) * (H ^ 2)) * ((R₁ ^ (R₁ + 1)) * factNat (m - 1)) := hsq2
      _ = factNat (m - 1) * (C₁ * (H ^ 2)) := by
          unfold C₁; grind
  -- 2. Bound each of the three factors!
  rcases hms_le_mul_pred_factNat hm with ⟨hm_le2, hm1_le3⟩
  have hfac1 : B_base ^ (m + 1) ≤ (B_base ^ (B_base + 2) * C₁) * (H ^ 2) := by
    have hm1_eq : m + 1 = (m - 1) + 2 := by omega
    rw [hm1_eq, Nat.pow_add]
    have hdom := pow_le_self_pow_mul_factNat hB (m - 1)
    have h1 : B_base ^ (m - 1) * (B_base ^ 2) ≤ (B_base ^ (B_base + 2)) * factNat (m - 1) := by
      rw [Nat.add_comm B_base 2, Nat.pow_add]
      calc B_base ^ (m - 1) * (B_base ^ 2)
          ≤ (B_base ^ B_base * factNat (m - 1)) * (B_base ^ 2) := Nat.mul_le_mul_right _ hdom
        _ = ((B_base ^ 2) * (B_base ^ B_base)) * factNat (m - 1) := by
            grind
    calc B_base ^ (m - 1) * (B_base ^ 2)
        ≤ (B_base ^ (B_base + 2)) * (C₁ * (H ^ 2)) :=
          Nat.le_trans h1 (Nat.mul_le_mul_left _ hfm1_le)
      _ = (B_base ^ (B_base + 2) * C₁) * (H ^ 2) := by simp [Nat.mul_assoc]
  have hfac2 : (m + 1) ^ (n + 1) ≤ ((3 * C₁) ^ (n + 1)) * (H ^ (2 * (n + 1))) := by
    have hbase : m + 1 ≤ (3 * C₁) * (H ^ 2) := by
      calc m + 1 ≤ 3 * (C₁ * (H ^ 2)) := Nat.le_trans hm1_le3 (Nat.mul_le_mul_left 3 hfm1_le)
        _ = (3 * C₁) * (H ^ 2) := by simp [Nat.mul_assoc]
    have hp := hpow_mono_base _ _ (n + 1) hbase
    rw [nbr_nat_mul_pow (3 * C₁) (H ^ 2) (n + 1), hpow_mul_exp H 2 (n + 1)] at hp
    exact hp
  have hfac3 : (factNat m) ^ n ≤ ((2 * C₁ * C₁) ^ n) * (H ^ (4 * n)) := by
    have hfm_eq : factNat m = m * factNat (m - 1) := by
      cases m with
      | zero => omega
      | succ u => simp [factNat_succ_eq]
    have hfm_le : factNat m ≤ (2 * C₁ * C₁) * (H ^ 4) := by
      rw [hfm_eq]
      have h1 : m * factNat (m - 1) ≤ (2 * factNat (m - 1)) * factNat (m - 1) :=
        Nat.mul_le_mul_right _ hm_le2
      have h2 : (2 * (C₁ * (H ^ 2))) * (C₁ * (H ^ 2)) = (2 * C₁ * C₁) * (H ^ 4) := by
        have hH4 : H ^ 4 = (H ^ 2) * (H ^ 2) := by rw [← Nat.pow_add]
        rw [hH4]; grind
      calc m * factNat (m - 1)
          ≤ (2 * factNat (m - 1)) * factNat (m - 1) := h1
        _ ≤ (2 * (C₁ * (H ^ 2))) * (C₁ * (H ^ 2)) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 2 hfm1_le) hfm1_le
        _ = (2 * C₁ * C₁) * (H ^ 4) := h2
    have hp := hpow_mono_base _ _ n hfm_le
    rw [nbr_nat_mul_pow (2 * C₁ * C₁) (H ^ 4) n, hpow_mul_exp H 4 n] at hp
    exact hp
  -- Multiply `hfac1`, `hfac2`, and `hfac3`!
  have hprod123 := Nat.mul_le_mul (Nat.mul_le_mul hfac1 hfac2) hfac3
  have hrearr :
      (((B_base ^ (B_base + 2) * C₁) * (H ^ 2)) * (((3 * C₁) ^ (n + 1)) * (H ^ (2 * (n + 1))))) *
        (((2 * C₁ * C₁) ^ n) * (H ^ (4 * n))) =
      C_den * (H ^ (2 + 2 * (n + 1) + 4 * n)) := by
    rw [Nat.pow_add H (2 + 2 * (n + 1)) (4 * n), Nat.pow_add H 2 (2 * (n + 1))]
    unfold C_den
    grind
  rw [hrearr] at hprod123
  have hexp_le : H ^ (2 + 2 * (n + 1) + 4 * n) ≤ H ^ (10 * n) :=
    nat_pow_mono_exp hH (by omega)
  exact Nat.le_trans hprod123 (Nat.mul_le_mul_left C_den hexp_le)

/-- Entrywise Padé remainder bound for `hmPadeIntEntry` (`1 ≤ n`, `1 ≤ m`, `i ≤ n`, `k ≤ n`, `N < T`):
`|M_m^{(r)}(i, 0) * expPartial T (k * r) - M_m^{(r)}(i, k)| ≤ A_rem(n, r) ^ (m + 1) / m!`! -/
theorem hmPadeIntEntry_remainder_bound
    {n m i k T : Nat} (_hn : 1 ≤ n) (hm : 1 ≤ m) (hi : i ≤ n) (hk : k ≤ n) (r : Rat)
    (hNT : (n + 1) * (m + 1) - 1 < T) :
    let B_xr : Nat := n * expRadiusNat r + 1
    let R_xr : Nat := 2 * B_xr
    let E_xr : Nat := 2 * (R_xr ^ R_xr)
    let A_rem : Nat :=
      E_xr * ((r.den * (B_xr + 1) * (n * r.num.natAbs + r.den)) ^ (n + 1)) + 1
    ratAbs ((hmPadeIntEntry n m r i 0 : Rat) * expPartial T (((k : Nat) : Rat) * r) -
      (hmPadeIntEntry n m r i k : Rat)) ≤
    (((A_rem ^ (m + 1) : Nat) : Rat)) / ((factNat m : Nat) : Rat) := by
  intro B_xr R_xr E_xr A_rem
  let N : Nat := (n + 1) * (m + 1) - 1
  have hN1 : N + 1 = (n + 1) * (m + 1) := by
    have hp : 1 ≤ (n + 1) * (m + 1) := Nat.mul_pos (by omega) (by omega)
    unfold N; omega
  rw [hmPadeIntEntry_cast_eq hm hi (Nat.zero_le n) r,
      hmPadeIntEntry_cast_eq hm hi hk r]
  have h0r : ((0 : Nat) : Rat) * r = 0 := by
    have hc : ((0 : Nat) : Rat) = 0 := rfl; rw [hc]; grind
  rw [h0r]
  let G := intPolyToRat (hmIntPoly n m i r)
  let F := hmDiffSum N G
  have hfactor :
      ((((r.den ^ N : Nat) : Rat) / ((factNat m : Nat) : Rat)) * polyEval F 0) *
        expPartial T (((k : Nat) : Rat) * r) -
      (((r.den ^ N : Nat) : Rat) / ((factNat m : Nat) : Rat)) *
        polyEval F (((k : Nat) : Rat) * r) =
      (((r.den ^ N : Nat) : Rat) / ((factNat m : Nat) : Rat)) *
        (polyEval F 0 * expPartial T (((k : Nat) : Rat) * r) -
          polyEval F (((k : Nat) : Rat) * r)) := by grind
  rw [hfactor, ratAbs_mul]
  have hscale_nn : (0 : Rat) ≤ ((r.den ^ N : Nat) : Rat) / ((factNat m : Nat) : Rat) := by
    rw [Rat.div_def]
    exact Rat.mul_nonneg (Rat.natCast_le_natCast.mpr (Nat.zero_le _))
      (by have := rat_inv_pos (rat_natCast_pos (hms_factNat_pos m)); grind)
  rw [ratAbs_of_nonneg hscale_nn]
  have hdeg_eq : hmDegUpTo m i n = N := by
    have h := hmDegUpTo_eq (m := m) (i := i) hm n
    simp only [hi, ↓reduceIte] at h; exact h
  have hbdG : PolyBoundedDeg G N := by
    unfold G hmIntPoly; rw [← hdeg_eq]
    exact (hmIntPolyAux_deg_and_L1 n m i r.num r.den n (Nat.le_refl n)).1
  have hL1G : hms_intPolyL1 (hmIntPoly n m i r) ≤ (n * r.num.natAbs + r.den) ^ N := by
    unfold hmIntPoly; rw [← hdeg_eq]
    exact (hmIntPolyAux_deg_and_L1 n m i r.num r.den n (Nat.le_refl n)).2
  have hrem := hmDiffSum_expPartial_remainder_bound hbdG hNT
    (hmIntPoly_origin_vanishing n m i r) (((k : Nat) : Rat) * r)
  dsimp only at hrem
  -- Bound `expRadiusNat (k * r) ≤ B_xr` so `2 * expRadiusNat (k * r) ≤ R_xr`!
  let x := ((k : Nat) : Rat) * r
  have hx_abs_le : ratAbs x ≤ ((B_xr : Nat) : Rat) := by
    unfold x
    rw [ratAbs_mul, ratAbs_of_nonneg (Rat.natCast_le_natCast.mpr (Nat.zero_le k))]
    have hk_le : ((k : Nat) : Rat) ≤ ((n : Nat) : Rat) := Rat.natCast_le_natCast.mpr hk
    have hr_le := ratAbs_le_expRadiusNat r
    have hm1 := rat_mul_le_mul hk_le hr_le
      (Rat.natCast_le_natCast.mpr (Nat.zero_le k))
      (Rat.natCast_le_natCast.mpr (Nat.zero_le _))
    rw [← Rat.natCast_mul] at hm1
    have hle_B : ((n * expRadiusNat r : Nat) : Rat) ≤ ((B_xr : Nat) : Rat) :=
      Rat.natCast_le_natCast.mpr (by unfold B_xr; omega)
    exact Rat.le_trans hm1 hle_B
  have hexpRad_le : expRadiusNat x ≤ B_xr := by
    -- `x.num.natAbs / x.den = |x| ≤ B_xr - 1` (`|k * r| ≤ n * expRadiusNat r`)!
    have hx_le_n : ratAbs x ≤ ((n * expRadiusNat r : Nat) : Rat) := by
      unfold x
      rw [ratAbs_mul, ratAbs_of_nonneg (Rat.natCast_le_natCast.mpr (Nat.zero_le k))]
      have hm1 := rat_mul_le_mul (Rat.natCast_le_natCast.mpr hk) (ratAbs_le_expRadiusNat r)
        (Rat.natCast_le_natCast.mpr (Nat.zero_le k))
        (Rat.natCast_le_natCast.mpr (Nat.zero_le _))
      rw [← Rat.natCast_mul] at hm1; exact hm1
    rw [ratAbs_eq_natAbs_div_den x] at hx_le_n
    have hxd_pos : (0 : Rat) < ((x.den : Nat) : Rat) :=
      rat_natCast_pos (Nat.pos_of_ne_zero x.den_nz)
    have hxd_ge1 : 1 ≤ x.den := Nat.pos_of_ne_zero x.den_nz
    have hm2 := rat_mul_le_mul_of_nonneg_right hx_le_n (by grind : (0 : Rat) ≤ ((x.den : Nat) : Rat))
    rw [Rat.div_def] at hm2
    have hcx := Rat.inv_mul_cancel ((x.den : Nat) : Rat) (rat_ne_zero_of_pos hxd_pos)
    have hl : (((x.num.natAbs : Nat) : Rat) * (((x.den : Nat) : Rat))⁻¹) * ((x.den : Nat) : Rat) =
        ((x.num.natAbs : Nat) : Rat) := by
      calc (((x.num.natAbs : Nat) : Rat) * (((x.den : Nat) : Rat))⁻¹) * ((x.den : Nat) : Rat)
          = ((x.num.natAbs : Nat) : Rat) * ((((x.den : Nat) : Rat))⁻¹ * ((x.den : Nat) : Rat)) := by grind
        _ = ((x.num.natAbs : Nat) : Rat) := by rw [hcx]; grind
    rw [hl, ← Rat.natCast_mul] at hm2
    have hnat_num : x.num.natAbs ≤ (n * expRadiusNat r) * x.den :=
      Rat.natCast_le_natCast.mp hm2
    -- Wait: `x.den` could be `> 1`! Notice `x = ((k : Int) * r.num) / r.den`, so `x.den ∣ r.den` (`x.den ≤ r.den`)?
    -- Even better: `x.num * r.den = (k * r.num) * x.den` with `x.den ≤ r.den`!
    -- Let's check: `(x.num.natAbs) * r.den = k * r.num.natAbs * x.den`, AND since `Nat.Coprime x.num.natAbs x.den`, `x.den ∣ r.den`, so `x.num.natAbs ≤ k * r.num.natAbs ≤ n * r.num.natAbs < B_xr`!
    have hcross : x.num * (r.den : Int) = ((k : Int) * r.num) * (x.den : Int) := by
      have hx_rep := rat_eq_num_div_den x
      have hr_rep := rat_eq_num_div_den r
      have heq_x : (x.num : Rat) / ((x.den : Nat) : Rat) =
          (((k : Int) * r.num : Int) : Rat) / ((r.den : Nat) : Rat) := by
        rw [← hx_rep, Rat.intCast_mul]
        have hkc : (((k : Int) : Rat)) = ((k : Nat) : Rat) := rfl
        rw [hkc]
        unfold x; conv => lhs; arg 2; rw [hr_rep]
        simp only [Rat.div_def]; grind
      have hrd_pos : (0 : Rat) < ((r.den : Nat) : Rat) :=
        rat_natCast_pos (Nat.pos_of_ne_zero r.den_nz)
      have hc1 := Rat.mul_inv_cancel ((x.den : Nat) : Rat) (rat_ne_zero_of_pos hxd_pos)
      have hc2 := Rat.mul_inv_cancel ((r.den : Nat) : Rat) (rat_ne_zero_of_pos hrd_pos)
      have hm_eq := congrArg (fun z : Rat => z * (((x.den : Nat) : Rat) * ((r.den : Nat) : Rat))) heq_x
      simp only [Rat.div_def] at hm_eq
      have hl1 : ((x.num : Rat) * (((x.den : Nat) : Rat))⁻¹) *
          (((x.den : Nat) : Rat) * ((r.den : Nat) : Rat)) =
          (x.num : Rat) * ((r.den : Nat) : Rat) := by
        have hc1' : (((x.den : Nat) : Rat))⁻¹ * ((x.den : Nat) : Rat) = 1 := by rw [← hc1]; grind
        calc ((x.num : Rat) * (((x.den : Nat) : Rat))⁻¹) *
              (((x.den : Nat) : Rat) * ((r.den : Nat) : Rat))
            = (x.num : Rat) * ((((x.den : Nat) : Rat))⁻¹ * ((x.den : Nat) : Rat)) *
                ((r.den : Nat) : Rat) := by grind
          _ = (x.num : Rat) * ((r.den : Nat) : Rat) := by rw [hc1']; grind
      have hr1 : ((((k : Int) * r.num : Int) : Rat) * (((r.den : Nat) : Rat))⁻¹) *
          (((x.den : Nat) : Rat) * ((r.den : Nat) : Rat)) =
          (((k : Int) * r.num : Int) : Rat) * ((x.den : Nat) : Rat) := by
        have hc2' : (((r.den : Nat) : Rat))⁻¹ * ((r.den : Nat) : Rat) = 1 := by rw [← hc2]; grind
        calc ((((k : Int) * r.num : Int) : Rat) * (((r.den : Nat) : Rat))⁻¹) *
              (((x.den : Nat) : Rat) * ((r.den : Nat) : Rat))
            = (((k : Int) * r.num : Int) : Rat) * ((x.den : Nat) : Rat) *
                ((((r.den : Nat) : Rat))⁻¹ * ((r.den : Nat) : Rat)) := by grind
          _ = (((k : Int) * r.num : Int) : Rat) * ((x.den : Nat) : Rat) := by rw [hc2']; grind
      rw [hl1, hr1] at hm_eq
      have hint0 : ((((x.num * (r.den : Int)) - (((k : Int) * r.num) * (x.den : Int)) : Int)) : Rat) = 0 := by
        have hdc1 : ((r.den : Int) : Rat) = ((r.den : Nat) : Rat) := rfl
        have hdc2 : ((x.den : Int) : Rat) = ((x.den : Nat) : Rat) := rfl
        rw [Rat.intCast_sub, Rat.intCast_mul, Rat.intCast_mul, hdc1, hdc2, hm_eq]
        grind
      have hz := Rat.intCast_eq_zero_iff.mp hint0
      omega
    have hcross_abs := congrArg Int.natAbs hcross
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul] at hcross_abs
    have hd_dvd : x.den ∣ r.den := by
      have hdvd_prod : x.den ∣ x.num.natAbs * r.den := ⟨k * r.num.natAbs, by
        change x.num.natAbs * r.den = k * r.num.natAbs * x.den at hcross_abs
        rw [hcross_abs, Nat.mul_comm]⟩
      exact (x.reduced.symm).dvd_of_dvd_mul_left hdvd_prod
    have hxd_le_rd : x.den ≤ r.den := Nat.le_of_dvd (Nat.pos_of_ne_zero r.den_nz) hd_dvd
    have hnum_mul_le : x.num.natAbs * r.den ≤ (n * r.num.natAbs) * r.den := by
      change x.num.natAbs * r.den = (k * r.num.natAbs) * x.den at hcross_abs
      rw [hcross_abs]
      exact Nat.mul_le_mul (Nat.mul_le_mul_right _ hk) hxd_le_rd
    have hxnum_le : x.num.natAbs ≤ n * r.num.natAbs :=
      Nat.le_of_mul_le_mul_right hnum_mul_le (Nat.pos_of_ne_zero r.den_nz)
    unfold B_xr expRadiusNat
    rw [Nat.mul_add, Nat.mul_one]
    omega
  -- Now bound each of the 3 factors in `hrem`!
  have h1x_le : ratPow (1 + ratAbs x) (N + 1) ≤ (((B_xr + 1) ^ (N + 1) : Nat) : Rat) := by
    rw [natCast_pow_eq_ratPow (B_xr + 1) (N + 1)]
    have hle : 1 + ratAbs x ≤ ((B_xr + 1 : Nat) : Rat) := by
      rw [Rat.natCast_add]; have h1 : ((1 : Nat) : Rat) = 1 := rfl; rw [h1]; grind
    exact ratPow_mono (by have := ratAbs_nonneg x; grind) hle (N + 1)
  have hRx_le : ((2 * ((2 * expRadiusNat x) ^ (2 * expRadiusNat x)) : Nat) : Rat) ≤
      ((E_xr : Nat) : Rat) := by
    apply Rat.natCast_le_natCast.mpr
    unfold E_xr R_xr
    apply Nat.mul_le_mul_left 2
    have h2le : 2 * expRadiusNat x ≤ 2 * B_xr := Nat.mul_le_mul_left 2 hexpRad_le
    have hbase_mono : ∀ (a b e : Nat), a ≤ b → a ^ e ≤ b ^ e := by
      intro a b e hab; induction e with
      | zero => exact Nat.le_refl 1
      | succ u ihu => rw [Nat.pow_succ, Nat.pow_succ]; exact Nat.mul_le_mul ihu hab
    exact Nat.le_trans (hbase_mono _ _ (2 * expRadiusNat x) h2le)
      (nat_pow_mono_exp (by unfold B_xr; omega) h2le)
  have hsumG_le :
      finSum (N + 1) (fun s => if m ≤ s then ratAbs (polyCoeff G s) else 0) ≤
      (((n * r.num.natAbs + r.den) ^ (N + 1) : Nat) : Rat) := by
    have hs1 :
        finSum (N + 1) (fun s => if m ≤ s then ratAbs (polyCoeff G s) else 0) ≤
        finSum (N + 1) (fun s => ratAbs (polyCoeff G s)) := by
      refine finSum_le_finSum (N + 1) ?_
      intro s _; split
      · exact Rat.le_refl
      · exact ratAbs_nonneg _
    have hs2 := finSum_abs_polyCoeff_le_hms_intPolyL1 (hmIntPoly n m i r) N
    have hL_pos : 1 ≤ n * r.num.natAbs + r.den := by
      have := Nat.pos_of_ne_zero r.den_nz; omega
    have hs3 : ((hms_intPolyL1 (hmIntPoly n m i r) : Nat) : Rat) ≤
        (((n * r.num.natAbs + r.den) ^ (N + 1) : Nat) : Rat) :=
      Rat.natCast_le_natCast.mpr
        (Nat.le_trans hL1G (nat_pow_mono_exp hL_pos (Nat.le_succ N)))
    exact Rat.le_trans hs1 (Rat.le_trans hs2 hs3)
  -- Combine `hrem` with `h1x_le`, `hRx_le`, `hsumG_le`, and `r.den ^ N ≤ r.den ^ (N + 1)`!
  have hprod_rem_le :
      ratAbs (polyEval F 0 * expPartial T x - polyEval F x) ≤
      (((E_xr * ((B_xr + 1) ^ (N + 1)) * ((n * r.num.natAbs + r.den) ^ (N + 1)) : Nat) : Rat)) := by
    have hm12 := rat_mul_le_mul h1x_le hRx_le
      (ratPow_nonneg (by have := ratAbs_nonneg x; grind) (N + 1))
      (Rat.natCast_le_natCast.mpr (Nat.zero_le E_xr))
    have hm123 := rat_mul_le_mul hm12 hsumG_le
      (Rat.mul_nonneg (ratPow_nonneg (by have := ratAbs_nonneg x; grind) (N + 1))
        (Rat.natCast_le_natCast.mpr (Nat.zero_le _)))
      (Rat.natCast_le_natCast.mpr (Nat.zero_le _))
    rw [Rat.natCast_mul, Rat.natCast_mul]
    have hcomm :
        ((((B_xr + 1) ^ (N + 1) : Nat) : Rat) * ((E_xr : Nat) : Rat)) *
          (((n * r.num.natAbs + r.den) ^ (N + 1) : Nat) : Rat) =
        (((E_xr : Nat) : Rat) * (((B_xr + 1) ^ (N + 1) : Nat) : Rat)) *
          (((n * r.num.natAbs + r.den) ^ (N + 1) : Nat) : Rat) := by grind
    rw [← hcomm]
    exact Rat.le_trans hrem hm123
  -- Compare `(r.den ^ N) * E_xr * (B_xr + 1)^{N+1} * L^{N+1} ≤ A_rem ^ (m + 1)` in `Nat`!
  have hnat_Arem :
      (r.den ^ N) * (E_xr * ((B_xr + 1) ^ (N + 1)) * ((n * r.num.natAbs + r.den) ^ (N + 1))) ≤
        A_rem ^ (m + 1) := by
    have hd_mono : r.den ^ N ≤ r.den ^ (N + 1) :=
      nat_pow_mono_exp (Nat.pos_of_ne_zero r.den_nz) (Nat.le_succ N)
    have hE_pos : 1 ≤ E_xr := by
      unfold E_xr R_xr B_xr
      exact Nat.mul_pos (by decide) (Nat.pow_pos (by omega))
    have hE_mono : E_xr ≤ E_xr ^ (m + 1) := by
      have h1 : E_xr ^ 1 ≤ E_xr ^ (m + 1) := nat_pow_mono_exp hE_pos (by omega)
      rwa [Nat.pow_one] at h1
    have hpow_mul_exp : ∀ (a u v : Nat), (a ^ u) ^ v = a ^ (u * v) := by
      intro a u v; induction v with
      | zero => simp
      | succ w ihw => rw [Nat.pow_succ, ihw, Nat.mul_succ, Nat.pow_add]
    have hbase_mono : ∀ (a b e : Nat), a ≤ b → a ^ e ≤ b ^ e := by
      intro a b e hab; induction e with
      | zero => exact Nat.le_refl 1
      | succ w ihw => rw [Nat.pow_succ, Nat.pow_succ]; exact Nat.mul_le_mul ihw hab
    let core := r.den * (B_xr + 1) * (n * r.num.natAbs + r.den)
    have hcore_pow :
        (r.den ^ (N + 1)) * ((B_xr + 1) ^ (N + 1)) * ((n * r.num.natAbs + r.den) ^ (N + 1)) =
        (core ^ (n + 1)) ^ (m + 1) := by
      rw [hpow_mul_exp, ← hN1]
      unfold core
      rw [nbr_nat_mul_pow (r.den * (B_xr + 1)) _ (N + 1), nbr_nat_mul_pow r.den (B_xr + 1) (N + 1)]
    calc (r.den ^ N) * (E_xr * ((B_xr + 1) ^ (N + 1)) * ((n * r.num.natAbs + r.den) ^ (N + 1)))
        ≤ (r.den ^ (N + 1)) *
            ((E_xr ^ (m + 1)) * ((B_xr + 1) ^ (N + 1)) * ((n * r.num.natAbs + r.den) ^ (N + 1))) :=
          Nat.mul_le_mul hd_mono (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hE_mono))
      _ = (E_xr ^ (m + 1)) *
            ((r.den ^ (N + 1)) * ((B_xr + 1) ^ (N + 1)) * ((n * r.num.natAbs + r.den) ^ (N + 1))) := by
            grind
      _ = (E_xr * (core ^ (n + 1))) ^ (m + 1) := by
            rw [hcore_pow, ← nbr_nat_mul_pow]
      _ ≤ A_rem ^ (m + 1) := hbase_mono _ A_rem (m + 1) (by unfold A_rem core; omega)
  have hm_scaled := Rat.mul_le_mul_of_nonneg_left hprod_rem_le hscale_nn
  have hrat_Arem := Rat.natCast_le_natCast.mpr hnat_Arem
  rw [Rat.natCast_mul] at hrat_Arem
  have hfm_inv_nn : (0 : Rat) ≤ (((factNat m : Nat) : Rat))⁻¹ := by
    have := rat_inv_pos (rat_natCast_pos (hms_factNat_pos m)); grind
  have hm_div := rat_mul_le_mul_of_nonneg_right hrat_Arem hfm_inv_nn
  simp only [Rat.div_def] at hm_scaled ⊢
  calc (((r.den ^ N : Nat) : Rat) * (((factNat m : Nat) : Rat))⁻¹) *
        ratAbs (polyEval F 0 * expPartial T x - polyEval F x)
      ≤ (((r.den ^ N : Nat) : Rat) * (((factNat m : Nat) : Rat))⁻¹) *
          (((E_xr * ((B_xr + 1) ^ (N + 1)) * ((n * r.num.natAbs + r.den) ^ (N + 1)) : Nat) : Rat)) :=
        hm_scaled
    _ = (((r.den ^ N : Nat) : Rat) *
          (((E_xr * ((B_xr + 1) ^ (N + 1)) * ((n * r.num.natAbs + r.den) ^ (N + 1)) : Nat) : Rat))) *
          (((factNat m : Nat) : Rat))⁻¹ := by grind
    _ ≤ ((A_rem ^ (m + 1) : Nat) : Rat) * (((factNat m : Nat) : Rat))⁻¹ := hm_div

/-- **Unconditional Mahler Degree-`n` Exponent Theorem for `exp(r)` (`expRat_eventuallyGeAbs_ten_mul`)**:
For every non-zero rational `r ∈ ℚ \ {0}` and every degree `n ≥ 1`, there exists an explicit
rational constant `c > 0` (depending only on `n` and `r`) such that **every** non-zero integer
polynomial `P ∈ ℤ[Y]` with `polyDeg P ≤ n` satisfies:
`SeqEventuallyGeAbs (fun K => evalIntPoly P ((expCauchy r).seq K)) (c / (intPolyHeight P)^{10 n})`! -/
theorem expRat_eventuallyGeAbs_ten_mul {r : Rat} (hr : r ≠ 0) {n : Nat} (hn : 1 ≤ n) :
    ∃ c : Rat, (0 : Rat) < c ∧
      ∀ P : List Int,
        polyDeg P ≤ n →
        IntPolyNonZero P →
        SeqEventuallyGeAbs (fun K => evalIntPoly P ((expCauchy r).seq K))
          (c / ratPow ((intPolyHeight P : Nat) : Rat) (10 * n)) := by
  let B_xr : Nat := n * expRadiusNat r + 1
  let R_xr : Nat := 2 * B_xr
  let E_xr : Nat := 2 * (R_xr ^ R_xr)
  let A_rem : Nat :=
    E_xr * ((r.den * (B_xr + 1) * (n * r.num.natAbs + r.den)) ^ (n + 1)) + 1
  let K₀ : Nat := 2 * (n + 1)
  let B_base : Nat := (8 * r.den * (n * r.num.natAbs + r.den) * (n + 1)) ^ (n + 1)
  let R₁ : Nat := A_rem * A_rem
  let C₁ : Nat := K₀ * K₀ * (R₁ ^ (R₁ + 1))
  let C_den : Nat :=
    (B_base ^ (B_base + 2) * C₁) * ((3 * C₁) ^ (n + 1)) * ((2 * C₁ * C₁) ^ n)
  have hK₀1 : 1 ≤ K₀ := by unfold K₀; omega
  have hA1 : 1 ≤ A_rem := by unfold A_rem; omega
  have hB1 : 1 ≤ B_base := by
    unfold B_base
    have hd := Nat.pos_of_ne_zero r.den_nz
    exact Nat.pow_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))
  have hC_den1 : 1 ≤ C_den := by
    have hR₁1 : 1 ≤ R₁ := Nat.mul_pos hA1 hA1
    have hC₁1 : 1 ≤ C₁ := Nat.mul_pos (Nat.mul_pos hK₀1 hK₀1) (Nat.pow_pos hR₁1)
    unfold C_den
    exact Nat.mul_pos
      (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos hB1) hC₁1) (Nat.pow_pos (by omega)))
      (Nat.pow_pos (Nat.mul_pos (by omega) hC₁1))
  let c : Rat := (1 : Rat) / ((4 * C_den : Nat) : Rat)
  have h4C_pos : (0 : Rat) < ((4 * C_den : Nat) : Rat) := rat_natCast_pos (by omega)
  have hc_pos : (0 : Rat) < c := by
    unfold c; rw [Rat.div_def]; exact rat_mul_pos (by decide) (rat_inv_pos h4C_pos)
  refine ⟨c, hc_pos, ?_⟩
  intro P hdegP hPnz
  let H : Nat := intPolyHeight P
  rcases hms_hms_intPolyCoeff_natAbs_le_height P with ⟨hH1, hcoeff_H⟩
  let m : Nat := chooseMahlerOrder K₀ H A_rem
  rcases chooseMahlerOrder_spec hK₀1 hH1 hA1 with ⟨hm1, hgood_m, hpred_m⟩
  let N : Nat := (n + 1) * (m + 1) - 1
  -- 1. Non-zero coefficient `< n + 1` and Cramer row selection `i₀ ≤ n` with `Z_{i₀} ≠ 0`!
  have hPlen : P.length ≤ n + 1 :=
    Nat.le_trans (listInt_length_le_polyDeg_succ P) (Nat.add_le_add_right hdegP 1)
  have hbdP : PolyBoundedDeg (intPolyToRat P) n := by
    intro k hk
    have hlen_rat : ∀ Q : List Int, (intPolyToRat Q).length = Q.length := by
      intro Q; induction Q with
      | nil => rfl
      | cons _ cs ih => change (intPolyToRat cs).length + 1 = cs.length + 1; rw [ih]
    apply polyCoeff_eq_zero_of_length_le
    rw [hlen_rat P]; omega
  have hex_coeff : ∃ k < n + 1, hms_intPolyCoeff P k ≠ 0 := by
    apply Classical.byContradiction
    intro hno
    apply hPnz
    intro k
    by_cases hkn : k < n + 1
    · rw [← hms_hms_intPolyCoeff_cast_eq P k]
      have hz : hms_intPolyCoeff P k = 0 :=
        Classical.byContradiction (fun hne => hno ⟨k, hkn, hne⟩)
      rw [hz]; rfl
    · exact hbdP k (by omega)
  have hex_row : ∃ i₀ < n + 1,
      intFinSum (n + 1) (fun k => hmPadeIntEntry n m r i₀ k * hms_intPolyCoeff P k) ≠ 0 := by
    apply Classical.byContradiction
    intro hno_row
    have hdet_nz := hermite_mahler_pade_det_ne_zero hn hm1 hr
    have hker_rat : ∀ i < n + 1,
        finSum (n + 1) (fun k => (hmPadeIntEntry n m r i k : Rat) * (hms_intPolyCoeff P k : Rat)) = 0 := by
      intro i hi
      have hz_int : intFinSum (n + 1) (fun k => hmPadeIntEntry n m r i k * hms_intPolyCoeff P k) = 0 :=
        Classical.byContradiction (fun hne => hno_row ⟨i, hi, hne⟩)
      have hc_rat := congrArg (fun z : Int => (z : Rat)) hz_int
      rw [intFinSum_cast_rat] at hc_rat
      have hsame :
          finSum (n + 1) (fun k => ((hmPadeIntEntry n m r i k * hms_intPolyCoeff P k : Int) : Rat)) =
          finSum (n + 1) (fun k => (hmPadeIntEntry n m r i k : Rat) * (hms_intPolyCoeff P k : Rat)) :=
        finSum_congr (n + 1) (fun _ _ => Rat.intCast_mul _ _)
      rw [← hsame]; exact hc_rat
    have hall0 := ratCramer_unique_zero (n + 1) hdet_nz hker_rat
    rcases hex_coeff with ⟨k₀, hk₀, hck_nz⟩
    have h0 := hall0 k₀ hk₀
    exact hck_nz (Rat.intCast_eq_zero_iff.mp h0)
  rcases hex_row with ⟨i₀, hi₀_lt, hZ_nz⟩
  have hi₀_le : i₀ ≤ n := by omega
  let Z : Int := intFinSum (n + 1) (fun k => hmPadeIntEntry n m r i₀ k * hms_intPolyCoeff P k)
  let Q0 : Int := hmPadeIntEntry n m r i₀ 0
  -- 2. Bound `Q0.natAbs ≤ C_den * H ^ (10 * n)`!
  have hQ0_col := hmPadeIntEntry_col0_natAbs_bound hn hm1 hi₀_le r
  rcases mahler_factorial_cascade hn hm1 hK₀1 hH1 hA1 hB1 hpred_m with ⟨_, hcas⟩
  have hQ0_le : Q0.natAbs ≤ C_den * (H ^ (10 * n)) := Nat.le_trans hQ0_col hcas
  -- 3. Show that for EVERY `T > N`, `2 * c / H^{10 n} ≤ |∑_{k=0}^n a_k * expPartial T (k * r)|`!
  let δ : Rat := c / ratPow ((H : Nat) : Rat) (10 * n)
  have hH_pow_pos : (0 : Rat) < ratPow ((H : Nat) : Rat) (10 * n) :=
    ratPow_pos (rat_natCast_pos hH1) (10 * n)
  have hδ_pos : (0 : Rat) < δ := by
    unfold δ; rw [Rat.div_def]; exact rat_mul_pos hc_pos (rat_inv_pos hH_pow_pos)
  have hlin_form_lb : ∀ T : Nat, N < T →
      2 * δ ≤ ratAbs (finSum (n + 1) (fun k =>
        (hms_intPolyCoeff P k : Rat) * expPartial T (((k : Nat) : Rat) * r))) := by
    intro T hNT
    let S_T : Rat := finSum (n + 1) (fun k =>
      (hms_intPolyCoeff P k : Rat) * expPartial T (((k : Nat) : Rat) * r))
    have hdecomp :
        (Q0 : Rat) * S_T - (Z : Rat) =
        finSum (n + 1) (fun k =>
          (hms_intPolyCoeff P k : Rat) *
            ((Q0 : Rat) * expPartial T (((k : Nat) : Rat) * r) -
              (hmPadeIntEntry n m r i₀ k : Rat))) := by
      unfold S_T Z
      rw [intFinSum_cast_rat, ← finSum_const_mul, ← nbr_finSum_sub]
      refine finSum_congr (n + 1) ?_
      intro k _
      rw [Rat.intCast_mul]
      grind
    -- Bound the total remainder sum by `1 / 2`!
    have herr_half :
        ratAbs (finSum (n + 1) (fun k =>
          (hms_intPolyCoeff P k : Rat) *
            ((Q0 : Rat) * expPartial T (((k : Nat) : Rat) * r) -
              (hmPadeIntEntry n m r i₀ k : Rat)))) ≤ (1 : Rat) / 2 := by
      have h1 := ratAbs_finSum_le (n + 1) (fun k =>
        (hms_intPolyCoeff P k : Rat) *
          ((Q0 : Rat) * expPartial T (((k : Nat) : Rat) * r) -
            (hmPadeIntEntry n m r i₀ k : Rat)))
      have h2 :
          finSum (n + 1) (fun k =>
            ratAbs ((hms_intPolyCoeff P k : Rat) *
              ((Q0 : Rat) * expPartial T (((k : Nat) : Rat) * r) -
                (hmPadeIntEntry n m r i₀ k : Rat)))) ≤
          finSum (n + 1) (fun _ =>
            ((H : Nat) : Rat) * ((((A_rem ^ (m + 1) : Nat) : Rat)) / ((factNat m : Nat) : Rat))) := by
        refine finSum_le_finSum (n + 1) ?_
        intro k hk
        rw [ratAbs_mul, ratAbs_intCast]
        have ha_le : (((hms_intPolyCoeff P k).natAbs : Nat) : Rat) ≤ ((H : Nat) : Rat) :=
          Rat.natCast_le_natCast.mpr (hcoeff_H k)
        have hr_le := hmPadeIntEntry_remainder_bound (k := k) hn hm1 hi₀_le (by omega) r hNT
        exact rat_mul_le_mul ha_le hr_le
          (Rat.natCast_le_natCast.mpr (Nat.zero_le _))
          (by
            rw [Rat.div_def]
            exact Rat.mul_nonneg (Rat.natCast_le_natCast.mpr (Nat.zero_le _))
              (by have := rat_inv_pos (rat_natCast_pos (hms_factNat_pos m)); grind))
      have hconst_sum : ∀ (L : Nat) (v : Rat), finSum L (fun _ => v) = ((L : Nat) : Rat) * v := by
        intro L v; induction L with
        | zero =>
          simp only [finSum_zero]
          have h0 : ((0 : Nat) : Rat) = 0 := rfl; rw [h0]; grind
        | succ u ihu =>
          rw [finSum_succ, ihu, Rat.natCast_add]
          have h1 : ((1 : Nat) : Rat) = 1 := rfl; rw [h1]; grind
      rw [hconst_sum] at h2
      -- From `hgood_m`: `2 * (n + 1) * H * A_rem^(m + 1) ≤ factNat m`, so `(n + 1) * H * A_rem^(m+1) / m! ≤ 1 / 2`!
      have hrat_good := Rat.natCast_le_natCast.mpr hgood_m
      rw [Rat.natCast_mul, Rat.natCast_mul] at hrat_good
      have hK₀_cast : ((K₀ : Nat) : Rat) = 2 * ((n + 1 : Nat) : Rat) := by
        unfold K₀; rw [Rat.natCast_mul]; rfl
      rw [hK₀_cast] at hrat_good
      have hfm_pos : (0 : Rat) < ((factNat m : Nat) : Rat) := rat_natCast_pos (hms_factNat_pos m)
      have h3 : ((n + 1 : Nat) : Rat) *
          (((H : Nat) : Rat) * ((((A_rem ^ (m + 1) : Nat) : Rat)) / ((factNat m : Nat) : Rat))) ≤
          (1 : Rat) / 2 := by
        have hrew : ((n + 1 : Nat) : Rat) *
            (((H : Nat) : Rat) * ((((A_rem ^ (m + 1) : Nat) : Rat)) / ((factNat m : Nat) : Rat))) =
            (((n + 1 : Nat) : Rat) * ((H : Nat) : Rat) * (((A_rem ^ (m + 1) : Nat) : Rat))) /
              ((factNat m : Nat) : Rat) := by
          simp only [Rat.div_def]; grind
        rw [hrew]
        apply rat_div_le_of_le_mul hfm_pos
        rw [Rat.div_def]
        have hc2 := Rat.mul_inv_cancel (2 : Rat) (by decide)
        have hm_half := Rat.mul_le_mul_of_nonneg_left hrat_good
          (show (0 : Rat) ≤ (2 : Rat)⁻¹ by have := rat_inv_pos (show (0 : Rat) < 2 by decide); grind)
        have hl : (2 : Rat)⁻¹ * (((2 * ((n + 1 : Nat) : Rat)) * ((H : Nat) : Rat)) *
            (((A_rem ^ (m + 1) : Nat) : Rat))) =
            ((n + 1 : Nat) : Rat) * ((H : Nat) : Rat) * (((A_rem ^ (m + 1) : Nat) : Rat)) := by
          have hc2' : (2 : Rat)⁻¹ * 2 = 1 := by rw [← hc2]; grind
          calc (2 : Rat)⁻¹ * (((2 * ((n + 1 : Nat) : Rat)) * ((H : Nat) : Rat)) *
                (((A_rem ^ (m + 1) : Nat) : Rat)))
              = ((2 : Rat)⁻¹ * 2) *
                  (((n + 1 : Nat) : Rat) * ((H : Nat) : Rat) * (((A_rem ^ (m + 1) : Nat) : Rat))) := by grind
            _ = _ := by rw [hc2']; grind
        rw [hl] at hm_half
        calc ((n + 1 : Nat) : Rat) * ((H : Nat) : Rat) * (((A_rem ^ (m + 1) : Nat) : Rat))
            ≤ (2 : Rat)⁻¹ * ((factNat m : Nat) : Rat) := hm_half
          _ = ((1 : Rat) * (2 : Rat)⁻¹) * ((factNat m : Nat) : Rat) := by grind
      exact Rat.le_trans h1 (Rat.le_trans h2 h3)
    -- Since `Z ≠ 0`, `1 ≤ |(Z : Rat)|`, hence `1 / 2 ≤ |(Q0 : Rat) * S_T|`!
    have hZ_ge1 : (1 : Rat) ≤ ratAbs (Z : Rat) := by
      rw [ratAbs_intCast Z]
      exact Rat.natCast_le_natCast.mpr (Int.natAbs_pos.mpr hZ_nz)
    have hZ_split : (Z : Rat) = (Q0 : Rat) * S_T +
        (-(finSum (n + 1) (fun k =>
          (hms_intPolyCoeff P k : Rat) *
            ((Q0 : Rat) * expPartial T (((k : Nat) : Rat) * r) -
              (hmPadeIntEntry n m r i₀ k : Rat))))) := by grind
    have ht_Z := ratAbs_add ((Q0 : Rat) * S_T)
      (-(finSum (n + 1) (fun k =>
        (hms_intPolyCoeff P k : Rat) *
          ((Q0 : Rat) * expPartial T (((k : Nat) : Rat) * r) -
            (hmPadeIntEntry n m r i₀ k : Rat)))))
    rw [← hZ_split, ratAbs_neg] at ht_Z
    have hQ0S_ge_half : (1 : Rat) / 2 ≤ ratAbs ((Q0 : Rat) * S_T) := by
      have hc2 := Rat.mul_inv_cancel (2 : Rat) (by decide)
      have hhalf_add : (1 : Rat) / 2 + (1 : Rat) / 2 = 1 := by
        simp only [Rat.div_def]
        calc (1 : Rat) * (2 : Rat)⁻¹ + (1 : Rat) * (2 : Rat)⁻¹
            = (2 : Rat) * (2 : Rat)⁻¹ := by grind
          _ = 1 := hc2
      grind
    rw [ratAbs_mul, ratAbs_intCast Q0] at hQ0S_ge_half
    -- Notice `(Q0.natAbs : Rat) ≤ C_den * H^(10 n)` (`> 0`), so `(C_den * H^(10 n)) * |S_T| ≥ 1 / 2`!
    have hQ0_rat_le : ((Q0.natAbs : Nat) : Rat) ≤
        ((C_den : Nat) : Rat) * ratPow ((H : Nat) : Rat) (10 * n) := by
      rw [← natCast_pow_eq_ratPow H (10 * n), ← Rat.natCast_mul]
      exact Rat.natCast_le_natCast.mpr hQ0_le
    have hCH_pos : (0 : Rat) < ((C_den : Nat) : Rat) * ratPow ((H : Nat) : Rat) (10 * n) :=
      rat_mul_pos (rat_natCast_pos hC_den1) hH_pow_pos
    have hCHS_ge_half :
        (1 : Rat) / 2 ≤ (((C_den : Nat) : Rat) * ratPow ((H : Nat) : Rat) (10 * n)) * ratAbs S_T :=
      Rat.le_trans hQ0S_ge_half (rat_mul_le_mul_of_nonneg_right hQ0_rat_le (ratAbs_nonneg S_T))
    -- Note `2 * δ * (C_den * H^(10 n)) = 1 / 2`!
    have h2δ_eq : (2 * δ) * (((C_den : Nat) : Rat) * ratPow ((H : Nat) : Rat) (10 * n)) =
        (1 : Rat) / 2 := by
      unfold δ c
      rw [Rat.natCast_mul 4 C_den]
      have h4c : ((4 : Nat) : Rat) = 4 := rfl
      rw [h4c]
      simp only [Rat.div_def]
      have hcC := Rat.inv_mul_cancel ((C_den : Nat) : Rat) (rat_ne_zero_of_pos (rat_natCast_pos hC_den1))
      have hcH := Rat.inv_mul_cancel (ratPow ((H : Nat) : Rat) (10 * n)) (rat_ne_zero_of_pos hH_pow_pos)
      have hinv4C : (4 * ((C_den : Nat) : Rat))⁻¹ = (4 : Rat)⁻¹ * (((C_den : Nat) : Rat))⁻¹ := by
        have h4C_pos' : (0 : Rat) < 4 * ((C_den : Nat) : Rat) :=
          rat_mul_pos (by decide) (rat_natCast_pos hC_den1)
        apply rat_eq_of_mul_eq_mul_left h4C_pos'
        have hc4C := Rat.mul_inv_cancel _ (rat_ne_zero_of_pos h4C_pos')
        have hc4 := Rat.mul_inv_cancel (4 : Rat) (by decide)
        have hcC' := Rat.mul_inv_cancel ((C_den : Nat) : Rat) (rat_ne_zero_of_pos (rat_natCast_pos hC_den1))
        calc (4 * ((C_den : Nat) : Rat)) * (4 * ((C_den : Nat) : Rat))⁻¹
            = 1 := hc4C
          _ = (4 * (4 : Rat)⁻¹) * (((C_den : Nat) : Rat) * (((C_den : Nat) : Rat))⁻¹) := by
              rw [hc4, hcC']; grind
          _ = (4 * ((C_den : Nat) : Rat)) * ((4 : Rat)⁻¹ * (((C_den : Nat) : Rat))⁻¹) := by
              generalize (((C_den : Nat) : Rat))⁻¹ = Ci
              generalize ((C_den : Nat) : Rat) = C
              grind
      have h2_4 : (2 : Rat) * (4 : Rat)⁻¹ = (1 : Rat) * (2 : Rat)⁻¹ := by
        apply rat_eq_of_mul_eq_mul_right (show (0 : Rat) < 4 by decide)
        have hc4 := Rat.inv_mul_cancel (4 : Rat) (by decide)
        have hc2 := Rat.inv_mul_cancel (2 : Rat) (by decide)
        calc ((2 : Rat) * (4 : Rat)⁻¹) * 4 = 2 * ((4 : Rat)⁻¹ * 4) := by grind
          _ = 2 := by rw [hc4]; grind
          _ = ((2 : Rat)⁻¹ * 2) * 2 := by rw [hc2]; grind
          _ = ((1 : Rat) * (2 : Rat)⁻¹) * 4 := by grind
      rw [hinv4C]
      calc (2 * (((1 : Rat) * ((4 : Rat)⁻¹ * (((C_den : Nat) : Rat))⁻¹)) *
              (ratPow ((H : Nat) : Rat) (10 * n))⁻¹)) *
            (((C_den : Nat) : Rat) * ratPow ((H : Nat) : Rat) (10 * n))
          = (2 * (4 : Rat)⁻¹) * ((((C_den : Nat) : Rat))⁻¹ * ((C_den : Nat) : Rat)) *
              ((ratPow ((H : Nat) : Rat) (10 * n))⁻¹ * ratPow ((H : Nat) : Rat) (10 * n)) := by
              generalize (((C_den : Nat) : Rat))⁻¹ = Ci
              generalize ((C_den : Nat) : Rat) = C
              generalize (ratPow ((H : Nat) : Rat) (10 * n))⁻¹ = Hi
              generalize ratPow ((H : Nat) : Rat) (10 * n) = Hp
              grind
        _ = (1 : Rat) * (2 : Rat)⁻¹ := by rw [hcC, hcH, h2_4]; grind
    rw [← h2δ_eq] at hCHS_ge_half
    apply rat_le_of_mul_le_mul_left hCH_pos
    calc (((C_den : Nat) : Rat) * ratPow ((H : Nat) : Rat) (10 * n)) * (2 * δ)
        = (2 * δ) * (((C_den : Nat) : Rat) * ratPow ((H : Nat) : Rat) (10 * n)) := by grind
      _ ≤ (((C_den : Nat) : Rat) * ratPow ((H : Nat) : Rat) (10 * n)) * ratAbs S_T := hCHS_ge_half
  -- 4. Bridge `evalIntPoly P ((expCauchy r).seq K)` to `∑_{k=0}^n a_k * expPartial (expTruncIdx r K) (k * r)`!
  have hidx_ge : ∀ K : Nat, K ≤ expTruncIdx r K := by
    intro K; unfold expTruncIdx; dsimp only; omega
  have hpoly_diff_zero :
      SeqTendsToZero (fun K =>
        evalIntPoly P ((expCauchy r).seq K) -
          finSum (n + 1) (fun k =>
            (hms_intPolyCoeff P k : Rat) * expPartial (expTruncIdx r K) (((k : Nat) : Rat) * r))) := by
    have heval_eq : ∀ K : Nat,
        evalIntPoly P ((expCauchy r).seq K) =
          finSum (n + 1) (fun k =>
            (hms_intPolyCoeff P k : Rat) * ratPow (expPartial (expTruncIdx r K) r) k) := by
      intro K
      rw [← polyEval_intPolyToRat, polyEval_eq_finSum hbdP]
      refine finSum_congr (n + 1) ?_
      intro k _
      rw [hms_hms_intPolyCoeff_cast_eq]
      rfl
    have hdiff_sum : ∀ K : Nat,
        evalIntPoly P ((expCauchy r).seq K) -
          finSum (n + 1) (fun k =>
            (hms_intPolyCoeff P k : Rat) * expPartial (expTruncIdx r K) (((k : Nat) : Rat) * r)) =
        finSum (n + 1) (fun k =>
          (hms_intPolyCoeff P k : Rat) *
            (ratPow (expPartial (expTruncIdx r K) r) k -
              expPartial (expTruncIdx r K) (((k : Nat) : Rat) * r))) := by
      intro K
      rw [heval_eq K, ← nbr_finSum_sub]
      refine finSum_congr (n + 1) ?_
      intro k _
      grind
    intro ε hε
    rcases seqTendsToZero_finSum_weighted (n + 1) (fun k => (hms_intPolyCoeff P k : Rat))
      (fun k K => ratPow (expPartial (expTruncIdx r K) r) k -
        expPartial (expTruncIdx r K) (((k : Nat) : Rat) * r))
      (fun k _ => expPartial_pow_sub_mul_tendsToZero r (expTruncIdx r) hidx_ge k)
      ε hε with ⟨N_conv, hN_conv⟩
    refine ⟨N_conv, fun K hK => ?_⟩
    dsimp only
    rw [hdiff_sum K]
    exact hN_conv K hK
  rcases hpoly_diff_zero δ hδ_pos with ⟨N_conv, hN_conv⟩
  refine ⟨Nat.max (N + 1) N_conv, fun K hK => ?_⟩
  have hNT_K : N < expTruncIdx r K :=
    Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self N) (Nat.le_trans (Nat.le_max_left _ _) hK))
      (hidx_ge K)
  have hlb_K := hlin_form_lb (expTruncIdx r K) hNT_K
  have herr_K := hN_conv K (Nat.le_trans (Nat.le_max_right _ _) hK)
  -- Reverse triangle inequality: `|S| ≤ |P(e_K)| + |P(e_K) - S| ≤ |P(e_K)| + δ`, and `2 * δ ≤ |S|`!
  let PK : Rat := evalIntPoly P ((expCauchy r).seq K)
  let SK : Rat := finSum (n + 1) (fun k =>
    (hms_intPolyCoeff P k : Rat) * expPartial (expTruncIdx r K) (((k : Nat) : Rat) * r))
  have hSK_eq : SK = PK + (-(PK - SK)) := by grind
  have ht := ratAbs_add PK (-(PK - SK))
  rw [← hSK_eq, ratAbs_neg] at ht
  change δ ≤ ratAbs PK
  change 2 * δ ≤ ratAbs SK at hlb_K
  change ratAbs (PK - SK) ≤ δ at herr_K
  grind

/-- **Mahler Upper Bound for `exp(r)` (`expRat_mahlerUpperBound_ten_mul`)**:
For every non-zero rational `r ∈ ℚ \ {0}` and every degree `n ≥ 1`,
`MahlerUpperBound (expCauchy r) n (10 * n)`. -/
theorem expRat_mahlerUpperBound_ten_mul {r : Rat} (hr : r ≠ 0) {n : Nat} (hn : 1 ≤ n) :
    MahlerUpperBound (expCauchy r) n (10 * n) := by
  rcases expRat_eventuallyGeAbs_ten_mul hr hn with ⟨c, hc_pos, hall⟩
  exact ⟨c, hc_pos, fun P hdeg hnz _ => hall P hdeg hnz⟩

/-- **Hermite–Lindemann Rational Transcendence Theorem (`expRat_transcendental`)**:
For **every** non-zero rational `r ∈ ℚ \ {0}`, `expCauchy r` is transcendental over `ℚ`
(`¬ IsAlgebraicCauchy (expCauchy r)`). -/
theorem expRat_transcendental (r : Rat) (hr : r ≠ 0) :
    ¬ IsAlgebraicCauchy (expCauchy r) := by
  rintro ⟨P, hPnz, htends⟩
  let n : Nat := Nat.max 1 (polyDeg P)
  have hn1 : 1 ≤ n := Nat.le_max_left 1 (polyDeg P)
  have hdeg : polyDeg P ≤ n := Nat.le_max_right 1 (polyDeg P)
  rcases expRat_eventuallyGeAbs_ten_mul hr hn1 with ⟨c, hc_pos, hall⟩
  have hev := hall P hdeg hPnz
  rcases hms_hms_intPolyCoeff_natAbs_le_height P with ⟨hH1, _⟩
  have hδ_pos : (0 : Rat) < c / ratPow ((intPolyHeight P : Nat) : Rat) (10 * n) := by
    rw [Rat.div_def]
    exact rat_mul_pos hc_pos (rat_inv_pos (ratPow_pos (rat_natCast_pos hH1) (10 * n)))
  exact not_tendsToZero_of_eventuallyGeAbs hδ_pos hev htends

/-- **Kurt Mahler's (1932) `S`-Number Theorem for `exp(r)` (`expRat_is_mahler_S`)**:
For **every** non-zero rational `r ∈ ℚ \ {0}`, `exp(r)` belongs to Mahler's transcendental class `S`
(`IsMahlerS (expCauchy r)`). -/
theorem expRat_is_mahler_S (r : Rat) (hr : r ≠ 0) :
    IsMahlerS (expCauchy r) := by
  refine ⟨expRat_transcendental r hr, ?_, ?_⟩
  · intro n hn
    exact ⟨10 * n, expRat_mahlerUpperBound_ten_mul hr hn⟩
  · exact ⟨10, fun n hn => expRat_mahlerUpperBound_ten_mul hr hn⟩

/-- **Kurt Mahler's (1932) Theorem `e ∈ S` (`expOne_is_mahler_S`)**:
Euler's number `e = expCauchy 1` belongs to Mahler's transcendental class `S`. -/
theorem expOne_is_mahler_S : IsMahlerS (expCauchy 1) :=
  expRat_is_mahler_S 1 (by decide)

/-- **Unconditional Non-Emptiness of Mahler's `S`-Class (`mahler_S_nonempty`)**. -/
theorem mahler_S_nonempty : ∃ ξ : CauchyReal, IsMahlerS ξ :=
  ⟨expCauchy 1, expOne_is_mahler_S⟩

/-! ### 5. Paranoid Negative Control -/

/-- **Negative Control 21A (`control_expZero_is_mahler_A_not_S`)**:
Dropping `r ≠ 0` collapses `expCauchy 0` identically to the rational constant `1`, which is
annihilated by `P(Y) = Y - 1` (`[-1, 1]`), placing `expCauchy 0` in `IsMahlerA` and strictly
outside `IsMahlerS`! -/
theorem control_expZero_is_mahler_A_not_S :
    (∀ K : Nat, (expCauchy 0).seq K = 1) ∧
    IsMahlerA (expCauchy 0) ∧
    ¬ IsMahlerS (expCauchy 0) := by
  have hexp0 : ∀ T : Nat, expPartial T 0 = 1 := by
    intro T; induction T with
    | zero =>
      unfold expPartial
      simp only [finSum_succ, finSum_zero, ratPow_zero, factNat_zero_eq, Rat.div_def]
      have h1 : ((1 : Nat) : Rat) = 1 := rfl; rw [h1]
      have hc := Rat.mul_inv_cancel (1 : Rat) (by decide); grind
    | succ m ihm =>
      have hstep : expPartial (m + 1) 0 =
          expPartial m 0 + ratPow 0 (m + 1) / ((factNat (m + 1) : Nat) : Rat) := rfl
      rw [hstep, ihm, ratPow_succ, Rat.div_def]; grind
  have hseq1 : ∀ K : Nat, (expCauchy 0).seq K = 1 := fun K => hexp0 (expTruncIdx 0 K)
  have hA : IsMahlerA (expCauchy 0) := by
    refine ⟨[-1, 1], ?_, ?_⟩
    · intro hz
      have h1 := hz 1
      dsimp [intPolyToRat, polyCoeff] at h1
      exact absurd h1 (by decide)
    · intro ε hε
      refine ⟨0, fun K _ => ?_⟩
      dsimp only
      rw [hseq1 K, evalIntPoly_pair]
      have hz : ((-1 : Int) : Rat) + ((1 : Int) : Rat) * 1 = 0 := by
        have h1 : ((-1 : Int) : Rat) = -1 := rfl
        have h2 : ((1 : Int) : Rat) = 1 := rfl
        rw [h1, h2]; grind
      rw [hz]
      have ha0 : ratAbs 0 = 0 := by unfold ratAbs; split <;> grind
      rw [ha0]; grind
  refine ⟨hseq1, hA, ?_⟩
  intro hS
  exact (mahler_classes_pairwise_disjoint (expCauchy 0)).1 ⟨hA, hS⟩

end DiophantineParanoid.Transcendental
