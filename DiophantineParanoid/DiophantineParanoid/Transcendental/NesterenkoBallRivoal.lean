import DiophantineParanoid.Transcendental.WronskianMultiplicity
import DiophantineParanoid.Transcendental.AperyZeta3Kernel

/-!
# Sprint 22 (`DP-SPRINT22-NESTERENKO-BALL-RIVOAL`): Simultaneous Dirichlet Pigeonhole, Nesterenko's (1985) Linear Independence Criterion & Ball–Rivoal Odd-Zeta Engine

Paranoid-grade, zero-`sorry`, zero-Mathlib Lean 4 formalization of:
1. **Constructive Euclidean Rational Floor/Fractional Decomposition & Simultaneous `k`-Dimensional
   Dirichlet Box Pigeonhole (`simultaneous_dirichlet_box_pigeonhole`)**:
   - `ratFloor` and `ratFract` satisfying `0 ≤ ratFract x < 1` and `x = ratFloor x + ratFract x`
     for every `x : Rat`.
   - For any dimension `k ≥ 1`, resolution `Q ≥ 1`, budget `M ≥ Q ^ k`, and vector `ξ : Nat → Rat`,
     constructive `encodeMixedRadix` + `pigeonhole_nat` produces `1 ≤ q ≤ M` and `b : Nat → Int`
     such that `∀ s < k, |q * ξ s - b s| < 1 / Q` simultaneously across all `k` coordinates.
2. **Nesterenko's (1985) Linear Independence Dimension Lower-Bound Criterion over `CauchyReal`
   (`nesterenko_linear_independence_window`, `nesterenko_dimension_exceeds_subspace`)**:
   - Proves that if `(θ_0, ..., θ_{d-1})` lies in the `ℚ`-span of `(1, ξ_0, ..., ξ_{k-1})` with
     common denominator `D ≥ 1` (`D * θ_j = c_{0, j} + ∑_{s < k} C_{j, s} ξ_s`), then **no** integer
     linear form `L(θ) = ∑_{j < d} p_j θ_j` can satisfy Nesterenko's two-sided decay window
     `0 < α ≤ |L(θ_K)| ≤ β` once `H / Q < D * α`, `4 * H ≤ Q`, and `Q ^ k * D * β ≤ 1 / 4`.
   - Consequently, an infinite family of two-sided small linear forms rules out every `(k + 1)`-dimensional
     rational subspace `(1, ξ_0, ..., ξ_{k-1})`, forcing `dim_ℚ span_ℚ(1, θ_0, ..., θ_{d-1}) ≥ k + 2`.
3. **Beukers–Ball–Rivoal Rising-Factorial Partial Fractions & `lcm(1..n)^{2a+1}` Odd-Zeta Clearing
   (`ball_rivoal_rising_partial_fraction`, `ball_rivoal_harmonic_tail_lcm_integrality`)**:
   - Exact telescoping partial-fraction identity for all `n ∈ ℕ` and `t ∉ {0, -1, ..., -n}`:
     `n! / ∏_{j=0}^n (t + j) = ∑_{j=0}^n (-1)^j C(n, j) / (t + j)`.
   - Exact denominator-clearing theorem: for all `0 ≤ j ≤ n` and pole orders `1 ≤ s ≤ 2a + 1`,
     `(lcmUpTo n)^{2a + 1} * ∑_{m=1}^j (1 / m^s)` is an exact integer (`den = 1`).
4. **Paranoid Negative Controls (`control_nesterenko_without_lower_bound_fails`,
   `control_ball_rivoal_exponent_2a_insufficient`)**:
   - Dropping `0 < α ≤ |L(θ)|` allows `θ = (1, 2, 3)` (`dim_ℚ = 1`) to admit `L(θ) = 3 θ_1 - 2 θ_2 = 0`.
   - At `a = 2, n = 2` (`2a + 1 = 5`), `(lcmUpTo 2)^{2a} = 16` fails to clear `∑_{m=1}^2 1 / m^5 = 33 / 32`
     (`16 * (33 / 32) = 33 / 2 ∉ ℤ`, `den = 2`), proving exponent `2a + 1` is sharp.
-/

namespace DiophantineParanoid.Transcendental

open DiophantineParanoid.Core
open DiophantineParanoid.Diophantine
open DiophantineParanoid.Cert

/-! ### 1. Euclidean Rational Floor, Fractional Part & Simultaneous `k`-D Dirichlet Pigeonhole -/

/-- Strict multiplication monotonicity on the right for `0 < c`. -/
theorem nbr_rat_mul_lt_mul_of_pos_right {x y c : Rat} (hxy : x < y) (hc : (0 : Rat) < c) :
    x * c < y * c := by
  have hdiff : (0 : Rat) < (y - x) * c := rat_mul_pos (by grind) hc
  grind

/-- Strict multiplication monotonicity on the left for `0 < c`. -/
theorem nbr_rat_mul_lt_mul_of_pos_left {x y c : Rat} (hxy : x < y) (hc : (0 : Rat) < c) :
    c * x < c * y := by
  have hdiff : (0 : Rat) < c * (y - x) := rat_mul_pos hc (by grind)
  grind

/-- Linearity of `finSum` over subtraction. -/
theorem nbr_finSum_sub :
    ∀ (n : Nat) (f g : Nat → Rat),
      finSum n (fun j => f j - g j) = finSum n f - finSum n g
  | 0, _, _ => by simp only [finSum_zero]; grind
  | m + 1, f, g => by
    simp only [finSum_succ, nbr_finSum_sub m f g]
    grind

/-- Constructive Euclidean floor `⌊x⌋` on `Rat` via `Int.ediv` (`x.num / (x.den : Int)`). -/
def ratFloor (x : Rat) : Int :=
  x.num / (x.den : Int)

/-- Fractional part `{x} = x - ⌊x⌋ ∈ [0, 1)` on `Rat`. -/
def ratFract (x : Rat) : Rat :=
  x - (ratFloor x : Rat)

/-- Exact identity `ratFract x = ((x.num % (x.den : Int)) : Rat) / ((x.den : Nat) : Rat)`. -/
theorem ratFract_eq_mod_div_den (x : Rat) :
    ratFract x = ((x.num % (x.den : Int)) : Rat) / ((x.den : Nat) : Rat) := by
  unfold ratFract ratFloor
  let fl : Int := x.num / (x.den : Int)
  let rem : Int := x.num % (x.den : Int)
  change x - (fl : Rat) = (rem : Rat) / ((x.den : Nat) : Rat)
  have hden_pos : 1 ≤ x.den := Nat.pos_of_ne_zero x.den_nz
  have hd_rpos : (0 : Rat) < ((x.den : Nat) : Rat) := rat_natCast_pos hden_pos
  have hc : ((x.den : Nat) : Rat) * (((x.den : Nat) : Rat))⁻¹ = 1 :=
    Rat.mul_inv_cancel ((x.den : Nat) : Rat) (rat_ne_zero_of_pos hd_rpos)
  have hx : x = (x.num : Rat) / ((x.den : Nat) : Rat) := rat_eq_num_div_den x
  have hdiv_mod : (x.den : Int) * fl + rem = x.num :=
    Int.mul_ediv_add_emod x.num (x.den : Int)
  have hcast : ((x.den : Nat) : Rat) * (fl : Rat) + (rem : Rat) = (x.num : Rat) := by
    have h1 := congrArg (fun z : Int => (z : Rat)) hdiv_mod
    rw [Rat.intCast_add, Rat.intCast_mul] at h1
    exact h1
  conv => lhs; arg 1; rw [hx]
  simp only [Rat.div_def]
  rw [← hcast]
  calc (((x.den : Nat) : Rat) * (fl : Rat) + (rem : Rat)) * (((x.den : Nat) : Rat))⁻¹ - (fl : Rat)
      = (fl : Rat) * (((x.den : Nat) : Rat) * (((x.den : Nat) : Rat))⁻¹) +
          (rem : Rat) * (((x.den : Nat) : Rat))⁻¹ - (fl : Rat) := by grind
    _ = (rem : Rat) * (((x.den : Nat) : Rat))⁻¹ := by rw [hc]; grind

/-- Half-open unit interval enclosure `0 ≤ ratFract x ∧ ratFract x < 1` for every `x : Rat`. -/
theorem ratFract_bounds (x : Rat) :
    (0 : Rat) ≤ ratFract x ∧ ratFract x < (1 : Rat) := by
  rw [ratFract_eq_mod_div_den x]
  have hden_pos : 1 ≤ x.den := Nat.pos_of_ne_zero x.den_nz
  have hd_ine : (x.den : Int) ≠ 0 := by omega
  have hd_ipos : (0 : Int) < (x.den : Int) := by omega
  have hrem_nn : (0 : Int) ≤ x.num % (x.den : Int) := Int.emod_nonneg x.num hd_ine
  have hrem_lt : x.num % (x.den : Int) < (x.den : Int) := Int.emod_lt_of_pos x.num hd_ipos
  have hd_rpos : (0 : Rat) < ((x.den : Nat) : Rat) := rat_natCast_pos hden_pos
  have hd_inv_pos : (0 : Rat) < (((x.den : Nat) : Rat))⁻¹ := rat_inv_pos hd_rpos
  have hrem_rnn : (0 : Rat) ≤ ((x.num % (x.den : Int) : Int) : Rat) :=
    Rat.intCast_le_intCast.mpr hrem_nn
  have hrem_rlt : ((x.num % (x.den : Int) : Int) : Rat) < ((x.den : Nat) : Rat) :=
    Rat.intCast_lt_intCast.mpr hrem_lt
  constructor
  · rw [Rat.div_def]
    exact Rat.mul_nonneg hrem_rnn (by grind)
  · rw [Rat.div_def]
    have hm := nbr_rat_mul_lt_mul_of_pos_right hrem_rlt hd_inv_pos
    have hc : ((x.den : Nat) : Rat) * (((x.den : Nat) : Rat))⁻¹ = 1 :=
      Rat.mul_inv_cancel ((x.den : Nat) : Rat) (rat_ne_zero_of_pos hd_rpos)
    rw [hc] at hm
    exact hm

/-- Half-open `[0, Q)` bucket index `⌊Q * {x}⌋ ∈ {0, ..., Q - 1}` for `1 ≤ Q`. -/
def dirichletBucket (Q : Nat) (x : Rat) : Nat :=
  (ratFloor (((Q : Nat) : Rat) * ratFract x)).toNat

/-- Every `dirichletBucket Q x` (`1 ≤ Q`) satisfies `dirichletBucket Q x < Q` and traps
`Q * ratFract x` inside `[b, b + 1)`. -/
theorem dirichletBucket_spec {Q : Nat} (hQ : 1 ≤ Q) (x : Rat) :
    dirichletBucket Q x < Q ∧
    ((dirichletBucket Q x : Nat) : Rat) ≤ ((Q : Nat) : Rat) * ratFract x ∧
    ((Q : Nat) : Rat) * ratFract x < ((dirichletBucket Q x + 1 : Nat) : Rat) := by
  let y : Rat := ((Q : Nat) : Rat) * ratFract x
  rcases ratFract_bounds x with ⟨hf_nn, hf_lt⟩
  have hQ_rpos : (0 : Rat) < ((Q : Nat) : Rat) := rat_natCast_pos hQ
  have hy_nn : (0 : Rat) ≤ y := Rat.mul_nonneg (by grind) hf_nn
  have hy_lt : y < ((Q : Nat) : Rat) := by
    have hm := nbr_rat_mul_lt_mul_of_pos_left hf_lt hQ_rpos
    grind
  rcases ratFract_bounds y with ⟨hyf_nn, hyf_lt⟩
  have hfl_le : (ratFloor y : Rat) ≤ y := by
    unfold ratFract at hyf_nn
    grind
  have hy_lt_fl1 : y < (ratFloor y : Rat) + 1 := by
    unfold ratFract at hyf_lt
    grind
  have hfl_gt_neg1 : (-1 : Rat) < (ratFloor y : Rat) := by grind
  have hfl_ge0_int : (0 : Int) ≤ ratFloor y := by
    have hlt_int : (-1 : Int) < ratFloor y := Rat.intCast_lt_intCast.mp hfl_gt_neg1
    omega
  have hfl_ltQ_int : ratFloor y < (Q : Int) := by
    have hfl_ltQ_rat : (ratFloor y : Rat) < ((Q : Int) : Rat) := by
      have hQc : ((Q : Int) : Rat) = ((Q : Nat) : Rat) := rfl
      rw [hQc]; grind
    exact Rat.intCast_lt_intCast.mp hfl_ltQ_rat
  have htoNat_cast : ((dirichletBucket Q x : Nat) : Int) = ratFloor y := by
    unfold dirichletBucket
    exact Int.toNat_of_nonneg hfl_ge0_int
  have hlt_Q : dirichletBucket Q x < Q := by omega
  have hrat_eq : ((dirichletBucket Q x : Nat) : Rat) = (ratFloor y : Rat) :=
    congrArg (fun z : Int => (z : Rat)) htoNat_cast
  have hrat_succ : ((dirichletBucket Q x + 1 : Nat) : Rat) = (ratFloor y : Rat) + 1 := by
    rw [Rat.natCast_add, hrat_eq]
    rfl
  exact ⟨hlt_Q, by rw [hrat_eq]; exact hfl_le, by rw [hrat_succ]; exact hy_lt_fl1⟩

/-- **Simultaneous `k`-Dimensional Dirichlet Box Pigeonhole (`simultaneous_dirichlet_box_pigeonhole`)**:
For any dimension `k ≥ 1`, resolution `Q ≥ 1`, budget `M ≥ Q ^ k`, and vector `ξ : Nat → Rat`,
there exist `q : Nat` (`1 ≤ q ≤ M`) and `b : Nat → Int` such that for all `s < k`,
`ratAbs ((q : Rat) * ξ s - (b s : Rat)) < 1 / (Q : Rat)`. -/
theorem simultaneous_dirichlet_box_pigeonhole {k Q M : Nat}
    (hk : 1 ≤ k) (hQ : 1 ≤ Q) (hM : Q ^ k ≤ M) (ξ : Nat → Rat) :
    ∃ (q : Nat) (b : Nat → Int),
      1 ≤ q ∧ q ≤ M ∧
      ∀ s < k, ratAbs (((q : Nat) : Rat) * ξ s - (b s : Rat)) < (1 : Rat) / ((Q : Nat) : Rat) := by
  by_cases hQ1 : Q = 1
  · subst hQ1
    refine ⟨1, fun s => ratFloor (ξ s), Nat.le_refl 1, by simp at hM; exact hM, ?_⟩
    intro s _
    rcases ratFract_bounds (ξ s) with ⟨hf_nn, hf_lt⟩
    have hdiff : ((1 : Nat) : Rat) * ξ s - (ratFloor (ξ s) : Rat) = ratFract (ξ s) := by
      unfold ratFract
      have h1 : ((1 : Nat) : Rat) = 1 := rfl
      rw [h1]; grind
    rw [hdiff, ratAbs_of_nonneg hf_nn]
    have h1div : (1 : Rat) / ((1 : Nat) : Rat) = 1 := by
      rw [Rat.div_def]
      have h1 : ((1 : Nat) : Rat) = 1 := rfl
      rw [h1]
      exact Rat.mul_inv_cancel 1 (by decide)
    rw [h1div]
    exact hf_lt
  · have hQ2 : 2 ≤ Q := by omega
    have hQk_ge2 : 2 ≤ Q ^ k := by
      have hp1 : Q ^ 1 ≤ Q ^ k := nat_pow_mono_exp (by omega) hk
      rw [Nat.pow_one] at hp1
      omega
    let code : Nat → Nat := fun m =>
      encodeMixedRadix k (fun _ => Q) (fun s => dirichletBucket Q (((m : Nat) : Rat) * ξ s))
    have hcode_lt : ∀ m, m ≤ Q ^ k → code m < Q ^ k := by
      intro m _
      have hlt := encodeMixedRadix_lt k (fun _ => Q)
        (fun s => dirichletBucket Q (((m : Nat) : Rat) * ξ s))
        (fun s _ => (dirichletBucket_spec hQ (((m : Nat) : Rat) * ξ s)).1)
      rw [natFinProd_const k Q] at hlt
      exact hlt
    rcases pigeonhole_nat (Q ^ k) code hcode_lt with ⟨m₁, m₂, hlt_m, hm₂_le, hceq⟩
    let q : Nat := m₂ - m₁
    let b : Nat → Int := fun s =>
      ratFloor (((m₂ : Nat) : Rat) * ξ s) - ratFloor (((m₁ : Nat) : Rat) * ξ s)
    refine ⟨q, b, by omega, by omega, ?_⟩
    intro s hs
    have hbuck_eq :
        dirichletBucket Q (((m₁ : Nat) : Rat) * ξ s) =
          dirichletBucket Q (((m₂ : Nat) : Rat) * ξ s) :=
      encodeMixedRadix_inj k (fun _ => Q)
        (fun j => dirichletBucket Q (((m₁ : Nat) : Rat) * ξ j))
        (fun j => dirichletBucket Q (((m₂ : Nat) : Rat) * ξ j))
        (fun j _ => (dirichletBucket_spec hQ (((m₁ : Nat) : Rat) * ξ j)).1)
        (fun j _ => (dirichletBucket_spec hQ (((m₂ : Nat) : Rat) * ξ j)).1)
        hceq s hs
    rcases dirichletBucket_spec hQ (((m₁ : Nat) : Rat) * ξ s) with ⟨_, hlo₁, hhi₁⟩
    rcases dirichletBucket_spec hQ (((m₂ : Nat) : Rat) * ξ s) with ⟨_, hlo₂, hhi₂⟩
    rw [← hbuck_eq] at hlo₂ hhi₂
    have hq_cast : ((q : Nat) : Rat) = ((m₂ : Nat) : Rat) - ((m₁ : Nat) : Rat) := by
      have hm_add : m₁ + q = m₂ := by omega
      have hc := congrArg (fun n : Nat => (n : Rat)) hm_add
      rw [Rat.natCast_add] at hc
      grind
    have hdiff_eq :
        ((q : Nat) : Rat) * ξ s - (b s : Rat) =
          ratFract (((m₂ : Nat) : Rat) * ξ s) - ratFract (((m₁ : Nat) : Rat) * ξ s) := by
      unfold b ratFract
      rw [hq_cast, Rat.intCast_sub]
      grind
    rw [hdiff_eq]
    have hQ_rpos : (0 : Rat) < ((Q : Nat) : Rat) := rat_natCast_pos hQ
    have hQ_inv_pos : (0 : Rat) < (((Q : Nat) : Rat))⁻¹ := rat_inv_pos hQ_rpos
    have hcQ : ((Q : Nat) : Rat) * (((Q : Nat) : Rat))⁻¹ = 1 :=
      Rat.mul_inv_cancel ((Q : Nat) : Rat) (rat_ne_zero_of_pos hQ_rpos)
    have hsucc_sub :
        ((dirichletBucket Q (((m₁ : Nat) : Rat) * ξ s) + 1 : Nat) : Rat) -
          ((dirichletBucket Q (((m₁ : Nat) : Rat) * ξ s) : Nat) : Rat) = 1 := by
      rw [Rat.natCast_add]
      have h1 : ((1 : Nat) : Rat) = 1 := rfl
      rw [h1]; grind
    have hQ_abs :
        ((Q : Nat) : Rat) *
          ratAbs (ratFract (((m₂ : Nat) : Rat) * ξ s) - ratFract (((m₁ : Nat) : Rat) * ξ s)) < 1 := by
      rw [← ratAbs_of_nonneg (show (0 : Rat) ≤ ((Q : Nat) : Rat) by grind), ← ratAbs_mul]
      have hexp :
          ((Q : Nat) : Rat) * (ratFract (((m₂ : Nat) : Rat) * ξ s) - ratFract (((m₁ : Nat) : Rat) * ξ s)) =
          ((Q : Nat) : Rat) * ratFract (((m₂ : Nat) : Rat) * ξ s) -
            ((Q : Nat) : Rat) * ratFract (((m₁ : Nat) : Rat) * ξ s) := by grind
      rw [hexp]
      unfold ratAbs
      split <;> grind
    have hm := nbr_rat_mul_lt_mul_of_pos_right hQ_abs hQ_inv_pos
    have hlhs :
        (((Q : Nat) : Rat) *
          ratAbs (ratFract (((m₂ : Nat) : Rat) * ξ s) - ratFract (((m₁ : Nat) : Rat) * ξ s))) *
          (((Q : Nat) : Rat))⁻¹ =
        ratAbs (ratFract (((m₂ : Nat) : Rat) * ξ s) - ratFract (((m₁ : Nat) : Rat) * ξ s)) := by
      calc (((Q : Nat) : Rat) *
            ratAbs (ratFract (((m₂ : Nat) : Rat) * ξ s) - ratFract (((m₁ : Nat) : Rat) * ξ s))) *
            (((Q : Nat) : Rat))⁻¹
          = ratAbs (ratFract (((m₂ : Nat) : Rat) * ξ s) - ratFract (((m₁ : Nat) : Rat) * ξ s)) *
              (((Q : Nat) : Rat) * (((Q : Nat) : Rat))⁻¹) := by grind
        _ = ratAbs (ratFract (((m₂ : Nat) : Rat) * ξ s) - ratFract (((m₁ : Nat) : Rat) * ξ s)) := by
            rw [hcQ]; grind
    rw [hlhs] at hm
    rw [Rat.div_def]
    grind

/-! ### 2. Nesterenko's (1985) Linear Independence Criterion over `CauchyReal` -/

/-- Triangle inequality across `finSum`: `|∑_{j < n} f j| ≤ ∑_{j < n} |f j|`. -/
theorem ratAbs_finSum_le :
    ∀ (n : Nat) (f : Nat → Rat),
      ratAbs (finSum n f) ≤ finSum n (fun j => ratAbs (f j))
  | 0, _ => by
    simp only [finSum_zero]
    unfold ratAbs; split <;> grind
  | m + 1, f => by
    simp only [finSum_succ]
    have ht := ratAbs_add (finSum m f) (f m)
    have ih := ratAbs_finSum_le m f
    grind

/-- Pointwise monotonicity of `finSum`: `(∀ j < n, f j ≤ g j) → ∑ f ≤ ∑ g`. -/
theorem finSum_le_finSum :
    ∀ (n : Nat) {f g : Nat → Rat},
      (∀ j < n, f j ≤ g j) → finSum n f ≤ finSum n g
  | 0, _, _, _ => by simp [finSum]
  | m + 1, f, g, h => by
    simp only [finSum_succ]
    have ih := finSum_le_finSum m (fun j hj => h j (Nat.lt_succ_of_lt hj))
    have hm := h m (Nat.lt_succ_self m)
    grind

/-- Cast of `natFinSum` to `Rat` equals `finSum` of casts. -/
theorem natFinSum_cast_rat :
    ∀ (n : Nat) (f : Nat → Nat),
      ((natFinSum n f : Nat) : Rat) = finSum n (fun j => ((f j : Nat) : Rat))
  | 0, _ => rfl
  | m + 1, f => by
    simp only [natFinSum_succ, finSum_succ, Rat.natCast_add, natFinSum_cast_rat m f]

/-- Cast of `intFinSum` to `Rat` equals `finSum` of casts. -/
theorem intFinSum_cast_rat :
    ∀ (n : Nat) (f : Nat → Int),
      ((intFinSum n f : Int) : Rat) = finSum n (fun j => ((f j : Int) : Rat))
  | 0, _ => rfl
  | m + 1, f => by
    simp only [intFinSum_succ, finSum_succ, Rat.intCast_add, intFinSum_cast_rat m f]

/-- Additivity of `natFinSum`: `natFinSum n (f + g) = natFinSum n f + natFinSum n g`. -/
theorem nbr_natFinSum_add :
    ∀ (n : Nat) (f g : Nat → Nat),
      natFinSum n (fun i => f i + g i) = natFinSum n f + natFinSum n g
  | 0, _, _ => rfl
  | m + 1, f, g => by
    simp only [natFinSum_succ, nbr_natFinSum_add m f g]
    omega

/-- Double sum swap for `natFinSum`. -/
theorem nbr_natFinSum_comm :
    ∀ (a b : Nat) (F : Nat → Nat → Nat),
      natFinSum a (fun s => natFinSum b (fun i => F s i)) =
      natFinSum b (fun i => natFinSum a (fun s => F s i))
  | 0, b, _ => by
    simp only [natFinSum_zero]
    induction b with
    | zero => rfl
    | succ r ihr => simp only [natFinSum_succ, ← ihr, Nat.add_zero]
  | r + 1, b, F => by
    simp only [natFinSum_succ, nbr_natFinSum_comm r b F, ← nbr_natFinSum_add]

/-- Predicate asserting that `d` `CauchyReal`s `θ_0, ..., θ_{d-1}` lie in the `(k + 1)`-dimensional
rational span of `(1, ξ_0, ..., ξ_{k-1})` with common denominator `D ≥ 1` and integer coordinates
`(c₀, C)`. -/
def InRationalAffineSpan (d k D : Nat) (θ ξ : Nat → CauchyReal)
    (c₀ : Nat → Int) (C : Nat → Nat → Int) : Prop :=
  1 ≤ D ∧
  ∀ j < d,
    SeqTendsToZero (fun K =>
      ((D : Nat) : Rat) * (θ j).seq K -
        ((c₀ j : Rat) + finSum k (fun s => (C j s : Rat) * (ξ s).seq K)))

/-- `s`-th projected coordinate `A_{s+1}(p) = ∑_{j < d} p_j C_{j, s}` of a linear form `p` on the
rational basis `(1, ξ_0, ..., ξ_{k-1})`. -/
def projectedBasisCoeff (d : Nat) (C : Nat → Nat → Int) (p : Nat → Int) (s : Nat) : Int :=
  intFinSum d (fun j => p j * C j s)

/-- Constant-term projected coordinate `A_0(p) = ∑_{j < d} p_j c_{0, j}`. -/
def projectedConstCoeff (d : Nat) (c₀ p : Nat → Int) : Int :=
  intFinSum d (fun j => p j * c₀ j)

/-- `ℓ¹` norm `∑_{s < k} |A_{s+1}(p)|` of the irrational-basis projected coordinates. -/
def projectedBasisL1 (d k : Nat) (C : Nat → Nat → Int) (p : Nat → Int) : Nat :=
  natFinSum k (fun s => (projectedBasisCoeff d C p s).natAbs)

/-- Exact bilinear projection identity:
`D * ∑_{j < d} p_j θ_j - (A_0 + ∑_{s < k} A_{s+1} ξ_s) = ∑_{j < d} p_j R_j`. -/
theorem projected_linear_form_error_eq (d k D : Nat)
    (θK ξK : Nat → Rat) (c₀ : Nat → Int) (C : Nat → Nat → Int) (p : Nat → Int) :
    ((D : Nat) : Rat) * finSum d (fun j => (p j : Rat) * θK j) -
      ((projectedConstCoeff d c₀ p : Rat) +
        finSum k (fun s => (projectedBasisCoeff d C p s : Rat) * ξK s)) =
    finSum d (fun j =>
      (p j : Rat) *
        (((D : Nat) : Rat) * θK j -
          ((c₀ j : Rat) + finSum k (fun s => (C j s : Rat) * ξK s)))) := by
  unfold projectedConstCoeff projectedBasisCoeff
  rw [intFinSum_cast_rat d]
  have hswap :
      finSum k (fun s => ((intFinSum d (fun j => p j * C j s) : Int) : Rat) * ξK s) =
      finSum d (fun j => (p j : Rat) * finSum k (fun s => (C j s : Rat) * ξK s)) := by
    have h1 :
        finSum k (fun s => ((intFinSum d (fun j => p j * C j s) : Int) : Rat) * ξK s) =
        finSum k (fun s => finSum d (fun j => (p j : Rat) * (C j s : Rat) * ξK s)) := by
      refine finSum_congr k ?_
      intro s _
      rw [intFinSum_cast_rat d, ← finSum_mul_const]
      refine finSum_congr d ?_
      intro j _
      rw [Rat.intCast_mul]
    rw [h1, finSum_comm k d]
    refine finSum_congr d ?_
    intro j _
    rw [← finSum_const_mul]
    refine finSum_congr k ?_
    intro s _
    grind
  rw [hswap]
  clear hswap
  induction d with
  | zero =>
    simp only [finSum_zero]
    grind
  | succ m ih =>
    simp only [finSum_succ, Rat.intCast_mul]
    rw [← ih]
    grind

/-- Weighted sum of `SeqTendsToZero` terms tends to `0`. -/
theorem seqTendsToZero_finSum_weighted :
    ∀ (d : Nat) (w : Nat → Rat) (R : Nat → Nat → Rat),
      (∀ j < d, SeqTendsToZero (R j)) →
      SeqTendsToZero (fun K => finSum d (fun j => w j * R j K))
  | 0, _, _, _ => by
    intro ε hε
    refine ⟨0, fun _ _ => ?_⟩
    simp only [finSum_zero]
    have ha0 : ratAbs 0 = 0 := by unfold ratAbs; split <;> grind
    rw [ha0]; grind
  | m + 1, w, R, hR => by
    intro ε hε
    have h2_pos : (0 : Rat) < 2 := by decide
    have hε2_pos : (0 : Rat) < ε / 2 := by
      rw [Rat.div_def]; exact rat_mul_pos hε (rat_inv_pos h2_pos)
    rcases seqTendsToZero_finSum_weighted m w R (fun j hj => hR j (Nat.lt_succ_of_lt hj))
      (ε / 2) hε2_pos with ⟨N₁, hN₁⟩
    let B : Rat := ratAbs (w m) + 1
    have hwm_nn : (0 : Rat) ≤ ratAbs (w m) := ratAbs_nonneg (w m)
    have hB_pos : (0 : Rat) < B := by unfold B; grind
    have hδ_pos : (0 : Rat) < (ε / 2) / B := by
      rw [Rat.div_def]; exact rat_mul_pos hε2_pos (rat_inv_pos hB_pos)
    rcases hR m (Nat.lt_succ_self m) ((ε / 2) / B) hδ_pos with ⟨N₂, hN₂⟩
    refine ⟨Nat.max N₁ N₂, fun K hK => ?_⟩
    simp only [finSum_succ]
    have ht := ratAbs_add (finSum m (fun j => w j * R j K)) (w m * R m K)
    have h1 : ratAbs (finSum m (fun j => w j * R j K)) ≤ ε / 2 :=
      hN₁ K (Nat.le_trans (Nat.le_max_left N₁ N₂) hK)
    have h2 : ratAbs (R m K) ≤ (ε / 2) / B :=
      hN₂ K (Nat.le_trans (Nat.le_max_right N₁ N₂) hK)
    have hmul : ratAbs (w m * R m K) ≤ ε / 2 := by
      rw [ratAbs_mul]
      have hle1 : ratAbs (w m) * ratAbs (R m K) ≤ B * ((ε / 2) / B) := by
        have hm1 := rat_mul_le_mul_of_nonneg_right (show ratAbs (w m) ≤ B by unfold B; grind)
          (ratAbs_nonneg (R m K))
        have hm2 := Rat.mul_le_mul_of_nonneg_left h2 (show (0 : Rat) ≤ B by grind)
        exact Rat.le_trans hm1 hm2
      have hcan : B * ((ε / 2) / B) = ε / 2 := by
        rw [Rat.div_def]
        have hc := Rat.mul_inv_cancel B (rat_ne_zero_of_pos hB_pos)
        calc B * ((ε / 2) * B⁻¹) = (ε / 2) * (B * B⁻¹) := by grind
          _ = ε / 2 := by rw [hc]; grind
      rw [hcan] at hle1
      exact hle1
    have hhalf_sum : ε / 2 + ε / 2 = ε := by
      rw [Rat.div_def]
      have hc := Rat.mul_inv_cancel (2 : Rat) (by decide)
      calc ε * (2 : Rat)⁻¹ + ε * (2 : Rat)⁻¹ = ε * ((2 : Rat) * (2 : Rat)⁻¹) := by grind
        _ = ε := by rw [hc]; grind
    grind

/-- **Nesterenko's (1985) Single-Window Subspace Obstruction (`nesterenko_linear_independence_window`)**:
Let `θ_0, ..., θ_{d-1}` lie in `InRationalAffineSpan d k D θ ξ c₀ C` (`1 ≤ k`, `1 ≤ D`).
Suppose an integer vector `p : Nat → Int` has projected height `projectedBasisL1 d k C p ≤ H`
and eventual two-sided decay window `∀ K ≥ N₀, α ≤ |∑_{j < d} p_j (θ_j)_K| ≤ β` (`0 < α`).
Then **no** resolution `Q ≥ 1` can simultaneously satisfy `H / Q < D * α`, `4 * H ≤ Q`, and
`Q ^ k * D * β ≤ 1 / 4`! -/
theorem nesterenko_linear_independence_window
    {d k D H Q N₀ : Nat} {θ ξ : Nat → CauchyReal}
    {c₀ : Nat → Int} {C : Nat → Nat → Int} {p : Nat → Int} {α β : Rat}
    (hk : 1 ≤ k) (hQ : 1 ≤ Q)
    (hspan : InRationalAffineSpan d k D θ ξ c₀ C)
    (hH : projectedBasisL1 d k C p ≤ H)
    (hα : (0 : Rat) < α)
    (hwin : ∀ K : Nat, N₀ ≤ K →
      α ≤ ratAbs (finSum d (fun j => (p j : Rat) * (θ j).seq K)) ∧
      ratAbs (finSum d (fun j => (p j : Rat) * (θ j).seq K)) ≤ β)
    (hgap : ((H : Nat) : Rat) / ((Q : Nat) : Rat) < ((D : Nat) : Rat) * α)
    (hHQ4 : 4 * H ≤ Q)
    (hQβ : ((Q ^ k : Nat) : Rat) * ((D : Nat) : Rat) * β ≤ (1 : Rat) / 4) :
    False := by
  rcases hspan with ⟨hD1, hrem⟩
  have hQ_rpos : (0 : Rat) < ((Q : Nat) : Rat) := rat_natCast_pos hQ
  have hQk_pos : 1 ≤ Q ^ k := Nat.pow_pos (by omega)
  have hQk_rpos : (0 : Rat) < ((Q ^ k : Nat) : Rat) := rat_natCast_pos hQk_pos
  have hcQ : ((Q : Nat) : Rat) * (((Q : Nat) : Rat))⁻¹ = 1 :=
    Rat.mul_inv_cancel ((Q : Nat) : Rat) (rat_ne_zero_of_pos hQ_rpos)
  have h4_pos : (0 : Rat) < 4 := by decide
  have h14_pos : (0 : Rat) < (1 : Rat) / 4 := by
    rw [Rat.div_def]; exact rat_mul_pos (by decide) (rat_inv_pos h4_pos)
  let gap : Rat := ((D : Nat) : Rat) * α - ((H : Nat) : Rat) / ((Q : Nat) : Rat)
  have hgap_pos : (0 : Rat) < gap := by unfold gap; grind
  have h2_pos : (0 : Rat) < 2 := by decide
  have hgap2_pos : (0 : Rat) < gap / 2 := by
    rw [Rat.div_def]; exact rat_mul_pos hgap_pos (rat_inv_pos h2_pos)
  let η : Rat := if gap / 2 ≤ (1 : Rat) / 4 then gap / 2 else (1 : Rat) / 4
  have hη_pos : (0 : Rat) < η := by unfold η; split <;> grind
  have hη_le_14 : η ≤ (1 : Rat) / 4 := by unfold η; split <;> grind
  have hη_le_gap2 : η ≤ gap / 2 := by unfold η; split <;> grind
  have hε_pos : (0 : Rat) < η / ((Q ^ k : Nat) : Rat) := by
    rw [Rat.div_def]; exact rat_mul_pos hη_pos (rat_inv_pos hQk_rpos)
  let E : Nat → Rat := fun K =>
    finSum d (fun j =>
      (p j : Rat) *
        (((D : Nat) : Rat) * (θ j).seq K -
          ((c₀ j : Rat) + finSum k (fun s => (C j s : Rat) * (ξ s).seq K))))
  have hE_zero : SeqTendsToZero E :=
    seqTendsToZero_finSum_weighted d (fun j => (p j : Rat))
      (fun j K => ((D : Nat) : Rat) * (θ j).seq K -
        ((c₀ j : Rat) + finSum k (fun s => (C j s : Rat) * (ξ s).seq K)))
      hrem
  rcases hE_zero (η / ((Q ^ k : Nat) : Rat)) hε_pos with ⟨N₁, hN₁⟩
  let K : Nat := Nat.max N₀ N₁
  rcases hwin K (Nat.le_max_left N₀ N₁) with ⟨hL_lo, hL_hi⟩
  have hEK_le : ratAbs (E K) ≤ η / ((Q ^ k : Nat) : Rat) :=
    hN₁ K (Nat.le_max_right N₀ N₁)
  rcases simultaneous_dirichlet_box_pigeonhole hk hQ (Nat.le_refl (Q ^ k))
    (fun s => (ξ s).seq K) with ⟨q, b, hq1, hq_le, hdir⟩
  let A₀ : Int := projectedConstCoeff d c₀ p
  let A : Nat → Int := projectedBasisCoeff d C p
  let Z : Int := (q : Int) * A₀ + intFinSum k (fun s => A s * b s)
  let LK : Rat := finSum d (fun j => (p j : Rat) * (θ j).seq K)
  have hproj_K :
      ((D : Nat) : Rat) * LK - ((A₀ : Rat) + finSum k (fun s => (A s : Rat) * (ξ s).seq K)) = E K :=
    projected_linear_form_error_eq d k D (fun j => (θ j).seq K) (fun s => (ξ s).seq K) c₀ C p
  have hZ_cast :
      (Z : Rat) = ((q : Nat) : Rat) * (A₀ : Rat) + finSum k (fun s => (A s : Rat) * (b s : Rat)) := by
    unfold Z
    rw [Rat.intCast_add, Rat.intCast_mul, intFinSum_cast_rat k]
    have hqc : (((q : Int) : Rat)) = ((q : Nat) : Rat) := rfl
    rw [hqc]
    have hsum :
        finSum k (fun s => ((A s * b s : Int) : Rat)) =
        finSum k (fun s => (A s : Rat) * (b s : Rat)) :=
      finSum_congr k (fun s _ => Rat.intCast_mul (A s) (b s))
    rw [hsum]
  have hdecomp :
      ((q : Nat) : Rat) * (((D : Nat) : Rat) * LK) - (Z : Rat) =
      finSum k (fun s => (A s : Rat) * (((q : Nat) : Rat) * (ξ s).seq K - (b s : Rat))) +
        ((q : Nat) : Rat) * E K := by
    have hm := congrArg (fun x : Rat => ((q : Nat) : Rat) * x) hproj_K
    have hlin :
        ((q : Nat) : Rat) * finSum k (fun s => (A s : Rat) * (ξ s).seq K) -
          finSum k (fun s => (A s : Rat) * (b s : Rat)) =
        finSum k (fun s => (A s : Rat) * (((q : Nat) : Rat) * (ξ s).seq K - (b s : Rat))) := by
      rw [← finSum_const_mul, ← nbr_finSum_sub]
      refine finSum_congr k ?_
      intro s _
      grind
    rw [hZ_cast]
    grind
  have hdir_sum_le :
      ratAbs (finSum k (fun s => (A s : Rat) * (((q : Nat) : Rat) * (ξ s).seq K - (b s : Rat)))) ≤
        ((H : Nat) : Rat) / ((Q : Nat) : Rat) := by
    have h1 := ratAbs_finSum_le k
      (fun s => (A s : Rat) * (((q : Nat) : Rat) * (ξ s).seq K - (b s : Rat)))
    have h2 :
        finSum k (fun s => ratAbs ((A s : Rat) * (((q : Nat) : Rat) * (ξ s).seq K - (b s : Rat)))) ≤
        finSum k (fun s => (((A s).natAbs : Nat) : Rat) * ((1 : Rat) / ((Q : Nat) : Rat))) := by
      refine finSum_le_finSum k ?_
      intro s hs
      rw [ratAbs_mul, ratAbs_intCast (A s)]
      have hlt_s := rat_le_of_lt (hdir s hs)
      exact Rat.mul_le_mul_of_nonneg_left hlt_s (Rat.natCast_le_natCast.mpr (Nat.zero_le _))
    have h3 :
        finSum k (fun s => (((A s).natAbs : Nat) : Rat) * ((1 : Rat) / ((Q : Nat) : Rat))) =
        ((projectedBasisL1 d k C p : Nat) : Rat) * ((1 : Rat) / ((Q : Nat) : Rat)) := by
      rw [finSum_mul_const]
      unfold projectedBasisL1
      rw [natFinSum_cast_rat k]
    have h4 :
        ((projectedBasisL1 d k C p : Nat) : Rat) * ((1 : Rat) / ((Q : Nat) : Rat)) ≤
        ((H : Nat) : Rat) / ((Q : Nat) : Rat) := by
      have hH_rat : ((projectedBasisL1 d k C p : Nat) : Rat) ≤ ((H : Nat) : Rat) :=
        Rat.natCast_le_natCast.mpr hH
      have h1Q_nn : (0 : Rat) ≤ (1 : Rat) / ((Q : Nat) : Rat) := by
        rw [Rat.div_def]; have := rat_inv_pos hQ_rpos; grind
      have hm := rat_mul_le_mul_of_nonneg_right hH_rat h1Q_nn
      have hrhs : ((H : Nat) : Rat) * ((1 : Rat) / ((Q : Nat) : Rat)) =
          ((H : Nat) : Rat) / ((Q : Nat) : Rat) := by
        simp only [Rat.div_def]; grind
      rw [hrhs] at hm
      exact hm
    exact Rat.le_trans h1 (Rat.le_trans h2 (by rw [h3]; exact h4))
  have hqEK_le : ratAbs (((q : Nat) : Rat) * E K) ≤ η := by
    rw [ratAbs_mul, ratAbs_of_nonneg (show (0 : Rat) ≤ ((q : Nat) : Rat) by grind)]
    have hq_rat : ((q : Nat) : Rat) ≤ ((Q ^ k : Nat) : Rat) := Rat.natCast_le_natCast.mpr hq_le
    have hm1 := rat_mul_le_mul_of_nonneg_right hq_rat (ratAbs_nonneg (E K))
    have hm2 := Rat.mul_le_mul_of_nonneg_left hEK_le (show (0 : Rat) ≤ ((Q ^ k : Nat) : Rat) by grind)
    have hcan : ((Q ^ k : Nat) : Rat) * (η / ((Q ^ k : Nat) : Rat)) = η := by
      rw [Rat.div_def]
      have hc := Rat.mul_inv_cancel ((Q ^ k : Nat) : Rat) (rat_ne_zero_of_pos hQk_rpos)
      calc ((Q ^ k : Nat) : Rat) * (η * (((Q ^ k : Nat) : Rat))⁻¹)
          = η * (((Q ^ k : Nat) : Rat) * (((Q ^ k : Nat) : Rat))⁻¹) := by grind
        _ = η := by rw [hc]; grind
    rw [hcan] at hm2
    exact Rat.le_trans hm1 hm2
  have hc4 : (4 : Rat) * (4 : Rat)⁻¹ = 1 := Rat.mul_inv_cancel 4 (by decide)
  have hHQ_le_14 : ((H : Nat) : Rat) / ((Q : Nat) : Rat) ≤ (1 : Rat) / 4 := by
    apply rat_div_le_of_le_mul hQ_rpos
    have h4H_rat : ((4 * H : Nat) : Rat) ≤ ((Q : Nat) : Rat) := Rat.natCast_le_natCast.mpr hHQ4
    rw [Rat.natCast_mul] at h4H_rat
    have h4_cast : ((4 : Nat) : Rat) = 4 := rfl
    rw [h4_cast] at h4H_rat
    have hm4 := Rat.mul_le_mul_of_nonneg_left h4H_rat
      (show (0 : Rat) ≤ (4 : Rat)⁻¹ by have := rat_inv_pos h4_pos; grind)
    rw [Rat.div_def]
    calc ((H : Nat) : Rat) = ((4 : Rat) * (4 : Rat)⁻¹) * ((H : Nat) : Rat) := by rw [hc4]; grind
      _ = (4 : Rat)⁻¹ * (4 * ((H : Nat) : Rat)) := by grind
      _ ≤ (4 : Rat)⁻¹ * ((Q : Nat) : Rat) := hm4
      _ = ((1 : Rat) * (4 : Rat)⁻¹) * ((Q : Nat) : Rat) := by grind
  have hqDL_hi : ratAbs (((q : Nat) : Rat) * (((D : Nat) : Rat) * LK)) ≤ (1 : Rat) / 4 := by
    rw [ratAbs_mul, ratAbs_mul,
        ratAbs_of_nonneg (show (0 : Rat) ≤ ((q : Nat) : Rat) by grind),
        ratAbs_of_nonneg (show (0 : Rat) ≤ ((D : Nat) : Rat) by grind)]
    have hq_rat : ((q : Nat) : Rat) ≤ ((Q ^ k : Nat) : Rat) := Rat.natCast_le_natCast.mpr hq_le
    have hD_nn : (0 : Rat) ≤ ((D : Nat) : Rat) := Rat.natCast_le_natCast.mpr (Nat.zero_le D)
    have h1 : ((q : Nat) : Rat) * (((D : Nat) : Rat) * ratAbs LK) ≤
        ((Q ^ k : Nat) : Rat) * (((D : Nat) : Rat) * β) := by
      have hm1 := Rat.mul_le_mul_of_nonneg_left hL_hi hD_nn
      have hm2 := rat_mul_le_mul_of_nonneg_right hq_rat (Rat.mul_nonneg hD_nn (ratAbs_nonneg LK))
      have hm3 := Rat.mul_le_mul_of_nonneg_left hm1 (show (0 : Rat) ≤ ((Q ^ k : Nat) : Rat) by grind)
      exact Rat.le_trans hm2 hm3
    have hassoc : ((Q ^ k : Nat) : Rat) * (((D : Nat) : Rat) * β) =
        ((Q ^ k : Nat) : Rat) * ((D : Nat) : Rat) * β := by grind
    rw [hassoc] at h1
    exact Rat.le_trans h1 hQβ
  have hZ_eq0 : Z = 0 := by
    have hZ_expr :
        (Z : Rat) = ((q : Nat) : Rat) * (((D : Nat) : Rat) * LK) +
          (-(finSum k (fun s => (A s : Rat) * (((q : Nat) : Rat) * (ξ s).seq K - (b s : Rat))) +
              ((q : Nat) : Rat) * E K)) := by
      grind
    have ht1 := ratAbs_add (((q : Nat) : Rat) * (((D : Nat) : Rat) * LK))
      (-(finSum k (fun s => (A s : Rat) * (((q : Nat) : Rat) * (ξ s).seq K - (b s : Rat))) +
          ((q : Nat) : Rat) * E K))
    rw [← hZ_expr, ratAbs_neg] at ht1
    have ht2 := ratAbs_add
      (finSum k (fun s => (A s : Rat) * (((q : Nat) : Rat) * (ξ s).seq K - (b s : Rat))))
      (((q : Nat) : Rat) * E K)
    have hZ_lt1 : ratAbs (Z : Rat) < 1 := by
      have hsum_le : ratAbs (Z : Rat) ≤ (1 : Rat) / 4 + ((1 : Rat) / 4 + (1 : Rat) / 4) := by
        grind
      have h34_lt1 : (1 : Rat) / 4 + ((1 : Rat) / 4 + (1 : Rat) / 4) < 1 := by
        simp only [Rat.div_def]
        have hi4 : (0 : Rat) < (4 : Rat)⁻¹ := rat_inv_pos h4_pos
        have h4sum : (1 : Rat) * (4 : Rat)⁻¹ + ((1 : Rat) * (4 : Rat)⁻¹ + (1 : Rat) * (4 : Rat)⁻¹) +
            (1 : Rat) * (4 : Rat)⁻¹ = 1 := by
          calc (1 : Rat) * (4 : Rat)⁻¹ + ((1 : Rat) * (4 : Rat)⁻¹ + (1 : Rat) * (4 : Rat)⁻¹) +
                (1 : Rat) * (4 : Rat)⁻¹
              = (4 : Rat) * (4 : Rat)⁻¹ := by grind
            _ = 1 := hc4
        grind
      grind
    rw [ratAbs_intCast Z] at hZ_lt1
    by_cases hZ0 : Z = 0
    · exact hZ0
    · exfalso
      have hZ1 : (1 : Rat) ≤ ((Z.natAbs : Nat) : Rat) :=
        Rat.natCast_le_natCast.mpr (Int.natAbs_pos.mpr hZ0)
      grind
  have hZ0_rat : (Z : Rat) = 0 := by rw [hZ_eq0]; rfl
  rw [hZ0_rat] at hdecomp
  have hsimp : ((q : Nat) : Rat) * (((D : Nat) : Rat) * LK) - 0 =
      ((q : Nat) : Rat) * (((D : Nat) : Rat) * LK) := by grind
  rw [hsimp] at hdecomp
  have hDα_le : ((D : Nat) : Rat) * α ≤ ratAbs (((q : Nat) : Rat) * (((D : Nat) : Rat) * LK)) := by
    rw [ratAbs_mul, ratAbs_mul,
        ratAbs_of_nonneg (show (0 : Rat) ≤ ((q : Nat) : Rat) by grind),
        ratAbs_of_nonneg (show (0 : Rat) ≤ ((D : Nat) : Rat) by grind)]
    have hq_ge1 : (1 : Rat) ≤ ((q : Nat) : Rat) := Rat.natCast_le_natCast.mpr hq1
    have hD_nn : (0 : Rat) ≤ ((D : Nat) : Rat) := Rat.natCast_le_natCast.mpr (Nat.zero_le D)
    have hα_nn : (0 : Rat) ≤ α := by grind
    have hm1 : ((D : Nat) : Rat) * α ≤ ((D : Nat) : Rat) * ratAbs LK :=
      Rat.mul_le_mul_of_nonneg_left hL_lo hD_nn
    have ha := rat_mul_le_mul_of_nonneg_right hq_ge1 (Rat.mul_nonneg hD_nn hα_nn)
    have hb := Rat.mul_le_mul_of_nonneg_left hm1 (show (0 : Rat) ≤ ((q : Nat) : Rat) by grind)
    have hc : (1 : Rat) * (((D : Nat) : Rat) * α) = ((D : Nat) : Rat) * α := by grind
    rw [hc] at ha
    exact Rat.le_trans ha hb
  rw [hdecomp] at hDα_le
  have ht := ratAbs_add
    (finSum k (fun s => (A s : Rat) * (((q : Nat) : Rat) * (ξ s).seq K - (b s : Rat))))
    (((q : Nat) : Rat) * E K)
  have hub : ((D : Nat) : Rat) * α ≤ ((H : Nat) : Rat) / ((Q : Nat) : Rat) + gap / 2 := by
    grind
  have hc2 : (2 : Rat) * (2 : Rat)⁻¹ = 1 := Rat.mul_inv_cancel 2 (by decide)
  have hstrict : ((H : Nat) : Rat) / ((Q : Nat) : Rat) + gap / 2 < ((D : Nat) : Rat) * α := by
    have hhalf_lt : gap / 2 < gap := by
      rw [Rat.div_def]
      have hp : (0 : Rat) < gap * (2 : Rat)⁻¹ := rat_mul_pos hgap_pos (rat_inv_pos h2_pos)
      have hsum : gap * (2 : Rat)⁻¹ + gap * (2 : Rat)⁻¹ = gap := by
        calc gap * (2 : Rat)⁻¹ + gap * (2 : Rat)⁻¹ = gap * ((2 : Rat) * (2 : Rat)⁻¹) := by grind
          _ = gap := by rw [hc2]; grind
      grind
    unfold gap at hhalf_lt ⊢
    grind
  grind

/-- **Nesterenko's (1985) Asymptotic Dimension Lower-Bound Theorem
(`nesterenko_dimension_exceeds_subspace`)**:
If for every `(D, M)` (`1 ≤ D`, `1 ≤ M`), a sequence of integer linear forms `p_N` on
`(θ_0, ..., θ_{d-1})` admits an index `N`, resolution `Q ≥ 1`, coefficient bound `H_N`
(`M * ∑_{j < d} |p_{N, j}| ≤ H_N`), and window `(α_N, β_N)` (`0 < α_N`) satisfying
`H_N / Q < D * α_N`, `4 * H_N ≤ Q`, and `Q ^ k * D * β_N ≤ 1 / 4`,
then `(θ_0, ..., θ_{d-1})` **cannot** lie in any `(k + 1)`-dimensional rational affine span
`(1, ξ_0, ..., ξ_{k-1})`! -/
theorem nesterenko_dimension_exceeds_subspace
    {d k : Nat} (hk : 1 ≤ k) (θ : Nat → CauchyReal)
    (p : Nat → Nat → Int)
    (hforms : ∀ (D M : Nat), 1 ≤ D → 1 ≤ M →
      ∃ (N Q H : Nat) (α β : Rat) (N₀ : Nat),
        1 ≤ Q ∧
        (0 : Rat) < α ∧
        M * natFinSum d (fun j => (p N j).natAbs) ≤ H ∧
        (∀ K : Nat, N₀ ≤ K →
          α ≤ ratAbs (finSum d (fun j => (p N j : Rat) * (θ j).seq K)) ∧
          ratAbs (finSum d (fun j => (p N j : Rat) * (θ j).seq K)) ≤ β) ∧
        ((H : Nat) : Rat) / ((Q : Nat) : Rat) < ((D : Nat) : Rat) * α ∧
        4 * H ≤ Q ∧
        ((Q ^ k : Nat) : Rat) * ((D : Nat) : Rat) * β ≤ (1 : Rat) / 4) :
    ∀ (D : Nat) (ξ : Nat → CauchyReal) (c₀ : Nat → Int) (C : Nat → Nat → Int),
      ¬ InRationalAffineSpan d k D θ ξ c₀ C := by
  intro D ξ c₀ C hspan
  have hD1 : 1 ≤ D := hspan.1
  let M : Nat := 1 + natFinSum k (fun s => natFinSum d (fun j => (C j s).natAbs))
  have hM1 : 1 ≤ M := by unfold M; omega
  rcases hforms D M hD1 hM1 with ⟨N, Q, H, α, β, N₀, hQ, hα, hMH, hwin, hgap, hHQ4, hQβ⟩
  have hproj_le : projectedBasisL1 d k C (p N) ≤ M * natFinSum d (fun j => (p N j).natAbs) := by
    have h1 : ∀ (n : Nat) (f : Nat → Nat) (i : Nat), i < n → f i ≤ natFinSum n f := by
      intro n f i hi
      induction n with
      | zero => omega
      | succ r ihr =>
        simp only [natFinSum_succ]
        by_cases hir : i = r
        · subst hir; omega
        · have := ihr (by omega); omega
    have hsum_s_le : ∀ j < d, natFinSum k (fun s => (C j s).natAbs) ≤ M := by
      intro j hj
      unfold M
      rw [nbr_natFinSum_comm k d (fun s i => (C i s).natAbs)]
      have hle := h1 d (fun i => natFinSum k (fun s => (C i s).natAbs)) j hj
      omega
    have hint_tri : ∀ (n : Nat) (g : Nat → Int),
        (intFinSum n g).natAbs ≤ natFinSum n (fun j => (g j).natAbs) := by
      intro n g; induction n with
      | zero => exact Nat.le_refl 0
      | succ r ihr =>
        simp only [intFinSum_succ, natFinSum_succ]
        have ht := Int.natAbs_add_le (intFinSum r g) (g r)
        omega
    have hnat_mono : ∀ (n : Nat) (f g : Nat → Nat),
        (∀ i < n, f i ≤ g i) → natFinSum n f ≤ natFinSum n g := by
      intro n f g h; induction n with
      | zero => exact Nat.le_refl 0
      | succ r ihr =>
        simp only [natFinSum_succ]
        exact Nat.add_le_add (ihr (fun i hi => h i (Nat.lt_succ_of_lt hi)))
          (h r (Nat.lt_succ_self r))
    unfold projectedBasisL1 projectedBasisCoeff
    have hstep1 :
        natFinSum k (fun s => (intFinSum d (fun j => p N j * C j s)).natAbs) ≤
        natFinSum k (fun s => natFinSum d (fun j => (p N j).natAbs * (C j s).natAbs)) := by
      refine hnat_mono k _ _ ?_
      intro s _
      have ht := hint_tri d (fun j => p N j * C j s)
      have heq : ∀ n : Nat,
          natFinSum n (fun j => (p N j * C j s).natAbs) =
          natFinSum n (fun j => (p N j).natAbs * (C j s).natAbs) := by
        intro n; induction n with
        | zero => rfl
        | succ r ihr => rw [natFinSum_succ, natFinSum_succ, Int.natAbs_mul, ihr]
      rw [← heq d]; exact ht
    rw [nbr_natFinSum_comm k d (fun s j => (p N j).natAbs * (C j s).natAbs)] at hstep1
    have hfactor : ∀ (n c : Nat) (f : Nat → Nat),
        natFinSum n (fun i => c * f i) = c * natFinSum n f := by
      intro n c f; induction n with
      | zero => simp [natFinSum]
      | succ r ihr => simp only [natFinSum_succ, ihr, Nat.mul_add]
    have hstep2 :
        natFinSum d (fun j => natFinSum k (fun s => (p N j).natAbs * (C j s).natAbs)) ≤
        natFinSum d (fun j => M * (p N j).natAbs) := by
      refine hnat_mono d _ _ ?_
      intro j hj
      rw [hfactor k (p N j).natAbs (fun s => (C j s).natAbs), Nat.mul_comm]
      exact Nat.mul_le_mul_right (p N j).natAbs (hsum_s_le j hj)
    rw [hfactor d M (fun j => (p N j).natAbs)] at hstep2
    exact Nat.le_trans hstep1 hstep2
  exact nesterenko_linear_independence_window hk hQ hspan (Nat.le_trans hproj_le hMH)
    hα hwin hgap hHQ4 hQβ

/-! ### 3. Beukers–Ball–Rivoal Rising-Factorial Partial Fractions & `lcm(1..n)^{2a+1}` Clearing -/

/-- Rising-factorial rational denominator `∏_{j=0}^n (t + j)` (`risingProd t 0 = t`). -/
def risingProd (t : Rat) : Nat → Rat
  | 0 => t
  | n + 1 => risingProd t n * (t + ((n + 1 : Nat) : Rat))

/-- Non-vanishing of `risingProd t n` when `t + j ≠ 0` for all `j ≤ n`. -/
theorem risingProd_ne_zero (t : Rat) :
    ∀ (n : Nat), (∀ j ≤ n, t + ((j : Nat) : Rat) ≠ 0) → risingProd t n ≠ 0
  | 0, h => by
    unfold risingProd
    have h0 := h 0 (Nat.le_refl 0)
    have hc0 : ((0 : Nat) : Rat) = 0 := rfl
    rw [hc0] at h0; grind
  | m + 1, h => by
    unfold risingProd
    have h1 := risingProd_ne_zero t m (fun j hj => h j (Nat.le_trans hj (Nat.le_succ m)))
    have h2 := h (m + 1) (Nat.le_refl (m + 1))
    intro hmul0
    have hp := rat_mul_pos (ratAbs_pos_of_ne_zero h1) (ratAbs_pos_of_ne_zero h2)
    rw [← ratAbs_mul, hmul0] at hp
    have ha0 : ratAbs 0 = 0 := by unfold ratAbs; split <;> grind
    rw [ha0] at hp; grind

/-- Shifting `risingProd`: `(t + n + 1) * risingProd t n = t * risingProd (t + 1) n`. -/
theorem risingProd_shift (t : Rat) :
    ∀ n : Nat,
      (t + ((n + 1 : Nat) : Rat)) * risingProd t n = t * risingProd (t + 1) n
  | 0 => by
    unfold risingProd
    have h1 : ((1 : Nat) : Rat) = 1 := rfl
    rw [h1]; grind
  | m + 1 => by
    have hlhs : risingProd t (m + 1) = risingProd t m * (t + ((m + 1 : Nat) : Rat)) := rfl
    have hrhs : risingProd (t + 1) (m + 1) =
        risingProd (t + 1) m * ((t + 1) + ((m + 1 : Nat) : Rat)) := rfl
    rw [hlhs, hrhs]
    have ih := risingProd_shift t m
    have hcast : (((m + 1) + 1 : Nat) : Rat) = (1 : Rat) + ((m + 1 : Nat) : Rat) := by
      rw [Rat.natCast_add]
      have h1 : ((1 : Nat) : Rat) = 1 := rfl
      rw [h1]; grind
    calc (t + (((m + 1) + 1 : Nat) : Rat)) * (risingProd t m * (t + ((m + 1 : Nat) : Rat)))
        = (t + (((m + 1) + 1 : Nat) : Rat)) * ((t + ((m + 1 : Nat) : Rat)) * risingProd t m) := by grind
      _ = (t + (((m + 1) + 1 : Nat) : Rat)) * (t * risingProd (t + 1) m) := by rw [ih]
      _ = t * (risingProd (t + 1) m * ((t + 1) + ((m + 1 : Nat) : Rat))) := by
          rw [hcast]; grind

/-- Pascal's identity for `certBinom`: `certBinom (n + 1) (j + 1) = certBinom n j + certBinom n (j + 1)`. -/
theorem nbr_certBinom_succ_succ (n j : Nat) :
    certBinom (n + 1) (j + 1) = certBinom n j + certBinom n (j + 1) := rfl

/-- **Beukers–Ball–Rivoal Rising-Factorial Partial-Fraction Identity
(`ball_rivoal_rising_partial_fraction`)**:
For every `n ∈ ℕ` and every `t : Rat` avoiding the poles `{0, -1, ..., -n}`,
`n! / ∏_{j=0}^n (t + j) = ∑_{j=0}^n (-1)^j C(n, j) / (t + j)`. -/
theorem ball_rivoal_rising_partial_fraction :
    ∀ (n : Nat) (t : Rat),
      (∀ j ≤ n, t + ((j : Nat) : Rat) ≠ 0) →
      ((factNat n : Nat) : Rat) / risingProd t n =
        finSum (n + 1) (fun j =>
          ratAltSign j * ((certBinom n j : Nat) : Rat) / (t + ((j : Nat) : Rat)))
  | 0, t, _ => by
    simp only [factNat_zero_eq, risingProd, finSum_succ, finSum_zero]
    have ha0 : ratAltSign 0 = 1 := rfl
    have hb0 : certBinom 0 0 = 1 := rfl
    have hc0 : ((0 : Nat) : Rat) = 0 := rfl
    have hc1 : ((1 : Nat) : Rat) = 1 := rfl
    rw [ha0, hb0, hc0, hc1]
    simp only [Rat.div_def]
    grind
  | m + 1, t, hpoles => by
    have hpoles_t : ∀ j ≤ m, t + ((j : Nat) : Rat) ≠ 0 :=
      fun j hj => hpoles j (Nat.le_trans hj (Nat.le_succ m))
    have hpoles_t1 : ∀ j ≤ m, (t + 1) + ((j : Nat) : Rat) ≠ 0 := by
      intro j hj
      have h1 := hpoles (j + 1) (Nat.succ_le_succ hj)
      have hc : ((j + 1 : Nat) : Rat) = ((j : Nat) : Rat) + 1 := by
        rw [Rat.natCast_add]; rfl
      rw [hc] at h1
      intro h0
      apply h1
      grind
    have hrp_t_nz : risingProd t m ≠ 0 := risingProd_ne_zero t m hpoles_t
    have hrp_t1_nz : risingProd (t + 1) m ≠ 0 := risingProd_ne_zero (t + 1) m hpoles_t1
    have hrp_full_nz : risingProd t (m + 1) ≠ 0 := risingProd_ne_zero t (m + 1) hpoles
    have htele :
        ((factNat (m + 1) : Nat) : Rat) / risingProd t (m + 1) =
          ((factNat m : Nat) : Rat) / risingProd t m -
            ((factNat m : Nat) : Rat) / risingProd (t + 1) m := by
      have hshift := risingProd_shift t m
      have hdef : risingProd t (m + 1) = risingProd t m * (t + ((m + 1 : Nat) : Rat)) := rfl
      have hmul_eq :
          (((factNat (m + 1) : Nat) : Rat) / risingProd t (m + 1)) *
            (risingProd t (m + 1) * risingProd (t + 1) m) =
          (((factNat m : Nat) : Rat) / risingProd t m -
            ((factNat m : Nat) : Rat) / risingProd (t + 1) m) *
            (risingProd t (m + 1) * risingProd (t + 1) m) := by
        simp only [Rat.div_def]
        have hc_full := Rat.inv_mul_cancel (risingProd t (m + 1)) hrp_full_nz
        have hc_t := Rat.inv_mul_cancel (risingProd t m) hrp_t_nz
        have hc_t1 := Rat.inv_mul_cancel (risingProd (t + 1) m) hrp_t1_nz
        have hlhs :
            (((factNat (m + 1) : Nat) : Rat) * (risingProd t (m + 1))⁻¹) *
              (risingProd t (m + 1) * risingProd (t + 1) m) =
            ((factNat (m + 1) : Nat) : Rat) * risingProd (t + 1) m := by
          calc (((factNat (m + 1) : Nat) : Rat) * (risingProd t (m + 1))⁻¹) *
                (risingProd t (m + 1) * risingProd (t + 1) m)
              = ((factNat (m + 1) : Nat) : Rat) *
                  (((risingProd t (m + 1))⁻¹ * risingProd t (m + 1)) * risingProd (t + 1) m) := by grind
            _ = ((factNat (m + 1) : Nat) : Rat) * risingProd (t + 1) m := by rw [hc_full]; grind
        have hrhs :
            (((factNat m : Nat) : Rat) * (risingProd t m)⁻¹ -
              ((factNat m : Nat) : Rat) * (risingProd (t + 1) m)⁻¹) *
              (risingProd t (m + 1) * risingProd (t + 1) m) =
            ((factNat m : Nat) : Rat) *
              ((t + ((m + 1 : Nat) : Rat)) * risingProd (t + 1) m - risingProd t (m + 1)) := by
          rw [hdef]
          calc (((factNat m : Nat) : Rat) * (risingProd t m)⁻¹ -
                ((factNat m : Nat) : Rat) * (risingProd (t + 1) m)⁻¹) *
                ((risingProd t m * (t + ((m + 1 : Nat) : Rat))) * risingProd (t + 1) m)
              = ((factNat m : Nat) : Rat) *
                  (((risingProd t m)⁻¹ * risingProd t m) *
                    ((t + ((m + 1 : Nat) : Rat)) * risingProd (t + 1) m) -
                  ((risingProd (t + 1) m)⁻¹ * risingProd (t + 1) m) *
                    (risingProd t m * (t + ((m + 1 : Nat) : Rat)))) := by grind
            _ = ((factNat m : Nat) : Rat) *
                  ((t + ((m + 1 : Nat) : Rat)) * risingProd (t + 1) m -
                    (risingProd t m * (t + ((m + 1 : Nat) : Rat)))) := by
                rw [hc_t, hc_t1]; grind
        rw [hlhs, hrhs, hdef]
        have hdiff_prod :
            (t + ((m + 1 : Nat) : Rat)) * risingProd (t + 1) m -
              risingProd t m * (t + ((m + 1 : Nat) : Rat)) =
            ((m + 1 : Nat) : Rat) * risingProd (t + 1) m := by
          have hs : risingProd t m * (t + ((m + 1 : Nat) : Rat)) =
              t * risingProd (t + 1) m := by rw [← hshift]; grind
          rw [hs]; grind
        rw [hdiff_prod, factNat_succ_eq, Rat.natCast_mul]
        grind
      have hprod_nz : risingProd t (m + 1) * risingProd (t + 1) m ≠ 0 := by
        intro h0
        have hp := rat_mul_pos (ratAbs_pos_of_ne_zero hrp_full_nz) (ratAbs_pos_of_ne_zero hrp_t1_nz)
        rw [← ratAbs_mul, h0] at hp
        have ha0 : ratAbs 0 = 0 := by unfold ratAbs; split <;> grind
        rw [ha0] at hp; grind
      have hinv := Rat.mul_inv_cancel _ hprod_nz
      have hcancel := congrArg (fun z => z * (risingProd t (m + 1) * risingProd (t + 1) m)⁻¹) hmul_eq
      simp only [Rat.mul_assoc, hinv, Rat.mul_one] at hcancel
      exact hcancel
    rw [htele,
        ball_rivoal_rising_partial_fraction m t hpoles_t,
        ball_rivoal_rising_partial_fraction m (t + 1) hpoles_t1]
    rw [finSum_succ_left m, finSum_succ_left (m + 1)]
    rw [finSum_succ m, finSum_succ m]
    have h0_same :
        ratAltSign 0 * ((certBinom m 0 : Nat) : Rat) / (t + ((0 : Nat) : Rat)) =
        ratAltSign 0 * ((certBinom (m + 1) 0 : Nat) : Rat) / (t + ((0 : Nat) : Rat)) := by
      have hb1 : certBinom m 0 = 1 := by cases m <;> rfl
      have hb2 : certBinom (m + 1) 0 = 1 := rfl
      rw [hb1, hb2]
    have hdiag_one : ∀ a : Nat, certBinom a a = 1 := by
      intro a; induction a with
      | zero => rfl
      | succ u ihu =>
        change certBinom u u + certBinom u (u + 1) = 1
        have hgt : ∀ x y : Nat, x < y → certBinom x y = 0 := by
          intro x; induction x with
          | zero => intro y hy; cases y with | zero => omega | succ _ => rfl
          | succ w ihw =>
            intro y hy; cases y with
            | zero => omega
            | succ z =>
              change certBinom w z + certBinom w (z + 1) = 0
              rw [ihw z (by omega), ihw (z + 1) (by omega)]
        rw [ihu, hgt u (u + 1) (Nat.lt_succ_self u)]
    have hlast :
        -(ratAltSign m * ((certBinom m m : Nat) : Rat) / ((t + 1) + ((m : Nat) : Rat))) =
        ratAltSign (m + 1) * ((certBinom (m + 1) (m + 1) : Nat) : Rat) /
          (t + ((m + 1 : Nat) : Rat)) := by
      rw [hdiag_one m, hdiag_one (m + 1), ratAltSign_succ m]
      have hcast : (t + 1) + ((m : Nat) : Rat) = t + ((m + 1 : Nat) : Rat) := by
        rw [Rat.natCast_add]; have h1 : ((1 : Nat) : Rat) = 1 := rfl; rw [h1]; grind
      rw [hcast]
      simp only [Rat.div_def]
      grind
    have hmid :
        finSum m (fun j =>
          ratAltSign (j + 1) * ((certBinom m (j + 1) : Nat) : Rat) /
            (t + ((j + 1 : Nat) : Rat))) -
        finSum m (fun j =>
          ratAltSign j * ((certBinom m j : Nat) : Rat) /
            ((t + 1) + ((j : Nat) : Rat))) =
        finSum m (fun j =>
          ratAltSign (j + 1) * ((certBinom (m + 1) (j + 1) : Nat) : Rat) /
            (t + ((j + 1 : Nat) : Rat))) := by
      rw [← nbr_finSum_sub]
      refine finSum_congr m ?_
      intro j _
      rw [nbr_certBinom_succ_succ m j, Rat.natCast_add, ratAltSign_succ j]
      have hcast : (t + 1) + ((j : Nat) : Rat) = t + ((j + 1 : Nat) : Rat) := by
        rw [Rat.natCast_add]; have h1 : ((1 : Nat) : Rat) = 1 := rfl; rw [h1]; grind
      rw [hcast]
      simp only [Rat.div_def]
      grind
    rw [h0_same, ← hlast, ← hmid]
    grind

/-- Finite shifted harmonic/zeta tail `H_j^{(s)} = ∑_{m=1}^j 1 / m^s` arising from pole shifts in
Ball–Rivoal odd-zeta partial fractions. -/
def harmonicPowerTail (s : Nat) : Nat → Rat
  | 0 => 0
  | m + 1 => harmonicPowerTail s m + (1 : Rat) / ratPow ((m + 1 : Nat) : Rat) s

/-- Every `1 ≤ m ≤ n` divides `lcmUpTo n`. -/
theorem dvd_lcmUpTo_of_le :
    ∀ (n m : Nat), 1 ≤ m → m ≤ n → m ∣ lcmUpTo n
  | 0, _, hm1, hm0 => by omega
  | k + 1, m, hm1, hmk => by
    unfold lcmUpTo
    by_cases hmeq : m = k + 1
    · subst hmeq
      exact Nat.dvd_lcm_right (lcmUpTo k) (k + 1)
    · exact Nat.dvd_trans (dvd_lcmUpTo_of_le k m hm1 (by omega))
        (Nat.dvd_lcm_left (lcmUpTo k) (k + 1))

/-- Sums of `den = 1` rationals have `den = 1`. -/
theorem rat_den_one_add {x y : Rat} (hx : x.den = 1) (hy : y.den = 1) :
    (x + y).den = 1 := by
  have hi : (1 : Rat) * (1 : Rat)⁻¹ = 1 := Rat.mul_inv_cancel 1 (by decide)
  have hxeq : x = (x.num : Rat) := by
    have hr := rat_eq_num_div_den x
    rw [hx] at hr
    have h1 : ((1 : Nat) : Rat) = 1 := rfl
    rw [h1, Rat.div_def] at hr
    grind
  have hyeq : y = (y.num : Rat) := by
    have hr := rat_eq_num_div_den y
    rw [hy] at hr
    have h1 : ((1 : Nat) : Rat) = 1 := rfl
    rw [h1, Rat.div_def] at hr
    grind
  rw [hxeq, hyeq, ← Rat.intCast_add]
  rfl

/-- Multiplication power law `(u * v) ^ s = u ^ s * v ^ s` on `Nat`. -/
theorem nbr_nat_mul_pow (u v : Nat) :
    ∀ s : Nat, (u * v) ^ s = u ^ s * v ^ s
  | 0 => rfl
  | r + 1 => by
    rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, nbr_nat_mul_pow u v r]
    grind

/-- **Ball–Rivoal Shifted Harmonic-Pole `lcm(1..n)^{2a+1}` Denominator-Clearing Theorem
(`ball_rivoal_harmonic_tail_lcm_integrality`)**:
For every odd-zeta parameter `a : Nat`, index `n : Nat`, pole shift `j ≤ n`, pole order
`1 ≤ s ≤ 2 * a + 1`, and integer residue coefficient `c : Int`,
`(((lcmUpTo n) ^ (2 * a + 1) : Nat) : Rat) * ((c : Rat) * harmonicPowerTail s j)`
is an exact integer (`den = 1`)! -/
theorem ball_rivoal_harmonic_tail_lcm_integrality
    (a n j s : Nat) (c : Int) (hjn : j ≤ n) (_hs1 : 1 ≤ s) (hsa : s ≤ 2 * a + 1) :
    ((((lcmUpTo n) ^ (2 * a + 1) : Nat) : Rat) * ((c : Rat) * harmonicPowerTail s j)).den = 1 := by
  induction j with
  | zero =>
    unfold harmonicPowerTail
    have hz : (((lcmUpTo n) ^ (2 * a + 1) : Nat) : Rat) * ((c : Rat) * 0) = ((0 : Int) : Rat) := by
      change _ = (0 : Rat); grind
    rw [hz]; rfl
  | succ m ih =>
    unfold harmonicPowerTail
    have hdist :
        (((lcmUpTo n) ^ (2 * a + 1) : Nat) : Rat) *
          ((c : Rat) * (harmonicPowerTail s m + (1 : Rat) / ratPow ((m + 1 : Nat) : Rat) s)) =
        (((lcmUpTo n) ^ (2 * a + 1) : Nat) : Rat) * ((c : Rat) * harmonicPowerTail s m) +
        (((lcmUpTo n) ^ (2 * a + 1) : Nat) : Rat) *
          ((c : Rat) * ((1 : Rat) / ratPow ((m + 1 : Nat) : Rat) s)) := by grind
    rw [hdist]
    refine rat_den_one_add (ih (by omega)) ?_
    have hm_dvd_lcm : (m + 1) ∣ lcmUpTo n := dvd_lcmUpTo_of_le n (m + 1) (by omega) hjn
    have hpow_dvd1 : (m + 1) ^ s ∣ (lcmUpTo n) ^ s := by
      rcases hm_dvd_lcm with ⟨q, hq⟩
      exact ⟨q ^ s, by rw [hq, nbr_nat_mul_pow]⟩
    have hpow_dvd2 : (lcmUpTo n) ^ s ∣ (lcmUpTo n) ^ (2 * a + 1) := by
      refine ⟨(lcmUpTo n) ^ ((2 * a + 1) - s), ?_⟩
      rw [← Nat.pow_add]
      have he : s + ((2 * a + 1) - s) = 2 * a + 1 := by omega
      rw [he]
    rcases Nat.dvd_trans hpow_dvd1 hpow_dvd2 with ⟨Q, hQ⟩
    have hm_pos : (0 : Rat) < (((m + 1) ^ s : Nat) : Rat) :=
      rat_natCast_pos (Nat.pow_pos (Nat.succ_pos m))
    have hpow_cast : ratPow ((m + 1 : Nat) : Rat) s = (((m + 1) ^ s : Nat) : Rat) :=
      (natCast_pow_eq_ratPow (m + 1) s).symm
    rw [hpow_cast, hQ, Rat.natCast_mul, Rat.div_def]
    have hc_m := Rat.mul_inv_cancel ((((m + 1) ^ s : Nat) : Rat)) (rat_ne_zero_of_pos hm_pos)
    have hint_eq :
        ((((m + 1) ^ s : Nat) : Rat) * ((Q : Nat) : Rat)) *
          ((c : Rat) * ((1 : Rat) * ((((m + 1) ^ s : Nat) : Rat))⁻¹)) =
        (((Q : Int) * c : Int) : Rat) := by
      rw [Rat.intCast_mul]
      have hQc : (((Q : Int) : Rat)) = ((Q : Nat) : Rat) := rfl
      rw [hQc]
      calc ((((m + 1) ^ s : Nat) : Rat) * ((Q : Nat) : Rat)) *
            ((c : Rat) * ((1 : Rat) * ((((m + 1) ^ s : Nat) : Rat))⁻¹))
          = (((Q : Nat) : Rat) * (c : Rat)) *
              (((((m + 1) ^ s : Nat) : Rat) * ((((m + 1) ^ s : Nat) : Rat))⁻¹)) := by grind
        _ = ((Q : Nat) : Rat) * (c : Rat) := by rw [hc_m]; grind
    rw [hint_eq]
    rfl

/-! ### 4. Paranoid Negative Controls -/

/-- **Negative Control 22A (`control_nesterenko_without_lower_bound_fails`)**:
Dropping Nesterenko's strict lower bound `0 < α ≤ |L(θ)|` breaks linear independence completely:
`θ = (1, 2, 3)` lies in the `1`-dimensional rational span of `1` (`InRationalAffineSpan 3 1 1`
with `C ≡ 0`), yet the non-zero integer form `p = (0, 3, -2)` satisfies `L(θ_K) = 0` for all `K`! -/
theorem control_nesterenko_without_lower_bound_fails :
    let θ : Nat → CauchyReal := fun j =>
      if j == 0 then CauchyReal.ofRat 1
      else if j == 1 then CauchyReal.ofRat 2
      else CauchyReal.ofRat 3
    let ξ : Nat → CauchyReal := fun _ => CauchyReal.ofRat 0
    let c₀ : Nat → Int := fun j => if j == 0 then 1 else if j == 1 then 2 else 3
    let C : Nat → Nat → Int := fun _ _ => 0
    let p : Nat → Int := fun j => if j == 0 then 0 else if j == 1 then 3 else -2
    InRationalAffineSpan 3 1 1 θ ξ c₀ C ∧
    p 1 ≠ 0 ∧
    ∀ K : Nat, finSum 3 (fun j => (p j : Rat) * (θ j).seq K) = 0 := by
  dsimp only
  refine ⟨⟨Nat.le_refl 1, ?_⟩, by decide, ?_⟩
  · intro j hj ε hε
    refine ⟨0, fun K _ => ?_⟩
    have hz : ((1 : Nat) : Rat) *
        ((if j == 0 then CauchyReal.ofRat 1
          else if j == 1 then CauchyReal.ofRat 2
          else CauchyReal.ofRat 3).seq K) -
        ((((if j == 0 then (1 : Int) else if j == 1 then (2 : Int) else (3 : Int)) : Int) : Rat) +
          finSum 1 (fun _ => ((0 : Int) : Rat) * (CauchyReal.ofRat 0).seq K)) = 0 := by
      match j with
      | 0 => dsimp [finSum, CauchyReal.ofRat]; grind
      | 1 => dsimp [finSum, CauchyReal.ofRat]; grind
      | 2 => dsimp [finSum, CauchyReal.ofRat]; grind
      | n + 3 => omega
    dsimp only
    rw [hz]
    have ha0 : ratAbs 0 = 0 := by unfold ratAbs; split <;> grind
    rw [ha0]; grind
  · intro K
    dsimp [finSum, CauchyReal.ofRat]
    grind

/-- **Negative Control 22B (`control_ball_rivoal_exponent_2a_insufficient`)**:
At `a = 2` (`2 * a + 1 = 5`, corresponding to `ζ(3), ζ(5)`) and `n = 2`, reducing the denominator
clearing exponent from `2 * a + 1 = 5` to `2 * a = 4` leaves a non-integer half-residue:
`(lcmUpTo 2)^4 * H_2^{(5)} = 16 * (1 + 1 / 32) = 33 / 2 ∉ ℤ` (`den = 2 ≠ 1`). -/
theorem control_ball_rivoal_exponent_2a_insufficient :
    ((((lcmUpTo 2) ^ (2 * 2) : Nat) : Rat) * harmonicPowerTail 5 2) = (33 : Rat) / 2 ∧
    ((((lcmUpTo 2) ^ (2 * 2) : Nat) : Rat) * harmonicPowerTail 5 2).den = 2 := by
  have hlcm : (((lcmUpTo 2) ^ (2 * 2) : Nat) : Rat) = 16 := rfl
  have hp1 : ratPow ((1 : Nat) : Rat) 5 = 1 := by
    rw [← natCast_pow_eq_ratPow 1 5]; rfl
  have hp2 : ratPow ((2 : Nat) : Rat) 5 = 32 := by
    rw [← natCast_pow_eq_ratPow 2 5]; rfl
  have htail : harmonicPowerTail 5 2 = (1 : Rat) / 1 + (1 : Rat) / 32 := by
    change ((0 : Rat) + (1 : Rat) / ratPow ((1 : Nat) : Rat) 5) +
      (1 : Rat) / ratPow ((2 : Nat) : Rat) 5 = _
    rw [hp1, hp2]
    grind
  have heq : (16 : Rat) * ((1 : Rat) / 1 + (1 : Rat) / 32) = (33 : Rat) / 2 := by
    simp only [Rat.div_def]
    have hc1 := Rat.mul_inv_cancel (1 : Rat) (by decide)
    have hc2 := Rat.mul_inv_cancel (2 : Rat) (by decide)
    have hc32 := Rat.mul_inv_cancel (32 : Rat) (by decide)
    apply rat_eq_of_mul_eq_mul_right (show (0 : Rat) < 32 by decide)
    calc ((16 : Rat) * ((1 : Rat) * (1 : Rat)⁻¹ + (1 : Rat) * (32 : Rat)⁻¹)) * 32
        = 512 * ((1 : Rat) * (1 : Rat)⁻¹) + 16 * ((32 : Rat) * (32 : Rat)⁻¹) := by grind
      _ = 528 := by rw [hc1, hc32]; grind
      _ = 33 * 16 * ((2 : Rat) * (2 : Rat)⁻¹) := by rw [hc2]; grind
      _ = ((33 : Rat) * (2 : Rat)⁻¹) * 32 := by grind
  rw [hlcm, htail, heq]
  refine ⟨rfl, ?_⟩
  have hdiv : ((33 : Int) : Rat) / ((2 : Int) : Rat) = (33 : Rat) / 2 := rfl
  rw [← hdiv, ← Rat.divInt_eq_div 33 2]
  rfl

end DiophantineParanoid.Transcendental
