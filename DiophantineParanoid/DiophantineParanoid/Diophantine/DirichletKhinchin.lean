import DiophantineParanoid.Core.RatAlgebra
import DiophantineParanoid.Core.Places
import DiophantineParanoid.Metric.ChungErdos

/-!
# Sprint 4 (`AG-09a-2`): Constructive Dirichlet Approximation & Khinchin 0–1 Measure Laws

Paranoid-grade, zero-`sorry` formalization of:
1. **Finite Pigeonhole Principle & Constructive Dirichlet Diophantine Approximation
   (`pigeonhole_nat` & `dirichlet_approximation_rat`)**:
   For every `ξ ∈ ℚ` and integer cutoff `N ≥ 1`, there exist `1 ≤ q ≤ N` and `p ∈ ℤ` such that
   `|q * ξ - p| < 1 / N` and `|ξ - p / q| < 1 / (q * N) ≤ 1 / q^2`.
2. **Khinchin Clipped Farey Resonant Measure Bound & Convergence Tail Law
   (`khinchin_farey_level_measure_le` & `khinchin_convergence_tail_bound`)**:
   At denominator `q ≥ 1` and tolerance `ψ(q) ≥ 0`, summing the exact clipped `[0, 1]` resonant
   interval lengths `I_{q,p}(ψ) = [max(0, (p - ψ)/q), min(1, (p + ψ)/q)]` across `0 ≤ p ≤ q`
   gives `∑_{p=0}^q len(I_{q,p}(ψ)) ≤ 2 * ψ(q)`, and across any tail window `[N, N + L)` gives
   measure `≤ 2 * ∑_{k < L} ψ(N + k)`.
3. **Khinchin–Kochen–Stone Quasi-Independent Divergence Criterion
   (`khinchin_quasi_indep_tail_lower_bound`)**:
   Composes Sprint 1 (`kochen_stone_tail_lower_bound`) directly with coprime Farey resonant sets
   `E'_q(ψ)`: positive totient-weighted sum plus uniform pairwise quasi-independence `C > 0`
   along cofinal windows forces every tail measure `T_{N_0} ≥ 1 / C`.
4. **Paranoid Controls**:
   - Positive witness: Explicit Dirichlet witness on `ξ = 7 / 5` at `N = 3`.
   - Negative Control 1 (`control_farey_unclipped_sum_exceeds_two_psi`): Omitting `[0, 1]`
     endpoint clipping violates `≤ 2 * ψ(q)` (`6 / 25 ≤ 1 / 5 → False`).
   - Negative Control 2 (`control_duffin_schaeffer_noncoprime_inclusion`): Non-coprime fraction
     `2 / 4` creates a strictly redundant resonant interval inside `E_2` when `ψ(4) ≤ 2 * ψ(2)`,
     illustrating why `gcd(p, q) = 1` cannot be omitted without monotonicity of `ψ`.
-/

namespace DiophantineParanoid.Diophantine

open DiophantineParanoid.Core
open DiophantineParanoid.Metric

/-! ### 1. Finite Pigeonhole Principle & Constructive Dirichlet Approximation -/

/-- Finite Pigeonhole Principle on `ℕ`: any map `B : {0, ..., N} → {0, ..., N - 1}`
admits `i < j ≤ N` with `B i = B j`. -/
theorem pigeonhole_nat :
    ∀ (N : Nat) (B : Nat → Nat),
      (∀ k, k ≤ N → B k < N) →
      ∃ i j, i < j ∧ j ≤ N ∧ B i = B j
  | 0, B, hB => by
    exfalso
    have h0 := hB 0 (Nat.le_refl 0)
    omega
  | N + 1, B, hB => by
    by_cases hhit : ∃ i, i < N + 1 ∧ B i = B (N + 1)
    · rcases hhit with ⟨i, hi, heq⟩
      exact ⟨i, N + 1, hi, Nat.le_refl (N + 1), heq⟩
    · let v := B (N + 1)
      have hv : v < N + 1 := hB (N + 1) (Nat.le_refl (N + 1))
      let B' : Nat → Nat := fun k => if B k < v then B k else B k - 1
      have hB' : ∀ k, k ≤ N → B' k < N := by
        intro k hk
        have hk_lt : k < N + 1 := by omega
        have hBk_lt : B k < N + 1 := hB k (by omega)
        have hBk_ne : B k ≠ v := fun heq => hhit ⟨k, hk_lt, heq⟩
        unfold B'
        split <;> omega
      rcases pigeonhole_nat N B' hB' with ⟨i, j, hij, hjN, hBij'⟩
      have hi_lt : i < N + 1 := by omega
      have hj_lt : j < N + 1 := by omega
      have hBi_ne : B i ≠ v := fun heq => hhit ⟨i, hi_lt, heq⟩
      have hBj_ne : B j ≠ v := fun heq => hhit ⟨j, hj_lt, heq⟩
      have hBij : B i = B j := by
        unfold B' at hBij'
        by_cases h1 : B i < v <;> by_cases h2 : B j < v <;>
          simp only [h1, h2, ↓reduceIte] at hBij' <;> omega
      exact ⟨i, j, hij, by omega, hBij⟩

/-- Euclidean integer floor of `k * ξ.num / ξ.den`. -/
def scaledFloor (ξ : Rat) (k : Nat) : Int :=
  ((k : Int) * ξ.num) / (ξ.den : Int)

/-- Non-negative Euclidean remainder `((k * ξ.num) % ξ.den).toNat ∈ {0, ..., ξ.den - 1}`. -/
def scaledRem (ξ : Rat) (k : Nat) : Nat :=
  (((k : Int) * ξ.num) % (ξ.den : Int)).toNat

/-- Remainder bound `scaledRem ξ k < ξ.den`. -/
theorem scaledRem_lt_den (ξ : Rat) (k : Nat) : scaledRem ξ k < ξ.den := by
  unfold scaledRem
  have hd_pos : (0 : Int) < (ξ.den : Int) := by
    have hp : 0 < ξ.den := Nat.pos_of_ne_zero ξ.den_nz
    omega
  have hd_ne : (ξ.den : Int) ≠ 0 := by omega
  have hnn : 0 ≤ ((k : Int) * ξ.num) % (ξ.den : Int) :=
    Int.emod_nonneg ((k : Int) * ξ.num) hd_ne
  have hlt : ((k : Int) * ξ.num) % (ξ.den : Int) < (ξ.den : Int) :=
    Int.emod_lt_of_pos ((k : Int) * ξ.num) hd_pos
  omega

/-- Strict positivity `(0 : Rat) < (n : Rat)` for `0 < n : Nat`. -/
theorem natCast_pos_rat {n : Nat} (hn : 0 < n) : (0 : Rat) < ((n : Nat) : Rat) :=
  Rat.natCast_lt_natCast (a := 0) (b := n) |>.mpr hn

/-- Fundamental Euclidean decomposition `(k : Rat) * ξ - scaledFloor ξ k = scaledRem ξ k / ξ.den`. -/
theorem rat_fracPart_eq (ξ : Rat) (k : Nat) :
    ((k : Nat) : Rat) * ξ - (scaledFloor ξ k : Rat) =
      ((scaledRem ξ k : Nat) : Rat) / ((ξ.den : Nat) : Rat) := by
  have hd_pos : 0 < ξ.den := Nat.pos_of_ne_zero ξ.den_nz
  have hd_int_ne : (ξ.den : Int) ≠ 0 := by omega
  have hd_rat_pos : (0 : Rat) < ((ξ.den : Nat) : Rat) := natCast_pos_rat hd_pos
  have hd_rat_ne : ((ξ.den : Nat) : Rat) ≠ 0 := by grind
  let A : Int := (k : Int) * ξ.num
  have hdiv_mod : (ξ.den : Int) * (A / (ξ.den : Int)) + A % (ξ.den : Int) = A :=
    Int.mul_ediv_add_emod A (ξ.den : Int)
  have hrem_nn : 0 ≤ A % (ξ.den : Int) := Int.emod_nonneg A hd_int_ne
  have hrem_cast : ((scaledRem ξ k : Nat) : Int) = A % (ξ.den : Int) := by
    unfold scaledRem
    change (Int.toNat (A % (ξ.den : Int)) : Int) = A % (ξ.den : Int)
    omega
  have hrat_id : ((ξ.den : Nat) : Rat) * (scaledFloor ξ k : Rat) +
      ((scaledRem ξ k : Nat) : Rat) = ((k : Nat) : Rat) * (ξ.num : Rat) := by
    have h1 := congrArg (fun z : Int => (z : Rat)) hdiv_mod
    rw [Rat.intCast_add, Rat.intCast_mul] at h1
    have hrem_r : ((A % (ξ.den : Int) : Int) : Rat) = ((scaledRem ξ k : Nat) : Rat) := by
      rw [← hrem_cast]
      rfl
    have hA_r : (A : Rat) = ((k : Nat) : Rat) * (ξ.num : Rat) := by
      unfold A
      rw [Rat.intCast_mul]
      rfl
    rw [hrem_r, hA_r] at h1
    exact h1
  have hxi_def : ξ = (ξ.num : Rat) * ((ξ.den : Nat) : Rat)⁻¹ := by
    have h1 := rat_eq_num_div_den ξ
    rw [Rat.div_def] at h1
    exact h1
  have hxi_mul : ((k : Nat) : Rat) * ξ =
      ((k : Nat) : Rat) * ((ξ.num : Rat) * ((ξ.den : Nat) : Rat)⁻¹) :=
    congrArg (fun z => ((k : Nat) : Rat) * z) hxi_def
  rw [hxi_mul, Rat.div_def]
  have hinv : ((ξ.den : Nat) : Rat) * ((ξ.den : Nat) : Rat)⁻¹ = 1 :=
    Rat.mul_inv_cancel _ hd_rat_ne
  calc ((k : Nat) : Rat) * ((ξ.num : Rat) * ((ξ.den : Nat) : Rat)⁻¹) - (scaledFloor ξ k : Rat)
      = (((k : Nat) : Rat) * (ξ.num : Rat)) * ((ξ.den : Nat) : Rat)⁻¹ -
        (scaledFloor ξ k : Rat) * (((ξ.den : Nat) : Rat) * ((ξ.den : Nat) : Rat)⁻¹) := by
        rw [hinv]
        grind
    _ = ((((k : Nat) : Rat) * (ξ.num : Rat)) -
          ((ξ.den : Nat) : Rat) * (scaledFloor ξ k : Rat)) *
        ((ξ.den : Nat) : Rat)⁻¹ := by grind
    _ = ((scaledRem ξ k : Nat) : Rat) * ((ξ.den : Nat) : Rat)⁻¹ := by
        rw [← hrat_id]
        grind

/-- Reciprocal inequality `1 / b ≤ 1 / a` for `0 < a ≤ b` in `Rat`. -/
theorem rat_one_div_le_one_div {a b : Rat} (ha : (0 : Rat) < a) (hab : a ≤ b) :
    (1 : Rat) / b ≤ (1 : Rat) / a := by
  have hb : (0 : Rat) < b := by grind
  apply rat_div_le_of_le_mul hb
  have ha_ne : a ≠ 0 := by grind
  have hinv_pos : (0 : Rat) < a⁻¹ := rat_inv_pos ha
  have hmul : a⁻¹ * a ≤ a⁻¹ * b := Rat.mul_le_mul_of_nonneg_left hab (by grind)
  rw [Rat.inv_mul_cancel a ha_ne] at hmul
  rw [Rat.div_def]
  grind

/-- Strict division bound `x / c < y / c` from `x < y` and `0 < c`. -/
theorem rat_div_lt_div_right {x y c : Rat} (hc : (0 : Rat) < c) (hxy : x < y) :
    x / c < y / c := by
  have hinv_pos : (0 : Rat) < c⁻¹ := rat_inv_pos hc
  have hdiff : (0 : Rat) < (y - x) * c⁻¹ := rat_mul_pos (by grind) hinv_pos
  rw [Rat.div_def, Rat.div_def]
  grind

/-- **Constructive Dirichlet Diophantine Approximation Theorem**:
For every rational `ξ ∈ ℚ` and integer cutoff `N ≥ 1`, there exist `q : Nat` (`1 ≤ q ≤ N`)
and `p : Int` such that
`|q * ξ - p| < 1 / N` and `|ξ - p / q| < 1 / (q * N) ≤ 1 / q^2`. -/
theorem dirichlet_approximation_rat (ξ : Rat) {N : Nat} (hN : 1 ≤ N) :
    ∃ (q : Nat) (p : Int),
      1 ≤ q ∧ q ≤ N ∧
      ratAbs (((q : Nat) : Rat) * ξ - (p : Rat)) < (1 : Rat) / ((N : Nat) : Rat) ∧
      ratAbs (ξ - (p : Rat) / ((q : Nat) : Rat)) <
        (1 : Rat) / (((q : Nat) : Rat) * ((N : Nat) : Rat)) ∧
      (1 : Rat) / (((q : Nat) : Rat) * ((N : Nat) : Rat)) ≤
        (1 : Rat) / (((q : Nat) : Rat) * ((q : Nat) : Rat)) := by
  let d := ξ.den
  have hd_pos : 0 < d := Nat.pos_of_ne_zero ξ.den_nz
  let bucket : Nat → Nat := fun k => (N * scaledRem ξ k) / d
  have hbucket : ∀ k, k ≤ N → bucket k < N := by
    intro k _
    unfold bucket
    have hr : scaledRem ξ k < d := scaledRem_lt_den ξ k
    have hmul : N * scaledRem ξ k < N * d := Nat.mul_lt_mul_of_pos_left hr (by omega)
    exact (Nat.div_lt_iff_lt_mul hd_pos).mpr hmul
  rcases pigeonhole_nat N bucket hbucket with ⟨i, j, hij, hjN, hBij⟩
  let q : Nat := j - i
  let p : Int := scaledFloor ξ j - scaledFloor ξ i
  have hq_ge1 : 1 ≤ q := by omega
  have hq_leN : q ≤ N := by omega
  have hji_cast : ((q : Nat) : Rat) = ((j : Nat) : Rat) - ((i : Nat) : Rat) := by
    have hadd : i + q = j := by omega
    have hc := Rat.natCast_add i q
    rw [hadd] at hc
    grind
  have hp_cast : (p : Rat) = (scaledFloor ξ j : Rat) - (scaledFloor ξ i : Rat) :=
    Rat.intCast_sub (scaledFloor ξ j) (scaledFloor ξ i)
  have hdiff_eq : ((q : Nat) : Rat) * ξ - (p : Rat) =
      (((scaledRem ξ j : Nat) : Rat) - ((scaledRem ξ i : Nat) : Rat)) / ((d : Nat) : Rat) := by
    have hfj := rat_fracPart_eq ξ j
    have hfi := rat_fracPart_eq ξ i
    have hlhs : ((q : Nat) : Rat) * ξ - (p : Rat) =
        (((j : Nat) : Rat) * ξ - (scaledFloor ξ j : Rat)) -
        (((i : Nat) : Rat) * ξ - (scaledFloor ξ i : Rat)) := by
      rw [hji_cast, hp_cast]
      grind
    rw [hlhs, hfj, hfi]
    change (((scaledRem ξ j : Nat) : Rat) / ((d : Nat) : Rat)) -
      (((scaledRem ξ i : Nat) : Rat) / ((d : Nat) : Rat)) = _
    rw [Rat.div_def, Rat.div_def, Rat.div_def]
    grind
  let m := bucket i
  have hbi_lo : m * d ≤ N * scaledRem ξ i := Nat.div_mul_le_self (N * scaledRem ξ i) d
  have hbi_hi : N * scaledRem ξ i < m * d + d := by
    have h1 : (N * scaledRem ξ i) / d < m + 1 := by
      unfold m bucket
      omega
    have h2 : N * scaledRem ξ i < (m + 1) * d := (Nat.div_lt_iff_lt_mul hd_pos).mp h1
    have hexp : (m + 1) * d = m * d + d := by rw [Nat.add_mul, Nat.one_mul]
    omega
  have hbj_lo : m * d ≤ N * scaledRem ξ j := by
    have h1 := Nat.div_mul_le_self (N * scaledRem ξ j) d
    have hm_eq : m = bucket j := hBij
    rw [hm_eq]
    exact h1
  have hbj_hi : N * scaledRem ξ j < m * d + d := by
    have h1 : (N * scaledRem ξ j) / d < m + 1 := by
      have hm_eq : m = bucket j := hBij
      rw [hm_eq]
      unfold bucket
      omega
    have h2 : N * scaledRem ξ j < (m + 1) * d := (Nat.div_lt_iff_lt_mul hd_pos).mp h1
    have hexp : (m + 1) * d = m * d + d := by rw [Nat.add_mul, Nat.one_mul]
    omega
  have hN_rat_pos : (0 : Rat) < ((N : Nat) : Rat) := natCast_pos_rat (by omega)
  have hd_rat_pos : (0 : Rat) < ((d : Nat) : Rat) := natCast_pos_rat hd_pos
  have habs_num_lt :
      ((N : Nat) : Rat) * ratAbs (((scaledRem ξ j : Nat) : Rat) - ((scaledRem ξ i : Nat) : Rat)) <
      ((d : Nat) : Rat) := by
    by_cases hcmp : scaledRem ξ i ≤ scaledRem ξ j
    · have hsub_nn : (0 : Rat) ≤ ((scaledRem ξ j : Nat) : Rat) - ((scaledRem ξ i : Nat) : Rat) := by
        have hle := Rat.natCast_le_natCast.mpr hcmp
        grind
      rw [ratAbs_of_nonneg hsub_nn]
      have hnat_le : N * scaledRem ξ j < N * scaledRem ξ i + d := by omega
      have hrat_lt := Rat.natCast_lt_natCast.mpr hnat_le
      rw [Rat.natCast_add, Rat.natCast_mul, Rat.natCast_mul] at hrat_lt
      grind
    · have hsub_neg : ((scaledRem ξ j : Nat) : Rat) - ((scaledRem ξ i : Nat) : Rat) < 0 := by
        have hlt : scaledRem ξ j < scaledRem ξ i := by omega
        have hle := Rat.natCast_lt_natCast.mpr hlt
        grind
      rw [ratAbs_of_neg hsub_neg]
      have hnat_le : N * scaledRem ξ i < N * scaledRem ξ j + d := by omega
      have hrat_lt := Rat.natCast_lt_natCast.mpr hnat_le
      rw [Rat.natCast_add, Rat.natCast_mul, Rat.natCast_mul] at hrat_lt
      grind
  have hbound1 : ratAbs (((q : Nat) : Rat) * ξ - (p : Rat)) < (1 : Rat) / ((N : Nat) : Rat) := by
    rw [hdiff_eq, Rat.div_def, ratAbs_mul]
    have hinv_d_pos : (0 : Rat) < ((d : Nat) : Rat)⁻¹ := rat_inv_pos hd_rat_pos
    have hinv_d_abs : ratAbs (((d : Nat) : Rat)⁻¹) = ((d : Nat) : Rat)⁻¹ :=
      ratAbs_of_nonneg (by grind)
    rw [hinv_d_abs, ← Rat.div_def]
    have hstep1 := rat_div_lt_div_right hN_rat_pos habs_num_lt
    have hN_ne : ((N : Nat) : Rat) ≠ 0 := by grind
    have hl : (((N : Nat) : Rat) *
        ratAbs (((scaledRem ξ j : Nat) : Rat) - ((scaledRem ξ i : Nat) : Rat))) /
        ((N : Nat) : Rat) =
        ratAbs (((scaledRem ξ j : Nat) : Rat) - ((scaledRem ξ i : Nat) : Rat)) := by
      rw [Rat.div_def]
      have hinvN := Rat.mul_inv_cancel ((N : Nat) : Rat) hN_ne
      calc (((N : Nat) : Rat) *
            ratAbs (((scaledRem ξ j : Nat) : Rat) - ((scaledRem ξ i : Nat) : Rat))) *
           ((N : Nat) : Rat)⁻¹
          = (((N : Nat) : Rat) * ((N : Nat) : Rat)⁻¹) *
            ratAbs (((scaledRem ξ j : Nat) : Rat) - ((scaledRem ξ i : Nat) : Rat)) := by grind
        _ = _ := by rw [hinvN]; grind
    rw [hl] at hstep1
    have hstep2 := rat_div_lt_div_right hd_rat_pos hstep1
    have hd_ne : ((d : Nat) : Rat) ≠ 0 := by grind
    have hr : (((d : Nat) : Rat) / ((N : Nat) : Rat)) / ((d : Nat) : Rat) =
        (1 : Rat) / ((N : Nat) : Rat) := by
      rw [Rat.div_def, Rat.div_def, Rat.div_def]
      have hinvd := Rat.mul_inv_cancel ((d : Nat) : Rat) hd_ne
      calc (((d : Nat) : Rat) * ((N : Nat) : Rat)⁻¹) * ((d : Nat) : Rat)⁻¹
          = (((d : Nat) : Rat) * ((d : Nat) : Rat)⁻¹) * ((N : Nat) : Rat)⁻¹ := by grind
        _ = 1 * ((N : Nat) : Rat)⁻¹ := by rw [hinvd]
    rw [hr] at hstep2
    exact hstep2
  have hq_rat_pos : (0 : Rat) < ((q : Nat) : Rat) := natCast_pos_rat (by omega)
  have hq_rat_ne : ((q : Nat) : Rat) ≠ 0 := by grind
  have hbound2 : ratAbs (ξ - (p : Rat) / ((q : Nat) : Rat)) <
      (1 : Rat) / (((q : Nat) : Rat) * ((N : Nat) : Rat)) := by
    have hfactor : ξ - (p : Rat) / ((q : Nat) : Rat) =
        (((q : Nat) : Rat) * ξ - (p : Rat)) / ((q : Nat) : Rat) := by
      rw [Rat.div_def, Rat.div_def]
      have hinvq := Rat.mul_inv_cancel ((q : Nat) : Rat) hq_rat_ne
      calc ξ - (p : Rat) * ((q : Nat) : Rat)⁻¹
          = ξ * (((q : Nat) : Rat) * ((q : Nat) : Rat)⁻¹) -
            (p : Rat) * ((q : Nat) : Rat)⁻¹ := by rw [hinvq]; grind
        _ = (((q : Nat) : Rat) * ξ - (p : Rat)) * ((q : Nat) : Rat)⁻¹ := by grind
    rw [hfactor, Rat.div_def, ratAbs_mul]
    have hinvq_pos : (0 : Rat) < ((q : Nat) : Rat)⁻¹ := rat_inv_pos hq_rat_pos
    have hinvq_abs : ratAbs (((q : Nat) : Rat)⁻¹) = ((q : Nat) : Rat)⁻¹ :=
      ratAbs_of_nonneg (by grind)
    rw [hinvq_abs, ← Rat.div_def]
    have hdiv := rat_div_lt_div_right hq_rat_pos hbound1
    have hr : ((1 : Rat) / ((N : Nat) : Rat)) / ((q : Nat) : Rat) =
        (1 : Rat) / (((q : Nat) : Rat) * ((N : Nat) : Rat)) := by
      rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.inv_mul_rev]
      grind
    rw [hr] at hdiv
    exact hdiv
  have hbound3 : (1 : Rat) / (((q : Nat) : Rat) * ((N : Nat) : Rat)) ≤
      (1 : Rat) / (((q : Nat) : Rat) * ((q : Nat) : Rat)) := by
    apply rat_one_div_le_one_div (rat_mul_pos hq_rat_pos hq_rat_pos)
    exact Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr hq_leN) (by grind)
  exact ⟨q, p, hq_ge1, hq_leN, hbound1, hbound2, hbound3⟩

/-! ### 2. Khinchin Farey Clipped Resonant Measure & Convergence Law -/

/-- Minimum of two rational numbers. -/
def ratMin (x y : Rat) : Rat :=
  if x ≤ y then x else y

/-- `ratMin x y ≤ x`. -/
theorem ratMin_le_left (x y : Rat) : ratMin x y ≤ x := by
  unfold ratMin
  split <;> grind

/-- `ratMin x y ≤ y`. -/
theorem ratMin_le_right (x y : Rat) : ratMin x y ≤ y := by
  unfold ratMin
  split <;> grind

/-- Length of a rational interval `[lo, hi]` (`max(0, hi - lo)`). -/
def intervalLen (lo hi : Rat) : Rat :=
  ratMax 0 (hi - lo)

/-- Length of `[p/q - ψ/q, p/q + ψ/q] ∩ [0, 1]` at Farey numerator `p` and denominator `q`. -/
def fareyResonantLen (q p : Nat) (ψ : Rat) : Rat :=
  let lo := ratMax 0 ((((p : Nat) : Rat) - ψ) / ((q : Nat) : Rat))
  let hi := ratMin 1 ((((p : Nat) : Rat) + ψ) / ((q : Nat) : Rat))
  intervalLen lo hi

/-- Total measure cover sum `∑_{p = 0}^q len(I_{q, p}(ψ))` at denominator `q`. -/
def fareyLevelMeasureCover (q : Nat) (ψ : Rat) : Rat :=
  finSum (q + 1) (fun p => fareyResonantLen q p ψ)

/-- Endpoint `p = 0` clipped resonant length is at most `ψ / q` (`q ≥ 1`, `ψ ≥ 0`). -/
theorem fareyResonantLen_zero_le {q : Nat} (hq : 1 ≤ q) {ψ : Rat} (hψ : (0 : Rat) ≤ ψ) :
    fareyResonantLen q 0 ψ ≤ ψ / ((q : Nat) : Rat) := by
  unfold fareyResonantLen intervalLen
  have hq_pos : (0 : Rat) < ((q : Nat) : Rat) := natCast_pos_rat (by omega)
  have hinv_pos : (0 : Rat) < ((q : Nat) : Rat)⁻¹ := rat_inv_pos hq_pos
  have h0_le_lo : (0 : Rat) ≤ ratMax 0 ((((0 : Nat) : Rat) - ψ) / ((q : Nat) : Rat)) :=
    le_ratMax_left _ _
  have hhi_le : ratMin 1 ((((0 : Nat) : Rat) + ψ) / ((q : Nat) : Rat)) ≤
      (((0 : Nat) : Rat) + ψ) / ((q : Nat) : Rat) :=
    ratMin_le_right _ _
  have hpsi_nn : (0 : Rat) ≤ ψ / ((q : Nat) : Rat) := by
    rw [Rat.div_def]
    exact Rat.mul_nonneg hψ (by grind)
  have hcast0 : ((0 : Nat) : Rat) = 0 := rfl
  apply ratMax_le hpsi_nn
  rw [hcast0] at hhi_le
  have h0add : (0 : Rat) + ψ = ψ := by grind
  rw [h0add] at hhi_le
  grind

/-- Endpoint `p = q` clipped resonant length is at most `ψ / q` (`q ≥ 1`, `ψ ≥ 0`). -/
theorem fareyResonantLen_top_le {q : Nat} (hq : 1 ≤ q) {ψ : Rat} (hψ : (0 : Rat) ≤ ψ) :
    fareyResonantLen q q ψ ≤ ψ / ((q : Nat) : Rat) := by
  unfold fareyResonantLen intervalLen
  have hq_pos : (0 : Rat) < ((q : Nat) : Rat) := natCast_pos_rat (by omega)
  have hq_ne : ((q : Nat) : Rat) ≠ 0 := by grind
  have hinv_pos : (0 : Rat) < ((q : Nat) : Rat)⁻¹ := rat_inv_pos hq_pos
  have hlo_ge : (((q : Nat) : Rat) - ψ) / ((q : Nat) : Rat) ≤
      ratMax 0 ((((q : Nat) : Rat) - ψ) / ((q : Nat) : Rat)) :=
    le_ratMax_right _ _
  have hhi_le1 : ratMin 1 ((((q : Nat) : Rat) + ψ) / ((q : Nat) : Rat)) ≤ 1 :=
    ratMin_le_left _ _
  have hpsi_nn : (0 : Rat) ≤ ψ / ((q : Nat) : Rat) := by
    rw [Rat.div_def]
    exact Rat.mul_nonneg hψ (by grind)
  apply ratMax_le hpsi_nn
  have hdecomp : (((q : Nat) : Rat) - ψ) / ((q : Nat) : Rat) = 1 - ψ / ((q : Nat) : Rat) := by
    rw [Rat.div_def, Rat.div_def]
    have hinv := Rat.mul_inv_cancel ((q : Nat) : Rat) hq_ne
    calc (((q : Nat) : Rat) - ψ) * ((q : Nat) : Rat)⁻¹
        = ((q : Nat) : Rat) * ((q : Nat) : Rat)⁻¹ - ψ * ((q : Nat) : Rat)⁻¹ := by grind
      _ = 1 - ψ * ((q : Nat) : Rat)⁻¹ := by rw [hinv]
  rw [hdecomp] at hlo_ge
  grind

/-- Interior `p` clipped resonant length is at most `(2 * ψ) / q` (`q ≥ 1`, `ψ ≥ 0`). -/
theorem fareyResonantLen_interior_le {q : Nat} (hq : 1 ≤ q) (p : Nat)
    {ψ : Rat} (hψ : (0 : Rat) ≤ ψ) :
    fareyResonantLen q p ψ ≤ ((2 : Rat) * ψ) / ((q : Nat) : Rat) := by
  unfold fareyResonantLen intervalLen
  have hq_pos : (0 : Rat) < ((q : Nat) : Rat) := natCast_pos_rat (by omega)
  have hinv_pos : (0 : Rat) < ((q : Nat) : Rat)⁻¹ := rat_inv_pos hq_pos
  have hlo_ge : (((p : Nat) : Rat) - ψ) / ((q : Nat) : Rat) ≤
      ratMax 0 ((((p : Nat) : Rat) - ψ) / ((q : Nat) : Rat)) :=
    le_ratMax_right _ _
  have hhi_le : ratMin 1 ((((p : Nat) : Rat) + ψ) / ((q : Nat) : Rat)) ≤
      (((p : Nat) : Rat) + ψ) / ((q : Nat) : Rat) :=
    ratMin_le_right _ _
  have h2psi_nn : (0 : Rat) ≤ ((2 : Rat) * ψ) / ((q : Nat) : Rat) := by
    rw [Rat.div_def]
    exact Rat.mul_nonneg (by grind) (by grind)
  apply ratMax_le h2psi_nn
  have hdiff : ((((p : Nat) : Rat) + ψ) / ((q : Nat) : Rat)) -
      ((((p : Nat) : Rat) - ψ) / ((q : Nat) : Rat)) =
      ((2 : Rat) * ψ) / ((q : Nat) : Rat) := by
    rw [Rat.div_def, Rat.div_def, Rat.div_def]
    grind
  grind

/-- **Exact Clipped Farey Resonant Level Measure Bound**:
For every denominator `q ≥ 1` and tolerance `ψ ≥ 0`,
`∑_{p = 0}^q len([p/q - ψ/q, p/q + ψ/q] ∩ [0, 1]) ≤ 2 * ψ`. -/
theorem khinchin_farey_level_measure_le {q : Nat} (hq : 1 ≤ q) {ψ : Rat} (hψ : (0 : Rat) ≤ ψ) :
    fareyLevelMeasureCover q ψ ≤ (2 : Rat) * ψ := by
  cases q with
  | zero => omega
  | succ m =>
    unfold fareyLevelMeasureCover
    rw [finSum_succ]
    have hhead_split : ∀ (k : Nat) (g : Nat → Rat),
        finSum (k + 1) g = g 0 + finSum k (fun i => g (i + 1)) := by
      intro k g
      induction k with
      | zero =>
        simp only [finSum_succ, finSum_zero]
        grind
      | succ r ihr =>
        rw [finSum_succ, ihr, finSum_succ]
        grind
    rw [hhead_split m (fun p => fareyResonantLen (m + 1) p ψ)]
    have h0 := fareyResonantLen_zero_le hq hψ
    have htop := fareyResonantLen_top_le hq hψ
    have hmid : finSum m (fun i => fareyResonantLen (m + 1) (i + 1) ψ) ≤
        ((m : Nat) : Rat) * (((2 : Rat) * ψ) / ((m + 1 : Nat) : Rat)) := by
      rw [← finSum_const m (((2 : Rat) * ψ) / ((m + 1 : Nat) : Rat))]
      exact finSum_mono m (fun i _ => fareyResonantLen_interior_le hq (i + 1) hψ)
    have hq_pos : (0 : Rat) < ((m + 1 : Nat) : Rat) := natCast_pos_rat (Nat.succ_pos m)
    have hq_ne : ((m + 1 : Nat) : Rat) ≠ 0 := by grind
    have hcast_m1 : ((m + 1 : Nat) : Rat) = ((m : Nat) : Rat) + 1 := Rat.natCast_add m 1
    have htotal : (ψ / ((m + 1 : Nat) : Rat)) +
        ((m : Nat) : Rat) * (((2 : Rat) * ψ) / ((m + 1 : Nat) : Rat)) +
        (ψ / ((m + 1 : Nat) : Rat)) = (2 : Rat) * ψ := by
      rw [Rat.div_def, Rat.div_def]
      have hinv := Rat.mul_inv_cancel ((m + 1 : Nat) : Rat) hq_ne
      calc ψ * ((m + 1 : Nat) : Rat)⁻¹ +
           ((m : Nat) : Rat) * (((2 : Rat) * ψ) * ((m + 1 : Nat) : Rat)⁻¹) +
           ψ * ((m + 1 : Nat) : Rat)⁻¹
          = ((2 : Rat) * ψ) * ((((m : Nat) : Rat) + 1) * ((m + 1 : Nat) : Rat)⁻¹) := by grind
        _ = ((2 : Rat) * ψ) * (((m + 1 : Nat) : Rat) * ((m + 1 : Nat) : Rat)⁻¹) := by
            rw [← hcast_m1]
        _ = (2 : Rat) * ψ := by rw [hinv]; grind
    grind

/-- **Khinchin First Borel–Cantelli Convergence Window Bound**:
On any tail window `q ∈ [N, N + L)` with `1 ≤ N` and `0 ≤ ψ(q)`, if a finite-atom probability
discretization `M` of `[0, 1]` assigns `M.meas (E q) ≤ fareyLevelMeasureCover q (ψ q)`, then
`M.meas (eventWindowUnion N L E) ≤ 2 * ∑_{k < L} ψ(N + k)`. -/
theorem khinchin_convergence_tail_bound
    (M : FiniteAtomMeasure) (N L : Nat) (hN : 1 ≤ N)
    (E : Nat → Nat → Bool) (ψ : Nat → Rat)
    (hψ_nn : ∀ k, k < L → (0 : Rat) ≤ ψ (N + k))
    (hmeas_le : ∀ k, k < L → M.meas (E (N + k)) ≤ fareyLevelMeasureCover (N + k) (ψ (N + k))) :
    M.meas (eventWindowUnion N L E) ≤ (2 : Rat) * finSum L (fun k => ψ (N + k)) := by
  unfold eventWindowUnion
  have hsub : M.meas (eventUnion L (fun k => E (N + k))) ≤
      finSum L (fun k => M.meas (E (N + k))) :=
    M.meas_eventUnion_le_sum L (fun k => E (N + k))
  have hstep : finSum L (fun k => M.meas (E (N + k))) ≤
      finSum L (fun k => (2 : Rat) * ψ (N + k)) := by
    refine finSum_mono L ?_
    intro k hk
    have h1 := hmeas_le k hk
    have h2 := khinchin_farey_level_measure_le (q := N + k) (by omega) (hψ_nn k hk)
    grind
  rw [finSum_const_mul] at hstep
  grind

/-- **Khinchin–Kochen–Stone Quasi-Independent Divergence Theorem**:
Suppose coprime resonant Diophantine events `E'_q` have Euler-totient lower bounds
`totientWeight q ≤ (M start len).meas (E' q)` with strictly positive window sums and uniform
quasi-independence constant `C > 0` along cofinal windows `[start, start + len)` (`N₀ ≤ start`).
Then every antitone tail upper-envelope measure `T N₀` (representing `μ(⋃_{q ≥ N₀} E'_q)`)
satisfies `(1 : Rat) / C ≤ T N₀` (yielding full measure `1` as `C → 1`). -/
theorem khinchin_quasi_indep_tail_lower_bound
    (M : Nat → Nat → FiniteAtomMeasure)
    (E' : Nat → Nat → Bool)
    (totientWeight : Nat → Rat)
    (T : Nat → Rat)
    (C : Rat) (hC : (0 : Rat) < C)
    (hT_antitone : ∀ n₁ n₂, n₁ ≤ n₂ → T n₂ ≤ T n₁)
    (hT_upper : ∀ start len, (M start len).meas (eventWindowUnion start len E') ≤ T start)
    (h_totient_le : ∀ start len k, k < len →
      totientWeight (start + k) ≤ (M start len).meas (E' (start + k)))
    (h_cofinal : ∀ N₀, ∃ start len, N₀ ≤ start ∧
      (0 : Rat) < finSum len (fun k => totientWeight (start + k)) ∧
      finSum len (fun i => finSum len (fun j =>
        (M start len).meas (eventInter (E' (start + i)) (E' (start + j))))) ≤
      C * (finSum len (fun k => (M start len).meas (E' (start + k))) *
           finSum len (fun k => (M start len).meas (E' (start + k))))) :
    ∀ N₀, (1 : Rat) / C ≤ T N₀ := by
  apply kochen_stone_tail_lower_bound M E' T C hC hT_antitone hT_upper
  intro N₀
  rcases h_cofinal N₀ with ⟨start, len, hle, htot_pos, hcorr⟩
  have hmono : finSum len (fun k => totientWeight (start + k)) ≤
      finSum len (fun k => (M start len).meas (E' (start + k))) :=
    finSum_mono len (fun k hk => h_totient_le start len k hk)
  refine ⟨start, len, hle, by grind, hcorr⟩

/-! ### 3. Paranoid Controls: Concrete Dirichlet Witness & Endpoint / Non-Coprime Falsifications -/

/-- **Positive Non-Vacuity Control 1**: For `ξ = 7 / 5` and `N = 3`, `q = 2 ≤ 3` and `p = 3`
satisfy `|2 * (7/5) - 3| = 1 / 5 < 1 / 3` and `|7/5 - 3/2| = 1 / 10 < 1 / (2 * 3) = 1 / 6`. -/
theorem control_dirichlet_seven_fifths :
    let ξ : Rat := (7 : Rat) / (5 : Rat)
    let N : Nat := 3
    let q : Nat := 2
    let p : Int := 3
    1 ≤ q ∧ q ≤ N ∧
    ratAbs (((q : Nat) : Rat) * ξ - (p : Rat)) < (1 : Rat) / ((N : Nat) : Rat) ∧
    ratAbs (ξ - (p : Rat) / ((q : Nat) : Rat)) <
      (1 : Rat) / (((q : Nat) : Rat) * ((N : Nat) : Rat)) := by
  unfold ratAbs
  refine ⟨by decide, by decide, ?_, ?_⟩
  · split <;> grind
  · split <;> grind

/-- **Negative Control 2 (Endpoint Clipping Necessity)**:
At `q = 5` and `ψ = 1 / 10`, summing unclipped lengths `2 * ψ / q` over all `0 ≤ p ≤ 5`
gives `(5 + 1) * (2 * (1/10) / 5) = 6 / 25 > 1 / 5 = 2 * ψ`, falsifying the unclipped bound. -/
theorem control_farey_unclipped_sum_exceeds_two_psi :
    let q : Nat := 5
    let ψ : Rat := (1 : Rat) / (10 : Rat)
    ¬ (finSum (q + 1) (fun _ => ((2 : Rat) * ψ) / ((q : Nat) : Rat)) ≤ (2 : Rat) * ψ) := by
  simp only [finSum]
  grind

/-- **Negative Control 3 (Duffin–Schaeffer Non-Coprime Redundancy Witness)**:
For non-coprime fraction `2 / 4 = 1 / 2`, whenever `ψ_4 ≤ 2 * ψ_2`, every `x` satisfying
`|x - 2 / 4| ≤ ψ_4 / 4` ALREADY satisfies `|x - 1 / 2| ≤ ψ_2 / 2`, so the non-coprime interval
adds ZERO new Lebesgue measure to `E_2 ∪ E_4`! -/
theorem control_duffin_schaeffer_noncoprime_inclusion
    (x ψ₂ ψ₄ : Rat) (hscale : ψ₄ ≤ (2 : Rat) * ψ₂)
    (hmem4 : ratAbs (x - (2 : Rat) / (4 : Rat)) ≤ ψ₄ / (4 : Rat)) :
    ratAbs (x - (1 : Rat) / (2 : Rat)) ≤ ψ₂ / (2 : Rat) := by
  have hfrac : (2 : Rat) / (4 : Rat) = (1 : Rat) / (2 : Rat) := by grind
  rw [hfrac] at hmem4
  have hrad : ψ₄ / (4 : Rat) ≤ ψ₂ / (2 : Rat) := by
    rw [Rat.div_def, Rat.div_def]
    grind
  grind

end DiophantineParanoid.Diophantine
