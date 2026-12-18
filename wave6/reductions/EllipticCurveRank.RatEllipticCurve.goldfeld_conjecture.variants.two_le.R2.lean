import FormalConjectures.Wikipedia.EllipticCurveRank
import Mathlib

/-!
Left to Solve Reduction R2 for `EllipticCurveRank.RatEllipticCurve.goldfeld_conjecture.variants.two_le`
(Alexander Smith 2025, `arXiv:2503.17619v1`, Theorem 1.1 & eq. (1.1)).

Decomposes Goldfeld's conjecture for Mordell-Weil rank `r >= 2` over all nonzero quadratic twists
`d ∈ twistIndexLE H` (`|d| ≤ H, d ≠ 0`) into two mathematically clean intermediate hypotheses:
- `H1`: Among nonzero twists in `twistIndexLE H`, the squarefree twists `d` with `2 ≤ E.twistRank d`
        have asymptotic density `0` (following from Smith's `2^∞`-Selmer corank distribution theorem
        and `rk(E^d) ≤ corank_2 Sel_{2^∞}(E^d)`).
- `H2`: Multiplying a nonzero twist parameter `s` by a nonzero integer square `m^2` preserves the
        rational Mordell-Weil rank `E.twistRank (s * m^2) = E.twistRank s` via the `ℚ`-isomorphism
        `(x, y) ↦ (m^2 x, m^3 y)`.

Inside `main`, we prove without `sorry`:
1. Signed squarefree decomposition `d = s * m^2` (`s` squarefree, `m ≥ 1`) for every `d ≠ 0`;
2. Exact integer Basel telescoping tail inequality `M * ∑ j ∈ range K, (H / (M + 1 + j)^2) ≤ H`;
3. Finite cutoff-`M` `Finset.biUnion` cover bound and monotonicity `{twistRank = r} ⊆ {twistRank ≥ 2}`
   for `2 ≤ r`, closing the limit at `atTop` via `tendsto_order`.
-/

open EllipticCurveRank Filter
open scoped Topology Classical

namespace OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R2

/-- Step 1 (Smith 2025 squarefree rank-at-least-2 density zero):
    For every rational elliptic curve `E`, the squarefree quadratic twists `d` in `twistIndexLE H`
    of Mordell-Weil rank at least `2` have asymptotic proportion `0` relative to `twistIndexLE H`. -/
def H1 : Prop :=
  ∀ E : RatEllipticCurve,
    atTop.Tendsto
      (fun H : ℕ ↦
        (({d ∈ RatEllipticCurve.twistIndexLE H | Squarefree d ∧ 2 ≤ E.twistRank d}.ncard : ℝ) /
          ((RatEllipticCurve.twistIndexLE H).ncard : ℝ)))
      (𝓝 0)

/-- Step 2 (Square-multiple rational isomorphism rank invariance):
    For every rational elliptic curve `E`, nonzero integer `s`, and positive natural number `m`,
    twisting by `s * m^2` yields the same Mordell-Weil rank over `ℚ` as twisting by `s`. -/
def H2 : Prop :=
  ∀ (E : RatEllipticCurve) (s : ℤ) (m : ℕ),
    s ≠ 0 → 0 < m → E.twistRank (s * (m : ℤ) ^ 2) = E.twistRank s

lemma twistIndexLE_finite (B : ℕ) : (RatEllipticCurve.twistIndexLE B).Finite :=
  (Set.finite_Icc (-(B : ℤ)) (B : ℤ)).subset (fun _ hd ↦ abs_le.mp hd.2)

lemma signed_sq_mul_squarefree {d : ℤ} (hd : d ≠ 0) :
    ∃ (s : ℤ) (m : ℕ),
      s ≠ 0 ∧ 0 < m ∧ Squarefree s ∧ d = s * (m : ℤ) ^ 2 ∧ s.natAbs * (m * m) = d.natAbs := by
  obtain ⟨a, b, ha, hb, hab, hsf⟩ := Nat.sq_mul_squarefree_of_pos (Int.natAbs_pos.mpr hd)
  have ha_ne : (a : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt ha)
  have hab_comm : a * (b * b) = d.natAbs := by
    calc
      a * (b * b) = (b ^ 2) * a := by
        rw [sq, Nat.mul_comm]
      _ = d.natAbs := hab
  have hab_int : (a : ℤ) * (b : ℤ) ^ 2 = (d.natAbs : ℤ) := by
    have hcast : ((b ^ 2 * a : ℕ) : ℤ) = (d.natAbs : ℤ) := congrArg Nat.cast hab
    push_cast at hcast
    linarith
  by_cases hnonneg : 0 ≤ d
  · refine ⟨(a : ℤ), b, ha_ne, hb, Int.squarefree_natCast.mpr hsf, ?_, ?_⟩
    · have hd_abs : (d.natAbs : ℤ) = d := Int.natAbs_of_nonneg hnonneg
      linarith
    · simpa using hab_comm
  · refine ⟨-(a : ℤ), b, neg_ne_zero.mpr ha_ne, hb, ?_, ?_, ?_⟩
    · apply Int.squarefree_natAbs.mp
      simpa using hsf
    · have hd_neg : d < 0 := lt_of_not_ge hnonneg
      have hd_abs : (d.natAbs : ℤ) = -d := by
        have h1 : ((d.natAbs : ℤ) : ℤ) = |d| := Int.natCast_natAbs d
        rw [h1, abs_of_neg hd_neg]
      linarith
    · simpa using hab_comm

lemma basel_range_telescoping (H M : ℕ) (hM : 0 < M) :
    ∀ K : ℕ,
      M * (M + K) * (∑ j ∈ Finset.range K, (H / ((M + 1 + j) * (M + 1 + j)))) ≤ H * K := by
  intro K
  induction K with
  | zero =>
    simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    set m : ℕ := M + k
    have hm_pos : 0 < m := Nat.add_pos_left hM k
    have h_ih_scaled : (m + 1) * (M * m * (∑ j ∈ Finset.range k, (H / ((M + 1 + j) * (M + 1 + j))))) ≤
        (m + 1) * (H * k) :=
      Nat.mul_le_mul_left (m + 1) ih
    have h_div : (H / ((m + 1) * (m + 1))) * (m * (m + 1)) ≤ H := by
      have h1 : m * (m + 1) ≤ (m + 1) * (m + 1) :=
        Nat.mul_le_mul_right (m + 1) (Nat.le_succ m)
      exact le_trans (Nat.mul_le_mul_left _ h1) (Nat.div_mul_le_self H ((m + 1) * (m + 1)))
    have h_term : M * ((H / ((m + 1) * (m + 1))) * (m * (m + 1))) ≤ M * H :=
      Nat.mul_le_mul_left M h_div
    have h_idx : M + 1 + k = m + 1 := by omega
    rw [h_idx]
    have h_comb :
        m * (M * (m + 1) * ((∑ j ∈ Finset.range k, (H / ((M + 1 + j) * (M + 1 + j)))) +
          (H / ((m + 1) * (m + 1))))) ≤
        m * (H * (k + 1)) := by
      set S : ℕ := ∑ j ∈ Finset.range k, (H / ((M + 1 + j) * (M + 1 + j)))
      set q : ℕ := H / ((m + 1) * (m + 1))
      have hL : m * (M * (m + 1) * (S + q)) =
          (m + 1) * (M * m * S) + M * (q * (m * (m + 1))) := by
        ring
      have hR : (m + 1) * (H * k) + M * H = m * (H * (k + 1)) := by
        show (M + k + 1) * (H * k) + M * H = (M + k) * (H * (k + 1))
        ring
      rw [hL, ← hR]
      exact Nat.add_le_add h_ih_scaled h_term
    have h_assoc : M * (M + (k + 1)) = M * (m + 1) := by
      show M * (M + (k + 1)) = M * (M + k + 1)
      ring
    rw [h_assoc]
    exact Nat.le_of_mul_le_mul_left h_comb hm_pos

lemma basel_range_mul_le (H M K : ℕ) (hM : 0 < M) :
    M * (∑ j ∈ Finset.range K, (H / ((M + 1 + j) * (M + 1 + j)))) ≤ H := by
  have hmk_pos : 0 < M + K := Nat.add_pos_left hM K
  have h_tel := basel_range_telescoping H M hM K
  have h_le : H * K ≤ H * (M + K) := Nat.mul_le_mul_left H (Nat.le_add_left K M)
  have h_comb : (M + K) * (M * (∑ j ∈ Finset.range K, (H / ((M + 1 + j) * (M + 1 + j))))) ≤
      (M + K) * H := by
    have h1 : (M + K) * (M * (∑ j ∈ Finset.range K, (H / ((M + 1 + j) * (M + 1 + j))))) =
        M * (M + K) * (∑ j ∈ Finset.range K, (H / ((M + 1 + j) * (M + 1 + j)))) := by
      ring
    rw [h1, Nat.mul_comm (M + K) H]
    exact le_trans h_tel h_le
  exact Nat.le_of_mul_le_mul_left h_comb hmk_pos

lemma exc_count_cutoff_le
    (h2 : H2) (E : RatEllipticCurve) (r H M : ℕ) (hr : 2 ≤ r) (hM : 0 < M) :
    {d ∈ RatEllipticCurve.twistIndexLE H | E.twistRank d = r}.ncard ≤
      M * {s ∈ RatEllipticCurve.twistIndexLE H | Squarefree s ∧ 2 ≤ E.twistRank s}.ncard +
      2 * (∑ j ∈ Finset.range H, (H / ((M + 1 + j) * (M + 1 + j)))) := by
  have hS_fin :
      ({s ∈ RatEllipticCurve.twistIndexLE H | Squarefree s ∧ 2 ≤ E.twistRank s}).Finite :=
    (twistIndexLE_finite H).subset (fun _ hs ↦ hs.1)
  set F_sf : Finset ℤ := hS_fin.toFinset
  have hF_sf_card :
      F_sf.card = {s ∈ RatEllipticCurve.twistIndexLE H | Squarefree s ∧ 2 ≤ E.twistRank s}.ncard := by
    rw [← Set.ncard_coe_finset, hS_fin.coe_toFinset]
  set F_head : Finset ℤ :=
    (Finset.range M).biUnion (fun i ↦ F_sf.image (fun s ↦ s * ((i + 1 : ℕ) : ℤ) ^ 2))
  set F_tail : Finset ℤ :=
    (Finset.range H).biUnion (fun j ↦
      ((twistIndexLE_finite (H / ((M + 1 + j) * (M + 1 + j)))).toFinset).image
        (fun s ↦ s * ((M + 1 + j : ℕ) : ℤ) ^ 2))
  set F_all : Finset ℤ := F_head ∪ F_tail
  have h_sub :
      {d ∈ RatEllipticCurve.twistIndexLE H | E.twistRank d = r} ⊆ (F_all : Set ℤ) := by
    intro d hd
    rcases hd with ⟨⟨hd_ne, hd_abs⟩, hd_rk⟩
    obtain ⟨s, m, hs_ne, hm_pos, hs_sf, hd_eq, habs_eq⟩ := signed_sq_mul_squarefree hd_ne
    have hd_natAbs_le : d.natAbs ≤ H := by
      have hcast : ((d.natAbs : ℕ) : ℤ) ≤ (H : ℤ) := by
        rw [Int.natCast_natAbs]
        exact hd_abs
      exact Nat.cast_le.mp hcast
    have hsm_le : s.natAbs * (m * m) ≤ H := by
      rw [habs_eq]
      exact hd_natAbs_le
    have hs_pos : 0 < s.natAbs := Int.natAbs_pos.mpr hs_ne
    have hm_le_H : m ≤ H := by
      have h1 : 1 * (1 * m) ≤ s.natAbs * (m * m) :=
        Nat.mul_le_mul hs_pos (Nat.mul_le_mul hm_pos (le_refl m))
      omega
    rw [Finset.mem_coe]
    apply Finset.mem_union.mpr
    by_cases hmM : m ≤ M
    · left
      apply Finset.mem_biUnion.mpr
      refine ⟨m - 1, Finset.mem_range.mpr (by omega), ?_⟩
      have hm_sub : m - 1 + 1 = m := Nat.sub_add_cancel hm_pos
      rw [hm_sub]
      apply Finset.mem_image.mpr
      refine ⟨s, ?_, hd_eq.symm⟩
      rw [hS_fin.mem_toFinset]
      refine ⟨⟨hs_ne, ?_⟩, hs_sf, ?_⟩
      · have hs_le_H : s.natAbs ≤ H := by
          have hmm_pos : 1 ≤ m * m := Nat.mul_pos hm_pos hm_pos
          have h1 : s.natAbs * 1 ≤ s.natAbs * (m * m) := Nat.mul_le_mul_left s.natAbs hmm_pos
          omega
        have h1 : |s| = (s.natAbs : ℤ) := (Int.natCast_natAbs s).symm
        rw [h1]
        exact_mod_cast hs_le_H
      · have hrk_eq : E.twistRank (s * (m : ℤ) ^ 2) = E.twistRank s := h2 E s m hs_ne hm_pos
        rw [← hd_eq, hd_rk] at hrk_eq
        omega
    · right
      apply Finset.mem_biUnion.mpr
      have hM1_le : M + 1 ≤ m := by omega
      refine ⟨m - (M + 1), Finset.mem_range.mpr (by omega), ?_⟩
      have hm_sub : M + 1 + (m - (M + 1)) = m := Nat.add_sub_of_le hM1_le
      rw [hm_sub]
      apply Finset.mem_image.mpr
      refine ⟨s, ?_, hd_eq.symm⟩
      rw [(twistIndexLE_finite (H / (m * m))).mem_toFinset]
      refine ⟨hs_ne, ?_⟩
      have hmm_pos : 0 < m * m := Nat.mul_pos hm_pos hm_pos
      have hs_div : s.natAbs ≤ H / (m * m) := (Nat.le_div_iff_mul_le hmm_pos).mpr hsm_le
      have h1 : |s| = (s.natAbs : ℤ) := (Int.natCast_natAbs s).symm
      rw [h1]
      exact_mod_cast hs_div
  have h_ncard_le :
      {d ∈ RatEllipticCurve.twistIndexLE H | E.twistRank d = r}.ncard ≤ F_all.card := by
    have h1 := Set.ncard_le_ncard h_sub F_all.finite_toSet
    rwa [Set.ncard_coe_finset] at h1
  have h_head_le : F_head.card ≤ M * F_sf.card := by
    calc
      F_head.card ≤ ∑ i ∈ Finset.range M, (F_sf.image (fun s ↦ s * ((i + 1 : ℕ) : ℤ) ^ 2)).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ Finset.range M, F_sf.card :=
        Finset.sum_le_sum (fun _ _ ↦ Finset.card_image_le)
      _ = M * F_sf.card := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  have h_tail_le :
      F_tail.card ≤ 2 * (∑ j ∈ Finset.range H, (H / ((M + 1 + j) * (M + 1 + j)))) := by
    calc
      F_tail.card ≤ ∑ j ∈ Finset.range H,
          (((twistIndexLE_finite (H / ((M + 1 + j) * (M + 1 + j)))).toFinset).image
            (fun s ↦ s * ((M + 1 + j : ℕ) : ℤ) ^ 2)).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ j ∈ Finset.range H,
          ((twistIndexLE_finite (H / ((M + 1 + j) * (M + 1 + j)))).toFinset).card :=
        Finset.sum_le_sum (fun _ _ ↦ Finset.card_image_le)
      _ = ∑ j ∈ Finset.range H, (2 * (H / ((M + 1 + j) * (M + 1 + j)))) := by
        refine Finset.sum_congr rfl (fun j _ ↦ ?_)
        rw [← Set.ncard_coe_finset,
            (twistIndexLE_finite (H / ((M + 1 + j) * (M + 1 + j)))).coe_toFinset,
            RatEllipticCurve.ncard_twistIndexLE]
      _ = 2 * (∑ j ∈ Finset.range H, (H / ((M + 1 + j) * (M + 1 + j)))) := by
        rw [Finset.mul_sum]
  calc
    {d ∈ RatEllipticCurve.twistIndexLE H | E.twistRank d = r}.ncard ≤ F_all.card := h_ncard_le
    _ ≤ F_head.card + F_tail.card := Finset.card_union_le F_head F_tail
    _ ≤ M * F_sf.card + 2 * (∑ j ∈ Finset.range H, (H / ((M + 1 + j) * (M + 1 + j)))) :=
      Nat.add_le_add h_head_le h_tail_le
    _ = M * {s ∈ RatEllipticCurve.twistIndexLE H | Squarefree s ∧ 2 ≤ E.twistRank s}.ncard +
        2 * (∑ j ∈ Finset.range H, (H / ((M + 1 + j) * (M + 1 + j)))) := by
      rw [hF_sf_card]

theorem main :
    H1 → H2 →
      type_of% @EllipticCurveRank.RatEllipticCurve.goldfeld_conjecture.variants.two_le := by
  intro h1 h2 E r hr
  rw [tendsto_order]
  constructor
  · intro b hb
    refine Filter.Eventually.of_forall (fun H ↦ ?_)
    have h_nonneg :
        (0 : ℝ) ≤
          (({d ∈ RatEllipticCurve.twistIndexLE H | E.twistRank d = r}.ncard : ℝ) /
            ((RatEllipticCurve.twistIndexLE H).ncard : ℝ)) :=
      div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    exact lt_of_lt_of_le hb h_nonneg
  · intro ε hε
    obtain ⟨M, hM_gt⟩ := exists_nat_gt (2 / ε)
    have hM_real_pos : (0 : ℝ) < (M : ℝ) := lt_trans (div_pos two_pos hε) hM_gt
    have hM_pos : 0 < M := Nat.cast_pos.mp hM_real_pos
    have h_inv_M : (1 : ℝ) / (M : ℝ) < ε / 2 := by
      rw [div_lt_iff₀ hM_real_pos]
      have h1 : 2 / ε * ε = 2 := div_mul_cancel₀ 2 (ne_of_gt hε)
      have h2 : 2 < (M : ℝ) * ε := by
        have hmul := mul_lt_mul_of_pos_right hM_gt hε
        linarith
      linarith
    have h_tol_pos : 0 < ε / (2 * (M : ℝ)) :=
      div_pos hε (mul_pos two_pos hM_real_pos)
    have h_sf_ev :
        ∀ᶠ H : ℕ in atTop,
          (({s ∈ RatEllipticCurve.twistIndexLE H | Squarefree s ∧ 2 ≤ E.twistRank s}.ncard : ℝ) /
            ((RatEllipticCurve.twistIndexLE H).ncard : ℝ)) <
          ε / (2 * (M : ℝ)) :=
      (tendsto_order.mp (h1 E)).2 (ε / (2 * (M : ℝ))) h_tol_pos
    filter_upwards [h_sf_ev, Filter.eventually_ge_atTop 1] with H h_sf_lt hH1
    have h2H_pos : (0 : ℝ) < ((RatEllipticCurve.twistIndexLE H).ncard : ℝ) := by
      rw [RatEllipticCurve.ncard_twistIndexLE H]
      have hpos : 0 < 2 * H := by omega
      exact Nat.cast_pos.mpr hpos
    have h_count := exc_count_cutoff_le h2 E r H M hr hM_pos
    have h_basel := basel_range_mul_le H M H hM_pos
    set C_full : ℕ := {d ∈ RatEllipticCurve.twistIndexLE H | E.twistRank d = r}.ncard
    set C_sf : ℕ := {s ∈ RatEllipticCurve.twistIndexLE H | Squarefree s ∧ 2 ≤ E.twistRank s}.ncard
    set T_sum : ℕ := ∑ j ∈ Finset.range H, (H / ((M + 1 + j) * (M + 1 + j)))
    have h_mul_nat : M * C_full ≤ M * (M * C_sf) + 2 * H := by
      have h1 : M * C_full ≤ M * (M * C_sf + 2 * T_sum) := Nat.mul_le_mul_left M h_count
      have h2 : M * (2 * T_sum) ≤ 2 * H := by
        calc
          M * (2 * T_sum) = 2 * (M * T_sum) := by ring
          _ ≤ 2 * H := Nat.mul_le_mul_left 2 h_basel
      linarith
    have h_mul_real :
        (M : ℝ) * (C_full : ℝ) ≤
          (M : ℝ) * ((M : ℝ) * (C_sf : ℝ)) + ((RatEllipticCurve.twistIndexLE H).ncard : ℝ) := by
      rw [RatEllipticCurve.ncard_twistIndexLE H]
      exact_mod_cast h_mul_nat
    have h_div_real :
        (C_full : ℝ) / ((RatEllipticCurve.twistIndexLE H).ncard : ℝ) ≤
          (M : ℝ) * ((C_sf : ℝ) / ((RatEllipticCurve.twistIndexLE H).ncard : ℝ)) +
            1 / (M : ℝ) := by
      set D : ℝ := ((RatEllipticCurve.twistIndexLE H).ncard : ℝ)
      have hMD_pos : 0 < (M : ℝ) * D := mul_pos hM_real_pos h2H_pos
      have h_step := div_le_div_of_nonneg_right h_mul_real (le_of_lt hMD_pos)
      have hL_eq : ((M : ℝ) * (C_full : ℝ)) / ((M : ℝ) * D) = (C_full : ℝ) / D := by
        field_simp [ne_of_gt hM_real_pos, ne_of_gt h2H_pos]
      have hR_eq :
          ((M : ℝ) * ((M : ℝ) * (C_sf : ℝ)) + D) / ((M : ℝ) * D) =
            (M : ℝ) * ((C_sf : ℝ) / D) + 1 / (M : ℝ) := by
        field_simp [ne_of_gt hM_real_pos, ne_of_gt h2H_pos]
        ring
      rwa [hL_eq, hR_eq] at h_step
    have h_head_lt :
        (M : ℝ) * ((C_sf : ℝ) / ((RatEllipticCurve.twistIndexLE H).ncard : ℝ)) < ε / 2 := by
      have h1 := mul_lt_mul_of_pos_left h_sf_lt hM_real_pos
      have h2 : (M : ℝ) * (ε / (2 * (M : ℝ))) = ε / 2 := by
        field_simp [ne_of_gt hM_real_pos]
      linarith
    linarith

end OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R2
