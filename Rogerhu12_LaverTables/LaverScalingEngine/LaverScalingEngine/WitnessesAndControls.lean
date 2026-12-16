/-
  LaverScalingEngine/WitnessesAndControls.lean
  Zero-Mathlib (`Init`-only) finite `rfl` witnesses and kernel-proved falsification /
  negative-control theorems auditing every boundary condition and manuscript subtlety across
  Sections 3, 5.1–5.2, 10, 11, and 12 of `lt-n-huge-en.tex`.
-/

import LaverScalingEngine.Section12Growth

namespace LaverScalingEngine

/-! ### 1. Concrete Finite Witnesses Across Sections 3, 5, 10, 11, 12 -/

/-- Full `4 × 4` classical Laver table `A_2` verified by kernel definitional reduction (`rfl`). -/
theorem witness_A2_table :
    ([[laver 2 0 0, laver 2 0 1, laver 2 0 2, laver 2 0 3],
      [laver 2 1 0, laver 2 1 1, laver 2 1 2, laver 2 1 3],
      [laver 2 2 0, laver 2 2 1, laver 2 2 2, laver 2 2 3],
      [laver 2 3 0, laver 2 3 1, laver 2 3 2, laver 2 3 3]] : List (List Nat)) =
    [[0, 1, 2, 3],
     [0, 2, 0, 2],
     [0, 3, 0, 3],
     [0, 0, 0, 0]] := rfl

/-- First five values of the first-row period sequence `p_n = period n 1`, including `p_1..p_3`
    by `rfl`, the plateau `p_4 = 4`, and period doubling `p_5 = 8`. -/
theorem witness_pSeq_1_to_5 :
    pSeq 1 = 1 ∧ pSeq 2 = 2 ∧ pSeq 3 = 4 ∧ pSeq 4 = 4 ∧ pSeq 5 = 8 := by
  refine ⟨pSeq_one, pSeq_two, pSeq_three, ?_, ?_⟩
  · have hl33 : laver 4 3 3 = 12 := by
      have h5 := laver_shift_row_mul (t := 2) (d := 2) (j := 3)
        ⟨1, rfl⟩ (Nat.dvd_refl 2) (by decide) (by decide) (by decide)
      have hp := laver_proj_le (show 4 ≤ 5 by decide) 3 3
      rw [h5] at hp
      exact hp.symm
    have hl12 : laver 4 1 2 = 12 := by
      rw [show (2 : Nat) = 1 + 1 from rfl, laver_succ_right, laver_one_right]
      change laver 4 2 (1 + 1) = 12
      rw [laver_succ_right, laver_one_right]
      exact hl33
    have hper15_4 : period 4 15 = 1 :=
      Nat.le_antisymm (period_le_sub (s := 4) (a := 15) (by decide) (by decide)) (period_pos 4 15)
    have hins4 := (lemma_10_2_insert (l := 4) (N := 2) (t := 2) (K := 12)
      ⟨1, rfl⟩ (Nat.dvd_refl 2) (by decide) ⟨3, rfl⟩
      (by rw [show 12 + 2 ^ 2 - 1 = 15 from rfl, hper15_4]; decide)).1 0 2
      (by rw [show 12 + 2 ^ 2 - 1 = 15 from rfl, hper15_4]; decide) (by decide) (by decide)
    have hl15_1 : laver 4 15 1 = 0 := by rw [laver_one_right]
    have hl12_2 : laver 4 12 2 = 14 := by
      rw [show 2 ^ 2 * 0 + 2 = 2 from rfl, show 12 + 2 ^ 2 - 1 = 15 from rfl,
        Nat.zero_add, hl15_1] at hins4
      exact hins4
    have hl13 : laver 4 1 3 = 14 := by
      rw [show (3 : Nat) = 2 + 1 from rfl, laver_succ_right, hl12, hl12_2]
    have hl14_2 : laver 4 14 2 = 0 := by
      rw [show (2 : Nat) = 1 + 1 from rfl, laver_succ_right, laver_one_right]
      change laver 4 15 15 = 0
      exact (laver_eq_zero_iff_period_dvd 4 15 15).mpr (by rw [hper15_4]; exact Nat.one_dvd _)
    have hl14 : laver 4 1 4 = 0 := by
      rw [show (4 : Nat) = 3 + 1 from rfl, laver_succ_right, hl13, hl14_2]
    have hle4 : pSeq 4 ≤ 4 := period_le_of_zero (by decide) hl14
    have hge4 : 4 ≤ pSeq 4 := by
      have hm := pSeq_mono (show 3 ≤ 4 by decide)
      rw [pSeq_three] at hm
      exact hm
    omega
  · have hl5_33 : laver 5 3 3 = 12 :=
      laver_shift_row_mul (t := 2) (d := 2) (j := 3)
        ⟨1, rfl⟩ (Nat.dvd_refl 2) (by decide) (by decide) (by decide)
    have hl5_12 : laver 5 1 2 = 12 := by
      rw [show (2 : Nat) = 1 + 1 from rfl, laver_succ_right, laver_one_right]
      change laver 5 2 (1 + 1) = 12
      rw [laver_succ_right, laver_one_right]
      exact hl5_33
    have hl5_15_1 : laver 5 15 1 = 16 := by rw [laver_one_right]
    have hl5_15_2 : laver 5 15 2 = 0 := by
      rw [show (2 : Nat) = 1 + 1 from rfl, laver_succ_right, hl5_15_1]
      change laver 5 16 (15 + 1) = 0
      have hper16 : period 5 16 ≤ 16 := period_le_sub (by decide) (by decide)
      rcases period_isPow2 5 16 with ⟨k, _, hpk⟩
      have hk_le4 : k ≤ 4 := by
        rcases Nat.lt_or_ge 4 k with hgt | hle
        · have := pow2_mono hgt; omega
        · exact hle
      exact (laver_eq_zero_iff_period_dvd 5 16 16).mpr
        (by rw [hpk]; exact pow2_dvd_pow2 hk_le4)
    have hper15_5 : period 5 15 = 2 := by
      have hle : period 5 15 ≤ 2 := period_le_of_zero (by decide) hl5_15_2
      have hpos : 1 ≤ period 5 15 := period_pos 5 15
      have hne1 : period 5 15 ≠ 1 := by
        intro h1
        have hz := laver_period_zero 5 15
        rw [h1, hl5_15_1] at hz
        omega
      omega
    have hins5 := (lemma_10_2_insert (l := 5) (N := 2) (t := 2) (K := 12)
      ⟨1, rfl⟩ (Nat.dvd_refl 2) (by decide) ⟨3, rfl⟩
      (by rw [show 12 + 2 ^ 2 - 1 = 15 from rfl, hper15_5]; decide)).1 0 2
      (by rw [show 12 + 2 ^ 2 - 1 = 15 from rfl, hper15_5]; decide) (by decide) (by decide)
    have hl5_12_2 : laver 5 12 2 = 14 := by
      rw [show 2 ^ 2 * 0 + 2 = 2 from rfl, show 12 + 2 ^ 2 - 1 = 15 from rfl,
        Nat.zero_add, hl5_15_1] at hins5
      exact hins5
    have hl5_13 : laver 5 1 3 = 14 := by
      rw [show (3 : Nat) = 2 + 1 from rfl, laver_succ_right, hl5_12, hl5_12_2]
    have hl5_14_2 : laver 5 14 2 = 16 := by
      rw [show (2 : Nat) = 1 + 1 from rfl, laver_succ_right, laver_one_right]
      change laver 5 15 15 = 16
      rw [laver_mod_period, hper15_5, show 15 % 2 = 1 from rfl, hl5_15_1]
    have hl5_14 : laver 5 1 4 = 16 := by
      rw [show (4 : Nat) = 3 + 1 from rfl, laver_succ_right, hl5_13, hl5_14_2]
    have hp4 : pSeq 4 = 4 := by
      have hl4_14 : laver 4 1 4 = 0 := by
        rw [← laver_proj_le (show 4 ≤ 5 by decide) 1 4, hl5_14]
      have hle4 : pSeq 4 ≤ 4 := period_le_of_zero (by decide) hl4_14
      have hge4 : 4 ≤ pSeq 4 := by
        have hm := pSeq_mono (show 3 ≤ 4 by decide)
        rw [pSeq_three] at hm
        exact hm
      omega
    rcases pSeq_step 4 with hs | hd
    · exfalso
      have hz : laver 5 1 (pSeq 5) = 0 := laver_period_zero 5 1
      rw [hs, hp4, hl5_14] at hz
      omega
    · rw [hd, hp4]

/-- Concrete Section 5.1 height-`1` columns `(0, 1)` and `(2, 3)`:
    - In `A_3`, `B_3 = (0, 1)` has `e(0) = 0, e(1) = 1, e(2) = 2, e(3) = 3` (`rfl`),
      and `(0, 1) → (2, 3)` IS an edge (witnessed by `Q = 3`, saturating at `J 3 3 2 = 3`).
    - In `A_4`, `(0, 1) → (2, 3)` is NOT an edge despite `1 < 2`, because strict increase below
      `s = 4` forces `Q(2) ≥ Q(0) + 2 = 4 > 3`. -/
def witnessColB3 : Column 3 1 :=
  Column.ofFn 3 1 (fun i => i) (by intro i j hij hj; omega) (by intro i hi; omega)

def witnessColB5 : Column 5 1 :=
  Column.ofFn 5 1 (fun i => i) (by intro i j hij hj; omega) (by intro i hi; omega)

def witnessColT5 : Column 5 1 :=
  Column.ofFn 5 1 (fun i => 2 * i + 2) (by intro i j hij hj; omega) (by intro i hi; omega)

def witnessColB4 : Column 4 1 :=
  Column.ofFn 4 1 (fun i => i) (by intro i j hij hj; omega) (by intro i hi; omega)

def witnessColT4NoEdge : Column 4 1 :=
  Column.ofFn 4 1 (fun i => i + 2) (by intro i j hij hj; omega) (by intro i hi; omega)

theorem witness_section5_eVal_rfl :
    eVal (Nat.le_refl 1) witnessColB3 0 = 0 ∧
    eVal (Nat.le_refl 1) witnessColB3 1 = 1 ∧
    eVal (Nat.le_refl 1) witnessColB3 2 = 2 ∧
    eVal (Nat.le_refl 1) witnessColB3 3 = 3 :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem witness_section5_edge :
    IsEdge witnessColB5 witnessColT5 ∧
    ¬ IsEdge witnessColB4 witnessColT4NoEdge := by
  refine ⟨?_, ?_⟩
  · refine ⟨by decide, ?_⟩
    intro r hr1 hrle
    have hr : r = 1 := by omega
    subst hr
    refine ⟨3, by decide, ?_, ?_, ?_⟩
    · intro t ht
      have h0 : witnessColB5.coord 0 = 0 := rfl
      omega
    · intro i hi1
      have hi0 : i = 0 := by omega
      subst hi0
      change J 5 3 0 = 2
      exact lemma_10_1_shift_trans (l := 5) (t := 2) (d := 2) (i := 0)
        ⟨1, rfl⟩ (Nat.dvd_refl 2) (by decide) (by decide) (by decide)
    · change J 5 3 2 ≤ 4
      have h2 : J 5 3 2 = 4 :=
        lemma_10_1_shift_trans (l := 5) (t := 2) (d := 2) (i := 2)
          ⟨1, rfl⟩ (Nat.dvd_refl 2) (by decide) (by decide) (by decide)
      rw [h2]
      exact Nat.le_refl 4
  · rintro ⟨_, hw⟩
    rcases hw 1 (Nat.le_refl 1) (Nat.le_refl 1) with ⟨Q, _, _, hMap, hStep⟩
    have hQ0 : J 4 Q 0 = 2 := hMap 0 (Nat.zero_lt_one)
    have hT0 : witnessColT4NoEdge.coord 0 = 2 := rfl
    have hT1 : witnessColT4NoEdge.coord 1 = 3 := rfl
    rw [hT0, hT1] at hStep
    have hlt1 : 2 < J 4 Q 1 := by
      rw [← hQ0]
      exact J_strictMono_step (by rw [hQ0]; decide)
    rcases Nat.lt_or_ge (J 4 Q 1) 4 with hunsat1 | hsat1
    · have hlt2 : J 4 Q 1 < J 4 Q 2 := J_strictMono_step hunsat1
      omega
    · have hle2 : J 4 Q 1 ≤ J 4 Q 2 := J_mono 4 Q (by decide)
      omega

/-- Concrete `Lemma 10.1` (`shift`) witnesses: by `rfl` in `A_3` (`t = 1, d = 1`) and by
    `laver_shift_row_mul` / `lemma_10_1_shift_trans` in `A_5` (`t = 2, d = 2`). -/
theorem witness_lemma_10_1_shift_rfl :
    (laver 3 1 1 = 2 ∧ laver 3 1 2 = 4 ∧ J 3 1 0 = 1 ∧ J 3 1 1 = 2) ∧
    (laver 5 3 1 = 4 ∧ laver 5 3 2 = 8 ∧ laver 5 3 3 = 12 ∧ laver 5 3 4 = 16 ∧
     J 5 3 0 = 2 ∧ J 5 3 1 = 3 ∧ J 5 3 2 = 4) := by
  refine ⟨⟨rfl, rfl, rfl, rfl⟩, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact laver_shift_row_mul (t := 2) (d := 2) (j := 1) ⟨1, rfl⟩ (Nat.dvd_refl 2) (by decide) (by decide) (by decide)
  · exact laver_shift_row_mul (t := 2) (d := 2) (j := 2) ⟨1, rfl⟩ (Nat.dvd_refl 2) (by decide) (by decide) (by decide)
  · exact laver_shift_row_mul (t := 2) (d := 2) (j := 3) ⟨1, rfl⟩ (Nat.dvd_refl 2) (by decide) (by decide) (by decide)
  · exact laver_shift_row_mul (t := 2) (d := 2) (j := 4) ⟨1, rfl⟩ (Nat.dvd_refl 2) (by decide) (by decide) (by decide)
  · exact lemma_10_1_shift_trans (l := 5) (t := 2) (d := 2) (i := 0) ⟨1, rfl⟩ (Nat.dvd_refl 2) (by decide) (by decide) (by decide)
  · exact lemma_10_1_shift_trans (l := 5) (t := 2) (d := 2) (i := 1) ⟨1, rfl⟩ (Nat.dvd_refl 2) (by decide) (by decide) (by decide)
  · exact lemma_10_1_shift_trans (l := 5) (t := 2) (d := 2) (i := 2) ⟨1, rfl⟩ (Nat.dvd_refl 2) (by decide) (by decide) (by decide)

/-- Concrete `Lemma 10.2` (`insert`) witnesses: by `rfl` in `A_3` (`N = 1, t = 1, D = 2, K = 4, a = 5`)
    including carry boundary `i = 2 = D`, plus `K = 12, D = 4, a = 15` at `l = 4` (`K * 4 = 0, π = 4`)
    and `l = 5` (`K * 4 = 16, π = 8`). -/
theorem witness_lemma_10_2_insert_rfl :
    (laver 3 4 0 = 0 ∧ laver 3 4 1 = 5 ∧ laver 3 4 2 = 6 ∧ laver 3 4 3 = 7 ∧ laver 3 4 4 = 0 ∧
     period 3 4 = 4 ∧ period 3 5 = 2) ∧
    (laver 4 12 4 = 0 ∧ period 4 12 = 4 ∧ laver 5 12 4 = 16 ∧ period 5 12 = 8) := by
  have hp3_5 : period 3 5 = 2 := by
    have hle : period 3 5 ≤ 2 := period_le_of_zero (s := 3) (a := 5) (by decide) rfl
    have hpos : 1 ≤ period 3 5 := period_pos 3 5
    have hne1 : period 3 5 ≠ 1 := by
      intro h1; have hz := laver_period_zero 3 5; rw [h1] at hz
      exact (by decide : laver 3 5 1 ≠ 0) hz
    omega
  have hp3_4 : period 3 4 = 4 := by
    have hins3 := lemma_10_2_insert (l := 3) (N := 1) (t := 1) (K := 4)
      isPow2_one (Nat.one_dvd 1) (by decide) ⟨2, rfl⟩
      (by change period 3 5 ≤ 2; rw [hp3_5]; decide)
    have hp := hins3.2.2
    change period 3 4 = 2 * period 3 5 at hp
    rw [hp, hp3_5]
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, hp3_4, hp3_5⟩, ?_⟩
  have hper15_4 : period 4 15 = 1 :=
    Nat.le_antisymm (period_le_sub (s := 4) (a := 15) (by decide) (by decide)) (period_pos 4 15)
  have hins4 := lemma_10_2_insert (l := 4) (N := 2) (t := 2) (K := 12)
    ⟨1, rfl⟩ (Nat.dvd_refl 2) (by decide) ⟨3, rfl⟩
    (by rw [show 12 + 2 ^ 2 - 1 = 15 from rfl, hper15_4]; decide)
  have hl5_15_1 : laver 5 15 1 = 16 := by rw [laver_one_right]
  have hl5_15_2 : laver 5 15 2 = 0 := by
    rw [show (2 : Nat) = 1 + 1 from rfl, laver_succ_right, hl5_15_1]
    have hper16 : period 5 16 ≤ 16 := period_le_sub (by decide) (by decide)
    rcases period_isPow2 5 16 with ⟨k, _, hpk⟩
    have hk_le4 : k ≤ 4 := by
      rcases Nat.lt_or_ge 4 k with hgt | hle
      · have := pow2_mono hgt; omega
      · exact hle
    exact (laver_eq_zero_iff_period_dvd 5 16 16).mpr
      (by rw [hpk]; exact pow2_dvd_pow2 hk_le4)
  have hper15_5 : period 5 15 = 2 := by
    have hle : period 5 15 ≤ 2 := period_le_of_zero (by decide) hl5_15_2
    have hpos : 1 ≤ period 5 15 := period_pos 5 15
    have hne1 : period 5 15 ≠ 1 := by
      intro h1; have hz := laver_period_zero 5 15; rw [h1, hl5_15_1] at hz; omega
    omega
  have hins5 := lemma_10_2_insert (l := 5) (N := 2) (t := 2) (K := 12)
    ⟨1, rfl⟩ (Nat.dvd_refl 2) (by decide) ⟨3, rfl⟩
    (by change period 5 15 ≤ 4; rw [hper15_5]; decide)
  refine ⟨hins4.2.1, ?_, hins5.2.1, ?_⟩
  · have hp := hins4.2.2
    change period 4 12 = 4 * period 4 15 at hp
    rw [hp, hper15_4]
  · have hp := hins5.2.2
    change period 5 12 = 4 * period 5 15 at hp
    rw [hp, hper15_5]

/-- Concrete `Corollary 10.3` (`secondbit`) witnesses: `rfl` in `A_3` (`a = 4`) and via
    `corollary_10_3_secondbit_char` + `rfl` at `l = 5, a = 13` (`01101_2`, zero bits at `1` and `4`). -/
theorem witness_corollary_10_3_rfl :
    (J 3 4 0 = 0 ∧ J 3 4 1 = 1 ∧ secondZeroBit 3 4 = 1) ∧
    (J 5 13 0 = 1 ∧ secondZeroBit 5 13 = 4 ∧ J 5 13 1 = 4) := by
  refine ⟨⟨rfl, rfl, rfl⟩, ?_, rfl, ?_⟩
  · rw [J_zero_eq_vTrunc_succ]; rfl
  · rw [corollary_10_3_secondbit_char]; rfl

/-- Concrete `Lemma 11.1` (`scale`) witnesses at `m = 0` (`N = 2, l = 3` by `rfl` and `l = 5` via
    `lemma_11_1_scale 0`) and `m = 1` (`N = 4, l = 17` via `lemma_11_1_scale 1`). -/
theorem witness_lemma_11_1_m0_rfl :
    (J 3 2 0 = 0 ∧ J 3 2 1 = 2 ∧ J 3 2 2 = 3) ∧
    (J 5 2 0 = 0 ∧ J 5 2 1 = 2 ∧ J 5 2 2 = 4) := by
  refine ⟨⟨rfl, rfl, rfl⟩, ?_, ?_, ?_⟩
  · exact lemma_11_1_scale 0 (l := 5) (i := 0) (by decide) (by decide)
  · exact lemma_11_1_scale 0 (l := 5) (i := 1) (by decide) (by decide)
  · exact lemma_11_1_scale 0 (l := 5) (i := 2) (by decide) (by decide)

theorem witness_lemma_11_1_m1 :
    ∀ i : Nat, i ≤ 4 → J 17 14 i = 4 * i :=
  fun i hi => lemma_11_1_scale 1 (show scaleN 1 * scaleN 1 < 17 by decide) hi

/-- Concrete `Proposition 12.1` parameter witness at `ell = 1, H = 6`, verified by `rfl`. -/
theorem witness_section12_params_rfl :
    uSeq 6 0 = 7 ∧ uSeq 6 1 = 6 ∧ uSeq 6 5 = 96 ∧ uSeq 6 6 = 192 ∧
    deltaVal 6 = 385 ∧ fVal 1 = 3 ∧ rVal 1 6 = 1161 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### 2. Kernel-Proved Falsification & Boundary-Audit Negative Controls -/

/-- Negative Control 1 (Section 3.1): Naive `Nat` subtraction `(laver s a (b + 1) - 1) % 2^s`
    for row composition truncates `0 - 1` to `0` instead of `2^s - 1` at `s = 2, a = 0, b = 3`,
    breaking `J_rowComp`, whereas `(laver s a (b + 1) + 2^s - 1) % 2^s` gives `3`. -/
theorem neg_ctrl_nat_rowComp_truncation :
    let s := 2
    let a := 0
    let b := 3
    let naiveComp := (laver s a (b + 1) - 1) % 2 ^ s
    naiveComp = 0 ∧
    rowComp s a b = 3 ∧
    J s naiveComp 0 ≠ J s a (J s b 0) ∧
    J s (rowComp s a b) 0 = J s a (J s b 0) := by
  decide

/-- Negative Control 2 (Section 3.1): `Fix s a u ↔ u ≤ crit s a` (`fix_iff_le_crit`) requires
    the domain bound `u ≤ s`; at `a = 0, u = s + 1`, `Fix s 0 (s + 1)` holds for every `s`,
    while `crit s 0 = s < s + 1`. -/
theorem neg_ctrl_fix_above_level (s : Nat) :
    Fix s 0 (s + 1) ∧ ¬ (s + 1 ≤ crit s 0) := by
  refine ⟨?_, ?_⟩
  · intro t ht
    rcases Nat.lt_or_ge t s with hlt | hge
    · exact J_zero_row_of_le (Nat.le_of_lt hlt)
    · have hts : t = s := by omega
      subst hts
      exact J_zero_row_of_le (Nat.le_refl t)
  · simp only [crit, vTrunc_zero]
    omega

/-- Negative Control 3 (`Lemma 10.1` strict bound): Dropping `2^t ≤ a % 2^(t + d)` breaks
    `t + d < J l a t` at `l = 3, t = 1, d = 1, a = 1`, where `J 3 1 1 = 2 = t + d` (`rfl`). -/
theorem neg_ctrl_lemma_10_1_strict_drop_rem :
    isPow2 1 ∧ (1 ∣ 1) ∧ (1 + 1 < 3) ∧ ¬ (2 ^ 1 ∣ 1) ∧
    (1 % 2 ^ (1 + 1) < 2 ^ 1) ∧
    J 3 1 1 = 1 + 1 ∧ ¬ (1 + 1 < J 3 1 1) := by
  refine ⟨isPow2_one, Nat.dvd_refl 1, by decide, by decide, by decide, rfl, by decide⟩

/-- Negative Control 4 (`Lemma 10.1` `isPow2 d` hypothesis): Dropping `isPow2 d` breaks even
    the weak bound `min l (t + d) ≤ J l a t` at `l = 6, t = 3, d = 3, a = 4` (`3 ∣ 3`,
    `¬ (2^3 ∣ 4)`), where `J 6 4 3 = 4 < 6 = min 6 (3 + 3)`. -/
theorem neg_ctrl_lemma_10_1_drop_isPow2 :
    ¬ isPow2 3 ∧ (3 ∣ 3) ∧ (3 ≤ 6) ∧ ¬ (2 ^ 3 ∣ 4) ∧
    J 6 4 3 = 4 ∧ ¬ (min 6 (3 + 3) ≤ J 6 4 3) := by
  have hnot_pow2 : ¬ isPow2 3 := by
    rintro ⟨k, hk⟩
    rcases k with _ | _ | k'
    · omega
    · omega
    · have : 4 ≤ 2 ^ (k' + 2) := pow2_mono (show 2 ≤ k' + 2 by omega)
      omega
  have hl5_7_2 : laver 5 7 2 = 16 :=
    laver_shift_row_mul (t := 3) (d := 1) (j := 2)
      isPow2_one (Nat.one_dvd 3) (by decide) (by decide) (by decide)
  have hl4_7_2 : laver 4 7 2 = 0 := by
    rw [← laver_proj_le (show 4 ≤ 5 by decide) 7 2, hl5_7_2]
  have hper4_7 : period 4 7 = 2 := by
    have hle : period 4 7 ≤ 2 := period_le_of_zero (by decide) hl4_7_2
    have hpos : 1 ≤ period 4 7 := period_pos 4 7
    have hne1 : period 4 7 ≠ 1 := by
      intro h1; have hz := laver_period_zero 4 7; rw [h1, laver_one_right] at hz; omega
    omega
  have hper5_7 : period 5 7 = 4 := by
    rcases period_lift_succ 4 7 with hs | hd
    · exfalso; have hz := laver_period_zero 5 7; rw [hs, hper4_7, hl5_7_2] at hz; omega
    · rw [hd, hper4_7]
  have hins := lemma_10_2_insert (l := 5) (N := 2) (t := 2) (K := 4)
    ⟨1, rfl⟩ (Nat.dvd_refl 2) (by decide) ⟨1, rfl⟩
    (by change period 5 7 ≤ 4; rw [hper5_7]; decide)
  have hl5_4_8 : laver 5 4 8 = 16 := by
    have h := hins.1 1 4 (by rw [show 4 + 2 ^ 2 - 1 = 7 from rfl, hper5_7]; decide) (by decide) (by decide)
    rw [show 2 ^ 2 * 1 + 4 = 8 from rfl, show 4 + 2 ^ 2 - 1 = 7 from rfl,
      show 1 + 1 = 2 from rfl, hl5_7_2] at h
    exact h
  have hJ5 : J 5 4 3 = 4 := by
    simp only [J]
    change vTrunc 5 (laver 5 4 8) = 4
    rw [hl5_4_8]
    rfl
  have hJ6 : J 6 4 3 = 4 := by
    have hp := J_proj_le (show 5 ≤ 6 by decide) 4 3
    rw [hJ5] at hp
    omega
  refine ⟨hnot_pow2, Nat.dvd_refl 3, by decide, by decide, hJ6, ?_⟩
  rw [hJ6]
  decide

/-- Resolution of `scaling.tex` line 28 (`2^N < a % 2^(N^2)` vs `2^N ≤ a % 2^(N^2)`):
    Under the specified-block hypothesis `a % 2^N = x` with `1 ≤ x ≤ 2^N - 2` (`N ≥ 2`),
    `a % 2^(N^2) = 2^N` is impossible (`(2^N) % 2^N = 0 ≠ x`), so strict `>` and non-strict `≥`
    are logically equivalent! -/
theorem scaling_line28_strict_iff_nonStrict {N a x : Nat}
    (hN2 : 2 ≤ N) (hx1 : 1 ≤ x) (_hx_hi : x ≤ 2 ^ N - 2)
    (hblk : a % 2 ^ N = x) :
    (2 ^ N < a % 2 ^ (N * N)) ↔ (2 ^ N ≤ a % 2 ^ (N * N)) := by
  constructor
  · exact Nat.le_of_lt
  · intro hle
    rcases Nat.eq_or_lt_of_le hle with heq | hlt
    · exfalso
      have hN_le_NN : N ≤ N * N := by
        have := Nat.mul_le_mul_left N (show 1 ≤ N by omega)
        simpa using this
      have hmod : a % 2 ^ N = (a % 2 ^ (N * N)) % 2 ^ N :=
        (Nat.mod_mod_of_dvd a (pow2_dvd_pow2 hN_le_NN)).symm
      rw [← heq, Nat.mod_self, hblk] at hmod
      omega
    · exact hlt

/-- Negative Control 5 (`Lemma 11.1`, `scaling.tex` line 14 vs lines 33–34 scope check):
    In `scaling.tex`, line 14 fixes `l = N^2 + 1` for the entire proof, under which line 33–34
    (`J l a N = l` when `t = 0, a % 2^N = x ∈ [1, 2^N - 2], 2^N < a % 2^(N^2)`) is TRUE
    (`scale_block_bound_at_L`). If detached from line 14 and asserted at arbitrary `l > N^2`,
    literal `J l a N = l` FAILS at `m = 0, N = 2, l = 9, a = 14, x = 2`:
    `14 % 4 = 2 ∈ [1, 2]` and `14 % 16 = 14 > 4`, yet `J 9 14 2 = 8 ≠ 9`
    (while the level-independent bound `N^2 + 1 = 5 ≤ 8 = J 9 14 2` holds). -/
theorem neg_ctrl_scaling_detached_line33 :
    let m := 0
    let N := scaleN m
    let l := 9
    let a := 14
    let x := 2
    N = 2 ∧
    N * N < l ∧
    1 ≤ x ∧ x ≤ 2 ^ N - 2 ∧
    a % 2 ^ N = x ∧
    2 ^ N < a % 2 ^ (N * N) ∧
    J l a N = 8 ∧
    J l a N ≠ l ∧
    N * N + 1 ≤ J l a N := by
  have h17 : J 17 14 2 = 8 := by
    have h := lemma_11_1_scale 1 (l := 17) (i := 2) (by decide) (by decide)
    simpa [scaleN] using h
  have h9 : J 9 14 2 = 8 := by
    rw [J_proj_le (show 9 ≤ 17 by decide) 14 2, h17]
    decide
  refine ⟨rfl, by decide, by decide, by decide, by decide, by decide, h9, ?_, ?_⟩
  · change J 9 14 2 ≠ 9
    rw [h9]; decide
  · change 5 ≤ J 9 14 2
    rw [h9]; decide

/-- Negative Control 6 (`Lemma 11.1` block hypotheses):
    At `m = 0, N = 2, L = 5`:
    - Dropping `1 ≤ x` (`x = 0, a = 4`, `4 % 4 = 0`) gives `J 5 4 2 = 3 < 4 = min 5 (0 + 4)`.
    - Dropping `2^N < a % 2^(N^2)` (`x = 2, a = 2`, `2 % 4 = 2, 2 % 16 = 2 ≤ 4`) gives
      `J 5 2 2 = 4 < 5 = L`. -/
theorem neg_ctrl_scaling_block_hypotheses_sharp :
    (4 % 2 ^ 2 = 0 ∧ J 5 4 2 = 3 ∧ J 5 4 2 < min 5 (0 + 2 * 2)) ∧
    (2 % 2 ^ 2 = 2 ∧ 2 % 2 ^ 4 ≤ 2 ^ 2 ∧ J 5 2 2 = 4 ∧ J 5 2 2 ≠ 5) := by
  have hcor := corollary_10_3_secondbit (l := 5) (N := 1) (t := 2) (K := 4)
    isPow2_one (Nat.one_dvd 2) (by decide) ⟨1, rfl⟩
  have hJ5_7_1 : J 5 7 1 = 4 :=
    lemma_10_1_shift_trans (l := 5) (t := 3) (d := 1) (i := 1)
      isPow2_one (Nat.one_dvd 3) (by decide) (Nat.le_refl 1) (by decide)
  have hl4_4_4 : laver 4 4 4 = 8 := by
    have hm : (laver 5 4 (2 ^ 2)) % 2 ^ (J 5 (4 + 2 ^ 2 - 1) 1) =
        (4 + 2 ^ 2) % 2 ^ (J 5 (4 + 2 ^ 2 - 1) 1) := hcor.2.2
    rw [show 4 + 2 ^ 2 - 1 = 7 from rfl, hJ5_7_1, show 2 ^ 2 = 4 from rfl,
      laver_proj_le (show 4 ≤ 5 by decide)] at hm
    exact hm
  have hJ4 : J 4 4 2 = 3 := by
    simp only [J]
    change vTrunc 4 (laver 4 4 4) = 3
    rw [hl4_4_4]
    rfl
  have hJ5_4_2 : J 5 4 2 = 3 := by
    have hp := J_proj_le (show 4 ≤ 5 by decide) 4 2
    rw [hJ4] at hp
    omega
  have hJ5_2_2 : J 5 2 2 = 4 :=
    lemma_11_1_scale 0 (l := 5) (i := 2) (by decide) (by decide)
  refine ⟨⟨by decide, hJ5_4_2, ?_⟩, ⟨by decide, by decide, hJ5_2_2, ?_⟩⟩
  · rw [hJ5_4_2]; decide
  · rw [hJ5_2_2]; decide

/-- Negative Control 7 (`scaling.tex` line 86 `Repeating bits` interpretation):
    At `N = 2, z = 1`, per-bit stuttering `stutterBits 2 1 = 3 = laver 5 2 1`, whereas naive
    `N`-fold block repetition `1 + 1 * 2^2 = 5 ≠ 3`. -/
theorem neg_ctrl_block_repeat_vs_stutter :
    stutterBits 2 1 = 3 ∧
    laver 5 (2 ^ 2 - 2) 1 = 3 ∧
    1 + 1 * 2 ^ 2 = 5 ∧
    1 + 1 * 2 ^ 2 ≠ laver 5 (2 ^ 2 - 2) 1 := by
  have hl : laver 5 (2 ^ 2 - 2) 1 = 3 := by
    change laver 5 2 1 = 3
    rw [laver_one_right]
  refine ⟨rfl, hl, by decide, ?_⟩
  rw [hl]
  decide

/-- Negative Control 8 (`Proposition 12.1`, `growth.tex` lines 163–169 scale floor):
    The inequality `2 * N^3 ≤ 2^N` fails at `N = 4` (`m = 1`) and `N = 8`, and holds first among
    allowed scales `scaleN m = 2^(2^m)` at `m = 2` (`N = 16`). -/
theorem neg_ctrl_prop12_scale_floor :
    ¬ (2 * 4 * 4 * 4 ≤ 2 ^ 4) ∧
    ¬ (2 * 8 * 8 * 8 ≤ 2 ^ 8) ∧
    (2 * 16 * 16 * 16 ≤ 2 ^ 16) := by
  decide

end LaverScalingEngine
