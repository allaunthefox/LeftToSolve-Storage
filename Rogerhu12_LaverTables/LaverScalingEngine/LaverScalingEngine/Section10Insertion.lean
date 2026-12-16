/-
  LaverScalingEngine/Section10Insertion.lean
  Zero-Mathlib (`Init`-only) formalization of Section 10 (`Lemma 10.1`, `Lemma 10.2`,
  `Corollary 10.3`) of `lt-n-huge-en.tex` (`source-en/insertion.tex`):
  - Binary bit helper `bitAt`, `bit_zero_of_J_eq_lt`, `J_zero_eq_vTrunc_succ`,
    orbit triples `w : α ↦ β ↦ γ` (`IsOrbitTriple`) and transport
  - `Lemma 10.1` (`lemma_10_1_shift`): weak bound `a(t) ≥ min(l, t + d)`,
    strict bound `a(t) > t + d` when `l > t + d` and `a % 2^(t+d) ≥ 2^t`,
    row entry `(2^t - 1) * j = 2^t * j` (`laver_shift_row_mul`), and
    translation action `J_{2^t - 1}(i) = t + i`
  - `Lemma 10.2` (`lemma_10_2_insert`): low-bit block insertion formula
    `K * (D w + j) = (a * (w + 1) + 2^l - D + j) % 2^l`, `K * D = (K + D) % 2^l`,
    and `period l K = D * r` across all cases (`t = 0`, `K = 0`, within-block, and carry `i = D w`)
  - `Corollary 10.3` (`corollary_10_3_secondbit_char` & `corollary_10_3_secondbit`):
    `a(1)` equals the second zero bit of `a` (defaulting to `l`), and eq. (10.6) (`add`).
-/

import LaverScalingEngine.Section3Tables

namespace LaverScalingEngine

/-! ### 1. Binary Bits, Zero-Bit Characterization, and Orbit Triples (`insertion.tex` lines 14–22) -/

/-- 0-indexed binary bit of `a` at position `j`: `(a / 2^j) % 2`. -/
def bitAt (a j : Nat) : Nat :=
  (a / 2 ^ j) % 2

theorem bitAt_lt_two (a j : Nat) : bitAt a j < 2 :=
  Nat.mod_lt _ (by decide)

theorem mod_pow2_succ_eq (a j : Nat) :
    a % 2 ^ (j + 1) = a % 2 ^ j + 2 ^ j * bitAt a j := by
  have hp : 0 < 2 ^ j := pow2_pos j
  have h1 : a = 2 ^ j * (a / 2 ^ j) + a % 2 ^ j := (Nat.div_add_mod a (2 ^ j)).symm
  have h2 : a / 2 ^ j = 2 * ((a / 2 ^ j) / 2) + (a / 2 ^ j) % 2 :=
    (Nat.div_add_mod (a / 2 ^ j) 2).symm
  have hrem_lt : a % 2 ^ j < 2 ^ j := Nat.mod_lt a hp
  have hbit_le : bitAt a j ≤ 1 := by have := bitAt_lt_two a j; omega
  have hsum_lt : a % 2 ^ j + 2 ^ j * bitAt a j < 2 ^ (j + 1) := by
    rw [Nat.pow_succ]
    have : 2 ^ j * bitAt a j ≤ 2 ^ j * 1 := Nat.mul_le_mul_left (2 ^ j) hbit_le
    omega
  have ha_decomp : a = 2 ^ (j + 1) * ((a / 2 ^ j) / 2) + (a % 2 ^ j + 2 ^ j * bitAt a j) := by
    simp only [bitAt]
    conv => lhs; rw [h1, h2]
    rw [Nat.mul_add, ← Nat.mul_assoc]
    have hp2 : 2 ^ j * 2 = 2 ^ (j + 1) := (Nat.pow_succ 2 j).symm
    rw [hp2]
    omega
  conv => lhs; rw [ha_decomp]
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hsum_lt]

theorem bitAt_eq_zero_iff (a j : Nat) :
    bitAt a j = 0 ↔ a % 2 ^ (j + 1) < 2 ^ j := by
  rw [mod_pow2_succ_eq a j]
  have hrem : a % 2 ^ j < 2 ^ j := Nat.mod_lt a (pow2_pos j)
  have hb : bitAt a j < 2 := bitAt_lt_two a j
  have hp : 0 < 2 ^ j := pow2_pos j
  rcases Nat.eq_zero_or_pos (bitAt a j) with hz | hpos
  · rw [hz, Nat.mul_zero, Nat.add_zero]
    exact ⟨fun _ => hrem, fun _ => rfl⟩
  · have hb1 : bitAt a j = 1 := by omega
    rw [hb1, Nat.mul_one]
    exact ⟨fun h => by omega, fun h => by omega⟩

theorem mod_pow2_add_eq_of_bits_zero (a t : Nat) :
    ∀ d : Nat, (∀ i, i < d → bitAt a (t + i) = 0) →
      a % 2 ^ (t + d) = a % 2 ^ t
  | 0, _ => by simp
  | d + 1, hall => by
    rw [show t + (d + 1) = (t + d) + 1 by omega, mod_pow2_succ_eq,
      hall d (Nat.lt_succ_self d), Nat.mul_zero, Nat.add_zero]
    exact mod_pow2_add_eq_of_bits_zero a t d (fun i hi => hall i (Nat.lt_succ_of_lt hi))

/-- If `J_l(a, i) = j < l`, then bit `j` of `a` is `0` (`insertion.tex` lines 14–16). -/
theorem bit_zero_of_J_eq_lt {l a i j : Nat} (hJ : J l a i = j) (hjl : j < l) :
    bitAt a j = 0 := by
  have hj1 : j + 1 ≤ l := hjl
  have hproj : J (j + 1) a i = j := by
    rw [J_proj_le hj1, hJ]
    omega
  -- At level `j + 1`, `vTrunc (j + 1) (laver (j + 1) a (2^i)) = j`, so output is `2^j`
  have hout : laver (j + 1) a (2 ^ i) = 2 ^ j := by
    have hv := (vTrunc_eq_iff (s := j + 1) (k := j) (by omega)).mp hproj
    rcases hv.1 with ⟨q, hq⟩
    have hndvd := hv.2 (Nat.lt_succ_self j)
    have hlt : laver (j + 1) a (2 ^ i) < 2 ^ j * 2 := by
      rw [← Nat.pow_succ]
      exact laver_lt (j + 1) a (2 ^ i)
    rcases q with _ | _ | q'
    · exfalso
      rw [Nat.mul_zero] at hq
      apply hndvd
      rw [hq]
      exact ⟨0, by simp⟩
    · rw [Nat.mul_one] at hq
      exact hq
    · exfalso
      have : 2 ^ j * 2 ≤ 2 ^ j * (q' + 1 + 1) := Nat.mul_le_mul_left (2 ^ j) (by omega)
      omega
  apply (bitAt_eq_zero_iff a j).mpr
  rcases Nat.eq_zero_or_pos (a % 2 ^ (j + 1)) with hz | hpos
  · rw [hz]; exact pow2_pos j
  · have hlt_mod : a % 2 ^ (j + 1) < 2 ^ (j + 1) := Nat.mod_lt a (pow2_pos (j + 1))
    rcases laver_zero_or_gt hpos hlt_mod (2 ^ i) with hz | hgt
    · rw [laver_mod_left, hout] at hz
      have := pow2_pos j
      omega
    · rw [laver_mod_left, hout] at hgt
      exact hgt

/-- `a(0) = v_l(a + 1)` (`insertion.tex` line 17). -/
theorem J_zero_eq_vTrunc_succ (l a : Nat) :
    J l a 0 = vTrunc l (a + 1) := by
  simp only [J, Nat.pow_zero, laver_one_right, vTrunc_mod_pow2]

/-- Orbit triple `w : α ↦ β ↦ γ` (`insertion.tex` lines 18–20):
    `w` has critical point `α` and next two orbit points `β, γ`. -/
def IsOrbitTriple (l w α β γ : Nat) : Prop :=
  crit l w = α ∧ J l w α = β ∧ J l w β = γ

/-- Transporting `w : α ↦ β ↦ γ` by `J_a` gives `J_a ⊳ w : J_a(α) ↦ J_a(β) ↦ J_a(γ)`
    (`insertion.tex` lines 20–22). -/
theorem orbitTriple_transport {l w α β γ : Nat} (a : Nat)
    (h : IsOrbitTriple l w α β γ) :
    IsOrbitTriple l (rowApp l a w) (J l a α) (J l a β) (J l a γ) := by
  rcases h with ⟨hc, h1, h2⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [crit_rowApp, hc]
  · rw [J_rowApp_apply, h1]
  · rw [J_rowApp_apply, h2]

/-! ### 2. `Lemma 10.1` (`lemma_10_1_shift`, `insertion.tex` lines 24–91) -/

/-- Auxiliary discrete intermediate-value step along `α_m` (`0 ≤ m ≤ k`):
    if `g 0 < t` and `t ≤ g k`, there is `m < k` with `g m < t` and `t ≤ g (m + 1)`. -/
private theorem exists_crossing_step (g : Nat → Nat) (t : Nat) :
    ∀ k : Nat, g 0 < t → t ≤ g k → ∃ m, m < k ∧ g m < t ∧ t ≤ g (m + 1)
  | 0, h0, hk => by omega
  | k + 1, h0, hk1 => by
    rcases Nat.lt_or_ge (g k) t with hlt | hge
    · exact ⟨k, Nat.lt_succ_self k, hlt, hk1⟩
    · rcases exists_crossing_step g t k h0 hge with ⟨m, hmk, hm1, hm2⟩
      exact ⟨m, Nat.lt_succ_of_lt hmk, hm1, hm2⟩

/-- Combined inductive invariant for `Lemma 10.1` on `t` (`1 ≤ t ≤ n`):
    1. Weak bound: `¬ (2^t ∣ a) → t ≤ l → min l (t + d) ≤ J l a t`
    2. Strict bound: `¬ (2^t ∣ a) → t + d < l → 2^t ≤ a % 2^(t + d) → t + d < J l a t`
    3. Row multiplication at level `t + d + 1`:
       `1 ≤ j ≤ 2^d → laver (t + d + 1) (2^t - 1) j = 2^t * j`
    4. Translation action: `i ≤ d → t + i < l → J l (2^t - 1) i = t + i`. -/
private def ShiftInvariant (t : Nat) : Prop :=
  (∀ l d a : Nat, isPow2 d → d ∣ t → t ≤ l → ¬ (2 ^ t ∣ a) →
    min l (t + d) ≤ J l a t) ∧
  (∀ l d a : Nat, isPow2 d → d ∣ t → t + d < l → ¬ (2 ^ t ∣ a) → 2 ^ t ≤ a % 2 ^ (t + d) →
    t + d < J l a t) ∧
  (∀ d j : Nat, isPow2 d → d ∣ t → 1 ≤ j → j ≤ 2 ^ d →
    laver (t + d + 1) (2 ^ t - 1) j = 2 ^ t * j) ∧
  (∀ l d i : Nat, isPow2 d → d ∣ t → i ≤ d → t + i < l →
    J l (2 ^ t - 1) i = t + i)

private theorem shiftInvariant_all : ∀ n t : Nat, 1 ≤ t → t ≤ n → ShiftInvariant t
  | 0, t, ht1, htn => by omega
  | n + 1, t, ht1, htn => by
    have ih : ∀ t', 1 ≤ t' → t' < t → ShiftInvariant t' :=
      fun t' ht'1 ht'lt => shiftInvariant_all n t' ht'1 (by omega)
    -- Largest power of two dividing `t`: `dMax = 2 ^ kMax`, `kMax = vTrunc t t`
    let kMax := vTrunc t t
    let dMax := 2 ^ kMax
    have hkMax_def : kMax = vTrunc t t := rfl
    have hdMax_def : dMax = 2 ^ kMax := rfl
    have hdMax_pow2 : isPow2 dMax := isPow2_two_pow kMax
    have hdMax_dvd : dMax ∣ t := dvd_pow_vTrunc t t
    have hkMax_lt_t : kMax < t := by
      rcases Nat.lt_or_ge kMax t with hlt | hge
      · exact hlt
      · exfalso
        have hdvd : 2 ^ t ∣ t := (pow2_dvd_iff_le_vTrunc t t t (Nat.le_refl t)).mpr hge
        have hle := Nat.le_of_dvd ht1 hdvd
        have hlt_2t : ∀ m, m < 2 ^ m := by
          intro m; induction m with | zero => decide | succ m ihm => rw [Nat.pow_succ]; omega
        have := hlt_2t t
        omega
    have h2dMax_ndvd : ¬ (2 * dMax ∣ t) := by
      intro hbad
      apply not_dvd_succ_vTrunc hkMax_lt_t
      have : 2 ^ (kMax + 1) = 2 * dMax := by
        change 2 ^ (kMax + 1) = 2 * 2 ^ kMax
        rw [Nat.pow_succ]; omega
      rw [this]
      exact hbad
    have hdMax_le_t : dMax ≤ t := Nat.le_of_dvd ht1 hdMax_dvd
    -- Step A: Prove weak and strict bounds for `dMax` at any `l > t + dMax`
    have h_dMax_bounds : ∀ l a : Nat, t + dMax < l → ¬ (2 ^ t ∣ a) →
        (t + dMax ≤ J l a t) ∧ (2 ^ t ≤ a % 2 ^ (t + dMax) → t + dMax < J l a t) := by
      intro l a hl hndvd
      -- Case 1: `dMax < t` and `¬ (2^(t - dMax) ∣ a)` (`insertion.tex` lines 45–47)
      by_cases hcase1 : dMax < t ∧ ¬ (2 ^ (t - dMax) ∣ a)
      · rcases hcase1 with ⟨hd_lt_t, hndvd_sub⟩
        -- Since `dMax ∣ t` and `¬ (2 * dMax ∣ t)`, quotient `q` is odd `≥ 3`, so `2 * dMax ∣ t - dMax`
        have h2d_dvd_sub : 2 * dMax ∣ t - dMax := by
          rcases hdMax_dvd with ⟨q, hq⟩
          have hq_odd : q % 2 = 1 := by
            by_cases hqe : q % 2 = 0
            · exfalso
              apply h2dMax_ndvd
              rcases Nat.dvd_of_mod_eq_zero hqe with ⟨q', hq'⟩
              refine ⟨q', ?_⟩
              rw [hq, hq', ← Nat.mul_assoc, Nat.mul_comm dMax 2]
            · omega
          have hqm1_even : (q - 1) % 2 = 0 := by
            have hq_gt1 : 1 < q := by
              rcases Nat.lt_or_ge 1 q with h | hle1
              · exact h
              · have := Nat.mul_le_mul_left dMax hle1; omega
            omega
          rcases Nat.dvd_of_mod_eq_zero hqm1_even with ⟨m, hm⟩
          refine ⟨m, ?_⟩
          have hsub : t - dMax = dMax * (q - 1) := by
            rw [Nat.mul_sub_left_distrib, Nat.mul_one, ← hq]
          rw [hsub, hm, ← Nat.mul_assoc, Nat.mul_comm dMax 2]
        have h2d_pow2 : isPow2 (2 * dMax) := ⟨kMax + 1, by
          change 2 * 2 ^ kMax = 2 ^ (kMax + 1)
          rw [Nat.pow_succ]; omega⟩
        have ht'_pos : 1 ≤ t - dMax := by omega
        have ht'_lt : t - dMax < t := by have := pow2_pos kMax; omega
        have hweak_prev := (ih (t - dMax) ht'_pos ht'_lt).1 l (2 * dMax) a
          h2d_pow2 h2d_dvd_sub (by omega) hndvd_sub
        have hmin_eq : min l ((t - dMax) + 2 * dMax) = t + dMax := by omega
        rw [hmin_eq] at hweak_prev
        -- Growth from `t - dMax` to `t` (`t - dMax < t`)
        have hstrict_all : t + dMax < J l a t := by
          rcases Nat.lt_or_ge (J l a (t - dMax)) l with hunsat | hsat
          · have hlt := J_strictMono ht'_lt hunsat
            omega
          · have hmono := J_mono l a (Nat.le_of_lt ht'_lt)
            omega
        exact ⟨Nat.le_of_lt hstrict_all, fun _ => hstrict_all⟩
      · -- Case 2: `2 ^ (t - dMax) ∣ a` (`insertion.tex` line 47)
        have hdvd_sub : 2 ^ (t - dMax) ∣ a := by
          rcases Nat.eq_or_lt_of_le hdMax_le_t with heq | hlt
          · rw [heq, Nat.sub_self, Nat.pow_zero]; exact Nat.one_dvd a
          · by_cases hd : 2 ^ (t - dMax) ∣ a
            · exact hd
            · exact False.elim (hcase1 ⟨hlt, hd⟩)
        -- Partition of `[t - dMax, t - 1]` when `kMax ≥ 1` (`insertion.tex` lines 49–62)
        have h_partition : 1 ≤ kMax →
            ∀ m : Nat, m < kMax →
              ∃ w : Nat, IsOrbitTriple l w (t - 2 ^ (kMax - m)) (t - 2 ^ (kMax - 1 - m)) t := by
          intro hk1 m hm
          let b := 2 ^ (kMax - 1 - m)
          have hb_def : b = 2 ^ (kMax - 1 - m) := rfl
          have hb_pos : 1 ≤ b := pow2_pos _
          have h2b_eq : 2 * b = 2 ^ (kMax - m) := by
            have hexp : kMax - m = (kMax - 1 - m) + 1 := by omega
            rw [hexp, Nat.pow_succ]
            omega
          have h2b_le_d : 2 * b ≤ dMax := by
            rw [h2b_eq]
            exact pow2_mono (by omega)
          have hb_lt_t : b < t := by omega
          have hb_pow2 : isPow2 b := isPow2_two_pow _
          -- Base triple `2^b - 1 : 0 ↦ b ↦ 2b` at level `l` (`2b ≤ dMax < l`)
          have hw_base : IsOrbitTriple l (2 ^ b - 1) 0 b (2 * b) := by
            have htr := (ih b hb_pos hb_lt_t).2.2.2 l b
            have hc0 : crit l (2 ^ b - 1) = 0 := by
              apply (vTrunc_eq_iff (Nat.zero_le l)).mpr
              refine ⟨Nat.one_dvd _, fun _ h2 => ?_⟩
              have hb_even : 2 ∣ 2 ^ b := by
                have hexp : b = (b - 1) + 1 := by omega
                rw [hexp, Nat.pow_succ]
                exact ⟨2 ^ (b - 1), Nat.mul_comm _ _⟩
              rcases h2 with ⟨q1, hq1⟩
              rcases hb_even with ⟨q2, hq2⟩
              have h2b_pos : 1 ≤ 2 ^ b := pow2_pos b
              change 2 ^ b - 1 = 2 * q1 at hq1
              omega
            refine ⟨hc0, ?_, ?_⟩
            · have h0 := htr 0 hb_pow2 (Nat.dvd_refl b) (Nat.zero_le b) (by omega)
              simpa using h0
            · have h1 := htr b hb_pow2 (Nat.dvd_refl b) (Nat.le_refl b) (by omega)
              omega
          -- Either `t = 2 * b` (no shift needed) or `0 < t - 2 * b` (transport by `2^(t - 2b) - 1`)
          rcases Nat.eq_or_lt_of_le (Nat.le_trans h2b_le_d hdMax_le_t) with ht_eq | ht_gt
          · refine ⟨2 ^ b - 1, ?_⟩
            have h1 : t - 2 ^ (kMax - m) = 0 := by rw [← h2b_eq, ← ht_eq, Nat.sub_self]
            have h2 : t - 2 ^ (kMax - 1 - m) = b := by change t - b = b; omega
            have h3 : 2 * b = t := ht_eq
            rw [h1, h2, ← h3]
            exact hw_base
          · let sShift := t - 2 * b
            have hs_pos : 1 ≤ sShift := by omega
            have hs_lt : sShift < t := by omega
            have h2b_pow2 : isPow2 (2 * b) := ⟨kMax - m, h2b_eq⟩
            have h2b_dvd_t : 2 * b ∣ t := by
              rw [h2b_eq]
              exact Nat.dvd_trans (pow2_dvd_pow2 (by omega)) hdMax_dvd
            have h2b_dvd_s : 2 * b ∣ sShift := by
              rcases h2b_dvd_t with ⟨q, hq⟩
              refine ⟨q - 1, ?_⟩
              rw [Nat.mul_sub_left_distrib, Nat.mul_one, ← hq]
            have htr_s := (ih sShift hs_pos hs_lt).2.2.2 l (2 * b)
            let T_shift := 2 ^ sShift - 1
            have hT0 : J l T_shift 0 = t - 2 ^ (kMax - m) := by
              rw [htr_s 0 h2b_pow2 h2b_dvd_s (Nat.zero_le _) (by omega)]
              omega
            have hTb : J l T_shift b = t - 2 ^ (kMax - 1 - m) := by
              rw [htr_s b h2b_pow2 h2b_dvd_s (by omega) (by omega)]
              change (t - 2 * b) + b = t - b
              omega
            have hT2b : J l T_shift (2 * b) = t := by
              rw [htr_s (2 * b) h2b_pow2 h2b_dvd_s (Nat.le_refl _) (by omega)]
              omega
            refine ⟨rowApp l T_shift (2 ^ b - 1), ?_⟩
            have htrans := orbitTriple_transport T_shift hw_base
            rw [hT0, hTb, hT2b] at htrans
            exact htrans
        -- Descending induction on nonzero remainder `a % 2^t` (`fuel = 2^t - a % 2^t`)
        have h_desc : ∀ fuel a' : Nat,
            2 ^ t - (a' % 2 ^ t) ≤ fuel →
            2 ^ (t - dMax) ∣ a' →
            ¬ (2 ^ t ∣ a') →
            (t + dMax ≤ J l a' t) ∧ (2 ^ t ≤ a' % 2 ^ (t + dMax) → t + dMax < J l a' t) := by
          intro fuel
          induction fuel with
          | zero =>
            intro a' hfuel _ _
            have hlt := Nat.mod_lt a' (pow2_pos t)
            omega
          | succ fuel ih_desc =>
            intro a' hfuel hdvd_sub' hndvd'
            -- Subcase A: `t ≤ J l a' (t - dMax)` (`insertion.tex` lines 64–68)
            rcases Nat.lt_or_ge (J l a' (t - dMax)) t with h_below_t | h_ge_t
            · -- Subcase B: `J l a' (t - dMax) < t` (`insertion.tex` lines 68–81)
              -- First show `t ≤ J l a' (t - 1)`
              have h_tm1_ge_t : t ≤ J l a' (t - 1) := by
                have ha'_mod_nz : a' % 2 ^ t ≠ 0 :=
                  fun h0 => hndvd' (Nat.dvd_of_mod_eq_zero h0)
                have hper_le : period t a' ≤ 2 ^ t - 1 := by
                  have h1 : 1 ≤ a' % 2 ^ t := by omega
                  have h2 : a' % 2 ^ t < 2 ^ t := Nat.mod_lt a' (pow2_pos t)
                  have hsub := period_le_sub h1 h2
                  rw [period_mod_left t a'] at hsub
                  omega
                have hper_dvd : period t a' ∣ 2 ^ (t - 1) := by
                  rcases period_isPow2 t a' with ⟨kp, hkp_le, hkp_eq⟩
                  have hkp_lt : kp ≤ t - 1 := by
                    rcases Nat.eq_or_lt_of_le hkp_le with rfl | hlt
                    · exfalso
                      have hp_pos := pow2_pos kp
                      rw [hkp_eq] at hper_le
                      omega
                    · omega
                  rw [hkp_eq]
                  exact pow2_dvd_pow2 hkp_lt
                have hl0 : laver t a' (2 ^ (t - 1)) = 0 :=
                  (laver_eq_zero_iff_period_dvd t a' (2 ^ (t - 1))).mpr hper_dvd
                have hJt : J t a' (t - 1) = t := by simp only [J, hl0, vTrunc_zero]
                have htl_le : t ≤ l := Nat.le_trans (Nat.le_add_right t dMax) (Nat.le_of_lt hl)
                rw [J_proj_le htl_le] at hJt
                omega
              have hk1 : 1 ≤ kMax := by
                rcases Nat.eq_zero_or_pos kMax with hk0 | hpos
                · exfalso
                  have hd1 : dMax = 1 := by change 2 ^ kMax = 1; rw [hk0]
                  rw [hd1] at h_below_t
                  omega
                · exact hpos
              let g : Nat → Nat := fun m => J l a' (t - 2 ^ (kMax - m))
              have hg0 : g 0 < t := by
                change J l a' (t - 2 ^ kMax) < t
                exact h_below_t
              have hgk : t ≤ g kMax := by
                change t ≤ J l a' (t - 2 ^ (kMax - kMax))
                rw [Nat.sub_self, Nat.pow_zero]
                exact h_tm1_ge_t
              rcases exists_crossing_step g t kMax hg0 hgk with ⟨m, hmk, hgm_lt, hgm1_ge⟩
              rcases h_partition hk1 m hmk with ⟨w, hw_triple⟩
              let α := t - 2 ^ (kMax - m)
              let β := t - 2 ^ (kMax - 1 - m)
              change J l a' α < t at hgm_lt
              have hgm1_eq : g (m + 1) = J l a' β := by
                change J l a' (t - 2 ^ (kMax - (m + 1))) = J l a' (t - 2 ^ (kMax - 1 - m))
                have hexp : kMax - (m + 1) = kMax - 1 - m := by omega
                rw [hexp]
              rw [hgm1_eq] at hgm1_ge
              change IsOrbitTriple l w α β t at hw_triple
              let aNext := rowApp l a' w
              have htl_le : t ≤ l := Nat.le_trans (Nat.le_add_right t dMax) (Nat.le_of_lt hl)
              have hsub_le_l : t - dMax ≤ l := Nat.le_trans (Nat.sub_le t dMax) htl_le
              have h_sub_le_α : t - dMax ≤ α := by
                have : 2 ^ (kMax - m) ≤ 2 ^ kMax := pow2_mono (by omega)
                change t - 2 ^ kMax ≤ t - 2 ^ (kMax - m)
                omega
              have hcrit_next : vTrunc l aNext = J l a' α := by
                change crit l aNext = J l a' α
                rw [crit_rowApp, hw_triple.1]
              have h_sub_le_Jα : t - dMax ≤ J l a' α :=
                Nat.le_trans (le_J a' hsub_le_l) (J_mono l a' h_sub_le_α)
              have hdvd_sub_next : 2 ^ (t - dMax) ∣ aNext :=
                (pow2_dvd_iff_le_vTrunc l aNext (t - dMax) hsub_le_l).mpr
                  (by rw [hcrit_next]; exact h_sub_le_Jα)
              have hndvd_next : ¬ (2 ^ t ∣ aNext) := by
                intro hbad
                have hle := (pow2_dvd_iff_le_vTrunc l aNext t htl_le).mp hbad
                rw [hcrit_next] at hle
                omega
              -- Remainder modulo `2^t` strictly increases
              have hmod_t_gt : a' % 2 ^ t < aNext % 2 ^ t := by
                have hproj_t : aNext % 2 ^ t = laver t (a' % 2 ^ t) w := by
                  change (laver l a' w) % 2 ^ t = laver t (a' % 2 ^ t) w
                  rw [laver_proj_le htl_le, laver_mod_left]
                have hnz_next : aNext % 2 ^ t ≠ 0 :=
                  fun h0 => hndvd_next (Nat.dvd_of_mod_eq_zero h0)
                have hnz_a' : 1 ≤ a' % 2 ^ t := by
                  have : a' % 2 ^ t ≠ 0 := fun h0 => hndvd' (Nat.dvd_of_mod_eq_zero h0)
                  omega
                rcases laver_zero_or_gt hnz_a' (Nat.mod_lt a' (pow2_pos t)) w with hz | hgt
                · rw [← hproj_t] at hz; exact False.elim (hnz_next hz)
                · rw [← hproj_t] at hgt; exact hgt
              -- Remainder modulo `2^(t + dMax)` also strictly increases when nonzero
              have hmod_td_preserve : 2 ^ t ≤ a' % 2 ^ (t + dMax) →
                  2 ^ t ≤ aNext % 2 ^ (t + dMax) := by
                intro hge_2t
                have hproj_td : aNext % 2 ^ (t + dMax) = laver (t + dMax) (a' % 2 ^ (t + dMax)) w := by
                  change (laver l a' w) % 2 ^ (t + dMax) = _
                  rw [laver_proj_le (Nat.le_of_lt hl), laver_mod_left]
                have hnz_td : aNext % 2 ^ (t + dMax) ≠ 0 := by
                  intro h0
                  have hdvd_td : 2 ^ (t + dMax) ∣ aNext := Nat.dvd_of_mod_eq_zero h0
                  exact hndvd_next (Nat.dvd_trans (pow2_dvd_pow2 (by omega : t ≤ t + dMax)) hdvd_td)
                rcases laver_zero_or_gt (by have := pow2_pos t; omega)
                  (Nat.mod_lt a' (pow2_pos (t + dMax))) w with hz | hgt
                · rw [← hproj_td] at hz; exact False.elim (hnz_td hz)
                · rw [← hproj_td] at hgt; omega
              -- `J l a' t = J l aNext (J l a' β) ≥ J l aNext t`
              have hJ_ge_next : J l aNext t ≤ J l a' t := by
                have heq_t : J l a' t = J l aNext (J l a' β) := by
                  conv => lhs; rw [← hw_triple.2.2]
                  exact (J_rowApp_apply l a' w β).symm
                rw [heq_t]
                exact J_mono l aNext hgm1_ge
              have hmod_lt : aNext % 2 ^ t < 2 ^ t := Nat.mod_lt aNext (pow2_pos t)
              rcases ih_desc aNext (by omega) hdvd_sub_next hndvd_next with ⟨hw_next, hs_next⟩
              refine ⟨Nat.le_trans hw_next hJ_ge_next, ?_⟩
              intro hrem_ge
              exact Nat.lt_of_lt_of_le (hs_next (hmod_td_preserve hrem_ge)) hJ_ge_next
            · -- Subcase A: `t ≤ J l a' (t - dMax)` (`insertion.tex` lines 64–68)
              rcases Nat.lt_or_ge (J l a' t) l with hJt_unsat | hJt_sat
              · have hadd : J l a' (t - dMax) + dMax ≤ J l a' t := by
                  have hsum : (t - dMax) + dMax = t := by omega
                  have h1 := J_add_le_of_unsat (s := l) (a := a') (t := t - dMax) dMax
                    (by rw [hsum]; exact hJt_unsat)
                  rw [hsum] at h1
                  exact h1
                have hweak : t + dMax ≤ J l a' t := by omega
                refine ⟨hweak, ?_⟩
                intro hrem_ge
                rcases Nat.eq_or_lt_of_le hweak with heq_td | hgt_td
                · exfalso
                  -- Equality forces `J l a' (t - dMax + i) = t + i` for all `0 ≤ i < dMax`
                  have hfill : ∀ i, i ≤ dMax → J l a' (t - dMax + i) = t + i := by
                    intro i hid
                    have h1 : J l a' (t - dMax) + i ≤ J l a' (t - dMax + i) := by
                      apply J_add_le_of_unsat i
                      have hle : J l a' (t - dMax + i) ≤ J l a' t :=
                        J_mono l a' (by omega)
                      omega
                    have h2 : J l a' (t - dMax + i) + (dMax - i) ≤ J l a' t := by
                      have hsum2 : (t - dMax + i) + (dMax - i) = t := by omega
                      have h3 := J_add_le_of_unsat (s := l) (a := a') (t := t - dMax + i)
                        (dMax - i) (by rw [hsum2]; exact hJt_unsat)
                      rw [hsum2] at h3
                      exact h3
                    omega
                  have hbits0 : ∀ i, i < dMax → bitAt a' (t + i) = 0 := by
                    intro i hid
                    exact bit_zero_of_J_eq_lt (hfill i (Nat.le_of_lt hid)) (by omega)
                  have hmod_eq : a' % 2 ^ (t + dMax) = a' % 2 ^ t :=
                    mod_pow2_add_eq_of_bits_zero a' t dMax hbits0
                  have hlt_2t : a' % 2 ^ t < 2 ^ t := Nat.mod_lt a' (pow2_pos t)
                  omega
                · exact hgt_td
              · -- Saturated: `J l a' t = l > t + dMax`
                exact ⟨by omega, fun _ => by omega⟩
        exact h_desc (2 ^ t - (a % 2 ^ t)) a (Nat.le_refl _) hdvd_sub hndvd
    -- Step B: Deduce general weak and strict bounds for ALL `isPow2 d`, `d ∣ t`, and ALL `l`
    have hd_le_dMax : ∀ d, isPow2 d → d ∣ t → d ≤ dMax := by
      intro d ⟨kd, hkd⟩ hd_dvd
      rw [hkd] at hd_dvd ⊢
      have hkd_lt : kd < t := by
        rcases Nat.lt_or_ge kd t with h | hge
        · exact h
        · exfalso
          have h2t_dvd : 2 ^ t ∣ t := Nat.dvd_trans (pow2_dvd_pow2 hge) hd_dvd
          have hle := Nat.le_of_dvd ht1 h2t_dvd
          have hlt_2t : ∀ m, m < 2 ^ m := by
            intro m; induction m with | zero => decide | succ m ihm => rw [Nat.pow_succ]; omega
          have := hlt_2t t
          omega
      have hkd_le : kd ≤ kMax :=
        (pow2_dvd_iff_le_vTrunc t t kd (Nat.le_of_lt hkd_lt)).mp hd_dvd
      exact pow2_mono hkd_le
    have h_weak_all : ∀ l d a : Nat, isPow2 d → d ∣ t → t ≤ l → ¬ (2 ^ t ∣ a) →
        min l (t + d) ≤ J l a t := by
      intro l d a hd_pow hd_dvd htl hndvd
      have hle_max : d ≤ dMax := hd_le_dMax d hd_pow hd_dvd
      let l₀ := max l (t + dMax + 1)
      have hl_le_l₀ : l ≤ l₀ := Nat.le_max_left _ _
      have hl₀_gt : t + dMax < l₀ := by
        have : t + dMax + 1 ≤ l₀ := Nat.le_max_right l (t + dMax + 1)
        omega
      have hw₀ : t + dMax ≤ J l₀ a t := (h_dMax_bounds l₀ a hl₀_gt hndvd).1
      rw [J_proj_le hl_le_l₀]
      omega
    have h_strict_all : ∀ l d a : Nat, isPow2 d → d ∣ t → t + d < l →
        ¬ (2 ^ t ∣ a) → 2 ^ t ≤ a % 2 ^ (t + d) → t + d < J l a t := by
      intro l d a hd_pow hd_dvd htd_lt hndvd hrem_ge
      have hle_max : d ≤ dMax := hd_le_dMax d hd_pow hd_dvd
      rcases Nat.eq_or_lt_of_le hle_max with rfl | hd_lt_max
      · exact (h_dMax_bounds l a htd_lt hndvd).2 hrem_ge
      · -- `d < dMax` are powers of two, so `t + d < t + dMax`, and weak bound for `dMax` suffices!
        have hw := h_weak_all l dMax a hdMax_pow2 hdMax_dvd (by omega) hndvd
        omega
    -- Step C: Row multiplication and translation (`insertion.tex` lines 83–90)
    have h_row_mul : ∀ d j : Nat, isPow2 d → d ∣ t → 1 ≤ j → j ≤ 2 ^ d →
        laver (t + d + 1) (2 ^ t - 1) j = 2 ^ t * j := by
      intro d j hd_pow hd_dvd hj1 hjd
      let L := t + d + 1
      let D := 2 ^ t
      have hD_pos : 1 ≤ D := pow2_pos t
      have h2td_lt_2L : 2 ^ (t + d) < 2 ^ L := pow2_strictMono (Nat.lt_succ_self (t + d))
      -- First prove `(D * m) * i = D * m + i` for `1 ≤ m < 2^d` and `1 ≤ i ≤ D`
      have h_K_add : ∀ m, 1 ≤ m → m < 2 ^ d →
          ∀ i, 1 ≤ i → i ≤ D → laver L (D * m) i = D * m + i := by
        intro m hm1 hmd
        have hDm_add_D_le : D * m + D ≤ 2 ^ (t + d) := by
          have h1 : m + 1 ≤ 2 ^ d := hmd
          have h2 : D * (m + 1) ≤ D * 2 ^ d := Nat.mul_le_mul_left D h1
          rw [Nat.mul_add, Nat.mul_one] at h2
          have hpow : D * 2 ^ d = 2 ^ (t + d) := (Nat.pow_add 2 t d).symm
          omega
        -- For `0 < i < D`, `period L (D * m + i) ∣ D`
        have hper_Ki : ∀ i, 1 ≤ i → i < D → period L (D * m + i) ∣ D := by
          intro i hi1 hiD
          have hndvd_Ki : ¬ (D ∣ (D * m + i)) := by
            intro hbad
            have hmod0 : (D * m + i) % D = 0 := Nat.mod_eq_zero_of_dvd hbad
            rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hiD] at hmod0
            omega
          have hrem_Ki : D ≤ (D * m + i) % 2 ^ (t + d) := by
            have hlt_td : D * m + i < 2 ^ (t + d) := by omega
            rw [Nat.mod_eq_of_lt hlt_td]
            have : D * 1 ≤ D * m := Nat.mul_le_mul_left D hm1
            omega
          have hJL_gt : t + d < J L (D * m + i) t :=
            h_strict_all L d (D * m + i) hd_pow hd_dvd (Nat.lt_succ_self (t + d)) hndvd_Ki hrem_Ki
          have hJL_eq : J L (D * m + i) t = L := by
            have := J_le L (D * m + i) t
            omega
          have hdvd_2L : 2 ^ L ∣ laver L (D * m + i) D :=
            (pow2_dvd_iff_le_vTrunc L (laver L (D * m + i) D) L (Nat.le_refl L)).mpr
              (by change L ≤ J L (D * m + i) t; omega)
          have hl0 : laver L (D * m + i) D = 0 := by
            have hlt_L := laver_lt L (D * m + i) D
            rcases hdvd_2L with ⟨q, hq⟩
            rcases q with _ | q'
            · rw [Nat.mul_zero] at hq; exact hq
            · exfalso
              have : 2 ^ L * 1 ≤ 2 ^ L * (q' + 1) := Nat.mul_le_mul_left (2 ^ L) (by omega)
              omega
          exact (laver_eq_zero_iff_period_dvd L (D * m + i) D).mp hl0
        intro i hi1 hiD
        induction i with
        | zero => omega
        | succ i ihi =>
          rcases Nat.eq_zero_or_pos i with rfl | hipos
          · rw [laver_one_right]
            exact Nat.mod_eq_of_lt (by omega)
          · have hi_lt_D : i < D := by omega
            rw [laver_succ_right, ihi hipos (by omega)]
            let pKi := period L (D * m + i)
            have hp_dvd : pKi ∣ D * m :=
              Nat.dvd_trans (hper_Ki i hipos hi_lt_D) ⟨m, rfl⟩
            rw [laver_mod_period L (D * m + i) (D * m + 1)]
            have hmod1 : (D * m + 1) % pKi = 1 % pKi := by
              rcases hp_dvd with ⟨q, hq⟩
              conv => lhs; arg 1; arg 1; rw [hq]
              rw [Nat.mul_add_mod]
            rw [hmod1, ← laver_mod_period L (D * m + i) 1, laver_one_right]
            rw [Nat.mod_eq_of_lt (by omega)]
            omega
      -- Now prove `(D - 1) * j = D * j` for `1 ≤ j ≤ 2^d`
      induction j with
      | zero => omega
      | succ j ihj =>
        rcases Nat.eq_zero_or_pos j with rfl | hjpos
        · rw [laver_one_right, Nat.mul_one]
          have hsum : D - 1 + 1 = D := by omega
          rw [hsum]
          have hD_lt : D < 2 ^ L := pow2_strictMono (show t < t + d + 1 by omega)
          exact Nat.mod_eq_of_lt hD_lt
        · rw [laver_succ_right, ihj hjpos (by omega)]
          have hsum : D - 1 + 1 = D := by omega
          rw [hsum, h_K_add j hjpos (by omega) D hD_pos (Nat.le_refl D), Nat.mul_succ]
    have h_trans : ∀ l d i : Nat, isPow2 d → d ∣ t → i ≤ d → t + i < l →
        J l (2 ^ t - 1) i = t + i := by
      intro l d i hd_pow hd_dvd hid hti_lt
      let L := t + d + 1
      have hmul : laver L (2 ^ t - 1) (2 ^ i) = 2 ^ (t + i) := by
        rw [h_row_mul d (2 ^ i) hd_pow hd_dvd (pow2_pos i) (pow2_mono hid), ← Nat.pow_add]
      have hJL : J L (2 ^ t - 1) i = t + i := by
        simp only [J, hmul, vTrunc_two_pow]
        omega
      rcases Nat.lt_or_ge l L with hl_lt | hl_ge
      · rw [J_proj_le (Nat.le_of_lt hl_lt), hJL]
        omega
      · have hproj := J_proj_le hl_ge (2 ^ t - 1) i
        rw [hJL] at hproj
        omega
    exact ⟨h_weak_all, h_strict_all, h_row_mul, h_trans⟩

/-- `Lemma 10.1` weak bound (`insertion.tex` lines 25–29). -/
theorem lemma_10_1_shift_weak {l t d a : Nat}
    (hd : isPow2 d) (hdvd : d ∣ t) (ht_pos : 0 < t) (ht_le : t ≤ l)
    (hndvd : ¬ (2 ^ t ∣ a)) :
    min l (t + d) ≤ J l a t :=
  (shiftInvariant_all t t ht_pos (Nat.le_refl t)).1 l d a hd hdvd ht_le hndvd

/-- `Lemma 10.1` strict bound (`insertion.tex` lines 30–31). -/
theorem lemma_10_1_shift_strict {l t d a : Nat}
    (hd : isPow2 d) (hdvd : d ∣ t) (ht_pos : 0 < t) (htd_lt : t + d < l)
    (hndvd : ¬ (2 ^ t ∣ a)) (hrem : 2 ^ t ≤ a % 2 ^ (t + d)) :
    t + d < J l a t :=
  (shiftInvariant_all t t ht_pos (Nat.le_refl t)).2.1 l d a hd hdvd htd_lt hndvd hrem

/-- `Lemma 10.1` row multiplication formula (`insertion.tex` lines 87–88):
    at level `t + d + 1`, `(2^t - 1) * j = 2^t * j` for `1 ≤ j ≤ 2^d`. -/
theorem laver_shift_row_mul {t d j : Nat}
    (hd : isPow2 d) (hdvd : d ∣ t) (ht_pos : 0 < t) (hj1 : 1 ≤ j) (hjd : j ≤ 2 ^ d) :
    laver (t + d + 1) (2 ^ t - 1) j = 2 ^ t * j :=
  (shiftInvariant_all t t ht_pos (Nat.le_refl t)).2.2.1 d j hd hdvd hj1 hjd

/-- `Lemma 10.1` translation formula (`insertion.tex` lines 32–35):
    `J_{2^t - 1}(i) = t + i` for `0 ≤ i ≤ d` and `t + i < l`. -/
theorem lemma_10_1_shift_trans {l t d i : Nat}
    (hd : isPow2 d) (hdvd : d ∣ t) (ht_pos : 0 < t) (hid : i ≤ d) (hti_lt : t + i < l) :
    J l (2 ^ t - 1) i = t + i :=
  (shiftInvariant_all t t ht_pos (Nat.le_refl t)).2.2.2 l d i hd hdvd hid hti_lt

/-- Bundled `Lemma 10.1` (`lemma_10_1_shift`, `insertion.tex` lines 24–36). -/
theorem lemma_10_1_shift {l t d : Nat}
    (hd : isPow2 d) (hdvd : d ∣ t) (ht_pos : 0 < t) (ht_le : t ≤ l) :
    (∀ a, ¬ (2 ^ t ∣ a) → min l (t + d) ≤ J l a t) ∧
    (t + d < l → ∀ a, ¬ (2 ^ t ∣ a) → 2 ^ t ≤ a % 2 ^ (t + d) → t + d < J l a t) ∧
    (∀ i, i ≤ d → t + i < l → J l (2 ^ t - 1) i = t + i) :=
  ⟨fun a h => lemma_10_1_shift_weak (a := a) hd hdvd ht_pos ht_le h,
   fun hlt a h1 h2 => lemma_10_1_shift_strict (a := a) hd hdvd ht_pos hlt h1 h2,
   fun i hi hlt => lemma_10_1_shift_trans (i := i) hd hdvd ht_pos hi hlt⟩

/-! ### 3. `Lemma 10.2` (`lemma_10_2_insert`, `insertion.tex` lines 103–202) -/

/-- Proposed periodic block-insertion function `F` (`insertion.tex` eq. (10.2) & lines 125–127)
    for table level `l`, block size `D = 2^t`, predecessor row `a = K + D - 1`, and period `r`. -/
def insertBlockFn (l D a r m : Nat) : Nat :=
  let m' := m % (D * r)
  if m' = 0 then
    0
  else
    let w := (m' - 1) / D
    let j := ((m' - 1) % D) + 1
    (laver l a (w + 1) + 2 ^ l - D + j) % 2 ^ l

private theorem div_mod_block_coords {D w j : Nat} (_hD : 1 ≤ D) (hj1 : 1 ≤ j) (hjD : j ≤ D) :
    (D * w + j - 1) / D = w ∧ ((D * w + j - 1) % D) + 1 = j := by
  have heq : D * w + j - 1 = (j - 1) + D * w := by omega
  have hj_lt : j - 1 < D := by omega
  have hdiv_mod : D * ((D * w + j - 1) / D) + (D * w + j - 1) % D = (j - 1) + D * w := by
    rw [← heq]
    exact Nat.div_add_mod _ D
  let q := (D * w + j - 1) / D
  let rem := (D * w + j - 1) % D
  change D * q + rem = (j - 1) + D * w at hdiv_mod
  have hrem_lt : rem < D := Nat.mod_lt _ (by omega)
  have hqw : q = w := by
    rcases Nat.lt_trichotomy q w with hlt | hsame | hgt
    · exfalso
      have hle : D * (q + 1) ≤ D * w := Nat.mul_le_mul_left D hlt
      rw [Nat.mul_add, Nat.mul_one] at hle
      omega
    · exact hsame
    · exfalso
      have hle : D * (w + 1) ≤ D * q := Nat.mul_le_mul_left D hgt
      rw [Nat.mul_add, Nat.mul_one] at hle
      omega
  rw [hqw] at hdiv_mod
  exact ⟨hqw, by omega⟩

private theorem laver_all_ones_zero (t c : Nat) :
    laver t (2 ^ t - 1) c = 0 := by
  induction c with
  | zero => exact laver_zero_right t _
  | succ c ih =>
    rw [laver_succ_right, ih, laver_zero_left]
    have hpos : 1 ≤ 2 ^ t := pow2_pos t
    rw [show 2 ^ t - 1 + 1 = 2 ^ t by omega, Nat.mod_self]

/-- If `2^t ∣ K` (`t ≤ l`), every output of `a = K + 2^t - 1` in `A_l` is divisible by `2^t`. -/
private theorem dvd_laver_pred_of_dvd {l t K : Nat} (htl : t ≤ l) (hDK : 2 ^ t ∣ K) (c : Nat) :
    2 ^ t ∣ laver l (K + 2 ^ t - 1) c := by
  apply Nat.dvd_of_mod_eq_zero
  rw [laver_proj_le htl, ← laver_mod_left t (K + 2 ^ t - 1) c]
  have hpos : 1 ≤ 2 ^ t := pow2_pos t
  rcases hDK with ⟨q, hq⟩
  have hsum : K + 2 ^ t - 1 = 2 ^ t * q + (2 ^ t - 1) := by omega
  rw [hsum, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : 2 ^ t - 1 < 2 ^ t)]
  exact laver_all_ones_zero t c

/-- Exact characterization of `insertBlockFn` on every `(w, j)` with `0 ≤ w < r` and `1 ≤ j ≤ D`. -/
private theorem insertBlockFn_eval {l D a r w j : Nat}
    (hD : 1 ≤ D) (hD_le : D ≤ 2 ^ l) (har0 : laver l a r = 0)
    (hw : w < r) (hj1 : 1 ≤ j) (hjD : j ≤ D) :
    insertBlockFn l D a r (D * w + j) = (laver l a (w + 1) + 2 ^ l - D + j) % 2 ^ l := by
  unfold insertBlockFn
  have hle_Dr : D * w + j ≤ D * r := by
    have h1 : w + 1 ≤ r := hw
    have h2 : D * (w + 1) ≤ D * r := Nat.mul_le_mul_left D h1
    rw [Nat.mul_add, Nat.mul_one] at h2
    omega
  rcases Nat.eq_or_lt_of_le hle_Dr with heq_Dr | hlt_Dr
  · -- Only happens when `w = r - 1` and `j = D`
    have hw_eq : w + 1 = r := by
      rcases Nat.lt_or_ge (w + 1) r with hlt_w | hge_w
      · exfalso
        have h2 : D * (w + 1 + 1) ≤ D * r := Nat.mul_le_mul_left D hlt_w
        rw [Nat.mul_add, Nat.mul_add, Nat.mul_one] at h2
        omega
      · omega
    have hj_eq : j = D := by
      have : D * (w + 1) = D * r := by rw [hw_eq]
      rw [Nat.mul_add, Nat.mul_one] at this
      omega
    rw [heq_Dr, Nat.mod_self]
    simp only [↓reduceIte]
    rw [hw_eq, har0, hj_eq, Nat.zero_add, show 2 ^ l - D + D = 2 ^ l by omega, Nat.mod_self]
  · have hpos_m : 1 ≤ D * w + j := by omega
    have hmod : (D * w + j) % (D * r) = D * w + j := Nat.mod_eq_of_lt hlt_Dr
    have hnz : (D * w + j = 0) = False := eq_false (by omega)
    simp only [hmod, hnz, ↓reduceIte]
    rcases div_mod_block_coords hD hj1 hjD with ⟨hd1, hd2⟩
    rw [hd1, hd2]

private theorem insertBlockFn_periodic (l D a r m : Nat) :
    insertBlockFn l D a r (m + D * r) = insertBlockFn l D a r m := by
  unfold insertBlockFn
  rw [Nat.add_mod_right]

/-- Core level-and-descending-`K` theorem for `Lemma 10.2` (`K < 2^l`). -/
private theorem lemma_10_2_insert_lt :
    ∀ (l : Nat) (N t K : Nat),
      isPow2 N → N ∣ t → t ≤ l →
      2 ^ t ∣ K → K < 2 ^ l →
      period l (K + 2 ^ t - 1) ≤ 2 ^ N →
      (∀ w j, w < period l (K + 2 ^ t - 1) → 1 ≤ j → j ≤ 2 ^ t →
        laver l K (2 ^ t * w + j) =
          (laver l (K + 2 ^ t - 1) (w + 1) + 2 ^ l - 2 ^ t + j) % 2 ^ l) ∧
      laver l K (2 ^ t) = (K + 2 ^ t) % 2 ^ l ∧
      period l K = 2 ^ t * period l (K + 2 ^ t - 1) := by
  intro l
  induction l with
  | zero =>
    intro N t K _ _ htl _ hK_lt _
    have ht0 : t = 0 := by omega
    have hK0 : K = 0 := by omega
    subst ht0; subst hK0
    have hp1 : period 0 0 = 1 := period_zero_row 0
    refine ⟨?_, ?_, ?_⟩
    · intro w j _ hj1 hjle
      have hj : j = 1 := by change j ≤ 1 at hjle; omega
      subst hj
      have hl1 : laver 0 0 (2 ^ 0 * w + 1) < 1 := laver_lt 0 0 (2 ^ 0 * w + 1)
      have hl2 : (laver 0 (0 + 2 ^ 0 - 1) (w + 1) + 2 ^ 0 - 2 ^ 0 + 1) % 1 < 1 :=
        Nat.mod_lt _ (by decide)
      change _ = _ % 1
      omega
    · have hl1 : laver 0 0 (2 ^ 0) < 1 := laver_lt 0 0 (2 ^ 0)
      have hl2 : (0 + 2 ^ 0) % 1 < 1 := Nat.mod_lt _ (by decide)
      change _ = _ % 1
      omega
    · simp only [Nat.pow_zero, Nat.zero_add, Nat.sub_self, Nat.one_mul]
  | succ l₀ ihl =>
    let l := l₀ + 1
    -- Descending induction on `K < 2^l` via `fuelK ≥ 2^l - K`
    suffices h_desc_K : ∀ (fuelK : Nat) (N t K : Nat),
        2 ^ l - K ≤ fuelK →
        isPow2 N → N ∣ t → t ≤ l →
        2 ^ t ∣ K → K < 2 ^ l →
        period l (K + 2 ^ t - 1) ≤ 2 ^ N →
        (∀ w j, w < period l (K + 2 ^ t - 1) → 1 ≤ j → j ≤ 2 ^ t →
          laver l K (2 ^ t * w + j) =
            (laver l (K + 2 ^ t - 1) (w + 1) + 2 ^ l - 2 ^ t + j) % 2 ^ l) ∧
        laver l K (2 ^ t) = (K + 2 ^ t) % 2 ^ l ∧
        period l K = 2 ^ t * period l (K + 2 ^ t - 1) by
      intro N t K hN hNt htl hDK hK_lt hr_le
      exact h_desc_K (2 ^ l - K) N t K (Nat.le_refl _) hN hNt htl hDK hK_lt hr_le
    intro fuelK
    induction fuelK with
    | zero =>
      intro N t K hfuel _ _ _ _ hK_lt _
      omega
    | succ fuelK ihK =>
      intro N t K hfuel hN hNt htl hDK hK_lt hr_le
      -- Case 1: `t = 0` (`insertion.tex` lines 114–115)
      rcases Nat.eq_zero_or_pos t with rfl | ht_pos
      · refine ⟨?_, ?_, ?_⟩
        · intro w j _ hj1 hjle
          have hj : j = 1 := by omega
          subst hj
          simp only [Nat.pow_zero, Nat.one_mul, Nat.add_sub_cancel]
          have hsum : laver l K (w + 1) + 2 ^ l - 1 + 1 = laver l K (w + 1) + 2 ^ l := by
            have := pow2_pos l; omega
          rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (laver_lt l K (w + 1))]
        · simp only [Nat.pow_zero, laver_one_right]
        · simp only [Nat.pow_zero, Nat.one_mul, Nat.add_sub_cancel]
      · -- Case 2: `K = 0` and `t > 0` (`insertion.tex` lines 115–119)
        rcases Nat.eq_zero_or_pos K with rfl | hK_pos
        · let D := 2 ^ t
          have hD_def : D = 2 ^ t := rfl
          have hD_pos : 1 ≤ D := pow2_pos t
          have hD_le_2l : D ≤ 2 ^ l := pow2_mono htl
          simp only [Nat.zero_add] at hr_le ⊢
          -- Show `l ≤ t + N`; otherwise `Lemma 10.1` gives `J l (D - 1) N = t + N < l`, contradicting `r ≤ 2^N`
          have hl_le_tN : l ≤ t + N := by
            rcases Nat.lt_or_ge (t + N) l with hgt | hle
            · exfalso
              have hJN : J l (D - 1) N = t + N :=
                lemma_10_1_shift_trans hN hNt ht_pos (Nat.le_refl N) hgt
              -- Since `period l (D - 1) ≤ 2^N` and is a power of two, `period l (D - 1) ∣ 2^N`, so `J l (D - 1) N = l`!
              rcases period_isPow2 l (D - 1) with ⟨kr, _, hkr⟩
              have hkr_le_N : kr ≤ N := by
                rcases Nat.lt_or_ge N kr with hgt_k | hle_k
                · have hpow_gt := pow2_strictMono hgt_k
                  rw [hD_def] at hkr
                  omega
                · exact hle_k
              have hdvd_2N : period l (D - 1) ∣ 2 ^ N := by
                rw [hkr]; exact pow2_dvd_pow2 hkr_le_N
              have hl0 : laver l (D - 1) (2 ^ N) = 0 :=
                (laver_eq_zero_iff_period_dvd l (D - 1) (2 ^ N)).mpr hdvd_2N
              have hJN_l : J l (D - 1) N = l := by simp only [J, hl0, vTrunc_zero]
              omega
            · exact hle
          -- Project `laver (t + N + 1) (D - 1) m = D * m` (`1 ≤ m ≤ 2^N`) down to `l ≤ t + N < t + N + 1`
          have hl_lt_L : l ≤ t + N + 1 := by omega
          have h2lt_eq : D * 2 ^ (l - t) = 2 ^ l := by
            change 2 ^ t * 2 ^ (l - t) = 2 ^ l
            rw [← Nat.pow_add, Nat.add_sub_of_le htl]
          have hlt_2N : 2 ^ (l - t) ≤ 2 ^ N := pow2_mono (by omega)
          have hl_Dm : ∀ m, 1 ≤ m → m ≤ 2 ^ (l - t) →
              laver l (D - 1) m = (D * m) % 2 ^ l := by
            intro m hm1 hmlt
            rw [← laver_proj_le hl_lt_L (D - 1) m]
            rw [laver_shift_row_mul hN hNt ht_pos hm1 (Nat.le_trans hmlt hlt_2N)]
          have hr_eq : period l (D - 1) = 2 ^ (l - t) := by
            have hz : laver l (D - 1) (2 ^ (l - t)) = 0 := by
              rw [hl_Dm (2 ^ (l - t)) (pow2_pos _) (Nat.le_refl _), h2lt_eq, Nat.mod_self]
            have hle : period l (D - 1) ≤ 2 ^ (l - t) :=
              period_le_of_zero (pow2_pos _) hz
            rcases Nat.eq_or_lt_of_le hle with heq | hlt
            · exact heq
            · exfalso
              have hp_pos := period_pos l (D - 1)
              have hval := hl_Dm (period l (D - 1)) hp_pos (Nat.le_of_lt hlt)
              rw [laver_period_zero] at hval
              have hmul_pos : 0 < D * period l (D - 1) := Nat.mul_pos hD_pos hp_pos
              have hmul_lt : D * period l (D - 1) < 2 ^ l := by
                rw [← h2lt_eq]
                exact (Nat.mul_lt_mul_left hD_pos).mpr hlt
              rw [Nat.mod_eq_of_lt hmul_lt] at hval
              omega
          refine ⟨?_, ?_, ?_⟩
          · intro w j hw hj1 hjD
            rw [hr_eq] at hw
            rw [laver_zero_left, hl_Dm (w + 1) (by omega) hw]
            have hmul_le : D * (w + 1) ≤ 2 ^ l := by
              rw [← h2lt_eq]
              exact Nat.mul_le_mul_left D hw
            rcases Nat.eq_or_lt_of_le hmul_le with heq_2l | hlt_2l
            · rw [heq_2l, Nat.mod_self, Nat.zero_add]
              have hDw : D * w = 2 ^ l - D := by
                rw [Nat.mul_add, Nat.mul_one] at heq_2l
                omega
              rw [hDw]
            · rw [Nat.mod_eq_of_lt hlt_2l, Nat.mul_add, Nat.mul_one]
              have hsum : D * w + D + 2 ^ l - D + j = (D * w + j) + 2 ^ l := by omega
              rw [hsum, Nat.add_mod_right]
          · rw [laver_zero_left]
          · rw [period_zero_row, hr_eq, h2lt_eq]
        · -- Case 3: `0 < t` and `0 < K < 2^l` (`insertion.tex` lines 121–201)
          let D := 2 ^ t
          have hD_def : D = 2 ^ t := rfl
          have hl_def : l = l₀ + 1 := rfl
          have hD_ge2 : 2 ≤ D := by
            have := pow2_mono ht_pos
            simpa [hD_def] using this
          have hD_le_K : D ≤ K := Nat.le_of_dvd hK_pos hDK
          have ht_lt_l : t < l := by
            rcases Nat.eq_or_lt_of_le htl with rfl | hlt
            · omega
            · exact hlt
          have ht_le_l0 : t ≤ l₀ := Nat.le_of_lt_succ ht_lt_l
          let H := 2 ^ l₀
          have hH_def : H = 2 ^ l₀ := rfl
          have h2l_eq_2H : 2 ^ l = 2 * H := by
            change 2 ^ (l₀ + 1) = 2 * 2 ^ l₀
            rw [Nat.pow_succ]; omega
          have hD_dvd_H : D ∣ H := pow2_dvd_pow2 ht_le_l0
          have hK_le_2l_sub_D : K + D ≤ 2 ^ l := by
            have hDK' : D ∣ K := hDK
            have hDL' : D ∣ 2 ^ l := pow2_dvd_pow2 (Nat.le_of_lt ht_lt_l)
            rcases hDK' with ⟨qK, hqK⟩
            rcases hDL' with ⟨qL, hqL⟩
            have hqK_lt : qK < qL := by
              rcases Nat.lt_or_ge qK qL with h | hge
              · exact h
              · have := Nat.mul_le_mul_left D hge; omega
            have h1 : D * (qK + 1) ≤ D * qL := Nat.mul_le_mul_left D hqK_lt
            rw [Nat.mul_add, Nat.mul_one, ← hqK, ← hqL] at h1
            exact h1
          let a := K + D - 1
          have ha_def : a = K + D - 1 := rfl
          have ha_def' : a = K + 2 ^ t - 1 := rfl
          have ha_gt_K : K < a := by omega
          have ha_lt_2l : a < 2 ^ l := by omega
          let r := period l a
          have hr_def : r = period l a := rfl
          have hr_le' : r ≤ 2 ^ N := hr_le
          have hr_pos : 1 ≤ r := period_pos l a
          -- Every output of `a` is divisible by `D`, and for `1 ≤ c < r`, `K + D * c ≤ laver l a c ≤ 2^l - D`
          have hD_dvd_la : ∀ c, D ∣ laver l a c :=
            dvd_laver_pred_of_dvd (Nat.le_of_lt ht_lt_l) hDK
          have hla_bounds : ∀ c, 1 ≤ c → c < r →
              K + D * c ≤ laver l a c ∧ laver l a c + D ≤ 2 ^ l := by
            intro c hc1 hcr
            have h_upper : ∀ m, laver l a m < 2 ^ l → laver l a m ≠ 0 → laver l a m + D ≤ 2 ^ l := by
              intro m hm_lt _
              have hDL' : D ∣ 2 ^ l := pow2_dvd_pow2 (Nat.le_of_lt ht_lt_l)
              rcases hD_dvd_la m with ⟨qm, hqm⟩
              rcases hDL' with ⟨qL, hqL⟩
              have hqm_lt : qm < qL := by
                rcases Nat.lt_or_ge qm qL with h | hge
                · exact h
                · have := Nat.mul_le_mul_left D hge; omega
              have h1 : D * (qm + 1) ≤ D * qL := Nat.mul_le_mul_left D hqm_lt
              rw [Nat.mul_add, Nat.mul_one, ← hqm, ← hqL] at h1
              exact h1
            induction c with
            | zero => omega
            | succ c ihc =>
              rcases Nat.eq_zero_or_pos c with rfl | hcpos
              · have hnz1 : laver l a 1 ≠ 0 := laver_ne_zero_lt_period (by decide) hcr
                have hl1 : laver l a 1 = K + D := by
                  have hsum : a + 1 = K + D := by omega
                  have hl1_mod : laver l a 1 = (K + D) % 2 ^ l := by
                    rw [laver_one_right, hsum]
                  rcases Nat.eq_or_lt_of_le hK_le_2l_sub_D with heq | hlt
                  · rw [heq, Nat.mod_self] at hl1_mod; exact False.elim (hnz1 hl1_mod)
                  · rw [hl1_mod, Nat.mod_eq_of_lt hlt]
                change K + D * 1 ≤ laver l a 1 ∧ laver l a 1 + D ≤ 2 ^ l
                rw [Nat.mul_one]
                exact ⟨by omega, h_upper 1 (laver_lt l a 1) hnz1⟩
              · rcases ihc hcpos (by omega) with ⟨hge_c, _⟩
                have hinc : laver l a c < laver l a (c + 1) :=
                  laver_strictMono_before_period (by omega) ha_lt_2l hcpos (Nat.lt_succ_self c) hcr
                rcases hD_dvd_la c with ⟨q1, hq1⟩
                rcases hD_dvd_la (c + 1) with ⟨q2, hq2⟩
                have hq1_lt_q2 : q1 < q2 := by
                  rcases Nat.lt_or_ge q1 q2 with h | hge
                  · exact h
                  · have := Nat.mul_le_mul_left D hge; omega
                have hstep_D : laver l a c + D ≤ laver l a (c + 1) := by
                  have h1 : D * (q1 + 1) ≤ D * q2 := Nat.mul_le_mul_left D hq1_lt_q2
                  rw [Nat.mul_add, Nat.mul_one, ← hq1, ← hq2] at h1
                  exact h1
                have hnz_c1 : laver l a (c + 1) ≠ 0 :=
                  laver_ne_zero_lt_period (by omega) hcr
                refine ⟨?_, h_upper (c + 1) (laver_lt l a (c + 1)) hnz_c1⟩
                rw [Nat.mul_succ]
                omega
          -- Hence `K + D * r ≤ 2^l`, so `D * r ≤ 2^l - D < 2^l`, and `D * r = 2 ^ s_small` with `s_small ≤ l₀`!
          have hK_add_Dr_le : K + D * r ≤ 2 ^ l := by
            rcases Nat.eq_or_lt_of_le hr_pos with hr1 | hr_gt1
            · rw [← hr1, Nat.mul_one]; exact hK_le_2l_sub_D
            · rcases hla_bounds (r - 1) (by omega) (by omega) with ⟨h1, h2⟩
              have hDr : D * r = D * (r - 1) + D := by
                conv => lhs; rw [show r = (r - 1) + 1 by omega, Nat.mul_succ]
              omega
          rcases period_isPow2 l a with ⟨s_r, _, hs_r⟩
          have hr_pow : r = 2 ^ s_r := hs_r
          let s_small := t + s_r
          have hs_small_def : s_small = t + s_r := rfl
          have hs_r_le_N : s_r ≤ N := by
            rcases Nat.lt_or_ge N s_r with hgt | hle
            · have := pow2_strictMono hgt; omega
            · exact hle
          have hDr_eq_pow : D * r = 2 ^ s_small := by
            rw [hD_def, hr_pow, hs_small_def, ← Nat.pow_add]
          have hs_small_le_l0 : s_small ≤ l₀ := by
            have hDr_lt : 2 ^ s_small < 2 ^ l := by
              rw [← hDr_eq_pow]
              omega
            rcases Nat.lt_or_ge s_small l with hlt | hge
            · omega
            · have := pow2_mono hge; omega
          have hDr_dvd_H : D * r ∣ H := by
            rw [hDr_eq_pow]
            exact pow2_dvd_pow2 hs_small_le_l0
          let F := insertBlockFn l D a r
          have hF0 : F 0 = 0 := by simp [F, insertBlockFn]
          have hF_eval : ∀ w j, w < r → 1 ≤ j → j ≤ D →
              F (D * w + j) = (laver l a (w + 1) + 2 ^ l - D + j) % 2 ^ l :=
            fun w j hw hj1 hjD =>
              insertBlockFn_eval (by omega) (by omega) (laver_period_zero l a) hw hj1 hjD
          have hF_per : ∀ m, F (m + D * r) = F m := insertBlockFn_periodic l D a r
          have hF_mod_Dr : ∀ m, F m = F (m % (D * r)) := by
            intro m
            unfold F insertBlockFn
            rw [Nat.mod_mod]
          -- Strict increase of `F` on `1 .. D * r - 1` and `K < F m < 2^l`
          have hF_exact_lt_Dr : ∀ w j, w < r → 1 ≤ j → j ≤ D → D * w + j < D * r →
              F (D * w + j) =
                (if w + 1 < r then laver l a (w + 1) - D + j else 2 ^ l - D + j) ∧
              K < F (D * w + j) ∧ F (D * w + j) < 2 ^ l := by
            intro w j hw hj1 hjD hlt_Dr
            rw [hF_eval w j hw hj1 hjD]
            by_cases hw1 : w + 1 < r
            · simp only [hw1, ↓reduceIte]
              rcases hla_bounds (w + 1) (by omega) hw1 with ⟨hlo, hhi⟩
              have hD_le_Dw1 : D ≤ D * (w + 1) := by
                have hmul := Nat.mul_le_mul_left D (show 1 ≤ w + 1 by omega)
                rw [Nat.mul_one] at hmul
                exact hmul
              have hKD_le_y : K + D ≤ laver l a (w + 1) := by omega
              have hsum : laver l a (w + 1) + 2 ^ l - D + j =
                  (laver l a (w + 1) - D + j) + 2 ^ l := by omega
              have hval_lt : laver l a (w + 1) - D + j < 2 ^ l := by omega
              rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hval_lt]
              exact ⟨rfl, by omega, hval_lt⟩
            · simp only [hw1, ↓reduceIte]
              have hw_eq : w + 1 = r := by omega
              have hj_lt_D : j < D := by
                have : D * (w + 1) = D * r := by rw [hw_eq]
                rw [Nat.mul_add, Nat.mul_one] at this
                omega
              have hD_le_2l : D ≤ 2 ^ l := by omega
              rw [hw_eq, laver_period_zero l a, Nat.zero_add,
                Nat.mod_eq_of_lt (by omega : 2 ^ l - D + j < 2 ^ l)]
              exact ⟨rfl, by omega, by omega⟩
          have hF_strictMono : ∀ m₁ m₂, 1 ≤ m₁ → m₁ < m₂ → m₂ < D * r → F m₁ < F m₂ := by
            intro m₁ m₂ hm₁ hm12 hm₂
            let w₁ := (m₁ - 1) / D
            let j₁ := ((m₁ - 1) % D) + 1
            let w₂ := (m₂ - 1) / D
            let j₂ := ((m₂ - 1) % D) + 1
            have hm₁_eq : D * w₁ + j₁ = m₁ := by
              have hdiv1 : D * w₁ + ((m₁ - 1) % D) = m₁ - 1 := Nat.div_add_mod (m₁ - 1) D
              have hj1_def : j₁ = ((m₁ - 1) % D) + 1 := rfl
              omega
            have hm₂_eq : D * w₂ + j₂ = m₂ := by
              have hdiv2 : D * w₂ + ((m₂ - 1) % D) = m₂ - 1 := Nat.div_add_mod (m₂ - 1) D
              have hj2_def : j₂ = ((m₂ - 1) % D) + 1 := rfl
              omega
            have hj₁_pos : 1 ≤ j₁ := by change 1 ≤ _ + 1; omega
            have hj₂_pos : 1 ≤ j₂ := by change 1 ≤ _ + 1; omega
            have hj₁_le : j₁ ≤ D := by have := Nat.mod_lt (m₁ - 1) (by omega : 0 < D); omega
            have hj₂_le : j₂ ≤ D := by have := Nat.mod_lt (m₂ - 1) (by omega : 0 < D); omega
            have hw₁_lt : w₁ < r := by
              rcases Nat.lt_or_ge w₁ r with h | hge
              · exact h
              · have := Nat.mul_le_mul_left D hge; omega
            have hw₂_lt : w₂ < r := by
              rcases Nat.lt_or_ge w₂ r with h | hge
              · exact h
              · have := Nat.mul_le_mul_left D hge; omega
            have hw1_le_w2 : w₁ ≤ w₂ := by
              rcases Nat.lt_or_ge w₂ w₁ with hgt | hle
              · exfalso
                have : D * (w₂ + 1) ≤ D * w₁ := Nat.mul_le_mul_left D hgt
                rw [Nat.mul_add, Nat.mul_one] at this
                omega
              · exact hle
            rw [← hm₁_eq, ← hm₂_eq]
            rcases (hF_exact_lt_Dr w₁ j₁ hw₁_lt (by omega) hj₁_le (by omega)) with ⟨hF1, _, _⟩
            rcases (hF_exact_lt_Dr w₂ j₂ hw₂_lt (by omega) hj₂_le (by omega)) with ⟨hF2, _, _⟩
            rw [hF1, hF2]
            rcases Nat.eq_or_lt_of_le hw1_le_w2 with hw_eq | hw_lt
            · rw [hw_eq]
              have hj_lt : j₁ < j₂ := by rw [hw_eq] at hm₁_eq; omega
              by_cases hw2 : w₂ + 1 < r
              · simp only [hw2, ↓reduceIte]
                rcases hla_bounds (w₂ + 1) (Nat.succ_pos w₂) hw2 with ⟨hlo2, _⟩
                have hD_le_Dw2 : D ≤ D * (w₂ + 1) := by
                  have hmul := Nat.mul_le_mul_left D (Nat.succ_pos w₂)
                  rw [Nat.mul_one] at hmul
                  exact hmul
                omega
              · simp only [hw2, ↓reduceIte]
                have hD_le_2l : D ≤ 2 ^ l := by omega
                omega
            · have hw1_lt_r : w₁ + 1 < r := by omega
              rcases hla_bounds (w₁ + 1) (Nat.succ_pos w₁) hw1_lt_r with ⟨hlo1, hhi1⟩
              have hD_le_la1 : D ≤ laver l a (w₁ + 1) := by
                have hmul := Nat.mul_le_mul_left D (Nat.succ_pos w₁)
                rw [Nat.mul_one] at hmul
                omega
              simp only [hw1_lt_r, ↓reduceIte]
              by_cases hw2_lt_r : w₂ + 1 < r
              · simp only [hw2_lt_r, ↓reduceIte]
                have ha_pos : 1 ≤ a := by omega
                have hinc : laver l a (w₁ + 1) < laver l a (w₂ + 1) :=
                  laver_strictMono_before_period ha_pos ha_lt_2l
                    (Nat.le_add_left 1 w₁) (Nat.add_lt_add_right hw_lt 1) hw2_lt_r
                rcases hD_dvd_la (w₁ + 1) with ⟨q1, hq1⟩
                rcases hD_dvd_la (w₂ + 1) with ⟨q2, hq2⟩
                have hq_lt : q1 < q2 := by
                  rcases Nat.lt_or_ge q1 q2 with h | hge
                  · exact h
                  · have := Nat.mul_le_mul_left D hge; omega
                have hstep : laver l a (w₁ + 1) + D ≤ laver l a (w₂ + 1) := by
                  have h1 : D * (q1 + 1) ≤ D * q2 := Nat.mul_le_mul_left D hq_lt
                  rw [Nat.mul_add, Nat.mul_one, ← hq1, ← hq2] at h1
                  exact h1
                omega
              · simp only [hw2_lt_r, ↓reduceIte]
                omega
          have hF_bounds : ∀ m, 1 ≤ m → m < D * r → K < F m ∧ F m < 2 ^ l := by
            intro m hm1 hmDr
            let w := (m - 1) / D
            let j := ((m - 1) % D) + 1
            have hj_pos : 1 ≤ j := by change 1 ≤ _ + 1; omega
            have hm_eq : D * w + j = m := by
              have hdiv_m : D * w + ((m - 1) % D) = m - 1 := Nat.div_add_mod (m - 1) D
              have hj_def : j = ((m - 1) % D) + 1 := rfl
              omega
            have hj_le : j ≤ D := by have := Nat.mod_lt (m - 1) (by omega : 0 < D); omega
            have hw_lt : w < r := by
              rcases Nat.lt_or_ge w r with h | hge
              · exact h
              · have := Nat.mul_le_mul_left D hge; omega
            rw [← hm_eq]
            rcases hF_exact_lt_Dr w j hw_lt (by omega) hj_le (by omega) with ⟨_, h1, h2⟩
            exact ⟨h1, h2⟩
          -- Step 1: Projection congruence `F m % H = (laver l K m) % H` (`insertion.tex` eq. (10.3))
          have h_proj_H : ∀ m : Nat, F m % H = (laver l K m) % H := by
            let K_lo := K % H
            have hKlo_def : K_lo = K % H := rfl
            have hD_dvd_Klo : D ∣ K_lo := (mod_pow2_dvd_iff ht_le_l0).mpr hDK
            have hKlo_add_D_le_H : K_lo + D ≤ H := by
              rcases hD_dvd_Klo with ⟨q1, hq1⟩
              rcases hD_dvd_H with ⟨q2, hq2⟩
              have hlt : K_lo < H := Nat.mod_lt K (pow2_pos l₀)
              have hq1_lt : q1 < q2 := by
                rcases Nat.lt_or_ge q1 q2 with h | hge
                · exact h
                · have := Nat.mul_le_mul_left D hge; omega
              have h1 : D * (q1 + 1) ≤ D * q2 := Nat.mul_le_mul_left D hq1_lt
              rw [Nat.mul_add, Nat.mul_one, ← hq1, ← hq2] at h1
              exact h1
            have ha_mod_H : a % H = K_lo + D - 1 := by
              rcases hDK with ⟨qK, hqK⟩
              rcases hD_dvd_H with ⟨qH, hqH⟩
              -- `K = H * (K / H) + K_lo`, and since `K + D ≤ 2^l`, `(K + D - 1) % H = K_lo + D - 1`
              have hK_div : K = H * (K / H) + K_lo := (Nat.div_add_mod K H).symm
              have ha_eq : a = H * (K / H) + (K_lo + D - 1) := by omega
              rw [ha_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : K_lo + D - 1 < H)]
            let r_lo := period l₀ (K_lo + D - 1)
            have hr_lo_def : r_lo = period l₀ (K_lo + D - 1) := rfl
            have hr_lo_eq : r_lo = period l₀ a := by
              rw [hr_lo_def, ← ha_mod_H, period_mod_left]
            have hr_lift : r = r_lo ∨ r = 2 * r_lo := by
              rw [hr_lo_eq]
              exact period_lift_succ l₀ a
            have hr_lo_le : period l₀ (K_lo + 2 ^ t - 1) ≤ 2 ^ N := by
              change r_lo ≤ 2 ^ N
              rcases hr_lift with h | h <;> omega
            have hr_lo_dvd_r : r_lo ∣ r := by
              rcases hr_lift with h | h
              · rw [h]; exact Nat.dvd_refl _
              · rw [h]; exact ⟨2, Nat.mul_comm _ _⟩
            rcases ihl N t K_lo hN hNt ht_le_l0 hD_dvd_Klo (Nat.mod_lt K (pow2_pos l₀)) hr_lo_le
              with ⟨h_lo_formula, _, h_lo_per⟩
            intro m
            rw [laver_proj_succ l₀ K m, ← laver_mod_left l₀ K m]
            -- Reduce both `F m % H` and `laver l₀ K_lo m` modulo `D * r`
            have hD_rlo_dvd_Dr : period l₀ K_lo ∣ D * r := by
              rw [h_lo_per]
              rcases hr_lo_dvd_r with ⟨qm, hqm⟩
              refine ⟨qm, ?_⟩
              rw [hqm, ← Nat.mul_assoc]
            rw [hF_mod_Dr m, laver_mod_period l₀ K_lo m,
              ← Nat.mod_mod_of_dvd m hD_rlo_dvd_Dr, ← laver_mod_period l₀ K_lo (m % (D * r))]
            generalize hm' : m % (D * r) = m'
            have hm'_lt : m' < D * r := by
              rw [← hm']; exact Nat.mod_lt m (Nat.mul_pos (by omega) hr_pos)
            rcases Nat.eq_zero_or_pos m' with rfl | hm'_pos
            · rw [hF0, Nat.zero_mod, laver_zero_right]
            · let w := (m' - 1) / D
              let j := ((m' - 1) % D) + 1
              have hj_pos : 1 ≤ j := by change 1 ≤ _ + 1; omega
              have hm'_eq : D * w + j = m' := by
                have hdiv_m : D * w + ((m' - 1) % D) = m' - 1 := Nat.div_add_mod (m' - 1) D
                have hj_def : j = ((m' - 1) % D) + 1 := rfl
                omega
              have hj_le : j ≤ D := by have := Nat.mod_lt (m' - 1) (by omega : 0 < D); omega
              have hw_lt : w < r := by
                rcases Nat.lt_or_ge w r with h | hge
                · exact h
                · have := Nat.mul_le_mul_left D hge; omega
              rw [← hm'_eq, hF_eval w j hw_lt (by omega) hj_le]
              -- Reduce `(laver l a (w + 1) + 2^l - D + j) % 2^l % H`
              have hmod_2l_H : ∀ x, (x % 2 ^ l) % H = x % H :=
                fun x => Nat.mod_mod_of_dvd x ⟨2, by rw [h2l_eq_2H, Nat.mul_comm]⟩
              rw [hmod_2l_H]
              -- Also reduce `D * w + j` modulo `D * r_lo` for `laver l₀ K_lo`
              have hw_div : w = r_lo * (w / r_lo) + (w % r_lo) := (Nat.div_add_mod w r_lo).symm
              let w_lo := w % r_lo
              have hw_lo_def : w_lo = w % r_lo := rfl
              have hw_lo_lt : w_lo < r_lo := Nat.mod_lt w (period_pos l₀ _)
              have hDw_eq : D * w + j = (D * w_lo + j) + (D * r_lo) * (w / r_lo) := by
                have hw_div' : w = r_lo * (w / r_lo) + w_lo := hw_div
                conv => lhs; arg 1; arg 2; rw [hw_div']
                rw [Nat.mul_add, ← Nat.mul_assoc]
                omega
              have hlo_shift : laver l₀ K_lo (D * w + j) = laver l₀ K_lo (D * w_lo + j) := by
                rw [laver_mod_period l₀ K_lo (D * w + j), h_lo_per, hDw_eq,
                  Nat.add_mul_mod_self_left, ← h_lo_per, ← laver_mod_period l₀ K_lo]
              rw [hlo_shift, h_lo_formula w_lo j hw_lo_lt (by omega) hj_le]
              -- Match `laver l a (w + 1) % H` with `laver l₀ (K_lo + D - 1) (w_lo + 1)`
              have hla_mod_H : laver l a (w + 1) % H = laver l₀ (K_lo + D - 1) (w_lo + 1) := by
                rw [laver_proj_succ l₀ a (w + 1), ← laver_mod_left l₀ a (w + 1), ha_mod_H]
                rw [laver_mod_period l₀ (K_lo + D - 1) (w + 1)]
                change laver l₀ (K_lo + D - 1) ((w + 1) % r_lo) = _
                have hw1_eq : w + 1 = r_lo * (w / r_lo) + (w_lo + 1) := by omega
                rw [hw1_eq, Nat.mul_add_mod, ← laver_mod_period l₀ (K_lo + D - 1) (w_lo + 1)]
              -- Both sides are `(X + ... - D + j) % H` with `D ≤ H` and `2^l = 2 * H`
              have h1 : (laver l a (w + 1) + 2 ^ l - D + j) % H =
                  (laver l a (w + 1) + H + (H - D + j)) % H := by
                have : laver l a (w + 1) + 2 ^ l - D + j =
                  laver l a (w + 1) + H + (H - D + j) := by
                  have := pow2_mono ht_le_l0
                  omega
                rw [this]
              rw [h1, show laver l a (w + 1) + H + (H - D + j) =
                H * 1 + (laver l a (w + 1) + (H - D + j)) by omega,
                Nat.mul_add_mod, Nat.add_mod, hla_mod_H, Nat.add_mod_mod]
              have hD_le_H : D ≤ H := pow2_mono ht_le_l0
              have h2 : laver l₀ (K_lo + D - 1) (w_lo + 1) + (H - D + j) =
                  laver l₀ (K_lo + D - 1) (w_lo + 1) + H - D + j := by omega
              rw [h2]
          -- Step 2: Simultaneous descent on `i = D * r - 1, ..., 1` in `A_{s_small}`
          -- (`D * r = 2 ^ s_small`, `insertion.tex` lines 140–201)
          have h_Fi_per_dvd_H : ∀ i, 1 ≤ i → i < D * r → period l (F i) ∣ H := by
            intro i hi1 hiDr
            rcases hF_bounds i hi1 hiDr with ⟨hFi_gt, hFi_lt⟩
            have hper_le : period l (F i) ≤ 2 ^ l - 1 := by
              have := period_le_sub (by omega : 1 ≤ F i) hFi_lt
              omega
            rcases period_isPow2 l (F i) with ⟨kp, hkp_le, hkp_eq⟩
            have hkp_le_l0 : kp ≤ l₀ := by
              rcases Nat.eq_or_lt_of_le hkp_le with rfl | hlt
              · exfalso; rw [hkp_eq] at hper_le; omega
              · omega
            rw [hkp_eq]
            exact pow2_dvd_pow2 hkp_le_l0
          have h_F_one : F 1 = K + 1 := by
            have h1 : 1 = D * 0 + 1 := by omega
            conv => lhs; rw [h1]
            rw [hF_eval 0 1 hr_pos (Nat.le_refl 1) (by omega)]
            rcases Nat.eq_or_lt_of_le hr_pos with hr1 | hr_gt1
            · have ha_max : a = 2 ^ l - 1 := by
                have hz1 : laver l a 1 = 0 := by rw [hr1]; exact laver_period_zero l a
                rw [laver_one_right] at hz1
                rcases Nat.eq_or_lt_of_le (show a + 1 ≤ 2 ^ l by omega) with heq | hlt
                · omega
                · rw [Nat.mod_eq_of_lt hlt] at hz1; omega
              have hK_eq : K = 2 ^ l - D := by omega
              have hz1 : laver l a 1 = 0 := by rw [hr1]; exact laver_period_zero l a
              rw [hz1, Nat.zero_add,
                Nat.mod_eq_of_lt (by omega : 2 ^ l - D + 1 < 2 ^ l)]
              omega
            · rw [laver_one_right]
              have ha1_lt : a + 1 < 2 ^ l := by
                rcases Nat.eq_or_lt_of_le (show a + 1 ≤ 2 ^ l by omega) with heq | hlt
                · exfalso
                  have hz1 : laver l a 1 = 0 := by rw [laver_one_right, heq, Nat.mod_self]
                  exact laver_ne_zero_lt_period (by decide) hr_gt1 hz1
                · exact hlt
              rw [Nat.mod_eq_of_lt ha1_lt]
              have hsum : a + 1 + 2 ^ l - D + 1 = (K + 1) + 2 ^ l := by omega
              rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : K + 1 < 2 ^ l)]
          let PreservesRow (u : Nat) : Prop :=
            ∀ j : Nat, laver l (F u) (F j) = F (laver s_small u j)
          have h_pres_zero : PreservesRow 0 := by
            intro j
            have hDr_pos : 0 < D * r := Nat.mul_pos (by omega) hr_pos
            rw [hF0, laver_zero_left, laver_zero_left, ← hDr_eq_pow, ← hF_mod_Dr j]
            rcases Nat.eq_zero_or_pos (j % (D * r)) with hz | hpos
            · rw [hF_mod_Dr j, hz, hF0, Nat.zero_mod]
            · have hlt : F (j % (D * r)) < 2 ^ l :=
                (hF_bounds (j % (D * r)) hpos (Nat.mod_lt j hDr_pos)).2
              rw [hF_mod_Dr j, Nat.mod_eq_of_lt hlt]
          have h_succ_to_pres : ∀ i, 1 ≤ i → i < D * r →
              (∀ u, (u = 0 ∨ (i < u ∧ u < D * r)) → PreservesRow u) →
              laver l (F i) (K + 1) = F (i + 1) →
              PreservesRow i := by
            intro i hi1 hiDr h_later h_succ
            have hper_H : period l (F i) ∣ H := h_Fi_per_dvd_H i hi1 hiDr
            have h_eq_Kj : ∀ j, laver l (F i) (F j) = laver l (F i) (laver l K j) := by
              intro j
              rw [laver_mod_period l (F i) (F j), laver_mod_period l (F i) (laver l K j),
                ← Nat.mod_mod_of_dvd (F j) hper_H, ← Nat.mod_mod_of_dvd (laver l K j) hper_H,
                h_proj_H j]
            intro j
            rw [h_eq_Kj j]
            induction j with
            | zero =>
              rw [laver_zero_right, laver_zero_right, laver_zero_right, hF0]
            | succ j ihj =>
              rw [laver_succ_right l K j, laver_left_distrib, ihj, h_succ]
              have hi_lt_pow : i < 2 ^ s_small := by rw [← hDr_eq_pow]; exact hiDr
              have hu_lt : laver s_small i j < D * r := by
                rw [hDr_eq_pow]; exact laver_lt s_small i j
              have hu_or : laver s_small i j = 0 ∨ (i < laver s_small i j ∧ laver s_small i j < D * r) := by
                rcases laver_zero_or_gt hi1 hi_lt_pow j with hz | hgt
                · exact Or.inl hz
                · exact Or.inr ⟨hgt, hu_lt⟩
              have hF_i1_mod : F (i + 1) = F ((i + 1) % 2 ^ s_small) := by
                rw [← hDr_eq_pow]; exact hF_mod_Dr (i + 1)
              rw [hF_i1_mod, h_later (laver s_small i j) hu_or ((i + 1) % 2 ^ s_small),
                ← laver_succ_right_lt hi_lt_pow j]
          -- Simultaneous descending induction on `k` from `0` to `D * r - 1` (`i = D * r - k`)
          have h_descent : ∀ k : Nat, k ≤ D * r - 1 →
              ∀ i, (i = 0 ∨ D * r - k ≤ i) → i < D * r →
                PreservesRow i ∧ (1 ≤ i → laver l (F i) (K + 1) = F (i + 1)) := by
            intro k hk
            induction k with
            | zero =>
              intro i hi _
              have hi0 : i = 0 := by rcases hi with rfl | hge <;> omega
              subst hi0
              exact ⟨h_pres_zero, fun h => by omega⟩
            | succ k ihk =>
              intro i hi hiDr
              rcases hi with rfl | hge
              · exact ⟨h_pres_zero, fun h => by omega⟩
              · rcases Nat.eq_or_lt_of_le (show D * r - 1 - k ≤ i by omega) with hi_eq | hi_gt
                · have hi_eq' : i = D * r - 1 - k := hi_eq.symm
                  subst hi_eq'
                  let i₀ := D * r - 1 - k
                  have hi₀_pos : 1 ≤ i₀ := by omega
                  have h_later : ∀ u, (u = 0 ∨ (i₀ < u ∧ u < D * r)) → PreservesRow u := by
                    intro u hu
                    rcases hu with rfl | ⟨hgt, hlt⟩
                    · exact h_pres_zero
                    · exact (ihk (by omega) u (Or.inr (by omega)) hlt).1
                  -- Prove `laver l (F i₀) (K + 1) = F (i₀ + 1)` in two subcases: `¬ (D ∣ i₀)` vs `D ∣ i₀`
                  have h_ins_succ : laver l (F i₀) (K + 1) = F (i₀ + 1) := by
                    by_cases hD_dvd_i : D ∣ i₀
                    · -- Carry case: `i₀ = D * w` with `1 ≤ w < r` (`insertion.tex` lines 168–199)
                      rcases hD_dvd_i with ⟨w, hw_eq⟩
                      have hw_pos : 1 ≤ w := by
                        rcases Nat.eq_zero_or_pos w with rfl | hp
                        · rw [Nat.mul_zero] at hw_eq; omega
                        · exact hp
                      have hw_lt_r : w < r := by
                        rcases Nat.lt_or_ge w r with h | hge
                        · exact h
                        · have := Nat.mul_le_mul_left D hge; omega
                      have hr_ge2 : 2 ≤ r := by omega
                      -- `C = F (D * w) = laver l a w`
                      have hC_eq : F i₀ = laver l a w := by
                        have hi_block : i₀ = D * (w - 1) + D := by
                          rw [hw_eq]
                          conv => lhs; rw [show w = (w - 1) + 1 by omega, Nat.mul_succ]
                        rw [hi_block, hF_eval (w - 1) D (by omega) (by omega) (Nat.le_refl D)]
                        have hw1 : w - 1 + 1 = w := by omega
                        rw [hw1]
                        have hsum : laver l a w + 2 ^ l - D + D = laver l a w + 2 ^ l := by omega
                        rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (laver_lt l a w)]
                      let C := laver l a w
                      have hC_def : C = laver l a w := rfl
                      rcases hF_bounds i₀ hi₀_pos hiDr with ⟨hFi_gt_K, hFi_lt_2l⟩
                      rw [hC_eq] at hFi_gt_K hFi_lt_2l ⊢
                      have hD_dvd_C : D ∣ C := hD_dvd_la w
                      -- `laver l C (K + 1) % D = 1`, hence `≥ 1`
                      have hCK1_mod_D : laver l C (K + 1) % D = 1 := by
                        rw [laver_proj_le (Nat.le_of_lt ht_lt_l), ← laver_mod_left t C (K + 1),
                          Nat.mod_eq_zero_of_dvd hD_dvd_C, laver_zero_left]
                        rcases hDK with ⟨qK, hqK⟩
                        rw [hqK, Nat.mul_add_mod]
                        exact Nat.mod_eq_of_lt hD_ge2
                      have hCK1_pos : 1 ≤ laver l C (K + 1) := by
                        rcases Nat.eq_zero_or_pos (laver l C (K + 1)) with hz0 | hp0
                        · rw [hz0, Nat.zero_mod] at hCK1_mod_D; omega
                        · exact hp0
                      let K' := laver l C (K + 1) - 1
                      have hK'_def : K' = laver l C (K + 1) - 1 := rfl
                      have hK'_eq_comp : K' = rowComp l C K := by
                        simp only [rowComp]
                        have hlt_CK1 : laver l C (K + 1) < 2 ^ l := laver_lt l C (K + 1)
                        have hsum : laver l C (K + 1) + 2 ^ l - 1 = (laver l C (K + 1) - 1) + 2 ^ l := by
                          omega
                        rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                      have hD_dvd_K' : D ∣ K' := by
                        apply Nat.dvd_of_mod_eq_zero
                        have h1 : laver l C (K + 1) = D * (laver l C (K + 1) / D) + 1 := by
                          have := Nat.div_add_mod (laver l C (K + 1)) D
                          omega
                        have h2 : K' = D * (laver l C (K + 1) / D) := by omega
                        rw [h2, Nat.mul_mod_right]
                      have hC_le_K' : C ≤ K' := by
                        rcases laver_zero_or_gt (by omega : 1 ≤ C) hFi_lt_2l (K + 1) with hz | hgt
                        · omega
                        · omega
                      have hK_lt_K' : K < K' := Nat.lt_of_lt_of_le hFi_gt_K hC_le_K'
                      have hK'_lt_2l : K' < 2 ^ l := by
                        have := laver_lt l C (K + 1); omega
                      have hK'_add_D_le_2l : K' + D ≤ 2 ^ l := by
                        have hDL' : D ∣ 2 ^ l := pow2_dvd_pow2 (Nat.le_of_lt ht_lt_l)
                        rcases hD_dvd_K' with ⟨q1, hq1⟩
                        rcases hDL' with ⟨q2, hq2⟩
                        have hq1_lt : q1 < q2 := by
                          rcases Nat.lt_or_ge q1 q2 with h | hge
                          · exact h
                          · have := Nat.mul_le_mul_left D hge; omega
                        have h1 : D * (q1 + 1) ≤ D * q2 := Nat.mul_le_mul_left D hq1_lt
                        rw [Nat.mul_add, Nat.mul_one, ← hq1, ← hq2] at h1
                        exact h1
                      -- Congruence mod `H` (`lines 176–181`): `(K' + D) % H = laver l a (w + 1) % H`
                      have hK'D_mod_H : (K' + D) % H = laver l a (w + 1) % H := by
                        have h1 : F (i₀ + 1) % H = (K' + 1) % H := by
                          rw [h_proj_H (i₀ + 1), laver_succ_right l K i₀,
                            laver_proj_succ l₀ (laver l K i₀) (K + 1),
                            ← laver_mod_left l₀ (laver l K i₀) (K + 1)]
                          have hCi_H : (laver l K i₀) % H = C % H := by
                            rw [← h_proj_H i₀, hC_eq]
                          rw [hCi_H, laver_mod_left l₀ C (K + 1), ← laver_proj_succ l₀ C (K + 1)]
                          have hCK1_eq : laver l C (K + 1) = K' + 1 := by omega
                          rw [hCK1_eq]
                        have h2 : F (i₀ + 1) % H = (laver l a (w + 1) + H - D + 1) % H := by
                          have hi1_eq : i₀ + 1 = D * w + 1 := by rw [hw_eq]
                          rw [hi1_eq, hF_eval w 1 hw_lt_r (Nat.le_refl 1) (by omega)]
                          rw [Nat.mod_mod_of_dvd _ ⟨2, by rw [h2l_eq_2H, Nat.mul_comm]⟩]
                          have hD_le_H : D ≤ H := pow2_mono ht_le_l0
                          have hsplit : laver l a (w + 1) + 2 ^ l - D + 1 =
                              H * 1 + (laver l a (w + 1) + H - D + 1) := by omega
                          rw [hsplit, Nat.mul_add_mod]
                        -- Add `D - 1` modulo `H` to `(K' + 1) % H = (laver l a (w + 1) + H - D + 1) % H`
                        have hD_le_H : D ≤ H := pow2_mono ht_le_l0
                        have h_add := congrArg (fun x => (x + (D - 1)) % H) (h1.symm.trans h2)
                        simp only [Nat.mod_add_mod] at h_add
                        have hlhs : K' + 1 + (D - 1) = K' + D := by omega
                        have hrhs : laver l a (w + 1) + H - D + 1 + (D - 1) =
                            H * 1 + laver l a (w + 1) := by omega
                        rw [hlhs, hrhs, Nat.mul_add_mod] at h_add
                        exact h_add
                      -- Period bound `period l (K' + D - 1) ≤ r` (`lines 183–190`)
                      let a' := K' + D - 1
                      have ha'_def : a' = K' + D - 1 := rfl
                      have ha'_def2 : a' = K' + 2 ^ t - 1 := rfl
                      have hper_a'_le_r : period l a' ≤ r := by
                        rcases Nat.eq_or_lt_of_le (show w + 1 ≤ r by omega) with hw_end | hw1_lt_r
                        · -- `w + 1 = r`: `laver l a (w + 1) = 0`, so `(K' + D) % H = 0`, `K' + D ∈ {H, 2H}`
                          have hmod0 : (K' + D) % H = 0 := by
                            rw [hK'D_mod_H, hw_end, laver_period_zero, Nat.zero_mod]
                          rcases Nat.dvd_of_mod_eq_zero hmod0 with ⟨qm, hqm⟩
                          have hqm_pos : 1 ≤ qm := by
                            rcases Nat.eq_zero_or_pos qm with rfl | hp
                            · rw [Nat.mul_zero] at hqm; omega
                            · exact hp
                          have hqm_le2 : qm ≤ 2 := by
                            rcases Nat.lt_or_ge 2 qm with hgt | hle
                            · exfalso
                              have : H * 3 ≤ H * qm := Nat.mul_le_mul_left H hgt
                              omega
                            · exact hle
                          rcases Nat.eq_or_lt_of_le hqm_pos with hq1 | hq_gt1
                          · -- `K' + D = H`, `a' = H - 1`: `period l₀ (H - 1) = 1`, `period l (H - 1) ≤ 2 ≤ r`
                            have hKD_eq : K' + D = H := by rw [← hq1, Nat.mul_one] at hqm; exact hqm
                            have ha'_eq : a' = H - 1 := by omega
                            have hp_lo : period l₀ a' = 1 := by
                              apply Nat.le_antisymm _ (period_pos l₀ a')
                              apply period_le_of_zero (Nat.le_refl 1)
                              rw [ha'_eq, laver_all_ones_zero]
                            (have hlift := period_lift_succ l₀ a'; change period l a' = period l₀ a' ∨ period l a' = 2 * period l₀ a' at hlift; rcases hlift with hs | hd <;> omega)
                          · -- `K' + D = 2 * H = 2 ^ l`, `a' = 2 ^ l - 1`: `period l a' = 1 ≤ r`
                            have hq2 : qm = 2 := by omega
                            have hKD_eq : K' + D = 2 ^ l := by
                              rw [hq2] at hqm; omega
                            have ha'_eq : a' = 2 ^ l - 1 := by omega
                            have hp1 : period l a' ≤ 1 := by
                              apply period_le_of_zero (Nat.le_refl 1)
                              rw [ha'_eq, laver_all_ones_zero]
                            omega
                        · -- `1 ≤ w < r - 1`: subalgebra generated by `y = laver l a (w + 1)` avoids `a + 1`!
                          let y := laver l a (w + 1)
                          have hy_gt_a1 : a + 1 < y := by
                            have hl1 : laver l a 1 = a + 1 := by
                              rw [laver_one_right]
                              have hlt : a + 1 < 2 ^ l := by
                                rcases hla_bounds 1 (by decide) hr_ge2 with ⟨_, hhi⟩
                                omega
                              exact Nat.mod_eq_of_lt hlt
                            rw [← hl1]
                            exact laver_strictMono_before_period (by omega) ha_lt_2l
                              (by decide) (by omega) hw1_lt_r
                          -- Cyclic powers `cycPow (laver l) 0 y` in `A_l`
                          -- Wait: `laver l 0 x = x % 2^l = x` on `Fin_2l := {x : Nat // x < 2^l}`!
                          -- Work on the subtype `A_l_Elem := {x : Nat // x < 2^l}` so `I * x = x` holds literally!
                          let Elem := { x : Nat // x < 2 ^ l }
                          let opE : Elem → Elem → Elem := fun u v => ⟨laver l u.val v.val, laver_lt l _ _⟩
                          let IE : Elem := ⟨0, pow2_pos l⟩
                          let yE : Elem := ⟨y, laver_lt l a (w + 1)⟩
                          have hIl : ∀ u : Elem, opE IE u = u := by
                            intro ⟨u, hu⟩
                            apply Subtype.ext
                            change laver l 0 u = u
                            rw [laver_zero_left, Nat.mod_eq_of_lt hu]
                          have hIr : ∀ u : Elem, opE u IE = IE := by
                            intro ⟨u, _⟩
                            apply Subtype.ext
                            exact laver_zero_right l u
                          have hLD : ∀ u v z : Elem, opE u (opE v z) = opE (opE u v) (opE u z) := by
                            intro u v z
                            apply Subtype.ext
                            exact laver_left_distrib l u.val v.val z.val
                          -- Cyclic powers of `yE` are `(cycPow opE IE yE k).val = laver l y_pred k` where `y_pred = y - 1`!
                          have hy_pos : 1 ≤ y := by omega
                          let y_pred := y - 1
                          have hy_pred_lt : y_pred < 2 ^ l := by have := laver_lt l a (w + 1); omega
                          have hcyc_eq : ∀ m, (cycPow opE IE yE m).val = laver l y_pred m := by
                            intro m
                            induction m with
                            | zero =>
                              rw [laver_zero_right]; rfl
                            | succ m ihm =>
                              change laver l (cycPow opE IE yE m).val y = laver l y_pred (m + 1)
                              rw [ihm, laver_succ_right]
                              have : y_pred + 1 = y := by omega
                              rw [this]
                          let t₀ := period l y_pred
                          have ht₀_pos : 1 ≤ t₀ := period_pos l y_pred
                          have ht₀_hit : cycPow opE IE yE t₀ = IE := by
                            apply Subtype.ext
                            change (cycPow opE IE yE t₀).val = 0
                            rw [hcyc_eq, laver_period_zero]
                          have ht₀_first : ∀ m, 1 ≤ m → m < t₀ → cycPow opE IE yE m ≠ IE := by
                            intro m hm1 hmt hbad
                            have hval0 : (cycPow opE IE yE m).val = 0 := congrArg Subtype.val hbad
                            rw [hcyc_eq] at hval0
                            exact laver_ne_zero_lt_period hm1 hmt hval0
                          have ht₀_pow2 : isPow2 t₀ := period_isPow2 l y_pred |> fun ⟨kt, _, hkt⟩ => ⟨kt, hkt⟩
                          have ht₀_inj : ∀ m₁ m₂, m₁ < t₀ → m₂ < t₀ →
                              laver l y_pred m₁ = laver l y_pred m₂ → m₁ = m₂ := by
                            intro m₁ m₂ hm₁ hm₂ heq
                            rcases lemma_3_1_monogenic opE IE yE hIl hIr hLD ht₀_pos ht₀_hit ht₀_first
                              with ⟨st, hst, hinj_E, _⟩
                            rw [hst] at hm₁ hm₂
                            apply hinj_E m₁ m₂ hm₁ hm₂
                            apply Subtype.ext
                            rw [hcyc_eq, hcyc_eq, heq]
                          -- Every `laver l y_pred m` lies in `{laver l a c | c < r}` AND avoids `a + 1`!
                          have h_in_img : ∀ m,
                              (∃ c, c < r ∧ laver l y_pred m = laver l a c) ∧
                              (laver l y_pred m = 0 ∨ a + 1 < laver l y_pred m) := by
                            intro m
                            induction m with
                            | zero =>
                              rw [laver_zero_right]
                              exact ⟨⟨0, hr_pos, (laver_zero_right l a).symm⟩, Or.inl rfl⟩
                            | succ m ihm =>
                              rcases ihm with ⟨⟨c, _, hcm⟩, hor_m⟩
                              have hstep : laver l y_pred (m + 1) = laver l (laver l y_pred m) y := by
                                rw [laver_succ_right, show y_pred + 1 = y by omega]
                              refine ⟨?_, ?_⟩
                              · let c' := (laver l c (w + 1)) % r
                                refine ⟨c', Nat.mod_lt _ hr_pos, ?_⟩
                                rw [hstep, hcm, ← laver_left_distrib l a c (w + 1),
                                  laver_mod_period l a (laver l c (w + 1))]
                              · rw [hstep]
                                rcases hor_m with hz | hgt
                                · rw [hz, laver_zero_left, Nat.mod_eq_of_lt (laver_lt l a (w + 1))]
                                  exact Or.inr hy_gt_a1
                                · rcases laver_zero_or_gt (by omega) (laver_lt l y_pred m) y with hz' | hgt'
                                  · exact Or.inl hz'
                                  · exact Or.inr (Nat.lt_trans hgt hgt')
                          -- Construct injection `{0, ..., t₀ - 1} → {0, ..., r - 2}` (`size r - 1`)
                          let idxMap : Nat → Nat := fun m =>
                            let c := findBelow r (fun c => laver l a c = laver l y_pred m)
                            if c = 0 then 0 else c - 1
                          have hfind_spec : ∀ m,
                              findBelow r (fun c => laver l a c = laver l y_pred m) < r ∧
                              laver l a (findBelow r (fun c => laver l a c = laver l y_pred m)) =
                                laver l y_pred m := by
                            intro m
                            rcases (h_in_img m).1 with ⟨c, hcr, hcm⟩
                            have hle := findBelow_lt_of_exists (P := fun c => laver l a c = laver l y_pred m) hcr hcm.symm
                            have hlt : findBelow r (fun c => laver l a c = laver l y_pred m) < r :=
                              Nat.lt_of_le_of_lt hle hcr
                            exact ⟨hlt, findBelow_spec hlt⟩
                          have hfind_ne1 : ∀ m,
                              findBelow r (fun c => laver l a c = laver l y_pred m) ≠ 1 := by
                            intro m h1
                            have heq := (hfind_spec m).2
                            rw [h1] at heq
                            have hla1 : laver l a 1 = a + 1 := by
                              rw [laver_one_right]
                              rcases hla_bounds 1 (by decide) hr_ge2 with ⟨_, hhi⟩
                              exact Nat.mod_eq_of_lt (by omega)
                            rw [hla1] at heq
                            rcases (h_in_img m).2 with hz | hgt <;> omega
                          have hidx_lt : ∀ m, m < t₀ → idxMap m < r - 1 := by
                            intro m _
                            have hlt_r := (hfind_spec m).1
                            have hne1 := hfind_ne1 m
                            dsimp only [idxMap]
                            split <;> omega
                          have hidx_inj : ∀ m₁ m₂, m₁ < m₂ → m₂ < t₀ → idxMap m₁ ≠ idxMap m₂ := by
                            intro m₁ m₂ hm12 hm₂ heq_idx
                            let c₁ := findBelow r (fun c => laver l a c = laver l y_pred m₁)
                            let c₂ := findBelow r (fun c => laver l a c = laver l y_pred m₂)
                            have hne1_1 : c₁ ≠ 1 := hfind_ne1 m₁
                            have hne1_2 : c₂ ≠ 1 := hfind_ne1 m₂
                            have hc_eq : c₁ = c₂ := by
                              change (if c₁ = 0 then 0 else c₁ - 1) =
                                (if c₂ = 0 then 0 else c₂ - 1) at heq_idx
                              by_cases h1 : c₁ = 0 <;> by_cases h2 : c₂ = 0
                              · omega
                              · simp only [h1, h2, ↓reduceIte] at heq_idx; omega
                              · simp only [h1, h2, ↓reduceIte] at heq_idx; omega
                              · simp only [h1, h2, ↓reduceIte] at heq_idx; omega
                            have hl_eq : laver l y_pred m₁ = laver l y_pred m₂ := by
                              have hf1 : laver l a c₁ = laver l y_pred m₁ := (hfind_spec m₁).2
                              have hf2 : laver l a c₂ = laver l y_pred m₂ := (hfind_spec m₂).2
                              rw [← hf1, ← hf2, hc_eq]
                            have hm_eq := ht₀_inj m₁ m₂ (Nat.lt_trans hm12 hm₂) hm₂ hl_eq
                            omega
                          have ht₀_le_rm1 : t₀ ≤ r - 1 :=
                            pigeonhole_nat (r - 1) t₀ idxMap hidx_lt hidx_inj
                          have ht₀_lt_r : t₀ < r := by omega
                          have h2t₀_le_r : 2 * t₀ ≤ r := by
                            rcases ht₀_pow2 with ⟨kt, hkt⟩
                            rw [hkt, hr_pow]
                            apply pow2_lt_pow2_le_half
                            rw [← hkt, ← hr_pow]
                            exact ht₀_lt_r
                          -- Project row `y_pred` to `A_{l₀}`: `(a' + 1) % H = (K' + D) % H = y % H = (y_pred + 1) % H`,
                          -- so in `A_{l₀}` row `a'` and row `y_pred` have identical successor `1`-column and hence are the SAME row mod `H`!
                          have ha'_mod_H_eq : laver l₀ a' 1 = laver l₀ y_pred 1 := by
                            rw [laver_one_right, laver_one_right]
                            have h1 : a' + 1 = K' + D := by omega
                            have h2 : y_pred + 1 = y := by omega
                            rw [h1, h2]
                            exact hK'D_mod_H
                          have ha'_eq_ypred_H : a' % H = y_pred % H :=
                            eq_of_laver_one_eq (Nat.mod_lt a' (pow2_pos l₀))
                              (Nat.mod_lt y_pred (pow2_pos l₀))
                              (by rw [laver_mod_left, laver_mod_left]; exact ha'_mod_H_eq)
                          have hper_l0_a' : period l₀ a' ≤ t₀ := by
                            rw [← period_mod_left l₀ a', ha'_eq_ypred_H, period_mod_left]
                            apply period_le_of_zero ht₀_pos
                            rw [← laver_proj_succ l₀ y_pred t₀, laver_period_zero, Nat.zero_mod]
                          (have hlift := period_lift_succ l₀ a'; change period l a' = period l₀ a' ∨ period l a' = 2 * period l₀ a' at hlift; rcases hlift with hs | hd <;> omega)
                      have hper_a'_le_2N : period l (K' + 2 ^ t - 1) ≤ 2 ^ N :=
                        Nat.le_trans hper_a'_le_r hr_le'
                      have hK'_res := ihK N t K' (by omega) hN hNt htl hD_dvd_K' hK'_lt_2l hper_a'_le_2N
                      have hK'D_eq : laver l K' D = (K' + D) % 2 ^ l := hK'_res.2.1
                      -- `K'*D = C*(K*D) = C*(K+D) = a*(w+1)` (`insertion.tex` line 195)
                      have hCKD : laver l K' D = laver l a (w + 1) := by
                        rw [hK'_eq_comp, laver_rowComp]
                        -- Use `(laver l K D) % H = F D % H = (K + D) % H` and `period l C ∣ H`
                        have hFD : F D = K + D := by
                          have hD_eq : D = D * 0 + D := by omega
                          conv => lhs; rw [hD_eq]
                          rw [hF_eval 0 D hr_pos (by omega) (Nat.le_refl D)]
                          have hla1 : laver l a 1 = K + D := by
                            rw [laver_one_right]
                            rcases hla_bounds 1 (by decide) hr_ge2 with ⟨_, hhi⟩
                            have : a + 1 = K + D := by omega
                            rw [this]
                            exact Nat.mod_eq_of_lt (by omega)
                          rw [hla1]
                          have hsum : K + D + 2 ^ l - D + D = (K + D) + 2 ^ l := by omega
                          have hKD_lt : K + D < 2 ^ l := by
                            rcases hla_bounds 1 (by decide) hr_ge2 with ⟨hlo, hhi⟩
                            omega
                          rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hKD_lt]
                        have hperC_H : period l C ∣ H := by
                          rw [hC_def, ← hC_eq]
                          exact h_Fi_per_dvd_H i₀ hi₀_pos hiDr
                        have hC_KD : laver l C (laver l K D) = laver l C (K + D) := by
                          rw [laver_mod_period l C (laver l K D), laver_mod_period l C (K + D),
                            ← Nat.mod_mod_of_dvd (laver l K D) hperC_H,
                            ← Nat.mod_mod_of_dvd (K + D) hperC_H,
                            ← h_proj_H D, hFD]
                        rw [hC_KD]
                        have hKD_a1 : K + D = a + 1 := by omega
                        rw [hKD_a1]
                        exact (laver_succ_right l a w).symm
                      have hKD_mod_eq : (K' + D) % 2 ^ l = laver l a (w + 1) :=
                        hK'D_eq.symm.trans hCKD
                      -- Conclude `F (i₀ + 1) = K' + 1 = laver l C (K + 1)`
                      have hi1_eq : i₀ + 1 = D * w + 1 := by rw [hw_eq]
                      rw [hi1_eq, hF_eval w 1 hw_lt_r (Nat.le_refl 1) (by omega), ← hKD_mod_eq]
                      rcases Nat.eq_or_lt_of_le hK'_add_D_le_2l with hKD_2l | hKD_lt
                      · rw [hKD_2l, Nat.mod_self, Nat.zero_add,
                          Nat.mod_eq_of_lt (by omega : 2 ^ l - D + 1 < 2 ^ l)]
                        rw [← hC_def]
                        omega
                      · rw [Nat.mod_eq_of_lt hKD_lt]
                        have hsum : K' + D + 2 ^ l - D + 1 = (K' + 1) + 2 ^ l := by omega
                        rw [hsum, Nat.add_mod_right,
                          Nat.mod_eq_of_lt (by omega : K' + 1 < 2 ^ l)]
                        rw [← hC_def]
                        omega
                    · -- Within-block case: `¬ (D ∣ i₀)` (`insertion.tex` lines 159–166)
                      let w := (i₀ - 1) / D
                      let j := ((i₀ - 1) % D) + 1
                      have hj_pos : 1 ≤ j := by change 1 ≤ _ + 1; omega
                      have hi₀_eq : D * w + j = i₀ := by
                        have hdiv_i : D * w + ((i₀ - 1) % D) = i₀ - 1 := Nat.div_add_mod (i₀ - 1) D
                        have hj_def : j = ((i₀ - 1) % D) + 1 := rfl
                        omega
                      have hj_le : j ≤ D := by have := Nat.mod_lt (i₀ - 1) (by omega : 0 < D); omega
                      have hj_lt_D : j < D := by
                        rcases Nat.eq_or_lt_of_le hj_le with hjeq | hjlt
                        · exfalso
                          apply hD_dvd_i
                          refine ⟨w + 1, ?_⟩
                          rw [Nat.mul_add, Nat.mul_one, ← hi₀_eq, hjeq]
                        · exact hjlt
                      have hw_lt_r : w < r := by
                        rcases Nat.lt_or_ge w r with h | hge
                        · exact h
                        · have := Nat.mul_le_mul_left D hge; omega
                      -- Show `F (i₀ + 1) = (F i₀ + 1) % 2^l`
                      have hF_succ_one : F (i₀ + 1) = (F i₀ + 1) % 2 ^ l := by
                        rw [← hi₀_eq, hF_eval w j hw_lt_r hj_pos hj_le,
                          show D * w + j + 1 = D * w + (j + 1) by omega,
                          hF_eval w (j + 1) hw_lt_r (by omega) hj_lt_D,
                          Nat.mod_add_mod, ← Nat.add_assoc]
                      -- Track `laver l (F i₀) c = F (laver s_small i₀ c)` by induction on `c`
                      have hi₀_lt_pow : i₀ < 2 ^ s_small := by rw [← hDr_eq_pow]; exact hiDr
                      have h_track_c : ∀ c : Nat, laver l (F i₀) c = F (laver s_small i₀ c) := by
                        intro c
                        induction c with
                        | zero => rw [laver_zero_right, laver_zero_right, hF0]
                        | succ c ihc =>
                          rcases hF_bounds i₀ hi₀_pos hiDr with ⟨_, hFi_lt⟩
                          rw [laver_succ_right_lt hFi_lt c, ihc, ← hF_succ_one]
                          have hF_mod_s : F (i₀ + 1) = F ((i₀ + 1) % 2 ^ s_small) := by
                            rw [← hDr_eq_pow]; exact hF_mod_Dr (i₀ + 1)
                          rw [hF_mod_s]
                          have hu_lt : laver s_small i₀ c < D * r := by
                            rw [hDr_eq_pow]; exact laver_lt s_small i₀ c
                          have hu_or : laver s_small i₀ c = 0 ∨
                              (i₀ < laver s_small i₀ c ∧ laver s_small i₀ c < D * r) := by
                            rcases laver_zero_or_gt hi₀_pos hi₀_lt_pow c with hz | hgt
                            · exact Or.inl hz
                            · exact Or.inr ⟨hgt, hu_lt⟩
                          rw [h_later (laver s_small i₀ c) hu_or ((i₀ + 1) % 2 ^ s_small),
                            ← laver_succ_right_lt hi₀_lt_pow c]
                      -- Hence `laver l (F i₀) D = F (laver s_small i₀ D) = 0` by `Lemma 10.1` in `A_{s_small}`!
                      have h_small_D0 : laver s_small i₀ D = 0 := by
                        have hJs : s_small ≤ J s_small i₀ t := by
                          have hw_b := lemma_10_1_shift_weak hN hNt ht_pos
                            (show t ≤ s_small by omega) hD_dvd_i
                          have hmin_eq : min s_small (t + N) = s_small := by omega
                          rw [hmin_eq] at hw_b
                          exact hw_b
                        have hdvd_pow : 2 ^ s_small ∣ laver s_small i₀ D :=
                          (pow2_dvd_iff_le_vTrunc s_small (laver s_small i₀ D) s_small
                            (Nat.le_refl _)).mpr hJs
                        have hlt_s := laver_lt s_small i₀ D
                        rcases hdvd_pow with ⟨q, hq⟩
                        rcases q with _ | q'
                        · rw [Nat.mul_zero] at hq; exact hq
                        · exfalso
                          have : 2 ^ s_small * 1 ≤ 2 ^ s_small * (q' + 1) :=
                            Nat.mul_le_mul_left (2 ^ s_small) (by omega)
                          omega
                      have hFi_D0 : laver l (F i₀) D = 0 := by
                        rw [h_track_c D, h_small_D0, hF0]
                      have hper_dvd_D : period l (F i₀) ∣ D :=
                        (laver_eq_zero_iff_period_dvd l (F i₀) D).mp hFi_D0
                      have hper_dvd_K : period l (F i₀) ∣ K :=
                        Nat.dvd_trans hper_dvd_D hDK
                      rw [laver_mod_period l (F i₀) (K + 1)]
                      have hmod1 : (K + 1) % period l (F i₀) = 1 % period l (F i₀) := by
                        rcases hper_dvd_K with ⟨q, hq⟩
                        rw [hq, Nat.mul_add_mod]
                      rw [hmod1, ← laver_mod_period l (F i₀) 1, laver_one_right, hF_succ_one]
                  exact ⟨h_succ_to_pres i₀ hi₀_pos hiDr h_later h_ins_succ, fun _ => h_ins_succ⟩
                · exact ihk (by omega) i (Or.inr (by omega)) hiDr
          -- Step 3: Conclude `laver l K m = F m` for all `m : Nat`
          have h_ins_all : ∀ i, 1 ≤ i → i < D * r → laver l (F i) (K + 1) = F (i + 1) := by
            intro i hi1 hiDr
            exact (h_descent (D * r - 1) (Nat.le_refl _) i (Or.inr (by omega)) hiDr).2 hi1
          have h_K_eq_F : ∀ m : Nat, laver l K m = F m := by
            intro m
            induction m with
            | zero => rw [laver_zero_right, hF0]
            | succ m ihm =>
              rw [laver_succ_right l K m, ihm]
              let i := m % (D * r)
              have hi_def : m % (D * r) = i := rfl
              have hi_lt : i < D * r := Nat.mod_lt m (Nat.mul_pos (by omega) hr_pos)
              rw [hF_mod_Dr m, hi_def]
              rcases Nat.eq_zero_or_pos i with hi0 | hi_pos
              · rw [hi0, hF0, laver_zero_left]
                have hK1_lt : K + 1 < 2 ^ l := by omega
                rw [Nat.mod_eq_of_lt hK1_lt, ← h_F_one, hF_mod_Dr (m + 1)]
                have hm1_mod : (m + 1) % (D * r) = 1 % (D * r) := by
                  have hm_div : m = (D * r) * (m / (D * r)) + i := (Nat.div_add_mod m (D * r)).symm
                  rw [hi0, Nat.add_zero] at hm_div
                  conv => lhs; arg 1; arg 1; rw [hm_div]
                  rw [Nat.mul_add_mod]
                have hDr_ge2 : 2 ≤ D * r := by
                  have : D * 1 ≤ D * r := Nat.mul_le_mul_left D hr_pos
                  omega
                rw [hm1_mod, Nat.mod_eq_of_lt hDr_ge2]
              · rw [h_ins_all i hi_pos hi_lt]
                -- `F (i + 1) = F (m + 1)` since `i = m % (D * r)`
                rw [hF_mod_Dr (i + 1), hF_mod_Dr (m + 1), Nat.mod_add_mod]
          -- Assemble the three conclusions
          refine ⟨?_, ?_, ?_⟩
          · intro w j hw hj1 hjD
            rw [h_K_eq_F (D * w + j)]
            exact hF_eval w j hw hj1 hjD
          · change laver l K D = (K + D) % 2 ^ l
            rw [h_K_eq_F D]
            have hD_eq : D = D * 0 + D := by omega
            conv => lhs; rw [hD_eq]
            rw [hF_eval 0 D hr_pos (by omega) (Nat.le_refl D)]
            rcases Nat.eq_or_lt_of_le hr_pos with hr1 | hr_gt1
            · have hz1 : laver l a 1 = 0 := by rw [hr1]; exact laver_period_zero l a
              rw [hz1, Nat.zero_add]
              have ha_max : a = 2 ^ l - 1 := by
                rw [laver_one_right] at hz1
                rcases Nat.eq_or_lt_of_le (show a + 1 ≤ 2 ^ l by omega) with heq | hlt
                · omega
                · rw [Nat.mod_eq_of_lt hlt] at hz1; omega
              have hKD : K + D = 2 ^ l := by omega
              rw [hKD, show 2 ^ l - D + D = 2 ^ l by omega]
            · rw [laver_one_right]
              rcases hla_bounds 1 (by decide) hr_gt1 with ⟨_, hhi⟩
              have hl1_eq : laver l a 1 = K + D := by
                rw [laver_one_right]
                have ha1_eq : a + 1 = K + D := by omega
                rw [ha1_eq]
                rcases Nat.eq_or_lt_of_le hK_le_2l_sub_D with heq | hlt
                · exfalso
                  have hz1 : laver l a 1 = 0 := by rw [laver_one_right, ha1_eq, heq, Nat.mod_self]
                  exact laver_ne_zero_lt_period (by decide) hr_gt1 hz1
                · exact Nat.mod_eq_of_lt hlt
              have ha1_eq : a + 1 = K + D := by omega
              have hKD_lt : K + D < 2 ^ l := by rw [← hl1_eq]; omega
              rw [ha1_eq]
              conv => lhs; arg 1; arg 1; arg 1; arg 1; rw [Nat.mod_eq_of_lt hKD_lt]
              have hsum : K + D + 2 ^ l - D + D = (K + D) + 2 ^ l := by omega
              rw [hsum, Nat.add_mod_right]
          · have hz_Dr : laver l K (D * r) = 0 := by
              rw [h_K_eq_F (D * r), ← Nat.zero_add (D * r), hF_per 0, hF0]
            have hle_Dr : period l K ≤ D * r :=
              period_le_of_zero (Nat.mul_pos (by omega) hr_pos) hz_Dr
            rcases Nat.eq_or_lt_of_le hle_Dr with heq | hlt
            · exact heq
            · exfalso
              have hz_p := laver_period_zero l K
              rw [h_K_eq_F] at hz_p
              rcases hF_bounds (period l K) (period_pos l K) hlt with ⟨hgt, _⟩
              omega

/-- `Lemma 10.2` (`lemma_10_2_insert`, `insertion.tex` lines 103–112):
    Low-bit insertion formula for arbitrary `K` divisible by `D = 2^t` (`0 ≤ t ≤ l`, `isPow2 N`,
    `N ∣ t`, `r = period l (K + D - 1) ≤ 2^N`). -/
theorem lemma_10_2_insert {l N t K : Nat}
    (hN : isPow2 N) (hNt : N ∣ t) (htl : t ≤ l)
    (hDK : 2 ^ t ∣ K)
    (hr_le : period l (K + 2 ^ t - 1) ≤ 2 ^ N) :
    (∀ w j, w < period l (K + 2 ^ t - 1) → 1 ≤ j → j ≤ 2 ^ t →
      laver l K (2 ^ t * w + j) =
        (laver l (K + 2 ^ t - 1) (w + 1) + 2 ^ l - 2 ^ t + j) % 2 ^ l) ∧
    laver l K (2 ^ t) = (K + 2 ^ t) % 2 ^ l ∧
    period l K = 2 ^ t * period l (K + 2 ^ t - 1) := by
  let K' := K % 2 ^ l
  have hDK' : 2 ^ t ∣ K' := (mod_pow2_dvd_iff htl).mpr hDK
  have hK'_lt : K' < 2 ^ l := Nat.mod_lt K (pow2_pos l)
  -- `K' + 2^t - 1 ≡ K + 2^t - 1 (mod 2^l)` because `2^t ∣ K`, `2^t ∣ 2^l`, and `K' + 2^t ≤ 2^l`
  have ha'_mod : (K' + 2 ^ t - 1) % 2 ^ l = (K + 2 ^ t - 1) % 2 ^ l := by
    rcases hDK' with ⟨q1, hq1⟩
    rcases pow2_dvd_pow2 htl with ⟨q2, hq2⟩
    have hq1_lt : q1 < q2 := by
      rcases Nat.lt_or_ge q1 q2 with h | hge
      · exact h
      · have := Nat.mul_le_mul_left (2 ^ t) hge; omega
    have hle : K' + 2 ^ t ≤ 2 ^ l := by
      have h1 : 2 ^ t * (q1 + 1) ≤ 2 ^ t * q2 := Nat.mul_le_mul_left (2 ^ t) hq1_lt
      rw [Nat.mul_add, Nat.mul_one, ← hq1, ← hq2] at h1
      exact h1
    have hdiv : K = 2 ^ l * (K / 2 ^ l) + K' := (Nat.div_add_mod K (2 ^ l)).symm
    have hpos : 1 ≤ 2 ^ t := pow2_pos t
    have hsum : K + 2 ^ t - 1 = 2 ^ l * (K / 2 ^ l) + (K' + 2 ^ t - 1) := by omega
    rw [hsum, Nat.mul_add_mod]
  have hper_eq : period l (K' + 2 ^ t - 1) = period l (K + 2 ^ t - 1) := by
    rw [← period_mod_left l (K' + 2 ^ t - 1), ha'_mod, period_mod_left]
  have hla_eq : ∀ c, laver l (K' + 2 ^ t - 1) c = laver l (K + 2 ^ t - 1) c := by
    intro c
    rw [← laver_mod_left l (K' + 2 ^ t - 1) c, ha'_mod, laver_mod_left]
  have hr'_le : period l (K' + 2 ^ t - 1) ≤ 2 ^ N := by rw [hper_eq]; exact hr_le
  rcases lemma_10_2_insert_lt l N t K' hN hNt htl hDK' hK'_lt hr'_le with ⟨h1, h2, h3⟩
  refine ⟨?_, ?_, ?_⟩
  · intro w j hw hj1 hjD
    rw [← laver_mod_left l K, ← hla_eq (w + 1)]
    rw [← hper_eq] at hw
    exact h1 w j hw hj1 hjD
  · rw [← laver_mod_left l K, h2, Nat.mod_add_mod]
  · rw [← period_mod_left l K, h3, hper_eq]

/-! ### 4. `Corollary 10.3` (`corollary_10_3_secondbit`, `insertion.tex` lines 204–228) -/

/-- Second zero-bit position of `a` below `l`, or `l` if `a` has fewer than two zero bits below `l`. -/
def secondZeroBit (l a : Nat) : Nat :=
  let h := vTrunc l (a + 1)
  findBelow l (fun q => h < q ∧ bitAt a q = 0)

private theorem low_bits_all_ones_iff (a k : Nat) :
    (∀ j, j < k → bitAt a j = 1) ↔ a % 2 ^ k = 2 ^ k - 1 := by
  induction k with
  | zero =>
    simp [Nat.mod_one]
  | succ k ih =>
    rw [mod_pow2_succ_eq a k]
    have hrem_lt : a % 2 ^ k < 2 ^ k := Nat.mod_lt a (pow2_pos k)
    have hb_lt : bitAt a k < 2 := bitAt_lt_two a k
    have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
    constructor
    · intro hall
      have h1 : a % 2 ^ k = 2 ^ k - 1 := ih.mp (fun j hj => hall j (Nat.lt_succ_of_lt hj))
      have h2 : bitAt a k = 1 := hall k (Nat.lt_succ_self k)
      rw [h1, h2, Nat.mul_one]
      omega
    · intro hsum
      have hbk1 : bitAt a k = 1 := by
        rcases Nat.eq_zero_or_pos (bitAt a k) with hz | hpos
        · rw [hz, Nat.mul_zero, Nat.add_zero] at hsum; omega
        · omega
      have hrem_eq : a % 2 ^ k = 2 ^ k - 1 := by
        rw [hbk1, Nat.mul_one] at hsum; omega
      intro j hj
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | hlt
      · exact hbk1
      · exact ih.mpr hrem_eq j hlt

private theorem mod_eq_of_first_two_zero_bits {a h q : Nat}
    (hhq : h < q)
    (hlow : ∀ j, j < h → bitAt a j = 1)
    (hbh : bitAt a h = 0)
    (hmid : ∀ j, h < j → j < q → bitAt a j = 1)
    (hbq : bitAt a q = 0) :
    a % 2 ^ (q + 1) = 2 ^ q - 1 - 2 ^ h := by
  have h_upto_q : ∀ m, h < m → m ≤ q →
      (∀ j, h < j → j < m → bitAt a j = 1) →
      a % 2 ^ m = 2 ^ m - 1 - 2 ^ h := by
    intro m hhm hmq hmid_m
    induction m with
    | zero => omega
    | succ m ihm =>
      rw [mod_pow2_succ_eq a m]
      rcases Nat.eq_or_lt_of_le (show h ≤ m by omega) with rfl | hgt
      · rw [hbh, Nat.mul_zero, Nat.add_zero, (low_bits_all_ones_iff a h).mp hlow, Nat.pow_succ]
        have := pow2_pos h
        omega
      · have hprev := ihm hgt (by omega) (fun j h1 h2 => hmid_m j h1 (Nat.lt_succ_of_lt h2))
        have hbm1 : bitAt a m = 1 := hmid_m m hgt (Nat.lt_succ_self m)
        rw [hprev, hbm1, Nat.mul_one, Nat.pow_succ]
        have := pow2_strictMono hgt
        omega
  rw [mod_pow2_succ_eq a q, hbq, Nat.mul_zero, Nat.add_zero]
  exact h_upto_q q hhq (Nat.le_refl q) hmid

/-- `Corollary 10.3` Part 1 (`insertion.tex` lines 205–206, 215–221):
    `J_l(a, 1)` is the second zero bit of `a`, or `l` if `a` has fewer than two zero bits below `l`. -/
theorem corollary_10_3_secondbit_char (l a : Nat) :
    J l a 1 = secondZeroBit l a := by
  let h := vTrunc l (a + 1)
  have hJ0 : J l a 0 = h := J_zero_eq_vTrunc_succ l a
  rcases Nat.lt_or_ge h l with hhl | hge_l
  · have h_eq_l : h ≤ l := Nat.le_of_lt hhl
    have hbh : bitAt a h = 0 := bit_zero_of_J_eq_lt hJ0 hhl
    -- Upper bound `secondZeroBit l a ≤ J l a 1`
    have hJ0_lt_J1 : h < J l a 1 := by
      rw [← hJ0]
      exact J_strictMono_step (by rw [hJ0]; exact hhl)
    have hsz_le_J1 : secondZeroBit l a ≤ J l a 1 := by
      rcases Nat.lt_or_ge (J l a 1) l with hJ1_lt | hJ1_ge
      · have hb1 : bitAt a (J l a 1) = 0 := bit_zero_of_J_eq_lt rfl hJ1_lt
        exact findBelow_lt_of_exists hJ1_lt ⟨hJ0_lt_J1, hb1⟩
      · exact Nat.le_trans (findBelow_le l _) hJ1_ge
    -- Lower bound `J l a 1 ≤ secondZeroBit l a`
    rcases Nat.lt_or_ge (secondZeroBit l a) l with hq_lt | hq_ge
    · let q := secondZeroBit l a
      have hq_spec : h < q ∧ bitAt a q = 0 := findBelow_spec hq_lt
      have hhq : h < q := hq_spec.1
      have hbq : bitAt a q = 0 := hq_spec.2
      have hlow : ∀ j, j < h → bitAt a j = 1 := by
        have hdvd : 2 ^ h ∣ (a + 1) := dvd_pow_vTrunc l (a + 1)
        rcases hdvd with ⟨m, hm⟩
        have hpos_m : 1 ≤ m := by
          rcases Nat.eq_zero_or_pos m with rfl | hp
          · rw [Nat.mul_zero] at hm; omega
          · exact hp
        have ha_mod : a % 2 ^ h = 2 ^ h - 1 := by
          have h2h_pos : 1 ≤ 2 ^ h := pow2_pos h
          have h2h_le : 2 ^ h ≤ 2 ^ h * m := by
            have := Nat.mul_le_mul_left (2 ^ h) hpos_m
            simpa using this
          have ha_eq : a = 2 ^ h * (m - 1) + (2 ^ h - 1) := by
            rw [Nat.mul_sub_left_distrib, Nat.mul_one]
            omega
          rw [ha_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        exact (low_bits_all_ones_iff a h).mpr ha_mod
      have hmid : ∀ j, h < j → j < q → bitAt a j = 1 := by
        intro j hhj hjq
        have hnot : ¬ (h < j ∧ bitAt a j = 0) := findBelow_min hjq
        have hbj_lt : bitAt a j < 2 := bitAt_lt_two a j
        rcases Nat.eq_zero_or_pos (bitAt a j) with hz | hpos
        · exact False.elim (hnot ⟨hhj, hz⟩)
        · omega
      have ha_mod_q1 : a % 2 ^ (q + 1) = 2 ^ q - 1 - 2 ^ h :=
        mod_eq_of_first_two_zero_bits hhq hlow hbh hmid hbq
      -- Project to level `q + 1 ≤ l` (`insertion.tex` lines 215–220)
      let a' := 2 ^ q - 1 - 2 ^ h
      let K := 2 ^ q - 2 ^ h
      have h2h_lt_2q : 2 ^ h < 2 ^ q := pow2_strictMono hhq
      have ha'_succ : a' + 1 = K := by omega
      have hK_add : K + 2 ^ h - 1 = 2 ^ q - 1 := by omega
      -- `period (q + 1) (2^q - 1) = 2 ≤ 2^1`
      have hper_2q1 : period (q + 1) (2 ^ q - 1) ≤ 2 ^ 1 := by
        have hp_q : period q (2 ^ q - 1) = 1 := by
          apply Nat.le_antisymm _ (period_pos q _)
          exact period_le_of_zero (Nat.le_refl 1) (laver_all_ones_zero q 1)
        rcases period_lift_succ q (2 ^ q - 1) with hs | hd <;> omega
      have h2h_dvd_K : 2 ^ h ∣ K := by
        rcases pow2_dvd_pow2 (Nat.le_of_lt hhq) with ⟨m, hm⟩
        refine ⟨m - 1, ?_⟩
        rw [Nat.mul_sub_left_distrib, Nat.mul_one, ← hm]
      have hins := lemma_10_2_insert (l := q + 1) (N := 1) (t := h) (K := K)
        isPow2_one (Nat.one_dvd h) (by omega) h2h_dvd_K (by rw [hK_add]; exact hper_2q1)
      have hper_K : period (q + 1) K = 2 ^ (h + 1) := by
        have hnz1 : laver (q + 1) (2 ^ q - 1) 1 ≠ 0 := by
          rw [laver_one_right, show 2 ^ q - 1 + 1 = 2 ^ q by have := pow2_pos q; omega,
            Nat.mod_eq_of_lt (pow2_strictMono (Nat.lt_succ_self q))]
          have := pow2_pos q
          omega
        have hper_ne1 : period (q + 1) (2 ^ q - 1) ≠ 1 := by
          intro hp1
          have hz_per := laver_period_zero (q + 1) (2 ^ q - 1)
          rw [hp1] at hz_per
          exact hnz1 hz_per
        have hper_pos := period_pos (q + 1) (2 ^ q - 1)
        have hper_eq2 : period (q + 1) (2 ^ q - 1) = 2 := by omega
        rw [hins.2.2, hK_add, hper_eq2, Nat.pow_succ]
      -- `a' * 2 = K * K ≠ 0` in `A_{q+1}` because `2^(h+1) ∤ K = 2^q - 2^h`
      have ha'_mul2_nz : laver (q + 1) a (2 ^ 1) ≠ 0 := by
        rw [← laver_mod_left (q + 1) a 2, ha_mod_q1]
        change laver (q + 1) a' (1 + 1) ≠ 0
        rw [laver_succ_right, laver_one_right]
        have hK_lt : K < 2 ^ (q + 1) := by
          have := pow2_strictMono (Nat.lt_succ_self q)
          omega
        rw [ha'_succ, Nat.mod_eq_of_lt hK_lt]
        intro hz
        have hdvd_K : period (q + 1) K ∣ K := (laver_eq_zero_iff_period_dvd (q + 1) K K).mp hz
        rw [hper_K] at hdvd_K
        -- `2^(h+1) ∣ (2^q - 2^h)` and `2^(h+1) ∣ 2^q` (since `h + 1 ≤ q`) implies `2^(h+1) ∣ 2^h`, impossible!
        have hdvd_2q : 2 ^ (h + 1) ∣ 2 ^ q := pow2_dvd_pow2 hhq
        rcases hdvd_K with ⟨m1, hm1⟩
        rcases hdvd_2q with ⟨m2, hm2⟩
        have h2h_eq : 2 ^ h = 2 ^ (h + 1) * (m2 - m1) := by
          rw [Nat.mul_sub_left_distrib, ← hm2, ← hm1]
          omega
        have := le_of_pow2_dvd_pow2 ⟨m2 - m1, h2h_eq⟩
        omega
      -- Since `laver (q + 1) a 2 ≠ 0`, `J (q + 1) a 1 < q + 1`, hence `J l a 1 ≤ q`!
      have hJq1_lt : J (q + 1) a 1 < q + 1 := by
        rcases Nat.lt_or_ge (J (q + 1) a 1) (q + 1) with hlt | hge
        · exact hlt
        · exfalso
          have hdvd_q1 : 2 ^ (q + 1) ∣ laver (q + 1) a (2 ^ 1) :=
            (pow2_dvd_iff_le_vTrunc (q + 1) (laver (q + 1) a (2 ^ 1)) (q + 1)
              (Nat.le_refl _)).mpr hge
          have hlt_q1 := laver_lt (q + 1) a (2 ^ 1)
          rcases hdvd_q1 with ⟨m, hm⟩
          rcases m with _ | m'
          · rw [Nat.mul_zero] at hm; exact ha'_mul2_nz hm
          · have : 2 ^ (q + 1) * 1 ≤ 2 ^ (q + 1) * (m' + 1) :=
              Nat.mul_le_mul_left (2 ^ (q + 1)) (by omega)
            omega
      rw [J_proj_le (by omega : q + 1 ≤ l)] at hJq1_lt
      omega
    · have hJ1_le_l : J l a 1 ≤ l := J_le l a 1
      have hsz_le_l : secondZeroBit l a ≤ l := findBelow_le l _
      omega
  · -- `h = l`: `J l a 0 = l`, so `J l a 1 = l` and `secondZeroBit l a = l`
    have hh_eq : h = l := Nat.le_antisymm (vTrunc_le l (a + 1)) hge_l
    have hJ1_l : J l a 1 = l := J_sat_step (by rw [hJ0, hh_eq])
    have hsz_l : secondZeroBit l a = l := by
      rcases Nat.lt_or_ge (secondZeroBit l a) l with hlt | hge
      · exfalso
        have hspec : h < secondZeroBit l a ∧ _ := findBelow_spec hlt
        omega
      · exact Nat.le_antisymm (findBelow_le l _) hge
    rw [hJ1_l, hsz_l]

/-- `Corollary 10.3` Part 2, equation (10.6) (`corollary_10_3_secondbit`, `insertion.tex` lines 206–212):
    For `isPow2 N`, `N ∣ t`, `t + N ≤ l`, `2^t ∣ K`, `a = K + 2^t - 1`, `u = J_l(a, N)`,
    we have `t + N ≤ u`, `u ≤ J_l(K, t + N)`, and `(K * 2^t) % 2^u = (K + 2^t) % 2^u`. -/
theorem corollary_10_3_secondbit {l N t K : Nat}
    (hN : isPow2 N) (hNt : N ∣ t) (htN_le : t + N ≤ l) (hDK : 2 ^ t ∣ K) :
    let a := K + 2 ^ t - 1
    let u := J l a N
    t + N ≤ u ∧
    u ≤ J l K (t + N) ∧
    (laver l K (2 ^ t)) % 2 ^ u = (K + 2 ^ t) % 2 ^ u := by
  intro a u
  have htl : t ≤ l := by omega
  -- 1. `J l a 0 ≥ t`, so growth gives `u = J l a N ≥ t + N`
  have hJ0_ge_t : t ≤ J l a 0 := by
    rw [J_zero_eq_vTrunc_succ]
    apply (pow2_dvd_iff_le_vTrunc l (a + 1) t htl).mp
    have hsum : a + 1 = K + 2 ^ t := by have := pow2_pos t; omega
    rw [hsum]
    rcases hDK with ⟨q, hq⟩
    exact ⟨q + 1, by rw [Nat.mul_add, Nat.mul_one, hq]⟩
  have hu_ge_tN : t + N ≤ u := by
    rcases Nat.lt_or_ge u l with hu_lt | hu_ge
    · have hadd := J_add_le_of_unsat (s := l) (a := a) (t := 0) N (by simpa using hu_lt)
      simp only [Nat.zero_add] at hadd
      omega
    · omega
  have hu_le_l : u ≤ l := J_le l a N
  -- 2. Project to level `u`: `J u a N = u`, so `period u a ∣ 2^N`, hence `period u a ≤ 2^N`
  have hJu_eq_u : J u a N = u := by
    rw [J_proj_le hu_le_l]
    change min u u = u
    omega
  have hl_ua_0 : laver u a (2 ^ N) = 0 := by
    have hdvd : 2 ^ u ∣ laver u a (2 ^ N) :=
      (pow2_dvd_iff_le_vTrunc u (laver u a (2 ^ N)) u (Nat.le_refl u)).mpr
        (by change u ≤ J u a N; omega)
    have hlt := laver_lt u a (2 ^ N)
    rcases hdvd with ⟨q, hq⟩
    rcases q with _ | q'
    · rw [Nat.mul_zero] at hq; exact hq
    · exfalso
      have : 2 ^ u * 1 ≤ 2 ^ u * (q' + 1) := Nat.mul_le_mul_left (2 ^ u) (by omega)
      omega
  have hper_ua_dvd : period u a ∣ 2 ^ N :=
    (laver_eq_zero_iff_period_dvd u a (2 ^ N)).mp hl_ua_0
  have hper_ua_le : period u a ≤ 2 ^ N :=
    Nat.le_of_dvd (pow2_pos N) hper_ua_dvd
  -- Apply `Lemma 10.2` at level `u`
  have hins := lemma_10_2_insert (l := u) (N := N) (t := t) (K := K)
    hN hNt (by omega) hDK hper_ua_le
  -- `period u K = 2^t * period u a ∣ 2^(t + N)`, so `J u K (t + N) = u ≤ J l K (t + N)`
  have hper_uK_dvd : period u K ∣ 2 ^ (t + N) := by
    rw [hins.2.2, Nat.pow_add]
    rcases hper_ua_dvd with ⟨m, hm⟩
    refine ⟨m, ?_⟩
    rw [hm, Nat.mul_assoc]
  have hl_uK_0 : laver u K (2 ^ (t + N)) = 0 :=
    (laver_eq_zero_iff_period_dvd u K (2 ^ (t + N))).mpr hper_uK_dvd
  have hJuK_eq_u : J u K (t + N) = u := by
    simp only [J, hl_uK_0, vTrunc_zero]
  have hu_le_JlK : u ≤ J l K (t + N) := by
    rw [J_proj_le hu_le_l] at hJuK_eq_u
    omega
  -- `(laver l K (2^t)) % 2^u = laver u K (2^t) = (K + 2^t) % 2^u`
  have hmod_u : (laver l K (2 ^ t)) % 2 ^ u = (K + 2 ^ t) % 2 ^ u := by
    rw [laver_proj_le hu_le_l, hins.2.1]
  exact ⟨hu_ge_tN, hu_le_JlK, hmod_u⟩

end LaverScalingEngine
