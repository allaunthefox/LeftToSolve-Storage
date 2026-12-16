/-
  LaverScalingEngine/Section11Scaling.lean
  Zero-Mathlib (`Init`-only) formalization of Section 11 (`Lemma 11.1`, Square Scaling)
  of `lt-n-huge-en.tex` (`source-en/scaling.tex`):
  - Allowed double-exponential scales `scaleN m = 2 ^ (2 ^ m)` (`N ≥ 2`, `scaleN (m + 1) = N^2`)
  - Dyadic crossing triple endpoints `tripleAlpha m j = N / 2^(2^(j+1))` and
    `tripleBeta m j = N / 2^(2^j)` (`0 ≤ j < m`, `scaling.tex` eq. (11.1))
  - Per-bit stuttering `stutterBits N z` repeating each of the low `N` bits of `z`
    exactly `N` times (`scaling.tex` lines 86–91)
  - Specified-block bound (11.2) (`scale_block_bound`) and strengthened `t = 0` bound
    at `l = N^2 + 1` (`scale_block_bound_t0_L`) plus level-independent form
    `min l (N^2 + 1) ≤ J l a N` (`scale_block_bound_t0_general`)
  - `Lemma 11.1` (`lemma_11_1_scale`): for `N = 2^(2^m)` and `l > N^2`,
    `J l (2^N - 2) i = N * i` for all `0 ≤ i ≤ N`.
-/

import LaverScalingEngine.Section10Insertion

namespace LaverScalingEngine

private theorem exists_crossing_step (g : Nat → Nat) (t : Nat) :
    ∀ k : Nat, g 0 < t → t ≤ g k → ∃ m, m < k ∧ g m < t ∧ t ≤ g (m + 1)
  | 0, h0, hk => by omega
  | k + 1, h0, hk1 => by
    rcases Nat.lt_or_ge (g k) t with hlt | hge
    · exact ⟨k, Nat.lt_succ_self k, hlt, hk1⟩
    · rcases exists_crossing_step g t k h0 hge with ⟨m, hmk, hm1, hm2⟩
      exact ⟨m, Nat.lt_succ_of_lt hmk, hm1, hm2⟩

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

/-! ### 1. Allowed Scales `N = 2^(2^m)` and Crossing-Triple Endpoints -/

/-- Allowed scale `N = 2^(2^m)` (`scaling.tex` line 8). -/
def scaleN (m : Nat) : Nat :=
  2 ^ (2 ^ m)

theorem scaleN_zero : scaleN 0 = 2 := rfl

theorem scaleN_one : scaleN 1 = 4 := rfl

theorem scaleN_isPow2 (m : Nat) : isPow2 (scaleN m) :=
  ⟨2 ^ m, rfl⟩

theorem scaleN_ge_two (m : Nat) : 2 ≤ scaleN m := by
  have h1 : 1 ≤ 2 ^ m := pow2_pos m
  have h2 : 2 ^ 1 ≤ 2 ^ (2 ^ m) := pow2_mono h1
  simpa [scaleN] using h2

theorem scaleN_succ (m : Nat) : scaleN (m + 1) = scaleN m * scaleN m := by
  simp only [scaleN, Nat.pow_succ, ← Nat.pow_add]
  have : 2 ^ m * 2 = 2 ^ m + 2 ^ m := by omega
  rw [this]

/-- Left endpoint `N / 2^(2^(j+1)) = 2^(2^m - 2^(j+1))` of triple `j < m` (`scaling.tex` eq. (11.1)). -/
def tripleAlpha (m j : Nat) : Nat :=
  2 ^ (2 ^ m - 2 ^ (j + 1))

/-- Middle endpoint `N / 2^(2^j) = 2^(2^m - 2^j)` of triple `j < m` (`scaling.tex` eq. (11.1)). -/
def tripleBeta (m j : Nat) : Nat :=
  2 ^ (2 ^ m - 2 ^ j)

theorem tripleAlpha_eq_div {m j : Nat} (hj : j < m) :
    tripleAlpha m j = scaleN m / 2 ^ (2 ^ (j + 1)) := by
  have hle : 2 ^ (j + 1) ≤ 2 ^ m := pow2_mono hj
  have hmul : scaleN m = tripleAlpha m j * 2 ^ (2 ^ (j + 1)) := by
    simp only [scaleN, tripleAlpha, ← Nat.pow_add, Nat.sub_add_cancel hle]
  rw [hmul, Nat.mul_div_cancel _ (pow2_pos _)]

theorem tripleBeta_eq_div {m j : Nat} (hj : j < m) :
    tripleBeta m j = scaleN m / 2 ^ (2 ^ j) := by
  have hle : 2 ^ j ≤ 2 ^ m := pow2_mono (Nat.le_of_lt hj)
  have hmul : scaleN m = tripleBeta m j * 2 ^ (2 ^ j) := by
    simp only [scaleN, tripleBeta, ← Nat.pow_add, Nat.sub_add_cancel hle]
  rw [hmul, Nat.mul_div_cancel _ (pow2_pos _)]

theorem scaleN_mul_tripleAlpha {m j : Nat} (hj : j < m) :
    scaleN m * tripleAlpha m j = tripleAlpha (m + 1) j := by
  have hle : 2 ^ (j + 1) ≤ 2 ^ m := pow2_mono hj
  have hm2 : 2 ^ (m + 1) = 2 ^ m * 2 := Nat.pow_succ 2 m
  simp only [scaleN, tripleAlpha, ← Nat.pow_add, hm2]
  have hexp : 2 ^ m + (2 ^ m - 2 ^ (j + 1)) = 2 ^ m * 2 - 2 ^ (j + 1) := by omega
  rw [hexp]

theorem scaleN_mul_tripleBeta {m j : Nat} (hj : j < m) :
    scaleN m * tripleBeta m j = tripleBeta (m + 1) j := by
  have hle : 2 ^ j ≤ 2 ^ m := pow2_mono (Nat.le_of_lt hj)
  simp only [scaleN, tripleBeta, ← Nat.pow_add, Nat.pow_succ]
  have hexp : 2 ^ m + (2 ^ m - 2 ^ j) = 2 ^ m * 2 - 2 ^ j := by omega
  rw [hexp]

/-! ### 2. Per-Bit Stuttering `F(z)` (`Repeating bits`, `scaling.tex` lines 85–91) -/

/-- Sum of stuttered bit blocks `0 .. k - 1`, where block `r` is `bitAt z r * (2^N - 1) * 2^(N * r)`. -/
def stutterBitsAux (N z : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => stutterBitsAux N z k + bitAt z k * (2 ^ N - 1) * 2 ^ (N * k)

/-- `stutterBits N z` repeats each of the low `N` bits of `z` exactly `N` times (`scaling.tex` line 86). -/
def stutterBits (N z : Nat) : Nat :=
  stutterBitsAux N z N

/-- Upper tail `∑_{r = k}^{N - 1} bitAt z r * (2^N - 1) * 2^(N * r)`. -/
def stutterUpperSum (N z k : Nat) : Nat :=
  stutterBits N z - stutterBitsAux N z k

theorem stutterBitsAux_lt (N z : Nat) :
    ∀ k : Nat, stutterBitsAux N z k < 2 ^ (N * k)
  | 0 => by simp [stutterBitsAux]
  | k + 1 => by
    simp only [stutterBitsAux]
    have ih := stutterBitsAux_lt N z k
    have hb_le : bitAt z k ≤ 1 := by have := bitAt_lt_two z k; omega
    have hterm_le : bitAt z k * (2 ^ N - 1) * 2 ^ (N * k) ≤ (2 ^ N - 1) * 2 ^ (N * k) := by
      have h1 : bitAt z k * (2 ^ N - 1) ≤ 1 * (2 ^ N - 1) := Nat.mul_le_mul_right _ hb_le
      rw [Nat.one_mul] at h1
      exact Nat.mul_le_mul_right _ h1
    have hpow_pos : 1 ≤ 2 ^ N := pow2_pos N
    have htot : 2 ^ (N * k) + (2 ^ N - 1) * 2 ^ (N * k) = 2 ^ (N * (k + 1)) := by
      have h1 : 2 ^ (N * k) + (2 ^ N - 1) * 2 ^ (N * k) = (1 + (2 ^ N - 1)) * 2 ^ (N * k) := by
        rw [Nat.add_mul, Nat.one_mul]
      rw [h1, show 1 + (2 ^ N - 1) = 2 ^ N by omega, ← Nat.pow_add, Nat.mul_add, Nat.mul_one,
        Nat.add_comm N (N * k)]
    omega

theorem stutterBits_lt (N z : Nat) : stutterBits N z < 2 ^ (N * N) :=
  stutterBitsAux_lt N z N

theorem stutterBitsAux_mono (N z : Nat) {k₁ k₂ : Nat} (h : k₁ ≤ k₂) :
    stutterBitsAux N z k₁ ≤ stutterBitsAux N z k₂ := by
  induction k₂ with
  | zero =>
    have hk0 : k₁ = 0 := by omega
    subst hk0
    exact Nat.le_refl _
  | succ k₂ ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | hlt
    · exact Nat.le_refl _
    · have h1 := ih (by omega)
      simp only [stutterBitsAux]
      omega

private theorem bitAt_one (r : Nat) : bitAt 1 r = if r = 0 then 1 else 0 := by
  cases r with
  | zero => decide
  | succ r =>
    simp only [bitAt]
    have hgt : 1 < 2 ^ (r + 1) := by
      change 2 ^ 0 < 2 ^ (r + 1)
      exact pow2_strictMono (show 0 < r + 1 by omega)
    rw [Nat.div_eq_of_lt hgt]
    rfl

theorem stutterBits_one {N : Nat} (hN : 1 ≤ N) : stutterBits N 1 = 2 ^ N - 1 := by
  have haux : ∀ k, 1 ≤ k → stutterBitsAux N 1 k = 2 ^ N - 1 := by
    intro k hk1
    induction k with
    | zero => omega
    | succ k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · simp [stutterBitsAux, bitAt_one]
      · simp only [stutterBitsAux, ih hkpos, bitAt_one]
        have hne : (k = 0) = False := eq_false (by omega)
        simp only [hne, ↓reduceIte, Nat.zero_mul, Nat.add_zero]
  exact haux N hN

private theorem bitAt_pow2 (i r : Nat) : bitAt (2 ^ i) r = if r = i then 1 else 0 := by
  by_cases hri : r = i
  · subst hri
    simp only [↓reduceIte, bitAt, Nat.div_self (pow2_pos r)]
  · simp only [hri, ↓reduceIte, bitAt]
    rcases Nat.lt_or_ge i r with hlt | hge
    · rw [Nat.div_eq_of_lt (pow2_strictMono hlt)]
    · have hgt : r < i := by omega
      have hexp : 2 ^ i = 2 ^ r * (2 * 2 ^ (i - r - 1)) := by
        have hi_eq : i = r + (1 + (i - r - 1)) := by omega
        conv => lhs; rw [hi_eq, Nat.pow_add, Nat.pow_add, Nat.pow_one]
      rw [hexp, Nat.mul_div_right _ (pow2_pos r), Nat.mul_mod_right]

theorem stutterBits_pow2 {N i : Nat} (hi : i < N) :
    stutterBits N (2 ^ i) = (2 ^ N - 1) * 2 ^ (N * i) := by
  have haux : ∀ k, stutterBitsAux N (2 ^ i) k =
      if i < k then (2 ^ N - 1) * 2 ^ (N * i) else 0 := by
    intro k
    induction k with
    | zero => simp [stutterBitsAux]
    | succ k ih =>
      simp only [stutterBitsAux, ih, bitAt_pow2]
      rcases Nat.lt_trichotomy k i with hlt | rfl | hgt
      · have h1 : ¬ (i < k) := by omega
        have h2 : ¬ (k = i) := by omega
        have h3 : ¬ (i < k + 1) := by omega
        simp only [h1, h2, h3, ↓reduceIte, Nat.zero_mul, Nat.add_zero]
      · have h1 : ¬ (k < k) := Nat.lt_irrefl k
        have h2 : k < k + 1 := Nat.lt_succ_self k
        simp only [h1, h2, ↓reduceIte, Nat.one_mul, Nat.zero_add]
      · have h1 : i < k := hgt
        have h2 : ¬ (k = i) := by omega
        have h3 : i < k + 1 := by omega
        simp only [h1, h2, h3, ↓reduceIte, Nat.zero_mul, Nat.add_zero]
  change stutterBitsAux N (2 ^ i) N = _
  rw [haux N]
  simp only [hi, ↓reduceIte]

theorem stutterBits_all_ones (N : Nat) :
    stutterBits N (2 ^ N - 1) = 2 ^ (N * N) - 1 := by
  have hbits : ∀ r, r < N → bitAt (2 ^ N - 1) r = 1 :=
    (low_bits_all_ones_iff (2 ^ N - 1) N).mpr (Nat.mod_eq_of_lt (by have := pow2_pos N; omega))
  have haux : ∀ k, k ≤ N → stutterBitsAux N (2 ^ N - 1) k = 2 ^ (N * k) - 1 := by
    intro k hkN
    induction k with
    | zero => simp [stutterBitsAux]
    | succ k ih =>
      simp only [stutterBitsAux, ih (by omega), hbits k hkN, Nat.one_mul]
      have h1 : 1 ≤ 2 ^ (N * k) := pow2_pos (N * k)
      have h2 : 1 ≤ 2 ^ N := pow2_pos N
      have hprod : 2 ^ N * 2 ^ (N * k) = 2 ^ (N * (k + 1)) := by
        rw [← Nat.pow_add, Nat.mul_add, Nat.mul_one, Nat.add_comm N (N * k)]
      have hsub : (2 ^ N - 1) * 2 ^ (N * k) = 2 ^ (N * (k + 1)) - 2 ^ (N * k) := by
        rw [Nat.sub_mul, Nat.one_mul, hprod]
      rw [hsub]
      have hle_pow : 2 ^ (N * k) ≤ 2 ^ (N * (k + 1)) :=
        pow2_mono (by rw [Nat.mul_add, Nat.mul_one]; omega)
      omega
  exact haux N (Nat.le_refl N)

/-- Trailing-ones decomposition (11.4) (`scaling.tex` line 90):
    For `1 ≤ z < 2^N - 1` and `v = vTrunc N (z + 1)`, `t = N * v`, there exists `C`
    divisible by `2^(t + N)` such that `F(z) = C + 2^t - 1`, `F(z + 1) = C + 2^t * (2^N - 1)`,
    and when `t = 0` we have `2^N < C`. -/
theorem stutterBits_trailing_ones {N z : Nat} (hN2 : 2 ≤ N)
    (hz1 : 1 ≤ z) (hzY : z < 2 ^ N - 1) :
    let v := vTrunc N (z + 1)
    let t := N * v
    v < N ∧
    ∃ C : Nat,
      2 ^ (t + N) ∣ C ∧
      stutterBits N z = C + 2 ^ t - 1 ∧
      stutterBits N (z + 1) = C + 2 ^ t * (2 ^ N - 1) ∧
      (t = 0 → 2 ^ N < C) := by
  intro v t
  have hv_def : v = vTrunc N (z + 1) := rfl
  have ht_def : t = N * v := rfl
  -- `v < N` because `1 < z + 1 < 2^N`, so `2^N ∤ (z + 1)`
  have hv_lt_N : v < N := by
    rcases Nat.lt_or_ge v N with hlt | hge
    · exact hlt
    · exfalso
      have hdvd : 2 ^ N ∣ (z + 1) :=
        (pow2_dvd_iff_le_vTrunc N (z + 1) N (Nat.le_refl N)).mpr hge
      have hle := Nat.le_of_dvd (by omega) hdvd
      omega
  -- Compare bits of `z` and `z + 1`:
  -- Write `z + 1 = 2^v * m` with `m` odd (`m = 2 * q + 1`)
  have hv_dvd : 2 ^ v ∣ (z + 1) := dvd_pow_vTrunc N (z + 1)
  have hv1_ndvd : ¬ (2 ^ (v + 1) ∣ (z + 1)) := not_dvd_succ_vTrunc hv_lt_N
  rcases hv_dvd with ⟨m, hm⟩
  have hm_odd : m % 2 = 1 := by
    by_cases hme : m % 2 = 0
    · exfalso
      apply hv1_ndvd
      rcases Nat.dvd_of_mod_eq_zero hme with ⟨q, hq⟩
      refine ⟨q, ?_⟩
      rw [hm, hq, ← Nat.mul_assoc, ← Nat.pow_succ]
    · omega
  let q := m / 2
  have hm_eq : m = 2 * q + 1 := by have := Nat.div_add_mod m 2; omega
  have hz1_eq : z + 1 = 2 ^ (v + 1) * q + 2 ^ v := by
    rw [hm, hm_eq, Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, ← Nat.pow_succ]
  have hz_eq : z = 2 ^ (v + 1) * q + (2 ^ v - 1) := by
    have := pow2_pos v
    omega
  -- Bits `< v`
  have hbits_lt_v : ∀ r, r < v → bitAt z r = 1 ∧ bitAt (z + 1) r = 0 := by
    intro r hrv
    have hz_mod_v : z % 2 ^ v = 2 ^ v - 1 := by
      rw [hz_eq, show 2 ^ (v + 1) * q = 2 ^ v * (2 * q) by rw [Nat.pow_succ, Nat.mul_assoc],
        Nat.mul_add_mod, Nat.mod_eq_of_lt (by have := pow2_pos v; omega)]
    have hb_z : bitAt z r = 1 := by
      have h1 := (low_bits_all_ones_iff z v).mpr hz_mod_v r hrv
      exact h1
    have hb_z1 : bitAt (z + 1) r = 0 := by
      apply (bitAt_eq_zero_iff (z + 1) r).mpr
      have hdvd_r1 : 2 ^ (r + 1) ∣ (z + 1) :=
        Nat.dvd_trans (pow2_dvd_pow2 hrv) ⟨m, hm⟩
      rw [Nat.mod_eq_zero_of_dvd hdvd_r1]
      exact pow2_pos r
    exact ⟨hb_z, hb_z1⟩
  -- Bit `v`
  have hbit_v : bitAt z v = 0 ∧ bitAt (z + 1) v = 1 := by
    have hzv_mod : z % 2 ^ (v + 1) = 2 ^ v - 1 := by
      rw [hz_eq, Nat.mul_add_mod]
      have : 2 ^ v - 1 < 2 ^ (v + 1) := by
        have := pow2_pos v; rw [Nat.pow_succ]; omega
      exact Nat.mod_eq_of_lt this
    have hz1v_mod : (z + 1) % 2 ^ (v + 1) = 2 ^ v := by
      rw [hz1_eq, Nat.mul_add_mod]
      exact Nat.mod_eq_of_lt (pow2_strictMono (Nat.lt_succ_self v))
    have hb0 : bitAt z v = 0 :=
      (bitAt_eq_zero_iff z v).mpr (by rw [hzv_mod]; have := pow2_pos v; omega)
    have hb1 : bitAt (z + 1) v = 1 := by
      have hlt2 := bitAt_lt_two (z + 1) v
      rcases Nat.eq_zero_or_pos (bitAt (z + 1) v) with hz0 | hpos
      · exfalso
        have := (bitAt_eq_zero_iff (z + 1) v).mp hz0
        omega
      · omega
    exact ⟨hb0, hb1⟩
  -- Bits `> v`: for `r ≥ v + 1`, `z / 2^r = (z + 1) / 2^r`!
  have hbits_gt_v : ∀ r, v + 1 ≤ r → bitAt z r = bitAt (z + 1) r := by
    intro r hvr
    simp only [bitAt]
    rcases pow2_dvd_pow2 hvr with ⟨p, hp⟩
    -- Wait: `2^(v+1) ∣ 2^r` means `2^r = 2^(v+1) * p`!
    -- Even cleaner: divide `q` by `p`: `q = p * (q / p) + (q % p)`, so
    -- `2^(v+1) * q + rem = 2^r * (q / p) + (2^(v+1) * (q % p) + rem)` where second part `< 2^r`!
    have hp_pos : 1 ≤ p := by
      rcases Nat.eq_zero_or_pos p with rfl | hpp
      · rw [Nat.mul_zero] at hp; have := pow2_pos r; omega
      · exact hpp
    have hq_div : q = p * (q / p) + q % p := (Nat.div_add_mod q p).symm
    have hq_rem_lt : q % p < p := Nat.mod_lt q hp_pos
    have hbound_rem : ∀ rem, rem < 2 ^ (v + 1) →
        (2 ^ (v + 1) * q + rem) / 2 ^ r = q / p := by
      intro rem hrem_lt
      have hsmall : 2 ^ (v + 1) * (q % p) + rem < 2 ^ r := by
        have h1 : 2 ^ (v + 1) * (q % p + 1) ≤ 2 ^ (v + 1) * p :=
          Nat.mul_le_mul_left _ hq_rem_lt
        rw [Nat.mul_add, Nat.mul_one, ← hp] at h1
        omega
      have hrew : 2 ^ (v + 1) * q + rem = (2 ^ (v + 1) * (q % p) + rem) + (q / p) * 2 ^ r := by
        conv => lhs; arg 1; arg 2; rw [hq_div]
        rw [Nat.mul_add, ← Nat.mul_assoc, ← hp, Nat.mul_comm (2 ^ r) (q / p)]
        omega
      rw [hrew, Nat.add_mul_div_right _ _ (pow2_pos r), Nat.div_eq_of_lt hsmall, Nat.zero_add]
    have hrem1 : 2 ^ v - 1 < 2 ^ (v + 1) := by
      have := pow2_pos v; rw [Nat.pow_succ]; omega
    have hrem2 : 2 ^ v < 2 ^ (v + 1) := pow2_strictMono (Nat.lt_succ_self v)
    rw [hz1_eq, hz_eq, hbound_rem (2 ^ v - 1) hrem1, hbound_rem (2 ^ v) hrem2]
  -- Evaluate prefix `stutterBitsAux` up to `v + 1`
  have h_prefix_z : ∀ k, k ≤ v → stutterBitsAux N z k = 2 ^ (N * k) - 1 := by
    intro k hkv
    induction k with
    | zero => simp [stutterBitsAux]
    | succ k ih =>
      simp only [stutterBitsAux, ih (by omega), (hbits_lt_v k hkv).1, Nat.one_mul]
      have h1 : 1 ≤ 2 ^ (N * k) := pow2_pos (N * k)
      have hprod : 2 ^ N * 2 ^ (N * k) = 2 ^ (N * (k + 1)) := by
        rw [← Nat.pow_add, Nat.mul_add, Nat.mul_one, Nat.add_comm N (N * k)]
      have hsub : (2 ^ N - 1) * 2 ^ (N * k) = 2 ^ (N * (k + 1)) - 2 ^ (N * k) := by
        rw [Nat.sub_mul, Nat.one_mul, hprod]
      have hle_pow : 2 ^ (N * k) ≤ 2 ^ (N * (k + 1)) :=
        pow2_mono (by rw [Nat.mul_add, Nat.mul_one]; omega)
      omega
  have h_prefix_z1 : ∀ k, k ≤ v → stutterBitsAux N (z + 1) k = 0 := by
    intro k hkv
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [stutterBitsAux, ih (by omega), (hbits_lt_v k hkv).2, Nat.zero_mul, Nat.add_zero]
  have h_v1_z : stutterBitsAux N z (v + 1) = 2 ^ t - 1 := by
    simp only [stutterBitsAux, h_prefix_z v (Nat.le_refl v), hbit_v.1,
      Nat.zero_mul, Nat.add_zero]
    rfl
  have h_v1_z1 : stutterBitsAux N (z + 1) (v + 1) = 2 ^ t * (2 ^ N - 1) := by
    simp only [stutterBitsAux, h_prefix_z1 v (Nat.le_refl v), hbit_v.2,
      Nat.one_mul, Nat.zero_add]
    exact Nat.mul_comm _ _
  -- Define upper tail `C` recursively from `v + 1` to `N`
  have h_tail : ∀ k, v + 1 ≤ k → k ≤ N →
      ∃ Ck : Nat,
        2 ^ (t + N) ∣ Ck ∧
        stutterBitsAux N z k = Ck + (2 ^ t - 1) ∧
        stutterBitsAux N (z + 1) k = Ck + 2 ^ t * (2 ^ N - 1) := by
    intro k hvk hkN
    induction k with
    | zero => omega
    | succ k ih =>
      rcases Nat.eq_or_lt_of_le (show v ≤ k by omega) with rfl | hgt
      · refine ⟨0, ⟨0, by simp⟩, ?_, ?_⟩
        · rw [Nat.zero_add]; exact h_v1_z
        · rw [Nat.zero_add]; exact h_v1_z1
      · rcases ih hgt (by omega) with ⟨Ck, hdvd_Ck, hzk, hz1k⟩
        let term := bitAt z k * (2 ^ N - 1) * 2 ^ (N * k)
        have hdvd_term : 2 ^ (t + N) ∣ term := by
          have hexp_le : t + N ≤ N * k := by
            have h1 : N * (v + 1) ≤ N * k := Nat.mul_le_mul_left N hgt
            rw [Nat.mul_add, Nat.mul_one] at h1
            omega
          rcases pow2_dvd_pow2 hexp_le with ⟨u, hu⟩
          refine ⟨bitAt z k * (2 ^ N - 1) * u, ?_⟩
          dsimp only [term]
          rw [hu]
          have : 2 ^ (t + N) * (bitAt z k * (2 ^ N - 1) * u) =
              bitAt z k * (2 ^ N - 1) * (2 ^ (t + N) * u) := by
            rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ (t + N)) (bitAt z k * (2 ^ N - 1)), Nat.mul_assoc]
          exact this.symm
        rcases hdvd_Ck with ⟨u1, hu1⟩
        rcases hdvd_term with ⟨u2, hu2⟩
        refine ⟨Ck + term, ⟨u1 + u2, by rw [Nat.mul_add, ← hu1, ← hu2]⟩, ?_, ?_⟩
        · simp only [stutterBitsAux, hzk]
          dsimp only [term]
          omega
        · simp only [stutterBitsAux, hz1k, ← hbits_gt_v k hgt]
          dsimp only [term]
          omega
  rcases h_tail N hv_lt_N (Nat.le_refl N) with ⟨C, hdvd_C, hFz, hFz1⟩
  refine ⟨hv_lt_N, C, hdvd_C, ?_, hFz1, ?_⟩
  · have := pow2_pos t
    change stutterBitsAux N z N = C + 2 ^ t - 1
    omega
  · intro ht0
    -- When `t = 0` (`N * v = 0` with `N ≥ 2`), `v = 0`, so `z` is even (`bitAt z 0 = 0`) and `z ≥ 1`, hence `z ≥ 2`!
    have hv0 : v = 0 := by
      rcases Nat.eq_zero_or_pos v with hvz | hvp
      · exact hvz
      · have : N * 1 ≤ N * v := Nat.mul_le_mul_left N hvp; omega
    have hz_ge2 : 2 ≤ z := by
      have hb0 : bitAt z 0 = 0 := by
        have h := hbit_v.1
        rw [hv0] at h
        exact h
      have hmod2 : z % 2 < 1 := by
        have := (bitAt_eq_zero_iff z 0).mp hb0
        simpa using this
      omega
    -- Also `C + (2^0 - 1) = stutterBits N z`, so `C = stutterBits N z`
    have hC_eq_Fz : C = stutterBits N z := by
      change stutterBits N z = C + (2 ^ t - 1) at hFz
      rw [ht0] at hFz
      omega
    -- Since `2 ≤ z < 2^N`, find some bit `r ∈ [1, N - 1]` with `bitAt z r = 1`
    have hex_bit1 : ∃ r, 1 ≤ r ∧ r < N ∧ bitAt z r = 1 := by
      by_cases hex : ∃ r, 1 ≤ r ∧ r < N ∧ bitAt z r = 1
      · exact hex
      · exfalso
        have hall0 : ∀ i, i < N - 1 → bitAt z (1 + i) = 0 := by
          intro i hi
          have hlt2 := bitAt_lt_two z (1 + i)
          rcases Nat.eq_zero_or_pos (bitAt z (1 + i)) with hz0 | hpos
          · exact hz0
          · exact False.elim (hex ⟨1 + i, by omega, by omega, by omega⟩)
        have hmodN : z % 2 ^ N = z % 2 ^ 1 := by
          have hsumN : 1 + (N - 1) = N := by omega
          rw [← hsumN]
          exact mod_pow2_add_eq_of_bits_zero z 1 (N - 1) hall0
        have hz_lt_2N : z < 2 ^ N := by omega
        rw [Nat.mod_eq_of_lt hz_lt_2N] at hmodN
        have hlt2 : z % 2 ^ 1 < 2 := Nat.mod_lt z (by decide)
        omega
    rcases hex_bit1 with ⟨r, hr1, hrN, hbr1⟩
    have hterm_le_Fz : (2 ^ N - 1) * 2 ^ (N * r) ≤ stutterBits N z := by
      have h1 : stutterBitsAux N z (r + 1) ≤ stutterBitsAux N z N :=
        stutterBitsAux_mono N z hrN
      simp only [stutterBitsAux, hbr1, Nat.one_mul] at h1
      change _ ≤ stutterBitsAux N z N
      omega
    have h2N_lt_term : 2 ^ N < (2 ^ N - 1) * 2 ^ (N * r) := by
      have hge3 : 3 ≤ 2 ^ N - 1 := by
        have hge4 : 2 ^ 2 ≤ 2 ^ N := pow2_mono hN2
        omega
      have hpow_ge : 2 ^ N ≤ 2 ^ (N * r) :=
        pow2_mono (by have := Nat.mul_le_mul_left N hr1; simpa using this)
      have hmul3 : 3 * 2 ^ N ≤ (2 ^ N - 1) * 2 ^ (N * r) :=
        Nat.mul_le_mul hge3 hpow_ge
      have := pow2_pos N
      omega
    omega

/-! ### 3. Inductive Proof of `Lemma 11.1` (`scaling.tex` lines 14–119) -/

/-- Stage-`m` inductive invariant (`N = scaleN m = 2^(2^m)`):
    1. Availability of crossing triples `tripleAlpha m j ↦ tripleBeta m j ↦ N` (`0 ≤ j < m`)
       at every level `l > N^2` (`scaling.tex` eq. (11.1))
    2. Specified-block bound (11.2) & strengthened `t = 0` bound at `L = N^2 + 1`
    3. Square scaling `J l (2^N - 2) i = N * i` for `0 ≤ i ≤ N` and all `l > N^2`. -/
private def ScaleStageInvariant (m : Nat) : Prop :=
  let N := scaleN m
  let L := N * N + 1
  (∀ j l : Nat, j < m → N * N < l →
    ∃ w : Nat, IsOrbitTriple l w (tripleAlpha m j) (tripleBeta m j) N) ∧
  (∀ t x a : Nat, N ∣ t → t + N ≤ L →
    1 ≤ x → x ≤ 2 ^ N - 2 →
    a % 2 ^ (t + N) = 2 ^ t * x + 2 ^ t - 1 →
    min L (t + N * N) ≤ J L a N ∧
    (t = 0 → 2 ^ N < a % 2 ^ (N * N) → J L a N = L)) ∧
  (∀ l i : Nat, N * N < l → i ≤ N → J l (2 ^ N - 2) i = N * i)

/-- Given the crossing triples (11.1) at stage `m`, derive both the specified-block bound (11.2)
    (with strengthened `t = 0` bound at `L = N^2 + 1`) and the square scaling formula at all `l > N^2`. -/
private theorem scale_from_triples (m : Nat)
    (hTriples : ∀ j l : Nat, j < m → scaleN m * scaleN m < l →
      ∃ w : Nat, IsOrbitTriple l w (tripleAlpha m j) (tripleBeta m j) (scaleN m)) :
    let N := scaleN m
    let L := N * N + 1
    (∀ t x a : Nat, N ∣ t → t + N ≤ L →
      1 ≤ x → x ≤ 2 ^ N - 2 →
      a % 2 ^ (t + N) = 2 ^ t * x + 2 ^ t - 1 →
      min L (t + N * N) ≤ J L a N ∧
      (t = 0 → 2 ^ N < a % 2 ^ (N * N) → J L a N = L)) ∧
    (∀ l i : Nat, N * N < l → i ≤ N → J l (2 ^ N - 2) i = N * i) := by
  let N := scaleN m
  let L := N * N + 1
  have hN_def : N = scaleN m := rfl
  have hL_def : L = N * N + 1 := rfl
  have hN_pow2 : isPow2 N := scaleN_isPow2 m
  have hN_ge2 : 2 ≤ N := scaleN_ge_two m
  have hNN_ge4 : 4 ≤ N * N := Nat.mul_le_mul hN_ge2 hN_ge2
  have hL_gt_NN : N * N < L := Nat.lt_succ_self (N * N)
  have hN_lt_NN : N < N * N := by
    have h1 : N * 1 < N * 2 := (Nat.mul_lt_mul_left (by omega : 0 < N)).mpr (by decide)
    have h2 : N * 2 ≤ N * N := Nat.mul_le_mul_left N hN_ge2
    omega
  -- Part 1: Specified-block bound by descending induction on `x ≤ 2^N - 2` (`fuelX = 2^N - 2 - x`)
  have h_block : ∀ fuelX t x a : Nat,
      (2 ^ N - 2) - x ≤ fuelX →
      N ∣ t → t + N ≤ L →
      1 ≤ x → x ≤ 2 ^ N - 2 →
      a % 2 ^ (t + N) = 2 ^ t * x + 2 ^ t - 1 →
      min L (t + N * N) ≤ J L a N ∧
      (t = 0 → 2 ^ N < a % 2 ^ (N * N) → J L a N = L) := by
    intro fuelX
    induction fuelX with
    | zero =>
      -- Base of descent: `x = 2^N - 2` (`scaling.tex` lines 37–54)
      intro t x a hfuel hNt htN_le hx1 hx_hi ha_block
      have hx_max : x = 2 ^ N - 2 := by omega
      subst hx_max
      have h2N_ge4 : 4 ≤ 2 ^ N := pow2_mono hN_ge2
      -- Write `a % 2^(t + N) = 2^(t + N) - 1 - 2^t`
      have ha_mod_form : a % 2 ^ (t + N) = 2 ^ (t + N) - 1 - 2 ^ t := by
        rw [ha_block, Nat.pow_add]
        have h1 : 2 ^ t * (2 ^ N - 2) = 2 ^ t * 2 ^ N - 2 ^ t * 2 :=
          Nat.mul_sub_left_distrib (2 ^ t) (2 ^ N) 2
        have h2 : 2 ^ t * 2 ≤ 2 ^ t * 2 ^ N :=
          Nat.mul_le_mul_left (2 ^ t) (by omega)
        have h3 : 1 ≤ 2 ^ t := pow2_pos t
        omega
      -- First zero bit: `J L a 0 = t`
      have ha1_mod : (a + 1) % 2 ^ (t + N) = 2 ^ t * (2 ^ N - 1) := by
        have hdiv : a = 2 ^ (t + N) * (a / 2 ^ (t + N)) + a % 2 ^ (t + N) :=
          (Nat.div_add_mod a (2 ^ (t + N))).symm
        rw [ha_mod_form] at hdiv
        have hpos_t : 1 ≤ 2 ^ t := pow2_pos t
        have hlt_tN : 2 ^ t < 2 ^ (t + N) := pow2_strictMono (by omega)
        have hsum1 : a + 1 = 2 ^ (t + N) * (a / 2 ^ (t + N)) + (2 ^ (t + N) - 2 ^ t) := by omega
        have hdiff : 2 ^ (t + N) - 2 ^ t = 2 ^ t * (2 ^ N - 1) := by
          rw [Nat.mul_sub_left_distrib, Nat.mul_one, ← Nat.pow_add]
        have hlt2 : 2 ^ t * (2 ^ N - 1) < 2 ^ (t + N) := by rw [← hdiff]; omega
        rw [hsum1, Nat.mul_add_mod, hdiff, Nat.mod_eq_of_lt hlt2]
      have hJa0 : J L a 0 = t := by
        rw [J_zero_eq_vTrunc_succ]
        apply (vTrunc_eq_iff (by omega : t ≤ L)).mpr
        refine ⟨?_, ?_⟩
        · apply (mod_pow2_dvd_iff (s := t + N) (k := t) (by omega)).mp
          rw [ha1_mod]
          exact ⟨2 ^ N - 1, rfl⟩
        · intro _ hbad
          have hdvd_mod := (mod_pow2_dvd_iff (s := t + N) (k := t + 1) (by omega)).mpr hbad
          rw [ha1_mod, Nat.pow_succ] at hdvd_mod
          rcases hdvd_mod with ⟨q, hq⟩
          have heq2 : 2 ^ N - 1 = 2 * q :=
            Nat.eq_of_mul_eq_mul_left (pow2_pos t) (by rw [Nat.mul_assoc] at hq; exact hq)
          have h2_2N : 2 ^ N = 2 * 2 ^ (N - 1) := by
            conv => lhs; rw [show N = (N - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
          omega
      -- Second zero bit: `J L a 1 ≥ t + N` because bits `t + 1 .. t + N - 1` of `a` are all `1`
      have hbits_t1_tN : ∀ j, t < j → j < t + N → bitAt a j = 1 := by
        intro j htj hj_tN
        have hmod_j1 : a % 2 ^ (j + 1) = 2 ^ (j + 1) - 1 - 2 ^ t := by
          have h1 : a % 2 ^ (j + 1) = (a % 2 ^ (t + N)) % 2 ^ (j + 1) :=
            (Nat.mod_mod_of_dvd a (pow2_dvd_pow2 (by omega : j + 1 ≤ t + N))).symm
          rw [h1, ha_mod_form]
          rcases pow2_dvd_pow2 (by omega : j + 1 ≤ t + N) with ⟨qm, hqm⟩
          have hqm_pos : 1 ≤ qm := by
            rcases Nat.eq_zero_or_pos qm with rfl | hp
            · rw [Nat.mul_zero] at hqm; have := pow2_pos (t + N); omega
            · exact hp
          have hlt_j1 : 2 ^ t < 2 ^ (j + 1) := pow2_strictMono (by omega)
          have h2j1_le : 2 ^ (j + 1) ≤ 2 ^ (j + 1) * qm := by
            have := Nat.mul_le_mul_left (2 ^ (j + 1)) hqm_pos
            simpa using this
          have hrew : 2 ^ (t + N) - 1 - 2 ^ t =
              2 ^ (j + 1) * (qm - 1) + (2 ^ (j + 1) - 1 - 2 ^ t) := by
            rw [Nat.mul_sub_left_distrib, Nat.mul_one, ← hqm]
            omega
          rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        have hlt2 := bitAt_lt_two a j
        rcases Nat.eq_zero_or_pos (bitAt a j) with hz0 | hpos
        · exfalso
          have hlt_2j := (bitAt_eq_zero_iff a j).mp hz0
          rw [hmod_j1, Nat.pow_succ] at hlt_2j
          have := pow2_strictMono htj
          omega
        · omega
      have hJa1_ge : t + N ≤ J L a 1 := by
        rw [corollary_10_3_secondbit_char]
        unfold secondZeroBit
        have hh_eq : vTrunc L (a + 1) = t := by rw [← J_zero_eq_vTrunc_succ]; exact hJa0
        let qf := findBelow L (fun q => vTrunc L (a + 1) < q ∧ bitAt a q = 0)
        rcases Nat.lt_or_ge qf (t + N) with hlt | hge
        · exfalso
          have hlt_L : qf < L := by omega
          rcases findBelow_spec hlt_L with ⟨hgt_t, hb0⟩
          change bitAt a qf = 0 at hb0
          have hgt_t' : t < qf := by rw [← hh_eq]; exact hgt_t
          have hb1 := hbits_t1_tN qf hgt_t' hlt
          omega
        · exact hge
      -- Row translations `c_i = a * (2^i - 1)` for `0 ≤ i < N` (`scaling.tex` lines 38–43)
      have h_ci_map : ∀ i, i < N →
          J L (rowApp L a (2 ^ i - 1)) (J L a 0) = J L a i ∧
          J L (rowApp L a (2 ^ i - 1)) (J L a 1) = J L a (i + 1) := by
        intro i hiN
        rw [J_rowApp_apply, J_rowApp_apply]
        rcases Nat.eq_zero_or_pos i with rfl | hipos
        · have h20 : 2 ^ 0 - 1 = 0 := rfl
          rw [h20, J_zero_row_of_le (Nat.zero_le L), J_zero_row_of_le (show 1 ≤ L by omega)]
          exact ⟨rfl, rfl⟩
        · have htr0 := lemma_10_1_shift_trans (l := L) (t := i) (d := 1) (i := 0)
            isPow2_one (Nat.one_dvd i) hipos (Nat.zero_le 1) (by omega)
          have htr1 := lemma_10_1_shift_trans (l := L) (t := i) (d := 1) (i := 1)
            isPow2_one (Nat.one_dvd i) hipos (Nat.le_refl 1) (by omega)
          rw [htr0, htr1, Nat.add_zero]
          exact ⟨rfl, rfl⟩
      -- If `J L a N = L`, both claims are immediate; assume `J L a N < L`
      rcases Nat.lt_or_ge (J L a N) L with hJaN_lt | hJaN_ge
      · let gap := J L a 1 - t
        have hgap_ge_N : N ≤ gap := by omega
        have hJa1_eq : J L a 1 = J L a 0 + gap := by omega
        have h_step_gap : ∀ i, i < N → J L a i + gap ≤ J L a (i + 1) := by
          intro i hiN
          rcases h_ci_map i hiN with ⟨hm0, hm1⟩
          have hunsat_i1 : J L (rowApp L a (2 ^ i - 1)) (J L a 0 + gap) < L := by
            rw [← hJa1_eq, hm1]
            exact Nat.lt_of_le_of_lt (J_mono L a (by omega : i + 1 ≤ N)) hJaN_lt
          have hadd := J_add_le_of_unsat (s := L) (a := rowApp L a (2 ^ i - 1)) (t := J L a 0)
            gap hunsat_i1
          rw [← hJa1_eq, hm0, hm1] at hadd
          exact hadd
        have h_iter_gap : ∀ i, i ≤ N → t + N * i ≤ J L a i := by
          intro i hiN
          induction i with
          | zero => rw [Nat.mul_zero, Nat.add_zero, hJa0]; exact Nat.le_refl t
          | succ i ihi =>
            have h1 := ihi (by omega)
            have h2 := h_step_gap i (by omega)
            rw [Nat.mul_succ]
            omega
        have h_bound_N : t + N * N ≤ J L a N := h_iter_gap N (Nat.le_refl N)
        refine ⟨by omega, ?_⟩
        -- Strengthened `t = 0` bound (`scaling.tex` lines 45–53): show `J L a N < L` is impossible!
        intro ht0 hrem_gt_2N
        exfalso
        subst ht0
        simp only [Nat.zero_add] at h_bound_N ha_mod_form hJa0 hJa1_ge h_iter_gap
        have hJaN_eq : J L a N = N * N := by omega
        -- Every gap `J L a (i + 1) - J L a i` is ≥ `gap ≥ N`, and their sum is `N * N`, so `gap = N` and `J L a i = N * i`!
        have hJa_exact : ∀ i, i ≤ N → J L a i = N * i := by
          -- Also upper bound from top down: `J L a i + N * (N - i) ≤ J L a N`
          have h_down : ∀ k, k ≤ N → J L a (N - k) + N * k ≤ J L a N := by
            intro k hkN
            induction k with
            | zero => simp
            | succ k ihk =>
              have h1 := ihk (by omega)
              have h2 := h_step_gap (N - (k + 1)) (by omega)
              have hsub_eq : N - (k + 1) + 1 = N - k := by omega
              rw [hsub_eq] at h2
              rw [Nat.mul_succ]
              omega
          intro i hiN
          have hlo := h_iter_gap i hiN
          have hhi := h_down (N - i) (by omega)
          have hsub_i : N - (N - i) = i := by omega
          rw [hsub_i, hJaN_eq] at hhi
          have hsum_mul : N * i + N * (N - i) = N * N := by
            rw [← Nat.mul_add, show i + (N - i) = N by omega]
          omega
        have hJa1_N : J L a 1 = N := by simpa using hJa_exact 1 (by omega)
        -- For each `1 ≤ i < N`, `c_i = rowApp L a (2^i - 1)` maps `k ∈ [0, N]` to `N * i + k`
        have h_ci_exact : ∀ i k, 1 ≤ i → i < N → k ≤ N →
            J L (rowApp L a (2 ^ i - 1)) k = N * i + k := by
          intro i k hi1 hiN hkN
          let ci := rowApp L a (2 ^ i - 1)
          have hci_def : ci = rowApp L a (2 ^ i - 1) := rfl
          rcases h_ci_map i hiN with ⟨hm0, hm1⟩
          rw [← hci_def, hJa0, hJa_exact i (by omega)] at hm0
          rw [← hci_def, hJa1_N, hJa_exact (i + 1) (by omega), Nat.mul_succ] at hm1
          have hNi_le : N * i + N ≤ N * N := by
            rw [← Nat.mul_succ]
            exact Nat.mul_le_mul_left N hiN
          have hci_N_unsat : J L ci N < L := by omega
          have hlo_k : J L ci 0 + k ≤ J L ci k := by
            have h1 := J_add_le_of_unsat (s := L) (a := ci) (t := 0) k
              (Nat.lt_of_le_of_lt (J_mono L ci (by simpa using hkN)) hci_N_unsat)
            simpa using h1
          have hhi_k : J L ci k + (N - k) ≤ J L ci N := by
            have hsum_k : k + (N - k) = N := by omega
            have h2 := J_add_le_of_unsat (s := L) (a := ci) (t := k) (N - k)
              (by rw [hsum_k]; exact hci_N_unsat)
            rw [hsum_k] at h2
            exact h2
          change J L ci k = N * i + k
          omega
        -- `a` is even (`a % 2 = 0`), so for `1 ≤ i < N`, `c_i` is ODD (`c_i % 2 = 1`)
        have ha_even : a % 2 = 0 := by
          have h2_dvd_2N : 2 ^ 1 ∣ 2 ^ N := pow2_dvd_pow2 (by omega)
          have h1 : a % 2 = (a % 2 ^ N) % 2 :=
            (Nat.mod_mod_of_dvd a h2_dvd_2N).symm
          rw [h1, ha_mod_form, Nat.pow_zero]
          have hexp : 2 ^ N = 2 * 2 ^ (N - 1) := by
            conv => lhs; rw [show N = (N - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
          have hge2 : 1 ≤ 2 ^ (N - 1) := pow2_pos (N - 1)
          have hrew : 2 ^ N - 1 - 1 = 2 * (2 ^ (N - 1) - 1) := by
            rw [Nat.mul_sub_left_distrib, Nat.mul_one, ← hexp]
            omega
          rw [hrew, Nat.mul_mod_right]
        have hci_odd : ∀ i, 1 ≤ i → i < N → (rowApp L a (2 ^ i - 1)) % 2 = 1 := by
          intro i hi1 _
          change (laver L a (2 ^ i - 1)) % 2 ^ 1 = 1
          rw [laver_proj_le (by omega : 1 ≤ L), ← laver_mod_left 1 a]
          change laver 1 (a % 2) (2 ^ i - 1) = 1
          rw [ha_even, laver_zero_left]
          have h2i_even : 2 ^ i = 2 * 2 ^ (i - 1) := by
            conv => lhs; rw [show i = (i - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
          have hpos_i : 1 ≤ 2 ^ (i - 1) := pow2_pos (i - 1)
          have hrew : 2 ^ i - 1 = 2 * (2 ^ (i - 1) - 1) + 1 := by
            rw [Nat.mul_sub_left_distrib, Nat.mul_one, ← h2i_even]
            omega
          change (2 ^ i - 1) % 2 = 1
          rw [hrew, Nat.mul_add_mod]
        -- Show every bit `j` in `[N, N * N - 1]` of `a` is `0`!
        have hbits_a_zero : ∀ d, d < N * N - N → bitAt a (N + d) = 0 := by
          intro d hd_lt
          let j := N + d
          have hj_ge_N : N ≤ j := Nat.le_add_right N d
          have hj_lt_NN : j < N * N := by omega
          let i := j / N
          let k := j % N
          have hj_div : N * i + k = j := Nat.div_add_mod j N
          have hk_lt_N : k < N := Nat.mod_lt j (by omega)
          have hi_ge1 : 1 ≤ i := by
            rcases Nat.eq_zero_or_pos i with hi0 | hip
            · rw [hi0, Nat.mul_zero, Nat.zero_add] at hj_div; omega
            · exact hip
          have hi_lt_N : i < N := by
            rcases Nat.lt_or_ge i N with hlt | hge
            · exact hlt
            · have := Nat.mul_le_mul_left N hge; omega
          let ci := rowApp L a (2 ^ i - 1)
          have hJ_ci : J L ci k = j := by
            rw [h_ci_exact i k hi_ge1 hi_lt_N (Nat.le_of_lt hk_lt_N), hj_div]
          have hbit_ci_0 : bitAt ci j = 0 := bit_zero_of_J_eq_lt hJ_ci (by omega)
          have hci_mod_lt : ci % 2 ^ (j + 1) < 2 ^ j := (bitAt_eq_zero_iff ci j).mp hbit_ci_0
          have hci_mod_nz : ci % 2 ^ (j + 1) ≠ 0 := by
            intro h0
            have h2_dvd : 2 ^ 1 ∣ 2 ^ (j + 1) := pow2_dvd_pow2 (by omega)
            have hmod2 : ci % 2 = (ci % 2 ^ (j + 1)) % 2 := (Nat.mod_mod_of_dvd ci h2_dvd).symm
            rw [h0, Nat.zero_mod] at hmod2
            have hodd := hci_odd i hi_ge1 hi_lt_N
            omega
          -- In `A_{j+1}` (`j + 1 ≤ N * N < L`), `ci % 2^(j+1) = laver (j + 1) (a % 2^(j+1)) (2^i - 1) ≠ 0`
          have hproj_j1 : ci % 2 ^ (j + 1) = laver (j + 1) (a % 2 ^ (j + 1)) (2 ^ i - 1) := by
            change (laver L a (2 ^ i - 1)) % 2 ^ (j + 1) = _
            rw [laver_proj_le (by omega : j + 1 ≤ L), laver_mod_left]
          apply (bitAt_eq_zero_iff a j).mpr
          rcases Nat.eq_zero_or_pos (a % 2 ^ (j + 1)) with ha0 | hapos
          · rw [ha0]; exact pow2_pos j
          · rcases laver_zero_or_gt hapos (Nat.mod_lt a (pow2_pos (j + 1))) (2 ^ i - 1) with hz | hgt
            · rw [← hproj_j1] at hz; exact False.elim (hci_mod_nz hz)
            · rw [← hproj_j1] at hgt; exact Nat.lt_trans hgt hci_mod_lt
        have hmod_NN : a % 2 ^ (N * N) = a % 2 ^ N := by
          have hsum_NN : N + (N * N - N) = N * N := by omega
          rw [← hsum_NN]
          exact mod_pow2_add_eq_of_bits_zero a N (N * N - N) hbits_a_zero
        have hlt_2N : a % 2 ^ N < 2 ^ N := Nat.mod_lt a (pow2_pos N)
        omega
      · have hJaN_eq : J L a N = L := Nat.le_antisymm (J_le L a N) hJaN_ge
        exact ⟨by omega, fun _ _ => hJaN_eq⟩
    | succ fuelX ihX =>
      intro t x a hfuel hNt htN_le hx1 hx_hi ha_block
      rcases Nat.eq_or_lt_of_le hx_hi with hx_eq_max | hx_lt_max
      · exact ihX t x a (by omega) hNt htN_le hx1 hx_hi ha_block
      · -- Descent step `1 ≤ x < 2^N - 2` (`scaling.tex` lines 55–83)
        rcases Nat.lt_or_ge (J L a N) L with hJaN_lt | hJaN_ge
        · -- First check `t ≤ J L a 0 < t + N`
          have h2N_ge4 : 4 ≤ 2 ^ N := pow2_mono hN_ge2
          have ha1_mod : (a + 1) % 2 ^ (t + N) = 2 ^ t * (x + 1) := by
            have hdiv : a = 2 ^ (t + N) * (a / 2 ^ (t + N)) + a % 2 ^ (t + N) :=
              (Nat.div_add_mod a (2 ^ (t + N))).symm
            rw [ha_block] at hdiv
            have hpos_t : 1 ≤ 2 ^ t := pow2_pos t
            have hsum1 : a + 1 = 2 ^ (t + N) * (a / 2 ^ (t + N)) + 2 ^ t * (x + 1) := by
              rw [Nat.mul_add, Nat.mul_one]
              omega
            have hlt_x1 : 2 ^ t * (x + 1) < 2 ^ (t + N) := by
              rw [Nat.pow_add]
              exact (Nat.mul_lt_mul_left hpos_t).mpr (by omega)
            rw [hsum1, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt_x1]
          have hJa0_ge_t : t ≤ J L a 0 := by
            rw [J_zero_eq_vTrunc_succ]
            apply (pow2_dvd_iff_le_vTrunc L (a + 1) t (by omega)).mp
            apply (mod_pow2_dvd_iff (s := t + N) (k := t) (by omega)).mp
            rw [ha1_mod]
            exact ⟨x + 1, rfl⟩
          have hJa0_lt_tN : J L a 0 < t + N := by
            rcases Nat.lt_or_ge (J L a 0) (t + N) with hlt | hge
            · exact hlt
            · exfalso
              rw [J_zero_eq_vTrunc_succ] at hge
              have hdvd : 2 ^ (t + N) ∣ (a + 1) :=
                (pow2_dvd_iff_le_vTrunc L (a + 1) (t + N) htN_le).mpr hge
              have hmod0 : (a + 1) % 2 ^ (t + N) = 0 := Nat.mod_eq_zero_of_dvd hdvd
              rw [ha1_mod] at hmod0
              have := Nat.mul_pos (pow2_pos t) (show 0 < x + 1 by omega)
              omega
          -- Find a crossing triple `w : α ↦ β ↦ N` with `t < J L a α < t + N ≤ J L a β`
          have hex_crossing :
              ∃ w α β : Nat,
                IsOrbitTriple L w α β N ∧
                t < J L a α ∧ J L a α < t + N ∧ t + N ≤ J L a β := by
            rcases Nat.lt_or_ge (J L a 1) (t + N) with hJa1_lt_tN | hJa1_ge_tN
            · -- Subcase 2: `J L a 1 < t + N` (`scaling.tex` lines 65–71)
              have hJa0_lt_Ja1 : J L a 0 < J L a 1 :=
                J_strictMono_step (Nat.lt_of_lt_of_le hJa0_lt_tN htN_le)
              have ht_lt_Ja1 : t < J L a 1 := by omega
              -- Cannot occur for `m = 0` (`N = 2`), because `1 ≤ x < 2` forces `x = 1`, `J L a 0 = t + 1`, `J L a 1 ≥ t + 2`
              have hm_pos : 1 ≤ m := by
                rcases Nat.eq_zero_or_pos m with hm0 | hmp
                · exfalso
                  have hN2_eq : N = 2 := by rw [hN_def, hm0]; rfl
                  have hx_eq1 : x = 1 := by rw [hN2_eq] at hx_lt_max; omega
                  have ha1_2 : (a + 1) % 2 ^ (t + 2) = 2 ^ (t + 1) := by
                    rw [hN2_eq] at ha1_mod
                    rw [ha1_mod, hx_eq1, Nat.pow_succ]
                  have hdvd_t1 : 2 ^ (t + 1) ∣ (a + 1) :=
                    (mod_pow2_dvd_iff (s := t + 2) (k := t + 1) (by omega)).mp
                      (by rw [ha1_2]; exact Nat.dvd_refl _)
                  have hJa0_ge_t1 : t + 1 ≤ J L a 0 := by
                    rw [J_zero_eq_vTrunc_succ]
                    exact (pow2_dvd_iff_le_vTrunc L (a + 1) (t + 1) (by omega)).mp hdvd_t1
                  omega
                · exact hmp
              -- Show `t + N ≤ J L a (N - 1)` (`scaling.tex` lines 65–66)
              have hJaNm1_ge_tN : t + N ≤ J L a (N - 1) := by
                rcases Nat.lt_or_ge (J L a (N - 1)) (t + N) with hlt_Nm1 | hge_Nm1
                · exfalso
                  have hNm1_unsat : J L a (N - 1) < L := Nat.lt_of_lt_of_le hlt_Nm1 htN_le
                  have hJa_exact_t : ∀ k, k < N → J L a k = t + k := by
                    intro k hkN
                    have h1 : J L a 0 + k ≤ J L a k := by
                      have hunsat_k : J L a k < L :=
                        Nat.lt_of_le_of_lt (J_mono L a (by omega : k ≤ N - 1)) hNm1_unsat
                      have := J_add_le_of_unsat (s := L) (a := a) (t := 0) k (by simpa using hunsat_k)
                      simpa using this
                    have h2 : J L a k + (N - 1 - k) ≤ J L a (N - 1) := by
                      have hsum_k : k + (N - 1 - k) = N - 1 := by omega
                      have := J_add_le_of_unsat (s := L) (a := a) (t := k) (N - 1 - k)
                        (by rw [hsum_k]; exact hNm1_unsat)
                      rw [hsum_k] at this
                      exact this
                    omega
                  have hbits0 : ∀ k, k < N → bitAt a (t + k) = 0 := by
                    intro k hkN
                    exact bit_zero_of_J_eq_lt (hJa_exact_t k hkN) (by omega)
                  have hmod_eq : a % 2 ^ (t + N) = a % 2 ^ t :=
                    mod_pow2_add_eq_of_bits_zero a t N hbits0
                  have hlt_2t : a % 2 ^ t < 2 ^ t := Nat.mod_lt a (pow2_pos t)
                  have hge_2t : 2 ^ t ≤ a % 2 ^ (t + N) := by
                    rw [ha_block]
                    have : 2 ^ t * 1 ≤ 2 ^ t * x := Nat.mul_le_mul_left (2 ^ t) hx1
                    have := pow2_pos t
                    omega
                  omega
                · exact hge_Nm1
              -- Midpoint `N / 2 = 2 ^ (2^m - 1)`
              let kN := 2 ^ m
              have hkN_ge2 : 2 ≤ kN := by
                have := pow2_mono hm_pos
                simpa [kN] using this
              let mid := 2 ^ (kN - 1)
              have h2mid : 2 * mid = N := by
                change 2 * 2 ^ (kN - 1) = 2 ^ kN
                conv => rhs; rw [show kN = (kN - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
              rcases Nat.lt_or_ge (J L a mid) (t + N) with hmid_lt | hmid_ge
              · -- Crossing in `[mid, N - 1]` via `Lemma 10.1` shift triples `[N - 2b, N - b]`
                let δ : Nat → Nat := fun r => N - 2 ^ (kN - 1 - r)
                have hδ0 : δ 0 = mid := by
                  dsimp only [δ, mid]
                  have : N - mid = mid := by omega
                  simpa using this
                have hδ_end : δ (kN - 1) = N - 1 := by
                  dsimp only [δ]
                  rw [Nat.sub_self, Nat.pow_zero]
                let g : Nat → Nat := fun r => J L a (δ r)
                have hg0 : g 0 < t + N := by dsimp only [g]; rw [hδ0]; exact hmid_lt
                have hgend : t + N ≤ g (kN - 1) := by dsimp only [g]; rw [hδ_end]; exact hJaNm1_ge_tN
                rcases exists_crossing_step g (t + N) (kN - 1) hg0 hgend with ⟨r, hr_lt, hgr_lt, hgr1_ge⟩
                -- Construct shift-transported triple `δ r ↦ δ (r + 1) ↦ N`
                let b := 2 ^ (kN - 2 - r)
                have hb_pos : 1 ≤ b := pow2_pos _
                have h2b_eq : 2 * b = 2 ^ (kN - 1 - r) := by
                  conv => rhs; rw [show kN - 1 - r = (kN - 2 - r) + 1 by omega, Nat.pow_succ]
                  omega
                have hδr_eq : δ r = N - 2 * b := by dsimp only [δ]; rw [h2b_eq]
                have hδr1_eq : δ (r + 1) = N - b := by
                  dsimp only [δ, b]
                  have : kN - 1 - (r + 1) = kN - 2 - r := by omega
                  rw [this]
                have h2b_le_mid : 2 * b ≤ mid := by
                  rw [h2b_eq]
                  exact pow2_mono (by omega)
                have hsShift_pos : 1 ≤ N - 2 * b := by omega
                have h2b_pow2 : isPow2 (2 * b) := ⟨kN - 1 - r, h2b_eq⟩
                have h2b_dvd_N : 2 * b ∣ N := by
                  rw [h2b_eq]
                  exact pow2_dvd_pow2 (by omega : kN - 1 - r ≤ kN)
                have h2b_dvd_shift : 2 * b ∣ (N - 2 * b) := by
                  rcases h2b_dvd_N with ⟨q, hq⟩
                  refine ⟨q - 1, ?_⟩
                  rw [Nat.mul_sub_left_distrib, Nat.mul_one, ← hq]
                -- Base triple `2^b - 1 : 0 ↦ b ↦ 2b` at level `L`
                have hw_b : IsOrbitTriple L (2 ^ b - 1) 0 b (2 * b) := by
                  have hb_pow2 : isPow2 b := isPow2_two_pow _
                  have hc0 : crit L (2 ^ b - 1) = 0 := by
                    apply (vTrunc_eq_iff (Nat.zero_le L)).mpr
                    refine ⟨Nat.one_dvd _, fun _ h2 => ?_⟩
                    have hb_even : 2 ∣ 2 ^ b := by
                      conv => rhs; rw [show b = (b - 1) + 1 by omega, Nat.pow_succ]
                      exact ⟨2 ^ (b - 1), Nat.mul_comm _ _⟩
                    rcases h2 with ⟨q1, hq1⟩
                    rcases hb_even with ⟨q2, hq2⟩
                    have := pow2_pos b
                    change 2 ^ b - 1 = 2 * q1 at hq1
                    omega
                  refine ⟨hc0, ?_, ?_⟩
                  · have h0 := lemma_10_1_shift_trans (l := L) (t := b) (d := b) (i := 0)
                      hb_pow2 (Nat.dvd_refl b) hb_pos (Nat.zero_le b) (by omega)
                    simpa using h0
                  · have h1 := lemma_10_1_shift_trans (l := L) (t := b) (d := b) (i := b)
                      hb_pow2 (Nat.dvd_refl b) hb_pos (Nat.le_refl b) (by omega)
                    omega
                -- Transport by `T_s = 2^(N - 2b) - 1`
                let Ts := 2 ^ (N - 2 * b) - 1
                have hTs0 : J L Ts 0 = δ r := by
                  rw [lemma_10_1_shift_trans h2b_pow2 h2b_dvd_shift hsShift_pos
                    (Nat.zero_le _) (by omega), Nat.add_zero, hδr_eq]
                have hTsb : J L Ts b = δ (r + 1) := by
                  rw [lemma_10_1_shift_trans h2b_pow2 h2b_dvd_shift hsShift_pos
                    (by omega) (by omega), hδr1_eq]
                  omega
                have hTs2b : J L Ts (2 * b) = N := by
                  rw [lemma_10_1_shift_trans h2b_pow2 h2b_dvd_shift hsShift_pos
                    (Nat.le_refl _) (by omega)]
                  omega
                have hw_tr := orbitTriple_transport Ts hw_b
                rw [hTs0, hTsb, hTs2b] at hw_tr
                have h1_le_δr : 1 ≤ δ r := by rw [hδr_eq]; omega
                have ht_lt_Jδr : t < J L a (δ r) :=
                  Nat.lt_of_lt_of_le ht_lt_Ja1 (J_mono L a h1_le_δr)
                exact ⟨rowApp L Ts (2 ^ b - 1), δ r, δ (r + 1), hw_tr, ht_lt_Jδr, hgr_lt, hgr1_ge⟩
              · -- Crossing in `[1, mid]` via stage-`m` triples (11.1) in reverse index order
                let γ : Nat → Nat := fun r => 2 ^ (kN - 2 ^ (m - r))
                have hγ0 : γ 0 = 1 := by
                  dsimp only [γ, kN]
                  rw [Nat.sub_zero, Nat.sub_self, Nat.pow_zero]
                have hγm : γ m = mid := by
                  dsimp only [γ, mid]
                  rw [Nat.sub_self, Nat.pow_zero]
                let g : Nat → Nat := fun r => J L a (γ r)
                have hg0 : g 0 < t + N := by dsimp only [g]; rw [hγ0]; exact hJa1_lt_tN
                have hgm : t + N ≤ g m := by dsimp only [g]; rw [hγm]; exact hmid_ge
                rcases exists_crossing_step g (t + N) m hg0 hgm with ⟨r, hrm, hgr_lt, hgr1_ge⟩
                let j := m - 1 - r
                have hjm : j < m := by omega
                have hγr_eq : γ r = tripleAlpha m j := by
                  dsimp only [γ, tripleAlpha, kN, j]
                  have : m - r = (m - 1 - r) + 1 := by omega
                  rw [this]
                have hγr1_eq : γ (r + 1) = tripleBeta m j := by
                  dsimp only [γ, tripleBeta, kN, j]
                  have : m - (r + 1) = m - 1 - r := by omega
                  rw [this]
                rcases hTriples j L hjm hL_gt_NN with ⟨w, hw_tr⟩
                have h1_le_α : 1 ≤ tripleAlpha m j := pow2_pos _
                have ht_lt_Jα : t < J L a (tripleAlpha m j) :=
                  Nat.lt_of_lt_of_le ht_lt_Ja1 (J_mono L a h1_le_α)
                dsimp only [g] at hgr_lt hgr1_ge
                rw [hγr_eq] at hgr_lt
                rw [hγr1_eq] at hgr1_ge
                exact ⟨w, tripleAlpha m j, tripleBeta m j, hw_tr, ht_lt_Jα, hgr_lt, hgr1_ge⟩
            · -- Subcase 1: `t + N ≤ J L a 1` (`scaling.tex` lines 60–64)
              -- First show `J L a 0 ≠ t` (since `J L a 0 = t` and `J L a 1 ≥ t + N` forces `x = 2^N - 2`)
              have ht_lt_Ja0 : t < J L a 0 := by
                rcases Nat.eq_or_lt_of_le hJa0_ge_t with hJa0_eq_t | hgt
                · exfalso
                  have hbt0 : bitAt a t = 0 := bit_zero_of_J_eq_lt hJa0_eq_t.symm (by omega)
                  have hlow_ones : ∀ j, j < t → bitAt a j = 1 := by
                    have hdvd_t : 2 ^ t ∣ (a + 1) := by
                      apply (pow2_dvd_iff_le_vTrunc L (a + 1) t (by omega)).mpr
                      rw [← J_zero_eq_vTrunc_succ, hJa0_eq_t.symm]
                      exact Nat.le_refl t
                    rcases hdvd_t with ⟨qm, hqm⟩
                    have hqm_pos : 1 ≤ qm := by
                      rcases Nat.eq_zero_or_pos qm with rfl | hp
                      · rw [Nat.mul_zero] at hqm; omega
                      · exact hp
                    have h2t_pos : 1 ≤ 2 ^ t := pow2_pos t
                    have h2t_le : 2 ^ t ≤ 2 ^ t * qm := by
                      have := Nat.mul_le_mul_left (2 ^ t) hqm_pos
                      simpa using this
                    have ha_eq : a = 2 ^ t * (qm - 1) + (2 ^ t - 1) := by
                      rw [Nat.mul_sub_left_distrib, Nat.mul_one]
                      omega
                    have ha_mod_t : a % 2 ^ t = 2 ^ t - 1 := by
                      rw [ha_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
                    exact (low_bits_all_ones_iff a t).mpr ha_mod_t
                  have hmid_ones : ∀ j, t < j → j < t + N → bitAt a j = 1 := by
                    intro j htj hjtN
                    have hsz : t + N ≤ secondZeroBit L a := by
                      rw [← corollary_10_3_secondbit_char]
                      exact hJa1_ge_tN
                    have hnot : ¬ (vTrunc L (a + 1) < j ∧ bitAt a j = 0) :=
                      findBelow_min (Nat.lt_of_lt_of_le hjtN hsz)
                    have hvt_eq : vTrunc L (a + 1) = t := by
                      rw [← J_zero_eq_vTrunc_succ]; exact hJa0_eq_t.symm
                    rw [hvt_eq] at hnot
                    have hlt2 := bitAt_lt_two a j
                    rcases Nat.eq_zero_or_pos (bitAt a j) with hz0 | hpos
                    · exact False.elim (hnot ⟨htj, hz0⟩)
                    · omega
                  -- Reconstruct `a % 2^(t + N) = 2^(t + N) - 1 - 2^t`
                  have h_upto : ∀ k, t < k → k ≤ t + N → a % 2 ^ k = 2 ^ k - 1 - 2 ^ t := by
                    intro k htk hk_le
                    induction k with
                    | zero => omega
                    | succ k ihk =>
                      rw [mod_pow2_succ_eq a k]
                      rcases Nat.eq_or_lt_of_le (show t ≤ k by omega) with rfl | hgt_k
                      · rw [hbt0, Nat.mul_zero, Nat.add_zero,
                          (low_bits_all_ones_iff a t).mp hlow_ones, Nat.pow_succ]
                        have := pow2_pos t
                        omega
                      · rw [ihk hgt_k (by omega), hmid_ones k hgt_k hk_le, Nat.mul_one, Nat.pow_succ]
                        have := pow2_strictMono hgt_k
                        omega
                  have hmod_max : a % 2 ^ (t + N) = 2 ^ (t + N) - 1 - 2 ^ t :=
                    h_upto (t + N) (by omega) (Nat.le_refl _)
                  rw [ha_block, Nat.pow_add] at hmod_max
                  -- `2^t * x + 2^t - 1 = 2^t * 2^N - 1 - 2^t` implies `2^t * (x + 2) = 2^t * 2^N`
                  have hpos_t : 1 ≤ 2 ^ t := pow2_pos t
                  have h2t_le_prod : 2 ^ t * 2 ≤ 2 ^ t * 2 ^ N :=
                    Nat.mul_le_mul_left (2 ^ t) (by omega)
                  have hmul_eq : 2 ^ t * (x + 2) = 2 ^ t * 2 ^ N := by
                    rw [Nat.mul_add]
                    omega
                  have hx2 : x + 2 = 2 ^ N := Nat.eq_of_mul_eq_mul_left hpos_t hmul_eq
                  omega
                · exact hgt
              -- Verify `2^N - 3 : 0 ↦ 1 ↦ N` at level `L` (`scaling.tex` lines 63–64)
              let w3 := 2 ^ N - 3
              have hw3_crit : crit L w3 = 0 := by
                apply (vTrunc_eq_iff (Nat.zero_le L)).mpr
                refine ⟨Nat.one_dvd _, fun _ h2 => ?_⟩
                have h4_dvd : 4 ∣ 2 ^ N := by
                  change 2 ^ 2 ∣ 2 ^ N
                  exact pow2_dvd_pow2 hN_ge2
                rcases h2 with ⟨q1, hq1⟩
                rcases h4_dvd with ⟨q2, hq2⟩
                change 2 ^ N - 3 = 2 * q1 at hq1
                omega
              have hw3_0 : J L w3 0 = 1 := by
                rw [J_zero_eq_vTrunc_succ]
                have hsum3 : w3 + 1 = 2 ^ N - 2 := by omega
                rw [hsum3]
                apply (vTrunc_eq_iff (show 1 ≤ L by omega)).mpr
                have hexp : 2 ^ N - 2 = 2 * (2 ^ (N - 1) - 1) := by
                  rw [Nat.mul_sub_left_distrib, Nat.mul_one]
                  have : 2 * 2 ^ (N - 1) = 2 ^ N := by
                    conv => rhs; rw [show N = (N - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
                  rw [this]
                refine ⟨⟨2 ^ (N - 1) - 1, hexp⟩, fun _ h4 => ?_⟩
                rcases h4 with ⟨q1, hq1⟩
                have hge2_Nm1 : 2 ≤ 2 ^ (N - 1) := by
                  have := pow2_mono (show 1 ≤ N - 1 by omega)
                  simpa using this
                have hdiv_even : 2 ∣ 2 ^ (N - 1) := by
                  conv => rhs; rw [show N - 1 = (N - 2) + 1 by omega, Nat.pow_succ]
                  exact ⟨2 ^ (N - 2), Nat.mul_comm _ _⟩
                rcases hdiv_even with ⟨q2, hq2⟩
                change 2 ^ N - 2 = 4 * q1 at hq1
                omega
              have hw3_1 : J L w3 1 = N := by
                rw [corollary_10_3_secondbit_char]
                unfold secondZeroBit
                have hvt1 : vTrunc L (w3 + 1) = 1 := by
                  rw [← J_zero_eq_vTrunc_succ]; exact hw3_0
                rw [hvt1]
                -- Bits of `w3 = 2^N - 3 = (2^N - 1) - 2^1`: bit `N` is `0`, and bits `2 .. N - 1` are `1`!
                have hbitN_0 : bitAt w3 N = 0 :=
                  (bitAt_eq_zero_iff w3 N).mpr (by
                    rw [Nat.mod_eq_of_lt (show w3 < 2 ^ (N + 1) by
                      have := pow2_strictMono (Nat.lt_succ_self N); omega)]
                    omega)
                have hbits_2_N : ∀ j, 1 < j → j < N → bitAt w3 j = 1 := by
                  intro j h1j hjN
                  have hmod_j1 : w3 % 2 ^ (j + 1) = 2 ^ (j + 1) - 3 := by
                    rcases pow2_dvd_pow2 (show j + 1 ≤ N by omega) with ⟨qm, hqm⟩
                    have hqm_pos : 1 ≤ qm := by
                      rcases Nat.eq_zero_or_pos qm with rfl | hp
                      · rw [Nat.mul_zero] at hqm; omega
                      · exact hp
                    have hge8 : 8 ≤ 2 ^ (j + 1) := by
                      have := pow2_mono (show 3 ≤ j + 1 by omega)
                      simpa using this
                    have hle_mul : 2 ^ (j + 1) ≤ 2 ^ (j + 1) * qm := by
                      have := Nat.mul_le_mul_left (2 ^ (j + 1)) hqm_pos
                      simpa using this
                    have hrew : w3 = 2 ^ (j + 1) * (qm - 1) + (2 ^ (j + 1) - 3) := by
                      dsimp only [w3]
                      rw [Nat.mul_sub_left_distrib, Nat.mul_one, ← hqm]
                      omega
                    rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
                  have hlt2 := bitAt_lt_two w3 j
                  rcases Nat.eq_zero_or_pos (bitAt w3 j) with hz0 | hpos
                  · exfalso
                    have hlt_2j := (bitAt_eq_zero_iff w3 j).mp hz0
                    rw [hmod_j1, Nat.pow_succ] at hlt_2j
                    have : 4 ≤ 2 ^ j := by
                      have := pow2_mono (show 2 ≤ j by omega)
                      simpa using this
                    omega
                  · omega
                have hle_N : findBelow L (fun q => 1 < q ∧ bitAt w3 q = 0) ≤ N :=
                  findBelow_lt_of_exists (by omega : N < L) ⟨by omega, hbitN_0⟩
                rcases Nat.eq_or_lt_of_le hle_N with heq | hlt
                · exact heq
                · exfalso
                  rcases findBelow_spec (by omega : findBelow L (fun q => 1 < q ∧ bitAt w3 q = 0) < L)
                    with ⟨hgt1, hb0⟩
                  have hb1 := hbits_2_N _ hgt1 hlt
                  omega
              exact ⟨w3, 0, 1, ⟨hw3_crit, hw3_0, hw3_1⟩, ht_lt_Ja0, hJa0_lt_tN, hJa1_ge_tN⟩
          -- Apply the crossing triple `w : α ↦ β ↦ N` (`scaling.tex` lines 73–83)
          rcases hex_crossing with ⟨w, α, β, hw_tr, ht_lt_Jα, hJα_lt_tN, hJβ_ge_tN⟩
          let K := rowApp L a w
          have hK_def : K = laver L a w := rfl
          have hvK : vTrunc L K = J L a α := by
            change crit L K = J L a α
            rw [crit_rowApp, hw_tr.1]
          have h2t1_dvd_K : 2 ^ (t + 1) ∣ K :=
            (pow2_dvd_iff_le_vTrunc L K (t + 1) (by omega)).mpr (by rw [hvK]; omega)
          have h2t_dvd_K : 2 ^ t ∣ K :=
            Nat.dvd_trans (pow2_dvd_pow2 (Nat.le_succ t)) h2t1_dvd_K
          have h2tN_ndvd_K : ¬ (2 ^ (t + N) ∣ K) := by
            intro hbad
            have hle := (pow2_dvd_iff_le_vTrunc L K (t + N) htN_le).mp hbad
            omega
          -- Write `K % 2^(t + N) = 2^t * x'` with `x'` even, `x < x' ≤ 2^N - 2`
          have h2t1_dvd_Kmod : 2 ^ (t + 1) ∣ (K % 2 ^ (t + N)) :=
            (mod_pow2_dvd_iff (s := t + N) (k := t + 1) (by omega)).mpr h2t1_dvd_K
          rcases h2t1_dvd_Kmod with ⟨xhalf, hxhalf⟩
          let x' := 2 * xhalf
          have hKmod_eq : K % 2 ^ (t + N) = 2 ^ t * x' := by
            rw [hxhalf, Nat.pow_succ]
            dsimp only [x']
            rw [Nat.mul_assoc]
          have hx'_pos : 2 ≤ x' := by
            rcases Nat.eq_zero_or_pos xhalf with rfl | hp
            · exfalso
              rw [Nat.mul_zero] at hxhalf
              exact h2tN_ndvd_K (Nat.dvd_of_mod_eq_zero hxhalf)
            · dsimp only [x']; omega
          have hx'_le_max : x' ≤ 2 ^ N - 2 := by
            have hlt_Kmod : K % 2 ^ (t + N) < 2 ^ t * 2 ^ N := by
              rw [← Nat.pow_add]
              exact Nat.mod_lt K (pow2_pos (t + N))
            rw [hKmod_eq] at hlt_Kmod
            have hlt_2N : x' < 2 ^ N := (Nat.mul_lt_mul_left (pow2_pos t)).mp hlt_Kmod
            have h2N_even : (2 ^ N) % 2 = 0 := by
              conv => lhs; arg 1; rw [show N = (N - 1) + 1 by omega, Nat.pow_succ]
              exact Nat.mul_mod_left _ _
            have hx'_even : x' % 2 = 0 := by dsimp only [x']; omega
            omega
          -- `K % 2^(t + N)` is a nonzero output of `a % 2^(t + N)` in `A_{t + N}`, so `x < x'`!
          have hx_lt_x' : x < x' := by
            have hproj_tN : K % 2 ^ (t + N) = laver (t + N) (a % 2 ^ (t + N)) w := by
              rw [hK_def, laver_proj_le htN_le, laver_mod_left]
            have ha_mod_pos : 1 ≤ a % 2 ^ (t + N) := by
              rw [ha_block]
              have : 2 ^ t * 1 ≤ 2 ^ t * x := Nat.mul_le_mul_left (2 ^ t) hx1
              have := pow2_pos t
              omega
            rcases laver_zero_or_gt ha_mod_pos (Nat.mod_lt a (pow2_pos (t + N))) w with hz | hgt
            · rw [← hproj_tN] at hz
              exact False.elim (h2tN_ndvd_K (Nat.dvd_of_mod_eq_zero hz))
            · rw [← hproj_tN, ha_block, hKmod_eq] at hgt
              rcases Nat.lt_or_ge x x' with h | hge
              · exact h
              · exfalso
                have := Nat.mul_le_mul_left (2 ^ t) hge
                have := pow2_pos t
                omega
          let a' := K + 2 ^ t - 1
          have ha'_block : a' % 2 ^ (t + N) = 2 ^ t * x' + 2 ^ t - 1 := by
            have hdiv : K = 2 ^ (t + N) * (K / 2 ^ (t + N)) + K % 2 ^ (t + N) :=
              (Nat.div_add_mod K (2 ^ (t + N))).symm
            rw [hKmod_eq] at hdiv
            have hpos_t : 1 ≤ 2 ^ t := pow2_pos t
            have hsum_a' : a' = 2 ^ (t + N) * (K / 2 ^ (t + N)) + (2 ^ t * x' + 2 ^ t - 1) := by
              dsimp only [a']
              omega
            have hlt_rem : 2 ^ t * x' + 2 ^ t - 1 < 2 ^ (t + N) := by
              rw [Nat.pow_add]
              have : 2 ^ t * (x' + 1) ≤ 2 ^ t * 2 ^ N :=
                Nat.mul_le_mul_left (2 ^ t) (by omega)
              rw [Nat.mul_add, Nat.mul_one] at this
              omega
            rw [hsum_a', Nat.mul_add_mod, Nat.mod_eq_of_lt hlt_rem]
          -- Inheritance of `2^N < a' % 2^(N*N)` when `t = 0` (`scaling.tex` lines 77–79)
          have h_inherit_t0 : t = 0 → 2 ^ N < a % 2 ^ (N * N) → 2 ^ N < a' % 2 ^ (N * N) := by
            intro ht0 hgt_2N
            have ha'_eq_K : a' = K := by dsimp only [a']; rw [ht0, Nat.pow_zero]; omega
            rw [ha'_eq_K]
            have hK_NN_nz : K % 2 ^ (N * N) ≠ 0 := by
              intro h0
              have hdvd_NN : 2 ^ (N * N) ∣ K := Nat.dvd_of_mod_eq_zero h0
              have hle_vK := (pow2_dvd_iff_le_vTrunc L K (N * N) (Nat.le_of_lt hL_gt_NN)).mp hdvd_NN
              rw [hvK] at hle_vK
              rw [ht0, Nat.zero_add] at hJα_lt_tN
              omega
            have hproj_NN : K % 2 ^ (N * N) = laver (N * N) (a % 2 ^ (N * N)) w := by
              rw [hK_def, laver_proj_le (Nat.le_of_lt hL_gt_NN), laver_mod_left]
            rcases laver_zero_or_gt (by have := pow2_pos N; omega)
              (Nat.mod_lt a (pow2_pos (N * N))) w with hz | hgt
            · rw [← hproj_NN] at hz; exact False.elim (hK_NN_nz hz)
            · rw [← hproj_NN] at hgt; exact Nat.lt_trans hgt_2N hgt
          -- Apply `Corollary 10.3` and `(3.2a)` (`scaling.tex` eq. (11.3))
          have hcor := corollary_10_3_secondbit (l := L) (N := N) (t := t) (K := K)
            hN_pow2 hNt htN_le h2t_dvd_K
          have hJa'_le_JK : J L a' N ≤ J L K (t + N) := hcor.2.1
          have hJK_le_Ja : J L K (t + N) ≤ J L a N := by
            have heq_JaN : J L a N = J L K (J L a β) := by
              conv => lhs; rw [← hw_tr.2.2]
              exact (J_rowApp_apply L a w β).symm
            rw [heq_JaN]
            exact J_mono L K hJβ_ge_tN
          rcases ihX t x' a' (by omega) hNt htN_le (by omega) hx'_le_max ha'_block
            with ⟨hih_bound, hih_t0⟩
          refine ⟨Nat.le_trans hih_bound (Nat.le_trans hJa'_le_JK hJK_le_Ja), ?_⟩
          intro ht0 hrem_gt
          have ha'N_L : J L a' N = L := hih_t0 ht0 (h_inherit_t0 ht0 hrem_gt)
          have hle_L : J L a N ≤ L := J_le L a N
          omega
        · have hJaN_eq : J L a N = L := Nat.le_antisymm (J_le L a N) hJaN_ge
          exact ⟨by omega, fun _ _ => hJaN_eq⟩
  have h_block_all : ∀ t x a : Nat, N ∣ t → t + N ≤ L →
      1 ≤ x → x ≤ 2 ^ N - 2 →
      a % 2 ^ (t + N) = 2 ^ t * x + 2 ^ t - 1 →
      min L (t + N * N) ≤ J L a N ∧
      (t = 0 → 2 ^ N < a % 2 ^ (N * N) → J L a N = L) :=
    fun t x a hNt htN hx1 hxhi hblk =>
      h_block (2 ^ N - 2 - x) t x a (Nat.le_refl _) hNt htN hx1 hxhi hblk
  -- Part 2: Repeating bits (`scaling.tex` lines 85–111)
  let Y := 2 ^ N - 1
  have hY_def : Y = 2 ^ N - 1 := rfl
  have h2N_ge4 : 4 ≤ 2 ^ N := pow2_mono hN_ge2
  have hY_ge3 : 3 ≤ Y := by omega
  have h2NN_lt_2L : 2 ^ (N * N) < 2 ^ L := pow2_strictMono hL_gt_NN
  -- Claim: for `1 ≤ z < Y` and `1 ≤ u ≤ Y`, `laver L (stutterBits N z) u = C + 2^t * u`
  -- hence at `u = Y`, `laver L (stutterBits N z) Y = stutterBits N (z + 1)`!
  have h_stutter_step : ∀ z : Nat, 1 ≤ z → z < Y →
      laver L (stutterBits N z) Y = stutterBits N (z + 1) := by
    intro z hz1 hzY
    rcases stutterBits_trailing_ones hN_ge2 hz1 hzY with
      ⟨hv_lt_N, C, hdvd_C, hFz, hFz1, hC_gt_t0⟩
    let v := vTrunc N (z + 1)
    let t := N * v
    have ht_def : t = N * v := rfl
    change v < N at hv_lt_N
    change 2 ^ (t + N) ∣ C at hdvd_C
    change stutterBits N z = C + 2 ^ t - 1 at hFz
    change stutterBits N (z + 1) = C + 2 ^ t * Y at hFz1
    change t = 0 → 2 ^ N < C at hC_gt_t0
    have hNt : N ∣ t := ⟨v, ht_def⟩
    have htN_le_NN : t + N ≤ N * N := by
      have h1 : N * (v + 1) ≤ N * N := Nat.mul_le_mul_left N hv_lt_N
      rw [Nat.mul_add, Nat.mul_one] at h1
      omega
    have htN_le_L : t + N ≤ L := by omega
    have hFz1_lt_NN : C + 2 ^ t * Y < 2 ^ (N * N) := by
      rw [← hFz1]
      exact stutterBits_lt N (z + 1)
    have h_u_claim : ∀ u : Nat, 1 ≤ u → u ≤ Y →
        laver L (stutterBits N z) u = C + 2 ^ t * u := by
      intro u hu1 huY
      induction u with
      | zero => omega
      | succ u ihu =>
        rcases Nat.eq_zero_or_pos u with rfl | hupos
        · rw [laver_one_right, hFz, Nat.mul_one]
          have hpos_t : 1 ≤ 2 ^ t := pow2_pos t
          have hsum : C + 2 ^ t - 1 + 1 = C + 2 ^ t := by omega
          have hlt_2L : C + 2 ^ t < 2 ^ L := by
            have : 2 ^ t * 1 ≤ 2 ^ t * Y := Nat.mul_le_mul_left (2 ^ t) (by omega)
            omega
          rw [hsum, Nat.mod_eq_of_lt hlt_2L]
        · have hu_le_max : u ≤ 2 ^ N - 2 := by omega
          rw [laver_succ_right, ihu hupos (by omega)]
          let K := C + 2 ^ t * u
          have hFz_succ : stutterBits N z + 1 = C + 2 ^ t := by
            have := pow2_pos t
            omega
          rw [hFz_succ]
          -- Apply block bound to `a' = K + 2^t - 1` (`x = u ∈ [1, 2^N - 2]`)
          let a' := K + 2 ^ t - 1
          have ha'_mod : a' % 2 ^ (t + N) = 2 ^ t * u + 2 ^ t - 1 := by
            rcases hdvd_C with ⟨qC, hqC⟩
            have hpos_t : 1 ≤ 2 ^ t := pow2_pos t
            have ha'_eq : a' = 2 ^ (t + N) * qC + (2 ^ t * u + 2 ^ t - 1) := by
              dsimp only [a', K]
              rw [hqC]
              omega
            have hrem_lt : 2 ^ t * u + 2 ^ t - 1 < 2 ^ (t + N) := by
              rw [Nat.pow_add]
              have : 2 ^ t * (u + 1) ≤ 2 ^ t * 2 ^ N :=
                Nat.mul_le_mul_left (2 ^ t) (by omega)
              rw [Nat.mul_add, Nat.mul_one] at this
              omega
            rw [ha'_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]
          have ha'N_eq_L : J L a' N = L := by
            rcases h_block_all t u a' hNt htN_le_L hupos hu_le_max ha'_mod with ⟨hbd, ht0_bd⟩
            rcases Nat.eq_zero_or_pos t with ht0 | ht_pos
            · apply ht0_bd ht0
              have hC_gt := hC_gt_t0 ht0
              have ha'_val : a' = C + u := by
                dsimp only [a', K]
                rw [ht0, Nat.pow_zero, Nat.one_mul]
                omega
              have ha'_lt_NN : C + u < 2 ^ (N * N) := by
                rw [ht0, Nat.pow_zero, Nat.one_mul] at hFz1_lt_NN
                omega
              rw [ha'_val, Nat.mod_eq_of_lt ha'_lt_NN]
              omega
            · -- `t > 0` with `N ∣ t` implies `N ≤ t`, so `t + N * N ≥ N + N * N > N * N + 1 = L`
              have hN_le_t : N ≤ t := Nat.le_of_dvd ht_pos hNt
              have hL_le : L ≤ J L a' N := by omega
              exact Nat.le_antisymm (J_le L a' N) hL_le
          -- Apply `Corollary 10.3` to `(L, N, t, K)` with `u_val = J L a' N = L`
          have h2t_dvd_K : 2 ^ t ∣ K := by
            rcases hdvd_C with ⟨qC, hqC⟩
            rcases pow2_dvd_pow2 (Nat.le_add_right t N) with ⟨qN, hqN⟩
            refine ⟨qN * qC + u, ?_⟩
            dsimp only [K]
            rw [hqC, hqN, Nat.mul_add, Nat.mul_assoc]
          have hcor := corollary_10_3_secondbit (l := L) (N := N) (t := t) (K := K)
            hN_pow2 hNt htN_le_L h2t_dvd_K
          have hJLK_eq_L : J L K (t + N) = L := by
            have h1 : J L a' N ≤ J L K (t + N) := hcor.2.1
            have h2 : J L K (t + N) ≤ L := J_le L K (t + N)
            omega
          have hK_2t_eq : laver L K (2 ^ t) = K + 2 ^ t := by
            have hmod_u := hcor.2.2
            change (laver L K (2 ^ t)) % 2 ^ (J L a' N) = (K + 2 ^ t) % 2 ^ (J L a' N) at hmod_u
            rw [ha'N_eq_L] at hmod_u
            have hlt1 : laver L K (2 ^ t) < 2 ^ L := laver_lt L K (2 ^ t)
            have hlt2 : K + 2 ^ t < 2 ^ L := by
              have hsum_K : K + 2 ^ t = C + 2 ^ t * (u + 1) := by
                dsimp only [K]; rw [Nat.mul_succ]; omega
              have hle_Y : C + 2 ^ t * (u + 1) ≤ C + 2 ^ t * Y := by
                have := Nat.mul_le_mul_left (2 ^ t) huY
                omega
              omega
            rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hmod_u
            exact hmod_u
          have hperK_dvd_tN : period L K ∣ 2 ^ (t + N) := by
            have hdvd_2L : 2 ^ L ∣ laver L K (2 ^ (t + N)) :=
              (pow2_dvd_iff_le_vTrunc L (laver L K (2 ^ (t + N))) L (Nat.le_refl L)).mpr
                (by change L ≤ J L K (t + N); omega)
            have hl0 : laver L K (2 ^ (t + N)) = 0 := by
              have hlt := laver_lt L K (2 ^ (t + N))
              rcases hdvd_2L with ⟨q, hq⟩
              rcases q with _ | q'
              · rw [Nat.mul_zero] at hq; exact hq
              · exfalso
                have : 2 ^ L * 1 ≤ 2 ^ L * (q' + 1) := Nat.mul_le_mul_left (2 ^ L) (by omega)
                omega
            exact (laver_eq_zero_iff_period_dvd L K (2 ^ (t + N))).mp hl0
          have hperK_dvd_C : period L K ∣ C := Nat.dvd_trans hperK_dvd_tN hdvd_C
          -- `laver L K (C + 2^t) = laver L K (2^t) = K + 2^t = C + 2^t * (u + 1)`
          change laver L K (C + 2 ^ t) = C + 2 ^ t * (u + 1)
          rw [laver_mod_period L K (C + 2 ^ t)]
          have hmod_C : (C + 2 ^ t) % period L K = (2 ^ t) % period L K := by
            rcases hperK_dvd_C with ⟨q, hq⟩
            conv => lhs; arg 1; arg 1; rw [hq]
            rw [Nat.mul_add_mod]
          rw [hmod_C, ← laver_mod_period L K (2 ^ t), hK_2t_eq]
          dsimp only [K]
          rw [Nat.mul_succ]
          omega
    rw [h_u_claim Y (by omega) (Nat.le_refl Y), ← hFz1]
  -- Deduce `(Y - 1) * z = stutterBits N z` for `1 ≤ z ≤ Y` (`scaling.tex` lines 105–106)
  have h_Ym1_row : ∀ z : Nat, 1 ≤ z → z ≤ Y →
      laver L (Y - 1) z = stutterBits N z := by
    intro z hz1 hzY
    induction z with
    | zero => omega
    | succ z ihz =>
      rcases Nat.eq_zero_or_pos z with rfl | hzpos
      · rw [laver_one_right, stutterBits_one (by omega)]
        have hsum : Y - 1 + 1 = Y := by omega
        have hY_lt : Y < 2 ^ L := by
          have : 2 ^ N < 2 ^ L := pow2_strictMono (by omega)
          omega
        rw [hsum, ← hY_def, Nat.mod_eq_of_lt hY_lt]
      · rw [laver_succ_right, ihz hzpos (by omega)]
        have hsum : Y - 1 + 1 = Y := by omega
        rw [hsum]
        exact h_stutter_step z hzpos hzY
  -- Evaluate `J L (2^N - 2) i = N * i` for `0 ≤ i ≤ N` (`scaling.tex` lines 107–110)
  have h_JL_scale : ∀ i : Nat, i ≤ N → J L (2 ^ N - 2) i = N * i := by
    have hYm1_eq : 2 ^ N - 2 = Y - 1 := by omega
    rw [hYm1_eq]
    intro i hiN
    rcases Nat.eq_or_lt_of_le hiN with rfl | hi_lt_N
    · -- Endpoint `i = N` (`scaling.tex` lines 108–110)
      have hJ_Ym1_0 : J L (Y - 1) 0 = 0 := by
        rw [J_zero_eq_vTrunc_succ, show Y - 1 + 1 = Y by omega]
        apply (vTrunc_eq_iff (Nat.zero_le L)).mpr
        refine ⟨Nat.one_dvd _, fun _ h2 => ?_⟩
        have h2_dvd_2N : 2 ∣ 2 ^ N := by
          conv => rhs; rw [show N = (N - 1) + 1 by omega, Nat.pow_succ]
          exact ⟨2 ^ (N - 1), Nat.mul_comm _ _⟩
        rcases h2 with ⟨q1, hq1⟩
        rcases h2_dvd_2N with ⟨q2, hq2⟩
        change Y = 2 * q1 at hq1
        omega
      have hJ_Y_0 : J L Y 0 = N := by
        rw [J_zero_eq_vTrunc_succ, show Y + 1 = 2 ^ N by omega, vTrunc_two_pow]
        omega
      have hl_Ym1_Y : rowApp L (Y - 1) Y = 2 ^ (N * N) - 1 := by
        change laver L (Y - 1) Y = 2 ^ (N * N) - 1
        rw [h_Ym1_row Y (by omega) (Nat.le_refl Y), hY_def, stutterBits_all_ones]
      have hact := J_rowApp_apply L (Y - 1) Y 0
      rw [hl_Ym1_Y, hJ_Ym1_0, hJ_Y_0] at hact
      rw [← hact, J_zero_eq_vTrunc_succ,
        show 2 ^ (N * N) - 1 + 1 = 2 ^ (N * N) by have := pow2_pos (N * N); omega,
        vTrunc_two_pow]
      omega
    · -- `0 ≤ i < N` (`scaling.tex` line 107)
      have h2i_le_Y : 2 ^ i ≤ Y := by
        have h1 : 2 ^ i ≤ 2 ^ (N - 1) := pow2_mono (by omega)
        have h2 : 2 ^ N = 2 ^ (N - 1) * 2 := by
          conv => lhs; rw [show N = (N - 1) + 1 by omega, Nat.pow_succ]
        have := pow2_pos (N - 1)
        omega
      simp only [J]
      rw [h_Ym1_row (2 ^ i) (pow2_pos i) h2i_le_Y, stutterBits_pow2 hi_lt_N]
      apply (vTrunc_eq_iff (show N * i ≤ L by
        have := Nat.mul_le_mul_left N (Nat.le_of_lt hi_lt_N); omega)).mpr
      refine ⟨⟨2 ^ N - 1, Nat.mul_comm _ _⟩, fun _ hbad => ?_⟩
      rw [Nat.pow_succ] at hbad
      rcases hbad with ⟨q1, hq1⟩
      have heq_odd : 2 ^ N - 1 = 2 * q1 :=
        Nat.eq_of_mul_eq_mul_left (pow2_pos (N * i))
          (by rw [Nat.mul_comm (2 ^ N - 1) _, Nat.mul_assoc] at hq1; exact hq1)
      have h2_dvd_2N : 2 ∣ 2 ^ N := by
        conv => rhs; rw [show N = (N - 1) + 1 by omega, Nat.pow_succ]
        exact ⟨2 ^ (N - 1), Nat.mul_comm _ _⟩
      rcases h2_dvd_2N with ⟨q2, hq2⟩
      omega
  -- Lift from `L = N * N + 1` to any `l > N * N` (`L ≤ l`)
  have h_Jl_scale : ∀ l i : Nat, N * N < l → i ≤ N → J l (2 ^ N - 2) i = N * i := by
    intro l i hl_gt hiN
    have hL_le_l : L ≤ l := hl_gt
    have hproj := J_proj_le hL_le_l (2 ^ N - 2) i
    rw [h_JL_scale i hiN] at hproj
    have hNi_le_NN : N * i ≤ N * N := Nat.mul_le_mul_left N hiN
    omega
  exact ⟨h_block_all, h_Jl_scale⟩

private theorem scaleStageInvariant_all : ∀ m : Nat, ScaleStageInvariant m
  | 0 => by
    have hvac : ∀ j l : Nat, j < 0 → scaleN 0 * scaleN 0 < l →
        ∃ w : Nat, IsOrbitTriple l w (tripleAlpha 0 j) (tripleBeta 0 j) (scaleN 0) :=
      fun _ _ hj _ => absurd hj (Nat.not_lt_zero _)
    rcases scale_from_triples 0 hvac with ⟨hblk, hsc⟩
    exact ⟨hvac, hblk, hsc⟩
  | m + 1 => by
    rcases scaleStageInvariant_all m with ⟨hTr_m, _, hSc_m⟩
    let N := scaleN m
    have hN_ge2 : 2 ≤ N := scaleN_ge_two m
    -- Produce stage-`(m + 1)` triples at every `l > (scaleN (m + 1))^2` (`scaling.tex` lines 112–118)
    have hTr_next : ∀ j l : Nat, j < m + 1 → scaleN (m + 1) * scaleN (m + 1) < l →
        ∃ w : Nat, IsOrbitTriple l w (tripleAlpha (m + 1) j) (tripleBeta (m + 1) j) (scaleN (m + 1)) := by
      intro j l hj_lt hl_gt
      have hN1_eq : scaleN (m + 1) = N * N := scaleN_succ m
      have hNN_lt_l : N * N < l := by
        have h1 : N * N * 1 ≤ N * N * (N * N) :=
          Nat.mul_le_mul_left (N * N) (by have := Nat.mul_le_mul hN_ge2 hN_ge2; omega)
        rw [hN1_eq] at hl_gt
        omega
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj_lt) with hjm | hj_lt_m
      · -- `j = m`: new triple `1 ↦ N ↦ N^2`, witnessed by `2^N - 2` itself (`lines 115–117`)!
        rw [hjm]
        have hα_m : tripleAlpha (m + 1) m = 1 := by
          simp only [tripleAlpha, Nat.sub_self, Nat.pow_zero]
        have hβ_m : tripleBeta (m + 1) m = N := by
          simp only [tripleBeta, Nat.pow_succ]
          have : 2 ^ m * 2 - 2 ^ m = 2 ^ m := by omega
          rw [this]
          rfl
        rw [hα_m, hβ_m, hN1_eq]
        refine ⟨2 ^ N - 2, ?_, ?_, ?_⟩
        · -- `crit l (2^N - 2) = 1`
          apply (vTrunc_eq_iff (show 1 ≤ l by
            have := Nat.mul_le_mul hN_ge2 hN_ge2; omega)).mpr
          have hexp : 2 ^ N - 2 = 2 * (2 ^ (N - 1) - 1) := by
            rw [Nat.mul_sub_left_distrib, Nat.mul_one]
            have : 2 * 2 ^ (N - 1) = 2 ^ N := by
              conv => rhs; rw [show N = (N - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
            rw [this]
          refine ⟨⟨2 ^ (N - 1) - 1, hexp⟩, fun _ h4 => ?_⟩
          rcases h4 with ⟨q1, hq1⟩
          have hdiv_even : 2 ∣ 2 ^ (N - 1) := by
            conv => rhs; rw [show N - 1 = (N - 2) + 1 by omega, Nat.pow_succ]
            exact ⟨2 ^ (N - 2), Nat.mul_comm _ _⟩
          rcases hdiv_even with ⟨q2, hq2⟩
          have hge2 : 2 ≤ 2 ^ (N - 1) := by
            have := pow2_mono (show 1 ≤ N - 1 by omega)
            simpa using this
          change 2 ^ N - 2 = 4 * q1 at hq1
          omega
        · rw [hSc_m l 1 hNN_lt_l (by omega), Nat.mul_one]
        · rw [hSc_m l N hNN_lt_l (Nat.le_refl N)]
      · -- `0 ≤ j < m`: transport stage-`m` triple `j` by `2^N - 2` (`lines 114–115`)
        rcases hTr_m j l hj_lt_m hNN_lt_l with ⟨w, hw⟩
        have htr := orbitTriple_transport (2 ^ N - 2) hw
        have hα_le_N : tripleAlpha m j ≤ N := pow2_mono (Nat.sub_le _ _)
        have hβ_le_N : tripleBeta m j ≤ N := pow2_mono (Nat.sub_le _ _)
        rw [hSc_m l (tripleAlpha m j) hNN_lt_l hα_le_N,
          hSc_m l (tripleBeta m j) hNN_lt_l hβ_le_N,
          hSc_m l N hNN_lt_l (Nat.le_refl N),
          scaleN_mul_tripleAlpha hj_lt_m,
          scaleN_mul_tripleBeta hj_lt_m,
          ← hN1_eq] at htr
        exact ⟨rowApp l (2 ^ N - 2) w, htr⟩
    rcases scale_from_triples (m + 1) hTr_next with ⟨hblk_next, hsc_next⟩
    exact ⟨hTr_next, hblk_next, hsc_next⟩

/-! ### 4. Exported Section 11 Theorems -/

/-- `Lemma 11.1` (`lemma_11_1_scale`, `scaling.tex` lines 7–12):
    For `N = 2^(2^m)` and `l > N^2`, `J l (2^N - 2) i = N * i` for all `0 ≤ i ≤ N`. -/
theorem lemma_11_1_scale (m : Nat) {l i : Nat}
    (hl : scaleN m * scaleN m < l) (hi : i ≤ scaleN m) :
    J l (2 ^ (scaleN m) - 2) i = scaleN m * i :=
  (scaleStageInvariant_all m).2.2 l i hl hi

/-- Crossing triples (11.1) (`scaling.tex` lines 17–20) exported for all `m`, `j < m`, `l > N^2`. -/
theorem scale_crossing_triples (m : Nat) {j l : Nat}
    (hj : j < m) (hl : scaleN m * scaleN m < l) :
    ∃ w : Nat, IsOrbitTriple l w (tripleAlpha m j) (tripleBeta m j) (scaleN m) :=
  (scaleStageInvariant_all m).1 j l hj hl

/-- Specified-block bound (11.2) and strengthened `t = 0` bound at the proof's fixed level
    `L = N^2 + 1` (`scaling.tex` lines 14, 25–34). -/
theorem scale_block_bound_at_L (m : Nat) {t x a : Nat}
    (hNt : scaleN m ∣ t) (htN : t + scaleN m ≤ scaleN m * scaleN m + 1)
    (hx1 : 1 ≤ x) (hx_hi : x ≤ 2 ^ (scaleN m) - 2)
    (hblk : a % 2 ^ (t + scaleN m) = 2 ^ t * x + 2 ^ t - 1) :
    let N := scaleN m
    let L := N * N + 1
    min L (t + N * N) ≤ J L a N ∧
    (t = 0 → 2 ^ N < a % 2 ^ (N * N) → J L a N = L) :=
  (scaleStageInvariant_all m).2.1 t x a hNt htN hx1 hx_hi hblk

/-- Level-independent form of the strengthened `t = 0` bound across all `l > N^2`:
    when `a % 2^N = x ∈ [1, 2^N - 2]` and `2^N < a % 2^(N^2)`, we have
    `N^2 + 1 ≤ J l a N` (whereas literal `J l a N = l` fails at `l = 9, N = 2, a = 14`,
    where `J 9 14 2 = 8 ≥ 5 = N^2 + 1`). -/
theorem scale_block_bound_t0_general (m : Nat) {l x a : Nat}
    (hl : scaleN m * scaleN m < l)
    (hx1 : 1 ≤ x) (hx_hi : x ≤ 2 ^ (scaleN m) - 2)
    (hblk : a % 2 ^ (scaleN m) = x)
    (hgt : 2 ^ (scaleN m) < a % 2 ^ (scaleN m * scaleN m)) :
    scaleN m * scaleN m + 1 ≤ J l a (scaleN m) := by
  let N := scaleN m
  let L := N * N + 1
  have hN_def : N = scaleN m := rfl
  have hL_def : L = N * N + 1 := rfl
  have hN_ge2 : 2 ≤ N := scaleN_ge_two m
  have htN_L : 0 + N ≤ L := by
    have : N ≤ N * N := by
      have := Nat.mul_le_mul_left N (show 1 ≤ N by omega)
      simpa using this
    omega
  have hblk0 : a % 2 ^ (0 + N) = 2 ^ 0 * x + 2 ^ 0 - 1 := by
    simp only [Nat.zero_add, Nat.pow_zero, Nat.one_mul, Nat.add_sub_cancel]
    exact hblk
  have hJL : J L a N = L :=
    ((scaleStageInvariant_all m).2.1 0 x a ⟨0, by simp⟩ htN_L hx1 hx_hi hblk0).2 rfl hgt
  have hproj := J_proj_le (show L ≤ l from hl) a N
  rw [hJL] at hproj
  change L ≤ J l a N
  omega

end LaverScalingEngine
