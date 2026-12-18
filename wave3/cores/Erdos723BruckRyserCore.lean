/-
Copyright 2026 Left to Solve Outside-Audit Pipeline (Wave 3 Problem C).
Zero-Mathlib (Init-only) Lean 4 formal verification core for Erdos Problem #723 (order <= 11).

Proves from scratch in Lean 4 Init (0 custom axioms, 0 sorry, 0 native_decide):
1. Combinatorial projective plane non-degeneracy:
   - Exact equivalence `ExistsConfig v inc <-> HasQuadrangle v inc` on finite near-planes.
   - `projectivePlane_two_le_order`: `ExistsConfig` (or 4 points no 3 collinear) forces every line
     to have `>= 3` points, hence `2 <= order` (`1 < order`).
   - Explicit formal boundary decoys (`order = 0` `v = 1` disjoint point-line, `order = 1` `v = 3`
     triangle, and `v = 4` near-pencil) proved to satisfy `NearPlane` (`Nondegenerate + HasPoints +
     HasLines`) while failing `ExistsConfig`, plus constructive `PG(2, 2)` Fano plane (`v = 7`,
     `order = 2`) satisfying all axioms.
2. Prime-power classification for all `n <= 11`:
   - `not_isPrimePowNat_zero`, `not_isPrimePowNat_one`, `not_isPrimePowNat_six`, `not_isPrimePowNat_ten`,
   - `primePow_classification_leq_11`: `2 <= n -> n <= 11 -> IsPrimePowNat n \/ n = 6 \/ n = 10`.
3. Arithmetic infinite-descent & non-sum-of-two-squares certificates:
   - Mod-4 obstruction (`n % 4 = 3 -> n != a^2 + b^2`),
   - General `p = 3, 7` (`p = 3 mod 4`) strong-induction descent theorems
     `n * w^2 != d^2 + u^2` for `w != 0`, covering `n in {6, 14, 21, 30, 42}`.
4. Full unconditional Bruck-Ryser (1949) non-existence proof for `order = 6` (`v = 43`):
   - General `v x v` incidence quadratic-form identity `sum_l (sum_{p in l} x_p)^2 = n sum x_p^2 + (sum x_p)^2`,
   - Exact `43 x 43` Gram determinant square identity `(6 + 43) * 6^42 = (7 * 6^21)^2`,
   - Euler 4-square quaternion identity & `11`-block `44 x 44` orthogonal scaling `b6Eval`,
   - General `m x (m + 1)` homogeneous integer Witt square-elimination theorem (`int_witt_elimination`),
   - `no_projective_plane_order_6` and master reduction `erdos_723_leq_11_from_no_order_10`.
-/

namespace Erdos723BruckRyserCore

/-! ## Section 1: Finite Prefix Sums over `Nat` and `Int` -/

def sumPrefixNat (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => sumPrefixNat f k + f k

def sumPrefixInt (f : Nat → Int) : Nat → Int
  | 0 => 0
  | k + 1 => sumPrefixInt f k + f k

theorem sumPrefixNat_congr (f g : Nat → Nat) (n : Nat)
    (h : ∀ i : Nat, i < n → f i = g i) : sumPrefixNat f n = sumPrefixNat g n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumPrefixNat]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem sumPrefixNat_add (f g : Nat → Nat) (n : Nat) :
    sumPrefixNat (fun i => f i + g i) n = sumPrefixNat f n + sumPrefixNat g n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumPrefixNat]
    omega

theorem sumPrefixNat_le (f g : Nat → Nat) (n : Nat)
    (h : ∀ i : Nat, i < n → f i ≤ g i) : sumPrefixNat f n ≤ sumPrefixNat g n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    simp only [sumPrefixNat]
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h k (Nat.lt_succ_self k)
    omega

theorem sumPrefixNat_zero_of_ge (a n : Nat) (h : n ≤ a) :
    sumPrefixNat (fun i => if i = a then 1 else 0) n = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumPrefixNat]
    have hk : k ≠ a := by omega
    rw [ih (by omega)]
    simp [hk]

theorem sumPrefixNat_single (a n : Nat) (ha : a < n) :
    sumPrefixNat (fun i => if i = a then 1 else 0) n = 1 := by
  induction n with
  | zero => omega
  | succ k ih =>
    simp only [sumPrefixNat]
    by_cases hka : k = a
    · subst k
      rw [sumPrefixNat_zero_of_ge a a (Nat.le_refl a)]
      simp
    · have hlt : a < k := by omega
      rw [ih hlt]
      simp [hka]

theorem sumPrefixNat_ge_three_of_distinct (f : Nat → Nat) (n a b c : Nat)
    (ha : a < n) (hb : b < n) (hc : c < n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (fa : 1 ≤ f a) (fb : 1 ≤ f b) (fc : 1 ≤ f c) :
    3 ≤ sumPrefixNat f n := by
  let g : Nat → Nat := fun i =>
    ((if i = a then 1 else 0) + (if i = b then 1 else 0)) + (if i = c then 1 else 0)
  have hle : ∀ i : Nat, i < n → g i ≤ f i := by
    intro i _
    dsimp [g]
    by_cases hia : i = a
    · subst i
      simp [hab, hac]
      omega
    · by_cases hib : i = b
      · subst i
        simp [hia, hbc]
        omega
      · by_cases hic : i = c
        · subst i
          simp [hia, hib]
          omega
        · simp [hia, hib, hic]
  have hg : sumPrefixNat g n = 3 := by
    dsimp [g]
    rw [sumPrefixNat_add, sumPrefixNat_add,
        sumPrefixNat_single a n ha, sumPrefixNat_single b n hb, sumPrefixNat_single c n hc]
  have hsum := sumPrefixNat_le g f n hle
  omega

theorem sumPrefixInt_congr (f g : Nat → Int) (n : Nat)
    (h : ∀ i : Nat, i < n → f i = g i) : sumPrefixInt f n = sumPrefixInt g n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumPrefixInt]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem sumPrefixInt_zero (n : Nat) : sumPrefixInt (fun _ => (0 : Int)) n = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [sumPrefixInt, ih]

theorem sumPrefixInt_add (f g : Nat → Int) (n : Nat) :
    sumPrefixInt (fun i => f i + g i) n = sumPrefixInt f n + sumPrefixInt g n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumPrefixInt, ih]
    omega

theorem sumPrefixInt_mul_left (c : Int) (f : Nat → Int) (n : Nat) :
    sumPrefixInt (fun i => c * f i) n = c * sumPrefixInt f n := by
  induction n with
  | zero => simp [sumPrefixInt]
  | succ k ih =>
    simp only [sumPrefixInt, ih]
    grind

theorem sumPrefixInt_mul_right (f : Nat → Int) (c : Int) (n : Nat) :
    sumPrefixInt (fun i => f i * c) n = sumPrefixInt f n * c := by
  induction n with
  | zero => simp [sumPrefixInt]
  | succ k ih =>
    simp only [sumPrefixInt, ih]
    grind

theorem sumPrefixInt_comm (g : Nat → Nat → Int) (n m : Nat) :
    sumPrefixInt (fun i => sumPrefixInt (fun j => g i j) m) n =
      sumPrefixInt (fun j => sumPrefixInt (fun i => g i j) n) m := by
  induction n with
  | zero =>
    simp only [sumPrefixInt]
    exact (sumPrefixInt_zero m).symm
  | succ k ih =>
    simp only [sumPrefixInt]
    rw [ih, ← sumPrefixInt_add]

theorem sumPrefixInt_sq (f : Nat → Int) (n : Nat) :
    sumPrefixInt f n * sumPrefixInt f n =
      sumPrefixInt (fun i => sumPrefixInt (fun j => f i * f j) n) n := by
  calc
    sumPrefixInt f n * sumPrefixInt f n
        = sumPrefixInt (fun i => f i * sumPrefixInt f n) n :=
          (sumPrefixInt_mul_right f (sumPrefixInt f n) n).symm
    _ = sumPrefixInt (fun i => sumPrefixInt (fun j => f i * f j) n) n := by
          apply sumPrefixInt_congr
          intro i _
          exact (sumPrefixInt_mul_left (f i) f n).symm

theorem sumPrefixInt_zero_of_ge (a : Nat) (c : Int) (n : Nat) (h : n ≤ a) :
    sumPrefixInt (fun i => if i = a then c else 0) n = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumPrefixInt]
    have hk : k ≠ a := by omega
    rw [ih (by omega)]
    simp [hk]

theorem sumPrefixInt_single (a : Nat) (c : Int) (n : Nat) (ha : a < n) :
    sumPrefixInt (fun i => if i = a then c else 0) n = c := by
  induction n with
  | zero => omega
  | succ k ih =>
    simp only [sumPrefixInt]
    by_cases hka : k = a
    · subst k
      rw [sumPrefixInt_zero_of_ge a c a (Nat.le_refl a)]
      simp
    · have hlt : a < k := by omega
      rw [ih hlt]
      simp [hka]

theorem sumPrefixInt_split_at (f : Nat → Int) (k n : Nat) (hk : k < n) :
    sumPrefixInt f n = f k + sumPrefixInt (fun j => if j = k then 0 else f j) n := by
  have hdecomp : ∀ j : Nat, j < n →
      f j = (if j = k then f k else 0) + (if j = k then 0 else f j) := by
    intro j _
    by_cases hjk : j = k
    · subst j; simp
    · simp [hjk]
  rw [sumPrefixInt_congr f _ n hdecomp, sumPrefixInt_add, sumPrefixInt_single k (f k) n hk]

theorem sumPrefixInt_ofNat_boole (P : Nat → Bool) (n : Nat) :
    sumPrefixInt (fun i => if P i = true then (1 : Int) else 0) n =
      Int.ofNat (sumPrefixNat (fun i => if P i = true then 1 else 0) n) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumPrefixInt, sumPrefixNat, ih]
    cases P k <;> simp <;> omega

/-! ## Section 2: Combinatorial Projective Plane Axioms & Non-Degeneracy (`2 <= order`) -/

def lineCard (v : Nat) (inc : Fin v → Fin v → Bool) (l : Fin v) : Nat :=
  sumPrefixNat (fun p => if h : p < v then (if inc l ⟨p, h⟩ = true then 1 else 0) else 0) v

def pointDeg (v : Nat) (inc : Fin v → Fin v → Bool) (p : Fin v) : Nat :=
  sumPrefixNat (fun l => if h : l < v then (if inc ⟨l, h⟩ p = true then 1 else 0) else 0) v

/-- Finite near-plane axioms mirroring Mathlib `Configuration.{Nondegenerate, HasPoints, HasLines}`. -/
structure NearPlane (v : Nat) (inc : Fin v → Fin v → Bool) : Prop where
  exists_point : ∀ l : Fin v, ∃ p : Fin v, inc l p = false
  exists_line : ∀ p : Fin v, ∃ l : Fin v, inc l p = false
  eq_or_eq : ∀ p₁ p₂ : Fin v, ∀ l₁ l₂ : Fin v,
    inc l₁ p₁ = true → inc l₁ p₂ = true → inc l₂ p₁ = true → inc l₂ p₂ = true →
    p₁ = p₂ ∨ l₁ = l₂
  has_points : ∀ l₁ l₂ : Fin v, l₁ ≠ l₂ → ∃ p : Fin v, inc l₁ p = true ∧ inc l₂ p = true
  has_lines : ∀ p₁ p₂ : Fin v, p₁ ≠ p₂ → ∃ l : Fin v, inc l p₁ = true ∧ inc l p₂ = true

/-- Exact mirror of Mathlib `Configuration.ProjectivePlane.exists_config`. -/
def ExistsConfig (v : Nat) (inc : Fin v → Fin v → Bool) : Prop :=
  ∃ p₁ p₂ p₃ l₁ l₂ l₃ : Fin v,
    inc l₂ p₁ = false ∧ inc l₃ p₁ = false ∧
    inc l₁ p₂ = false ∧ inc l₂ p₂ = true ∧ inc l₃ p₂ = true ∧
    inc l₁ p₃ = false ∧ inc l₂ p₃ = true ∧ inc l₃ p₃ = false

/-- Classical projective plane non-degeneracy: 4 distinct points, no 3 collinear. -/
def HasQuadrangle (v : Nat) (inc : Fin v → Fin v → Bool) : Prop :=
  ∃ p₁ p₂ p₃ p₄ : Fin v,
    p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₁ ≠ p₄ ∧ p₂ ≠ p₃ ∧ p₂ ≠ p₄ ∧ p₃ ≠ p₄ ∧
    ∀ l : Fin v,
      ¬ (inc l p₁ = true ∧ inc l p₂ = true ∧ inc l p₃ = true) ∧
      ¬ (inc l p₁ = true ∧ inc l p₂ = true ∧ inc l p₄ = true) ∧
      ¬ (inc l p₁ = true ∧ inc l p₃ = true ∧ inc l p₄ = true) ∧
      ¬ (inc l p₂ = true ∧ inc l p₃ = true ∧ inc l p₄ = true)

theorem quadrangle_implies_existsConfig {v : Nat} {inc : Fin v → Fin v → Bool}
    (np : NearPlane v inc) (hq : HasQuadrangle v inc) : ExistsConfig v inc := by
  rcases hq with ⟨p₁, p₂, p₃, p₄, _, _, h14, h23, h24, _, hno3⟩
  rcases np.has_lines p₁ p₄ h14 with ⟨l₁, hl1_1, hl1_4⟩
  rcases np.has_lines p₂ p₃ h23 with ⟨l₂, hl2_2, hl2_3⟩
  rcases np.has_lines p₂ p₄ h24 with ⟨l₃, hl3_2, hl3_4⟩
  refine ⟨p₁, p₂, p₃, l₁, l₂, l₃, ?_, ?_, ?_, hl2_2, hl3_2, ?_, hl2_3, ?_⟩
  · cases h : inc l₂ p₁ with
    | false => rfl
    | true => exact False.elim ((hno3 l₂).1 ⟨h, hl2_2, hl2_3⟩)
  · cases h : inc l₃ p₁ with
    | false => rfl
    | true => exact False.elim ((hno3 l₃).2.1 ⟨h, hl3_2, hl3_4⟩)
  · cases h : inc l₁ p₂ with
    | false => rfl
    | true => exact False.elim ((hno3 l₁).2.1 ⟨hl1_1, h, hl1_4⟩)
  · cases h : inc l₁ p₃ with
    | false => rfl
    | true => exact False.elim ((hno3 l₁).2.2.1 ⟨hl1_1, h, hl1_4⟩)
  · cases h : inc l₃ p₃ with
    | false => rfl
    | true => exact False.elim ((hno3 l₃).2.2.2 ⟨hl3_2, h, hl3_4⟩)

theorem existsConfig_implies_quadrangle {v : Nat} {inc : Fin v → Fin v → Bool}
    (np : NearPlane v inc) (ec : ExistsConfig v inc) : HasQuadrangle v inc := by
  rcases ec with ⟨p₁, p₂, p₃, l₁, l₂, l₃, h12, h13, h21, h22, h23, h31, h32, h33⟩
  have hl13 : l₁ ≠ l₃ := by
    intro heq; rw [heq, h23] at h21; cases h21
  have hl12 : l₁ ≠ l₂ := by
    intro heq; rw [heq, h22] at h21; cases h21
  have hl23 : l₂ ≠ l₃ := by
    intro heq; rw [heq, h33] at h32; cases h32
  rcases np.has_points l₁ l₃ hl13 with ⟨p₄, hp4_1, hp4_3⟩
  rcases np.has_points l₁ l₂ hl12 with ⟨q₁₂, hq_1, hq_2⟩
  have ne_of_bit {a b : Fin v} {l : Fin v} (ha : inc l a = true) (hb : inc l b = false) : a ≠ b := by
    intro heq; rw [heq, hb] at ha; cases ha
  by_cases hp1_l1 : inc l₁ p₁ = true
  · refine ⟨p₁, p₂, p₃, p₄,
      (ne_of_bit h22 h12).symm, (ne_of_bit h32 h12).symm, (ne_of_bit hp4_3 h13).symm,
      ne_of_bit h23 h33, (ne_of_bit hp4_1 h21).symm, (ne_of_bit hp4_1 h31).symm, ?_⟩
    intro l
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro ⟨ha, hb, hc⟩
      rcases np.eq_or_eq p₂ p₃ l l₂ hb hc h22 h32 with heq | heq
      · exact (ne_of_bit h23 h33) heq
      · rw [heq, h12] at ha; cases ha
    · rintro ⟨ha, hb, hd⟩
      rcases np.eq_or_eq p₂ p₄ l l₃ hb hd h23 hp4_3 with heq | heq
      · exact (ne_of_bit hp4_1 h21).symm heq
      · rw [heq, h13] at ha; cases ha
    · rintro ⟨ha, hc, hd⟩
      rcases np.eq_or_eq p₁ p₄ l l₁ ha hd hp1_l1 hp4_1 with heq | heq
      · exact (ne_of_bit hp4_3 h13).symm heq
      · rw [heq, h31] at hc; cases hc
    · rintro ⟨hb, hc, hd⟩
      rcases np.eq_or_eq p₂ p₃ l l₂ hb hc h22 h32 with heq | heq
      · exact (ne_of_bit h23 h33) heq
      · rw [heq] at hd
        rcases np.eq_or_eq p₂ p₄ l₂ l₃ h22 hd h23 hp4_3 with heq2 | heq2
        · exact (ne_of_bit hp4_1 h21).symm heq2
        · exact hl23 heq2
  · have hp1_l1_f : inc l₁ p₁ = false := by
      cases h : inc l₁ p₁ with
      | false => rfl
      | true => exact False.elim (hp1_l1 h)
    have hp4_ne_q : p₄ ≠ q₁₂ := by
      intro heq
      rw [← heq] at hq_2
      rcases np.eq_or_eq p₂ p₄ l₂ l₃ h22 hq_2 h23 hp4_3 with heq2 | heq2
      · exact (ne_of_bit hp4_1 h21).symm heq2
      · exact hl23 heq2
    refine ⟨p₁, p₂, p₄, q₁₂,
      (ne_of_bit h22 h12).symm, (ne_of_bit hp4_1 hp1_l1_f).symm, (ne_of_bit hq_1 hp1_l1_f).symm,
      (ne_of_bit hp4_1 h21).symm, (ne_of_bit hq_1 h21).symm, hp4_ne_q, ?_⟩
    intro l
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro ⟨ha, hb, hc⟩
      rcases np.eq_or_eq p₂ p₄ l l₃ hb hc h23 hp4_3 with heq | heq
      · exact (ne_of_bit hp4_1 h21).symm heq
      · rw [heq, h13] at ha; cases ha
    · rintro ⟨ha, hb, hd⟩
      rcases np.eq_or_eq p₂ q₁₂ l l₂ hb hd h22 hq_2 with heq | heq
      · exact (ne_of_bit hq_1 h21).symm heq
      · rw [heq, h12] at ha; cases ha
    · rintro ⟨ha, hc, hd⟩
      rcases np.eq_or_eq p₄ q₁₂ l l₁ hc hd hp4_1 hq_1 with heq | heq
      · exact hp4_ne_q heq
      · rw [heq, hp1_l1_f] at ha; cases ha
    · rintro ⟨hb, hc, hd⟩
      rcases np.eq_or_eq p₄ q₁₂ l l₁ hc hd hp4_1 hq_1 with heq | heq
      · exact hp4_ne_q heq
      · rw [heq, h21] at hb; cases hb

theorem existsConfig_iff_hasQuadrangle {v : Nat} {inc : Fin v → Fin v → Bool}
    (np : NearPlane v inc) : ExistsConfig v inc ↔ HasQuadrangle v inc :=
  ⟨existsConfig_implies_quadrangle np, quadrangle_implies_existsConfig np⟩

theorem existsConfig_three_distinct_on_line {v : Nat} {inc : Fin v → Fin v → Bool}
    (np : NearPlane v inc) (ec : ExistsConfig v inc) :
    ∃ l q₁ q₂ q₃ : Fin v,
      q₁ ≠ q₂ ∧ q₁ ≠ q₃ ∧ q₂ ≠ q₃ ∧
      inc l q₁ = true ∧ inc l q₂ = true ∧ inc l q₃ = true := by
  rcases ec with ⟨_, p₂, p₃, l₁, l₂, l₃, _, _, h21, h22, h23, h31, h32, h33⟩
  have hl12 : l₁ ≠ l₂ := by
    intro heq; rw [heq, h22] at h21; cases h21
  rcases np.has_points l₁ l₂ hl12 with ⟨q, hq1, hq2⟩
  have hqp2 : q ≠ p₂ := by intro heq; rw [heq, h21] at hq1; cases hq1
  have hqp3 : q ≠ p₃ := by intro heq; rw [heq, h31] at hq1; cases hq1
  have hp23 : p₂ ≠ p₃ := by intro heq; rw [heq, h33] at h23; cases h23
  exact ⟨l₂, q, p₂, p₃, hqp2, hqp3, hp23, hq2, h22, h32⟩

theorem existsConfig_lineCard_ge_three {v : Nat} {inc : Fin v → Fin v → Bool}
    (np : NearPlane v inc) (ec : ExistsConfig v inc) :
    ∃ l : Fin v, 3 ≤ lineCard v inc l := by
  rcases existsConfig_three_distinct_on_line np ec with
    ⟨l, q₁, q₂, q₃, h12, h13, h23, hq1, hq2, hq3⟩
  refine ⟨l, ?_⟩
  unfold lineCard
  apply sumPrefixNat_ge_three_of_distinct _ v q₁.val q₂.val q₃.val q₁.isLt q₂.isLt q₃.isLt
  · intro heq; exact h12 (Fin.eq_of_val_eq heq)
  · intro heq; exact h13 (Fin.eq_of_val_eq heq)
  · intro heq; exact h23 (Fin.eq_of_val_eq heq)
  · simp [q₁.isLt, hq1]
  · simp [q₂.isLt, hq2]
  · simp [q₃.isLt, hq3]

theorem projectivePlane_two_le_order {v order : Nat} {inc : Fin v → Fin v → Bool}
    (np : NearPlane v inc) (ec : ExistsConfig v inc)
    (hreg : ∀ l : Fin v, lineCard v inc l = order + 1) : 2 ≤ order := by
  rcases existsConfig_lineCard_ge_three np ec with ⟨l, hl⟩
  have heq := hreg l
  omega

theorem quadrangle_two_le_order {v order : Nat} {inc : Fin v → Fin v → Bool}
    (np : NearPlane v inc) (hq : HasQuadrangle v inc)
    (hreg : ∀ l : Fin v, lineCard v inc l = order + 1) : 2 ≤ order :=
  projectivePlane_two_le_order np (quadrangle_implies_existsConfig np hq) hreg

/-! ## Section 3: Formal Boundary Decoys (`order = 0`, `order = 1`, `v = 4`) & Fano `PG(2, 2)` -/

def allFinAux (v : Nat) (P : Fin v → Bool) : (k : Nat) → k ≤ v → Bool
  | 0, _ => true
  | k + 1, hk => allFinAux v P k (Nat.le_of_succ_le hk) && P ⟨k, hk⟩

def allFin (v : Nat) (P : Fin v → Bool) : Bool :=
  allFinAux v P v (Nat.le_refl v)

def anyFinAux (v : Nat) (P : Fin v → Bool) : (k : Nat) → k ≤ v → Bool
  | 0, _ => false
  | k + 1, hk => anyFinAux v P k (Nat.le_of_succ_le hk) || P ⟨k, hk⟩

def anyFin (v : Nat) (P : Fin v → Bool) : Bool :=
  anyFinAux v P v (Nat.le_refl v)

theorem allFinAux_iff (v : Nat) (P : Fin v → Bool) (k : Nat) (hk : k ≤ v) :
    allFinAux v P k hk = true ↔ ∀ x : Fin v, x.val < k → P x = true := by
  induction k with
  | zero =>
    simp only [allFinAux]
    exact ⟨fun _ _ hx => by omega, fun _ => trivial⟩
  | succ m ih =>
    simp only [allFinAux, Bool.and_eq_true]
    rw [ih (Nat.le_of_succ_le hk)]
    constructor
    · rintro ⟨hprev, hm⟩ x hx
      by_cases hxm : x.val = m
      · have hfin : x = ⟨m, hk⟩ := Fin.eq_of_val_eq hxm
        rw [hfin]; exact hm
      · exact hprev x (by omega)
    · intro hall
      exact ⟨fun x hx => hall x (Nat.lt_succ_of_lt hx), hall ⟨m, hk⟩ (Nat.lt_succ_self m)⟩

theorem allFin_iff (v : Nat) (P : Fin v → Bool) :
    allFin v P = true ↔ ∀ x : Fin v, P x = true := by
  unfold allFin
  rw [allFinAux_iff]
  exact ⟨fun h x => h x x.isLt, fun h x _ => h x⟩

theorem anyFinAux_iff (v : Nat) (P : Fin v → Bool) (k : Nat) (hk : k ≤ v) :
    anyFinAux v P k hk = true ↔ ∃ x : Fin v, x.val < k ∧ P x = true := by
  induction k with
  | zero =>
    change false = true ↔ ∃ x : Fin v, x.val < 0 ∧ P x = true
    exact ⟨(fun h => by cases h), (fun ⟨_, hx, _⟩ => by omega)⟩
  | succ m ih =>
    simp only [anyFinAux, Bool.or_eq_true]
    rw [ih (Nat.le_of_succ_le hk)]
    constructor
    · rintro (⟨x, hx, hpx⟩ | hm)
      · exact ⟨x, Nat.lt_succ_of_lt hx, hpx⟩
      · exact ⟨⟨m, hk⟩, Nat.lt_succ_self m, hm⟩
    · rintro ⟨x, hx, hpx⟩
      by_cases hxm : x.val = m
      · have hfin : x = ⟨m, hk⟩ := Fin.eq_of_val_eq hxm
        rw [hfin] at hpx
        exact Or.inr hpx
      · exact Or.inl ⟨x, by omega, hpx⟩

theorem anyFin_iff (v : Nat) (P : Fin v → Bool) :
    anyFin v P = true ↔ ∃ x : Fin v, P x = true := by
  unfold anyFin
  rw [anyFinAux_iff]
  exact ⟨fun ⟨x, _, hp⟩ => ⟨x, hp⟩, fun ⟨x, hp⟩ => ⟨x, x.isLt, hp⟩⟩

def checkNearPlaneBool (v : Nat) (inc : Fin v → Fin v → Bool) : Bool :=
  allFin v (fun l => anyFin v (fun p => !inc l p)) &&
  allFin v (fun p => anyFin v (fun l => !inc l p)) &&
  allFin v (fun p₁ => allFin v (fun p₂ => allFin v (fun l₁ => allFin v (fun l₂ =>
    !(inc l₁ p₁ && inc l₁ p₂ && inc l₂ p₁ && inc l₂ p₂) || decide (p₁ = p₂) || decide (l₁ = l₂))))) &&
  allFin v (fun l₁ => allFin v (fun l₂ =>
    decide (l₁ = l₂) || anyFin v (fun p => inc l₁ p && inc l₂ p))) &&
  allFin v (fun p₁ => allFin v (fun p₂ =>
    decide (p₁ = p₂) || anyFin v (fun l => inc l p₁ && inc l p₂)))

def checkExistsConfigBool (v : Nat) (inc : Fin v → Fin v → Bool) : Bool :=
  anyFin v (fun p₁ => anyFin v (fun p₂ => anyFin v (fun p₃ =>
    anyFin v (fun l₁ => anyFin v (fun l₂ => anyFin v (fun l₃ =>
      !inc l₂ p₁ && !inc l₃ p₁ && !inc l₁ p₂ && inc l₂ p₂ && inc l₃ p₂ &&
      !inc l₁ p₃ && inc l₂ p₃ && !inc l₃ p₃))))))

theorem nearPlane_of_checkBool {v : Nat} {inc : Fin v → Fin v → Bool}
    (h : checkNearPlaneBool v inc = true) : NearPlane v inc := by
  unfold checkNearPlaneBool at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro l
    have hl := (allFin_iff v _).mp h1 l
    rcases (anyFin_iff v _).mp hl with ⟨p, hp⟩
    exact ⟨p, by revert hp; cases inc l p <;> simp⟩
  · intro p
    have hp := (allFin_iff v _).mp h2 p
    rcases (anyFin_iff v _).mp hp with ⟨l, hl⟩
    exact ⟨l, by revert hl; cases inc l p <;> simp⟩
  · intro p₁ p₂ l₁ l₂ a b c d
    have hx := (allFin_iff v _).mp ((allFin_iff v _).mp ((allFin_iff v _).mp ((allFin_iff v _).mp h3 p₁) p₂) l₁) l₂
    simp [a, b, c, d] at hx
    exact hx
  · intro l₁ l₂ hne
    have hx := (allFin_iff v _).mp ((allFin_iff v _).mp h4 l₁) l₂
    simp [hne] at hx
    rcases (anyFin_iff v _).mp hx with ⟨p, hp⟩
    simp [Bool.and_eq_true] at hp
    exact ⟨p, hp⟩
  · intro p₁ p₂ hne
    have hx := (allFin_iff v _).mp ((allFin_iff v _).mp h5 p₁) p₂
    simp [hne] at hx
    rcases (anyFin_iff v _).mp hx with ⟨l, hl⟩
    simp [Bool.and_eq_true] at hl
    exact ⟨l, hl⟩

theorem existsConfig_iff_checkBool (v : Nat) (inc : Fin v → Fin v → Bool) :
    checkExistsConfigBool v inc = true ↔ ExistsConfig v inc := by
  unfold checkExistsConfigBool ExistsConfig
  constructor
  · intro h
    rcases (anyFin_iff v _).mp h with ⟨p₁, h⟩
    rcases (anyFin_iff v _).mp h with ⟨p₂, h⟩
    rcases (anyFin_iff v _).mp h with ⟨p₃, h⟩
    rcases (anyFin_iff v _).mp h with ⟨l₁, h⟩
    rcases (anyFin_iff v _).mp h with ⟨l₂, h⟩
    rcases (anyFin_iff v _).mp h with ⟨l₃, h⟩
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩, g⟩, k⟩
    exact ⟨p₁, p₂, p₃, l₁, l₂, l₃, a, b, c, d, e, f, g, k⟩
  · rintro ⟨p₁, p₂, p₃, l₁, l₂, l₃, a, b, c, d, e, f, g, k⟩
    apply (anyFin_iff v _).mpr; refine ⟨p₁, ?_⟩
    apply (anyFin_iff v _).mpr; refine ⟨p₂, ?_⟩
    apply (anyFin_iff v _).mpr; refine ⟨p₃, ?_⟩
    apply (anyFin_iff v _).mpr; refine ⟨l₁, ?_⟩
    apply (anyFin_iff v _).mpr; refine ⟨l₂, ?_⟩
    apply (anyFin_iff v _).mpr; refine ⟨l₃, ?_⟩
    simp [a, b, c, d, e, f, g, k]

/-- Boundary Decoy 1: `v = 1` disjoint point/line (`lineCard = 0`, so `Nat` `order = 0 - 1 = 0`). -/
def disjoint1Inc (_ _ : Fin 1) : Bool := false

theorem disjoint1_is_nearPlane : NearPlane 1 disjoint1Inc :=
  nearPlane_of_checkBool (by decide)

theorem disjoint1_not_existsConfig : ¬ ExistsConfig 1 disjoint1Inc := by
  rw [← existsConfig_iff_checkBool]
  decide

/-- Boundary Decoy 2: `v = 3` Fano-like 3-point triangle (`order = 1`, `lineCard = 2`). -/
def triangle3Inc (l p : Fin 3) : Bool := decide (l.val ≠ p.val)

theorem triangle3_is_nearPlane : NearPlane 3 triangle3Inc :=
  nearPlane_of_checkBool (by decide)

theorem triangle3_lineCard_two : ∀ l : Fin 3, lineCard 3 triangle3Inc l = 1 + 1 := by
  intro l
  have h := (allFin_iff 3 (fun l => decide (lineCard 3 triangle3Inc l = 2))).mp (by decide) l
  exact of_decide_eq_true h

theorem triangle3_not_existsConfig : ¬ ExistsConfig 3 triangle3Inc := by
  rw [← existsConfig_iff_checkBool]
  decide

theorem triangle3_not_hasQuadrangle : ¬ HasQuadrangle 3 triangle3Inc := by
  intro hq
  exact triangle3_not_existsConfig (quadrangle_implies_existsConfig triangle3_is_nearPlane hq)

/-- Boundary Decoy 3: `v = 4` near-pencil `{{1,2,3}, {0,1}, {0,2}, {0,3}}`. -/
def nearPencil4Inc (l p : Fin 4) : Bool :=
  if l.val = 0 then decide (p.val ≠ 0)
  else decide (p.val = 0 ∨ p.val = l.val)

theorem nearPencil4_is_nearPlane : NearPlane 4 nearPencil4Inc :=
  nearPlane_of_checkBool (by decide)

theorem nearPencil4_not_existsConfig : ¬ ExistsConfig 4 nearPencil4Inc := by
  rw [← existsConfig_iff_checkBool]
  decide

/-- Constructive Order-2 Projective Plane: Fano Plane `PG(2, 2)` via cyclic difference set `{0, 1, 3} mod 7`. -/
def fano7Inc (l p : Fin 7) : Bool :=
  let d := (p.val + 7 - l.val) % 7
  decide (d = 0 ∨ d = 1 ∨ d = 3)

theorem fano7_is_nearPlane : NearPlane 7 fano7Inc :=
  nearPlane_of_checkBool (by decide)

theorem fano7_existsConfig : ExistsConfig 7 fano7Inc := by
  rw [← existsConfig_iff_checkBool]
  decide

theorem fano7_hasQuadrangle : HasQuadrangle 7 fano7Inc :=
  existsConfig_implies_quadrangle fano7_is_nearPlane fano7_existsConfig

theorem fano7_regular_order_two : ∀ l : Fin 7, lineCard 7 fano7Inc l = 2 + 1 := by
  intro l
  have h := (allFin_iff 7 (fun l => decide (lineCard 7 fano7Inc l = 3))).mp (by decide) l
  exact of_decide_eq_true h

/-! ## Section 4: Prime-Power Classification for `n <= 11` -/

def IsPrimeNat (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

def IsPrimePowNat (n : Nat) : Prop :=
  ∃ p k : Nat, IsPrimeNat p ∧ 0 < k ∧ p ^ k = n

theorem pow_pos_of_pos {p : Nat} (hp : 0 < p) (k : Nat) : 0 < p ^ k := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Nat.pow_succ]
    exact Nat.mul_pos ih hp

theorem pow_ge_base_of_pos {p k : Nat} (hp : 2 ≤ p) (hk : 0 < k) : p ≤ p ^ k := by
  cases k with
  | zero => omega
  | succ m =>
    rw [Nat.pow_succ]
    have hpos : 1 ≤ p ^ m := pow_pos_of_pos (by omega) m
    have hmul : 1 * p ≤ p ^ m * p := Nat.mul_le_mul_right p hpos
    omega

theorem not_isPrimePowNat_zero : ¬ IsPrimePowNat 0 := by
  rintro ⟨p, k, ⟨hp, _⟩, hk, heq⟩
  have hge := pow_ge_base_of_pos hp hk
  omega

theorem not_isPrimePowNat_one : ¬ IsPrimePowNat 1 := by
  rintro ⟨p, k, ⟨hp, _⟩, hk, heq⟩
  have hge := pow_ge_base_of_pos hp hk
  omega

theorem isPrimeNat_of_check (p : Nat) (hp2 : 2 ≤ p)
    (hchk : allFin (p + 1) (fun d => decide (¬ (p % d.val = 0) ∨ d.val = 1 ∨ d.val = p)) = true) :
    IsPrimeNat p := by
  refine ⟨hp2, ?_⟩
  intro d hdvd
  rcases hdvd with ⟨q, hq⟩
  have hd_le : d ≤ p := by
    cases q with
    | zero => omega
    | succ q' =>
      have : d * 1 ≤ d * (q' + 1) := Nat.mul_le_mul_left d (by omega)
      omega
  have hfin := (allFin_iff (p + 1) _).mp hchk ⟨d, by omega⟩
  have hdec := of_decide_eq_true hfin
  have hmod : p % d = 0 := by rw [hq, Nat.mul_mod_right]
  rcases hdec with hnot | h1 | hp_eq
  · exact False.elim (hnot hmod)
  · exact Or.inl h1
  · exact Or.inr hp_eq

theorem isPrimeNat_two : IsPrimeNat 2 := isPrimeNat_of_check 2 (by omega) (by decide)
theorem isPrimeNat_three : IsPrimeNat 3 := isPrimeNat_of_check 3 (by omega) (by decide)
theorem isPrimeNat_five : IsPrimeNat 5 := isPrimeNat_of_check 5 (by omega) (by decide)
theorem isPrimeNat_seven : IsPrimeNat 7 := isPrimeNat_of_check 7 (by omega) (by decide)
theorem isPrimeNat_eleven : IsPrimeNat 11 := isPrimeNat_of_check 11 (by omega) (by decide)

theorem not_isPrimePowNat_six : ¬ IsPrimePowNat 6 := by
  rintro ⟨p, k, ⟨hp2, hdiv⟩, hk, heq⟩
  have hp_le : p ≤ 6 := by have := pow_ge_base_of_pos hp2 hk; omega
  cases k with
  | zero => omega
  | succ m =>
    cases m with
    | zero =>
      have hp6 : p = 6 := by simp at heq; omega
      subst p
      rcases hdiv 2 ⟨3, rfl⟩ with h | h <;> omega
    | succ m2 =>
      have hpos : 1 ≤ p ^ m2 := pow_pos_of_pos (by omega) m2
      rw [Nat.pow_succ, Nat.pow_succ] at heq
      have hcases : p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl
      · cases m2 with
        | zero => omega
        | succ m3 =>
          have hpos3 : 1 ≤ 2 ^ m3 := pow_pos_of_pos (by omega) m3
          rw [Nat.pow_succ] at heq
          omega
      · omega
      · omega
      · omega
      · omega

theorem not_isPrimePowNat_ten : ¬ IsPrimePowNat 10 := by
  rintro ⟨p, k, ⟨hp2, hdiv⟩, hk, heq⟩
  have hp_le : p ≤ 10 := by have := pow_ge_base_of_pos hp2 hk; omega
  cases k with
  | zero => omega
  | succ m =>
    cases m with
    | zero =>
      have hp10 : p = 10 := by simp at heq; omega
      subst p
      rcases hdiv 2 ⟨5, rfl⟩ with h | h <;> omega
    | succ m2 =>
      have hpos : 1 ≤ p ^ m2 := pow_pos_of_pos (by omega) m2
      rw [Nat.pow_succ, Nat.pow_succ] at heq
      by_cases hp4 : 4 ≤ p
      · have h16 : 16 ≤ p ^ m2 * p * p := by
          have ha : 4 ≤ p ^ m2 * p := by have := Nat.mul_le_mul hpos hp4; omega
          have hb := Nat.mul_le_mul ha hp4
          omega
        omega
      · have hcases : p = 2 ∨ p = 3 := by omega
        rcases hcases with rfl | rfl
        · cases m2 with
          | zero => omega
          | succ m3 =>
            cases m3 with
            | zero => omega
            | succ m4 =>
              have hpos4 : 1 ≤ 2 ^ m4 := pow_pos_of_pos (by omega) m4
              rw [Nat.pow_succ, Nat.pow_succ] at heq
              omega
        · cases m2 with
          | zero => omega
          | succ m3 =>
            have hpos3 : 1 ≤ 3 ^ m3 := pow_pos_of_pos (by omega) m3
            rw [Nat.pow_succ] at heq
            omega

theorem primePow_classification_leq_11 (n : Nat) (hlow : 2 ≤ n) (hhigh : n ≤ 11) :
    IsPrimePowNat n ∨ n = 6 ∨ n = 10 := by
  have hcases :
      n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 := by
    omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨2, 1, isPrimeNat_two, by omega, rfl⟩
  · exact Or.inl ⟨3, 1, isPrimeNat_three, by omega, rfl⟩
  · exact Or.inl ⟨2, 2, isPrimeNat_two, by omega, rfl⟩
  · exact Or.inl ⟨5, 1, isPrimeNat_five, by omega, rfl⟩
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl ⟨7, 1, isPrimeNat_seven, by omega, rfl⟩
  · exact Or.inl ⟨2, 3, isPrimeNat_two, by omega, rfl⟩
  · exact Or.inl ⟨3, 2, isPrimeNat_three, by omega, rfl⟩
  · exact Or.inr (Or.inr rfl)
  · exact Or.inl ⟨11, 1, isPrimeNat_eleven, by omega, rfl⟩

/-! ## Section 5: Mod-4 & Infinite-Descent Non-Sum-of-Two-Squares Certificates (`p = 3, 7`) -/

theorem sq_mod4_zero_or_one (a : Nat) : (a * a) % 4 = 0 ∨ (a * a) % 4 = 1 := by
  have hrem : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
  have hmul : (a * a) % 4 = ((a % 4) * (a % 4)) % 4 := Nat.mul_mod a a 4
  rcases hrem with h | h | h | h <;> rw [hmul, h] <;> omega

theorem not_sum_two_squares_of_mod4_eq_3 (n a b : Nat) (hn : n % 4 = 3) :
    n ≠ a * a + b * b := by
  intro heq
  have ha := sq_mod4_zero_or_one a
  have hb := sq_mod4_zero_or_one b
  have hadd : (a * a + b * b) % 4 = ((a * a) % 4 + (b * b) % 4) % 4 := Nat.add_mod _ _ 4
  rw [heq] at hn
  rcases ha with ha0 | ha1 <;> rcases hb with hb0 | hb1 <;> omega

theorem mod3_sq_add_sq_eq_zero (d u : Nat) (h : (d * d + u * u) % 3 = 0) :
    d % 3 = 0 ∧ u % 3 = 0 := by
  have hd : d % 3 = 0 ∨ d % 3 = 1 ∨ d % 3 = 2 := by omega
  have hu : u % 3 = 0 ∨ u % 3 = 1 ∨ u % 3 = 2 := by omega
  have hdm : (d * d) % 3 = ((d % 3) * (d % 3)) % 3 := Nat.mul_mod d d 3
  have hum : (u * u) % 3 = ((u % 3) * (u % 3)) % 3 := Nat.mul_mod u u 3
  have hadd : (d * d + u * u) % 3 = ((d * d) % 3 + (u * u) % 3) % 3 := Nat.add_mod _ _ 3
  rcases hd with h1 | h1 | h1 <;> rcases hu with h2 | h2 | h2 <;>
    rw [hadd, hdm, hum, h1, h2] at h <;> omega

theorem mod3_mul_eq_zero {m w : Nat} (hm : m % 3 ≠ 0) (h : (m * (w * w)) % 3 = 0) :
    w % 3 = 0 := by
  have hmw : (m * (w * w)) % 3 = ((m % 3) * ((w * w) % 3)) % 3 := Nat.mul_mod m (w * w) 3
  have hww : (w * w) % 3 = ((w % 3) * (w % 3)) % 3 := Nat.mul_mod w w 3
  have hm3 : m % 3 = 1 ∨ m % 3 = 2 := by omega
  have hw3 : w % 3 = 0 ∨ w % 3 = 1 ∨ w % 3 = 2 := by omega
  rcases hm3 with a | a <;> rcases hw3 with b | b | b <;>
    rw [hmw, hww, a, b] at h <;> omega

/-- General mod-3 infinite descent: if `3 | n` and `9 ∤ n`, then `n * w^2 = d^2 + u^2` has no
nonzero solution `w != 0` in `Nat`. -/
theorem no_mul_sq_eq_add_sq_mod3 (n : Nat) (hn3 : n % 3 = 0) (hn9 : (n / 3) % 3 ≠ 0) :
    ∀ w : Nat, w ≠ 0 → ∀ d u : Nat, n * (w * w) ≠ d * d + u * u := by
  let m := n / 3
  have hnm : n = 3 * m := by dsimp [m]; omega
  intro w
  induction w using Nat.strongRecOn with
  | ind w ih =>
    intro hw d u heq
    have hmod3 : (d * d + u * u) % 3 = 0 := by
      rw [← heq, hnm, Nat.mul_assoc, Nat.mul_mod_right]
    rcases mod3_sq_add_sq_eq_zero d u hmod3 with ⟨hd3, hu3⟩
    let d' := d / 3
    let u' := u / 3
    have hd_eq : d = 3 * d' := by dsimp [d']; omega
    have hu_eq : u = 3 * u' := by dsimp [u']; omega
    have hstep1 : m * (w * w) = 3 * (d' * d' + u' * u') := by
      rw [hnm, hd_eq, hu_eq] at heq
      have hring : 3 * (m * (w * w)) = 3 * (3 * (d' * d' + u' * u')) := by grind
      omega
    have hw_mod3 : (m * (w * w)) % 3 = 0 := by
      rw [hstep1, Nat.mul_mod_right]
    have hw3 : w % 3 = 0 := mod3_mul_eq_zero hn9 hw_mod3
    let w' := w / 3
    have hw_eq : w = 3 * w' := by dsimp [w']; omega
    have hw'_lt : w' < w := by omega
    have hw'_ne : w' ≠ 0 := by omega
    have hdesc : n * (w' * w') = d' * d' + u' * u' := by
      rw [hw_eq] at hstep1
      rw [hnm]
      have hring : 3 * (3 * m * (w' * w')) = 3 * (d' * d' + u' * u') := by grind
      omega
    exact ih w' hw'_lt hw'_ne d' u' hdesc

theorem no_six_mul_sq_eq_add_sq (w d u : Nat) (hw : w ≠ 0) :
    6 * (w * w) ≠ d * d + u * u :=
  no_mul_sq_eq_add_sq_mod3 6 (by decide) (by decide) w hw d u

theorem not_sum_two_squares_six (a b : Nat) : 6 ≠ a * a + b * b := by
  have h := no_six_mul_sq_eq_add_sq 1 a b (by decide)
  omega

theorem no_21_mul_sq_eq_add_sq (w d u : Nat) (hw : w ≠ 0) :
    21 * (w * w) ≠ d * d + u * u :=
  no_mul_sq_eq_add_sq_mod3 21 (by decide) (by decide) w hw d u

theorem no_30_mul_sq_eq_add_sq (w d u : Nat) (hw : w ≠ 0) :
    30 * (w * w) ≠ d * d + u * u :=
  no_mul_sq_eq_add_sq_mod3 30 (by decide) (by decide) w hw d u

theorem no_42_mul_sq_eq_add_sq (w d u : Nat) (hw : w ≠ 0) :
    42 * (w * w) ≠ d * d + u * u :=
  no_mul_sq_eq_add_sq_mod3 42 (by decide) (by decide) w hw d u

theorem mod7_sq_add_sq_eq_zero (d u : Nat) (h : (d * d + u * u) % 7 = 0) :
    d % 7 = 0 ∧ u % 7 = 0 := by
  have hchk : ∀ a b : Fin 7, (a.val * a.val + b.val * b.val) % 7 = 0 →
      a.val = 0 ∧ b.val = 0 := by
    intro a b hab
    have hfin := (allFin_iff 7 (fun a => allFin 7 (fun b =>
      decide (¬ ((a.val * a.val + b.val * b.val) % 7 = 0) ∨ (a.val = 0 ∧ b.val = 0))))).mp
      (by decide) a
    have hfin2 := (allFin_iff 7 _).mp hfin b
    rcases of_decide_eq_true hfin2 with hnot | hok
    · exact False.elim (hnot hab)
    · exact hok
  have hmod : ((d % 7) * (d % 7) + (u % 7) * (u % 7)) % 7 = 0 := by
    have h1 := Nat.add_mod (d * d) (u * u) 7
    have h2 := Nat.mul_mod d d 7
    have h3 := Nat.mul_mod u u 7
    omega
  exact hchk ⟨d % 7, Nat.mod_lt d (by omega)⟩ ⟨u % 7, Nat.mod_lt u (by omega)⟩ hmod

theorem no_14_mul_sq_eq_add_sq :
    ∀ w : Nat, w ≠ 0 → ∀ d u : Nat, 14 * (w * w) ≠ d * d + u * u := by
  intro w
  induction w using Nat.strongRecOn with
  | ind w ih =>
    intro hw d u heq
    have h14 : 14 * (w * w) = 7 * (2 * (w * w)) := by omega
    have hmod7 : (d * d + u * u) % 7 = 0 := by
      rw [← heq, h14, Nat.mul_mod_right]
    rcases mod7_sq_add_sq_eq_zero d u hmod7 with ⟨hd7, hu7⟩
    let d' := d / 7
    let u' := u / 7
    have hd_eq : d = 7 * d' := by dsimp [d']; omega
    have hu_eq : u = 7 * u' := by dsimp [u']; omega
    have hstep1 : 2 * (w * w) = 7 * (d' * d' + u' * u') := by
      rw [hd_eq, hu_eq] at heq
      have hring : 7 * (2 * (w * w)) = 7 * (7 * (d' * d' + u' * u')) := by grind
      omega
    have hw_mod7 : ((w % 7) * (w % 7) * 2) % 7 = 0 := by
      have h1 : (2 * (w * w)) % 7 = 0 := by rw [hstep1, Nat.mul_mod_right]
      have h2 := Nat.mul_mod 2 (w * w) 7
      have h3 := Nat.mul_mod w w 7
      have h4 : 2 * (w * w) = (w * w) * 2 := Nat.mul_comm 2 (w * w)
      have h5 := Nat.mul_mod (w * w) 2 7
      omega
    have hw7 : w % 7 = 0 := by
      have hfin := (allFin_iff 7 (fun a =>
        decide (¬ ((a.val * a.val * 2) % 7 = 0) ∨ a.val = 0))).mp (by decide)
        ⟨w % 7, Nat.mod_lt w (by omega)⟩
      rcases of_decide_eq_true hfin with hnot | hok
      · exact False.elim (hnot hw_mod7)
      · exact hok
    let w' := w / 7
    have hw_eq : w = 7 * w' := by dsimp [w']; omega
    have hdesc : 14 * (w' * w') = d' * d' + u' * u' := by
      rw [hw_eq] at hstep1
      have hring : 7 * (14 * (w' * w')) = 7 * (d' * d' + u' * u') := by grind
      omega
    exact ih w' (by omega) (by omega) d' u' hdesc

theorem not_sum_two_squares_14 (a b : Nat) : 14 ≠ a * a + b * b := by
  have h := no_14_mul_sq_eq_add_sq 1 (by decide) a b
  omega

/-! ## Section 6: Incidence Matrix `A A^T = n I + J`, Euler 4-Square Map, & Homogeneous Witt Elimination -/

theorem gram_det_six_43_is_square :
    (6 + 43) * (6 ^ 42) = (7 * (6 ^ 21)) * (7 * (6 ^ 21)) := by
  decide

theorem euler_four_squares_int (a b c d x0 x1 x2 x3 : Int) :
    (a * x0 - b * x1 - c * x2 - d * x3) * (a * x0 - b * x1 - c * x2 - d * x3) +
    (a * x1 + b * x0 + c * x3 - d * x2) * (a * x1 + b * x0 + c * x3 - d * x2) +
    (a * x2 - b * x3 + c * x0 + d * x1) * (a * x2 - b * x3 + c * x0 + d * x1) +
    (a * x3 + b * x2 - c * x1 + d * x0) * (a * x3 + b * x2 - c * x1 + d * x0) =
    (a * a + b * b + c * c + d * d) * (x0 * x0 + x1 * x1 + x2 * x2 + x3 * x3) := by
  grind

/-- Exact `4 x 4` Euler quaternion block for `(a, b, c, d) = (2, 1, 1, 0)` (`2^2 + 1^2 + 1^2 + 0^2 = 6`). -/
def q6Entry (r c : Nat) : Int :=
  match r, c with
  | 0, 0 => 2  | 0, 1 => -1 | 0, 2 => -1 | 0, 3 => 0
  | 1, 0 => 1  | 1, 1 => 2  | 1, 2 => 0  | 1, 3 => 1
  | 2, 0 => 1  | 2, 1 => 0  | 2, 2 => 2  | 2, 3 => -1
  | 3, 0 => 0  | 3, 1 => -1 | 3, 2 => 1  | 3, 3 => 2
  | _, _ => 0

def b6Coeff (p j : Nat) : Int :=
  if p / 4 = j / 4 then q6Entry (p % 4) (j % 4) else 0

def b6Eval (z : Nat → Int) (p : Nat) : Int :=
  let base := 4 * (p / 4)
  match p % 4 with
  | 0 => 2 * z base - z (base + 1) - z (base + 2)
  | 1 => 2 * z (base + 1) + z base + z (base + 3)
  | 2 => 2 * z (base + 2) - z (base + 3) + z base
  | _ => 2 * z (base + 3) + z (base + 2) - z (base + 1)

def evalForm (m : Nat) (c : Nat → Int) (z : Nat → Int) : Int :=
  sumPrefixInt (fun j => c j * z j) (m + 1)

theorem b6_block_norm (z : Nat → Int) (blk : Nat) :
    let base := 4 * blk
    b6Eval z base * b6Eval z base +
    b6Eval z (base + 1) * b6Eval z (base + 1) +
    b6Eval z (base + 2) * b6Eval z (base + 2) +
    b6Eval z (base + 3) * b6Eval z (base + 3) =
    6 * (z base * z base + z (base + 1) * z (base + 1) +
         z (base + 2) * z (base + 2) + z (base + 3) * z (base + 3)) := by
  intro base
  have h0d : base / 4 = blk := by omega
  have h1d : (base + 1) / 4 = blk := by omega
  have h2d : (base + 2) / 4 = blk := by omega
  have h3d : (base + 3) / 4 = blk := by omega
  have h0m : base % 4 = 0 := by omega
  have h1m : (base + 1) % 4 = 1 := by omega
  have h2m : (base + 2) % 4 = 2 := by omega
  have h3m : (base + 3) % 4 = 3 := by omega
  unfold b6Eval
  simp only [h0d, h1d, h2d, h3d, h0m, h1m, h2m, h3m]
  have he := euler_four_squares_int 2 1 1 0 (z base) (z (base + 1)) (z (base + 2)) (z (base + 3))
  grind

theorem b6_blocks_sum_sq (z : Nat → Int) (k : Nat) :
    sumPrefixInt (fun p => b6Eval z p * b6Eval z p) (4 * k) =
      6 * sumPrefixInt (fun j => z j * z j) (4 * k) := by
  induction k with
  | zero => rfl
  | succ m ih =>
    have h4 : 4 * (m + 1) = 4 * m + 4 := by omega
    rw [h4]
    simp only [sumPrefixInt]
    have hblk := b6_block_norm z m
    dsimp at hblk
    rw [ih]
    grind

theorem evalForm_b6Coeff_eq (z : Nat → Int) (p : Nat) (hp : p < 44) :
    evalForm 43 (b6Coeff p) z = b6Eval z p := by
  let blk := p / 4
  have hblk : blk < 11 := by dsimp [blk]; omega
  let base := 4 * blk
  have hb0 : base < 44 := by dsimp [base]; omega
  have hb1 : base + 1 < 44 := by dsimp [base]; omega
  have hb2 : base + 2 < 44 := by dsimp [base]; omega
  have hb3 : base + 3 < 44 := by dsimp [base]; omega
  unfold evalForm
  rw [sumPrefixInt_split_at _ base 44 hb0]
  rw [sumPrefixInt_split_at _ (base + 1) 44 hb1]
  rw [sumPrefixInt_split_at _ (base + 2) 44 hb2]
  rw [sumPrefixInt_split_at _ (base + 3) 44 hb3]
  have hrest : sumPrefixInt (fun j =>
      if j = base + 3 then 0 else if j = base + 2 then 0 else if j = base + 1 then 0 else
      if j = base then 0 else b6Coeff p j * z j) 44 = 0 := by
    refine (sumPrefixInt_congr _ (fun _ => (0 : Int)) 44 ?_).trans (sumPrefixInt_zero 44)
    intro j _
    by_cases h3 : j = base + 3
    · simp [h3]
    · by_cases h2 : j = base + 2
      · simp [h2]
      · by_cases h1 : j = base + 1
        · simp [h1]
        · by_cases h0 : j = base
          · simp [h0]
          · have hdiv : p / 4 ≠ j / 4 := by dsimp [base, blk] at *; omega
            simp [h3, h2, h1, h0, b6Coeff, hdiv]
  rw [hrest]
  have hne10 : base + 1 ≠ base := by omega
  have hne21 : base + 2 ≠ base + 1 := by omega
  have hne20 : base + 2 ≠ base := by omega
  have hne32 : base + 3 ≠ base + 2 := by omega
  have hne31 : base + 3 ≠ base + 1 := by omega
  have hne30 : base + 3 ≠ base := by omega
  simp only [hne10, hne21, hne20, hne32, hne31, hne30, ↓reduceIte]
  have hd0 : base / 4 = p / 4 := by dsimp [base, blk]; omega
  have hd1 : (base + 1) / 4 = p / 4 := by dsimp [base, blk]; omega
  have hd2 : (base + 2) / 4 = p / 4 := by dsimp [base, blk]; omega
  have hd3 : (base + 3) / 4 = p / 4 := by dsimp [base, blk]; omega
  have hm0 : base % 4 = 0 := by dsimp [base]; omega
  have hm1 : (base + 1) % 4 = 1 := by dsimp [base]; omega
  have hm2 : (base + 2) % 4 = 2 := by dsimp [base]; omega
  have hm3 : (base + 3) % 4 = 3 := by dsimp [base]; omega
  unfold b6Coeff b6Eval
  simp only [hd0, hd1, hd2, hd3, hm0, hm1, hm2, hm3, ↓reduceIte]
  have hrem : p % 4 = 0 ∨ p % 4 = 1 ∨ p % 4 = 2 ∨ p % 4 = 3 := by omega
  rcases hrem with hr | hr | hr | hr <;> simp [hr, q6Entry, base, blk] <;> grind

theorem incidence_quad_form_identity (v n : Nat) (inc : Fin v → Fin v → Bool)
    (hcol : ∀ p : Fin v, pointDeg v inc p = n + 1)
    (hpair : ∀ p q : Fin v, p ≠ q →
      ∃ l : Fin v, inc l p = true ∧ inc l q = true ∧
        ∀ m : Fin v, inc m p = true → inc m q = true → m = l)
    (x : Nat → Int) :
    let incN (l p : Nat) : Bool :=
      if hl : l < v then if hp : p < v then inc ⟨l, hl⟩ ⟨p, hp⟩ else false else false
    sumPrefixInt (fun l =>
      let s := sumPrefixInt (fun p => if incN l p = true then x p else 0) v
      s * s) v =
      Int.ofNat n * sumPrefixInt (fun p => x p * x p) v +
        sumPrefixInt x v * sumPrefixInt x v := by
  intro incN
  have hstep1 :
      sumPrefixInt (fun l =>
        sumPrefixInt (fun p => if incN l p = true then x p else 0) v *
        sumPrefixInt (fun p => if incN l p = true then x p else 0) v) v =
      sumPrefixInt (fun p => sumPrefixInt (fun q =>
        sumPrefixInt (fun l =>
          if (incN l p && incN l q) = true then (1 : Int) else 0) v * (x p * x q)) v) v := by
    calc
      _ = sumPrefixInt (fun l => sumPrefixInt (fun p => sumPrefixInt (fun q =>
            (if incN l p = true then x p else 0) *
            (if incN l q = true then x q else 0)) v) v) v := by
            apply sumPrefixInt_congr
            intro l _
            exact sumPrefixInt_sq _ v
      _ = sumPrefixInt (fun p => sumPrefixInt (fun l => sumPrefixInt (fun q =>
            (if incN l p = true then x p else 0) *
            (if incN l q = true then x q else 0)) v) v) v :=
            sumPrefixInt_comm _ v v
      _ = sumPrefixInt (fun p => sumPrefixInt (fun q => sumPrefixInt (fun l =>
            (if incN l p = true then x p else 0) *
            (if incN l q = true then x q else 0)) v) v) v := by
            apply sumPrefixInt_congr
            intro p _
            exact sumPrefixInt_comm _ v v
      _ = _ := by
            apply sumPrefixInt_congr
            intro p _
            apply sumPrefixInt_congr
            intro q _
            rw [← sumPrefixInt_mul_right]
            apply sumPrefixInt_congr
            intro l _
            cases incN l p <;> cases incN l q <;> simp
  rw [hstep1]
  have hcount : ∀ p : Nat, p < v → ∀ q : Nat, q < v →
      sumPrefixInt (fun l => if (incN l p && incN l q) = true then (1 : Int) else 0) v =
        if p = q then Int.ofNat n + 1 else 1 := by
    intro p hp q hq
    by_cases hpq : p = q
    · subst q
      simp only [↓reduceIte]
      have hsame : sumPrefixInt (fun l => if (incN l p && incN l p) = true then (1 : Int) else 0) v =
          Int.ofNat (pointDeg v inc ⟨p, hp⟩) := by
        rw [sumPrefixInt_ofNat_boole]
        unfold pointDeg
        apply congrArg Int.ofNat
        apply sumPrefixNat_congr
        intro l hl
        simp [incN, hl, hp]
      rw [hsame, hcol ⟨p, hp⟩]
      rfl
    · simp only [hpq, ↓reduceIte]
      have hne_fin : (⟨p, hp⟩ : Fin v) ≠ ⟨q, hq⟩ := by
        intro heq; exact hpq (congrArg Fin.val heq)
      rcases hpair ⟨p, hp⟩ ⟨q, hq⟩ hne_fin with ⟨l₀, hl0p, hl0q, huniq⟩
      refine (sumPrefixInt_congr _ (fun l => if l = l₀.val then (1 : Int) else 0) v ?_).trans
        (sumPrefixInt_single l₀.val (1 : Int) v l₀.isLt)
      intro l hl
      by_cases hll0 : l = l₀.val
      · subst l
        simp [incN, l₀.isLt, hp, hq, hl0p, hl0q]
      · simp only [hll0, ↓reduceIte]
        cases hbit : (incN l p && incN l q) with
        | false => rfl
        | true =>
          simp [incN, hl, hp, hq, Bool.and_eq_true] at hbit
          have hm_eq := huniq ⟨l, hl⟩ hbit.1 hbit.2
          exact False.elim (hll0 (congrArg Fin.val hm_eq))
  calc
    sumPrefixInt (fun p => sumPrefixInt (fun q =>
        sumPrefixInt (fun l => if (incN l p && incN l q) = true then (1 : Int) else 0) v *
          (x p * x q)) v) v
      = sumPrefixInt (fun p => sumPrefixInt (fun q =>
          (if q = p then Int.ofNat n * (x p * x p) else 0) + x p * x q) v) v := by
          apply sumPrefixInt_congr
          intro p hp
          apply sumPrefixInt_congr
          intro q hq
          rw [hcount p hp q hq]
          by_cases hqp : q = p
          · subst q; simp; grind
          · have hpq : p ≠ q := fun h => hqp h.symm
            simp [hqp, hpq]
    _ = sumPrefixInt (fun p =>
          Int.ofNat n * (x p * x p) + sumPrefixInt (fun q => x p * x q) v) v := by
          apply sumPrefixInt_congr
          intro p hp
          rw [sumPrefixInt_add, sumPrefixInt_single p (Int.ofNat n * (x p * x p)) v hp]
    _ = Int.ofNat n * sumPrefixInt (fun p => x p * x p) v +
          sumPrefixInt x v * sumPrefixInt x v := by
          rw [sumPrefixInt_add, sumPrefixInt_mul_left, sumPrefixInt_sq]

theorem evalForm_witt_step (m k : Nat) (hk : k < m) (d : Int)
    (pivRow row zSub : Nat → Int) :
    let w : Nat → Int := fun j =>
      if j = k then sumPrefixInt (fun t => if t = k then 0 else pivRow t * zSub t) (m + 1)
      else d * zSub j
    evalForm m row w =
      evalForm m (fun j => if j = k then 0 else row j * d + row k * pivRow j) zSub := by
  intro w
  have hk1 : k < m + 1 := by omega
  unfold evalForm
  rw [sumPrefixInt_split_at (fun j => row j * w j) k (m + 1) hk1]
  have hwk : w k = sumPrefixInt (fun j => if j = k then 0 else pivRow j * zSub j) (m + 1) := by
    dsimp [w]; simp
  rw [hwk, ← sumPrefixInt_mul_left, ← sumPrefixInt_add]
  apply sumPrefixInt_congr
  intro j _
  by_cases hjk : j = k
  · simp [hjk]
  · dsimp [w]
    simp only [hjk, ↓reduceIte]
    grind

theorem int_witt_elimination_prefix (m : Nat) :
    ∀ k : Nat, k ≤ m → ∀ (s : Int), s ≠ 0 → ∀ (c : Nat → Nat → Int),
      ∃ z : Nat → Int, z m ≠ 0 ∧
        ∀ i : Nat, i < k →
          evalForm m (c i) z * evalForm m (c i) z = (s * z i) * (s * z i) := by
  intro k
  induction k with
  | zero =>
    intro _ _ _ _
    refine ⟨fun _ => 1, (fun h0 => by cases h0), fun _ hi => by omega⟩
  | succ k ih =>
    intro hk1 s hs c
    have hk : k < m := by omega
    let a : Int := c k k
    let eps : Int := if a = s then -1 else 1
    have heps_sq : eps * eps = 1 := by
      dsimp [eps]; by_cases h : a = s <;> simp [h]
    let d : Int := s * eps - a
    have hd_ne : d ≠ 0 := by
      dsimp [d, eps]
      by_cases h : a = s
      · simp [h]; omega
      · simp [h]; omega
    have hsd_ne : s * d ≠ 0 := by
      intro hzero
      rcases Int.mul_eq_zero.mp hzero with h0 | h0
      · exact hs h0
      · exact hd_ne h0
    let c' : Nat → Nat → Int := fun i j =>
      if j = k then 0 else c i j * d + c i k * c k j
    rcases ih (by omega) (s * d) hsd_ne c' with ⟨zSub, hz_m, hprev⟩
    let w : Nat → Int := fun j =>
      if j = k then sumPrefixInt (fun t => if t = k then 0 else c k t * zSub t) (m + 1)
      else d * zSub j
    refine ⟨w, ?_, ?_⟩
    · have hmk : m ≠ k := by omega
      dsimp [w]
      simp only [hmk, ↓reduceIte]
      intro hzero
      rcases Int.mul_eq_zero.mp hzero with h0 | h0
      · exact hd_ne h0
      · exact hz_m h0
    · intro i hi
      by_cases hik : i = k
      · subst i
        have hstep := evalForm_witt_step m k hk d (c k) (c k) zSub
        dsimp at hstep
        have hpiv : evalForm m (fun j => if j = k then 0 else c k j * d + c k k * c k j) zSub =
            (s * eps) * w k := by
          have hwk : w k = sumPrefixInt (fun j => if j = k then 0 else c k j * zSub j) (m + 1) := by
            dsimp [w]; simp
          rw [hwk, ← sumPrefixInt_mul_left]
          unfold evalForm
          apply sumPrefixInt_congr
          intro j _
          by_cases hjk : j = k
          · simp [hjk]
          · simp only [hjk, ↓reduceIte]
            dsimp [d, a]
            grind
        change evalForm m (c k) w * evalForm m (c k) w = (s * w k) * (s * w k)
        rw [hstep, hpiv]
        calc
          ((s * eps) * w k) * ((s * eps) * w k)
              = (eps * eps) * ((s * w k) * (s * w k)) := by grind
          _ = (s * w k) * (s * w k) := by rw [heps_sq]; grind
      · have hilt : i < k := by omega
        have hstep := evalForm_witt_step m k hk d (c k) (c i) zSub
        dsimp at hstep
        change evalForm m (c i) w * evalForm m (c i) w = (s * w i) * (s * w i)
        rw [hstep]
        have hih := hprev i hilt
        have hwi : w i = d * zSub i := by dsimp [w]; simp [hik]
        rw [hwi]
        have hscale : (s * (d * zSub i)) * (s * (d * zSub i)) =
            ((s * d) * zSub i) * ((s * d) * zSub i) := by grind
        rw [hscale]
        exact hih

theorem int_witt_elimination (m : Nat) (s : Int) (hs : s ≠ 0) (c : Nat → Nat → Int) :
    ∃ z : Nat → Int, z m ≠ 0 ∧
      ∀ i : Nat, i < m →
        evalForm m (c i) z * evalForm m (c i) z = (s * z i) * (s * z i) :=
  int_witt_elimination_prefix m m (Nat.le_refl m) s hs c

/-! ## Section 7: Complete Unconditional Non-Existence of a Projective Plane of Order 6 -/

theorem int_ofNat_add (a b : Nat) : Int.ofNat (a + b) = Int.ofNat a + Int.ofNat b := rfl

theorem int_ofNat_mul (a b : Nat) : Int.ofNat (a * b) = Int.ofNat a * Int.ofNat b := rfl

theorem int_sq_eq_ofNat_natAbs_sq (t : Int) :
    t * t = Int.ofNat (t.natAbs * t.natAbs) := by
  cases t with
  | ofNat m => rfl
  | negSucc m =>
    change Int.negSucc m * Int.negSucc m = Int.ofNat ((m + 1) * (m + 1))
    have hneg : Int.negSucc m = - Int.ofNat (m + 1) := rfl
    rw [hneg, int_ofNat_mul]
    grind

theorem no_projective_plane_order_6 (inc : Fin 43 → Fin 43 → Bool)
    (hcol : ∀ p : Fin 43, pointDeg 43 inc p = 7)
    (hpair : ∀ p q : Fin 43, p ≠ q →
      ∃ l : Fin 43, inc l p = true ∧ inc l q = true ∧
        ∀ m : Fin 43, inc m p = true → inc m q = true → m = l) : False := by
  let incN (l p : Nat) : Bool :=
    if hl : l < 43 then if hp : p < 43 then inc ⟨l, hl⟩ ⟨p, hp⟩ else false else false
  let lCoeff (l j : Nat) : Int :=
    sumPrefixInt (fun p => if incN l p = true then b6Coeff p j else 0) 43
  rcases int_witt_elimination 43 6 (by decide) lCoeff with ⟨z, hz43, hwitt⟩
  let x : Nat → Int := b6Eval z
  have hlForm : ∀ l : Nat, l < 43 →
      evalForm 43 (lCoeff l) z =
        sumPrefixInt (fun p => if incN l p = true then x p else 0) 43 := by
    intro l _
    unfold evalForm
    calc
      sumPrefixInt (fun j => lCoeff l j * z j) 44
          = sumPrefixInt (fun j => sumPrefixInt (fun p =>
              (if incN l p = true then b6Coeff p j else 0) * z j) 43) 44 := by
              apply sumPrefixInt_congr
              intro j _
              exact (sumPrefixInt_mul_right _ (z j) 43).symm
      _ = sumPrefixInt (fun p => sumPrefixInt (fun j =>
              (if incN l p = true then b6Coeff p j else 0) * z j) 44) 43 :=
              sumPrefixInt_comm _ 44 43
      _ = sumPrefixInt (fun p => if incN l p = true then x p else 0) 43 := by
              apply sumPrefixInt_congr
              intro p hp
              by_cases hbit : incN l p = true
              · simp only [hbit, ↓reduceIte]
                exact evalForm_b6Coeff_eq z p (by omega)
              · simp [hbit, sumPrefixInt_zero]
  have hsum_sq_eq :
      sumPrefixInt (fun l =>
        let s := sumPrefixInt (fun p => if incN l p = true then x p else 0) 43
        s * s) 43 =
      sumPrefixInt (fun i => (6 * z i) * (6 * z i)) 43 := by
    apply sumPrefixInt_congr
    intro l hl
    dsimp
    rw [← hlForm l hl]
    exact hwitt l hl
  have hinc := incidence_quad_form_identity 43 6 inc hcol hpair x
  dsimp at hinc
  rw [hsum_sq_eq] at hinc
  have hquat44 := b6_blocks_sum_sq z 11
  change sumPrefixInt (fun p => x p * x p) 44 = 6 * sumPrefixInt (fun j => z j * z j) 44 at hquat44
  simp only [sumPrefixInt] at hquat44
  have hscale_z : 6 * (6 * sumPrefixInt (fun j => z j * z j) 43) =
      sumPrefixInt (fun i => (6 * z i) * (6 * z i)) 43 := by
    rw [← sumPrefixInt_mul_left, ← sumPrefixInt_mul_left]
    apply sumPrefixInt_congr
    intro i _
    grind
  have hdescent_int :
      (6 : Int) * (x 43 * x 43) =
        (6 * z 43) * (6 * z 43) + sumPrefixInt x 43 * sumPrefixInt x 43 := by
    have h6q : (6 : Int) * (sumPrefixInt (fun p => x p * x p) 43 + x 43 * x 43) =
        (6 : Int) * (6 * (sumPrefixInt (fun j => z j * z j) 43 + z 43 * z 43)) :=
      congrArg ((6 : Int) * ·) hquat44
    grind
  let wNat : Nat := (x 43).natAbs
  let dNat : Nat := (6 * z 43).natAbs
  let uNat : Nat := (sumPrefixInt x 43).natAbs
  have hdescent_nat : 6 * (wNat * wNat) = dNat * dNat + uNat * uNat := by
    rw [int_sq_eq_ofNat_natAbs_sq (x 43),
        int_sq_eq_ofNat_natAbs_sq (6 * z 43),
        int_sq_eq_ofNat_natAbs_sq (sumPrefixInt x 43)] at hdescent_int
    have hcast_eq : Int.ofNat (6 * (wNat * wNat)) = Int.ofNat (dNat * dNat + uNat * uNat) :=
      hdescent_int
    exact Int.ofNat.inj hcast_eq
  have hd_pos : 0 < dNat := by
    dsimp [dNat]
    have h6z : (6 : Int) * z 43 ≠ 0 := by omega
    exact Int.natAbs_pos.mpr h6z
  have hw_ne : wNat ≠ 0 := by
    intro hw0
    rw [hw0] at hdescent_nat
    have hd_sq_pos : 0 < dNat * dNat := Nat.mul_pos hd_pos hd_pos
    omega
  exact no_six_mul_sq_eq_add_sq wNat dNat uNat hw_ne hdescent_nat

theorem erdos_723_leq_11_from_no_order_10
    (no_order_10 : ∀ inc10 : Fin 111 → Fin 111 → Bool,
      (∀ l : Fin 111, lineCard 111 inc10 l = 11) →
      (∀ p : Fin 111, pointDeg 111 inc10 p = 11) →
      NearPlane 111 inc10 →
      ExistsConfig 111 inc10 → False)
    {v n : Nat} (inc : Fin v → Fin v → Bool)
    (np : NearPlane v inc) (ec : ExistsConfig v inc)
    (hv : v = n * n + n + 1)
    (hrow : ∀ l : Fin v, lineCard v inc l = n + 1)
    (hcol : ∀ p : Fin v, pointDeg v inc p = n + 1)
    (hn_le : n ≤ 11) : IsPrimePowNat n := by
  have hn_ge2 : 2 ≤ n := projectivePlane_two_le_order np ec hrow
  rcases primePow_classification_leq_11 n hn_ge2 hn_le with hpp | rfl | rfl
  · exact hpp
  · have hv43 : v = 43 := by omega
    subst v
    have hpair6 : ∀ p q : Fin 43, p ≠ q →
        ∃ l : Fin 43, inc l p = true ∧ inc l q = true ∧
          ∀ m : Fin 43, inc m p = true → inc m q = true → m = l := by
      intro p q hpq
      rcases np.has_lines p q hpq with ⟨l, hlp, hlq⟩
      refine ⟨l, hlp, hlq, fun m hmp hmq => ?_⟩
      rcases np.eq_or_eq p q m l hmp hmq hlp hlq with heq | heq
      · exact False.elim (hpq heq)
      · exact heq
    exact False.elim (no_projective_plane_order_6 inc hcol hpair6)
  · have hv111 : v = 111 := by omega
    subst v
    exact False.elim (no_order_10 inc hrow hcol np ec)

end Erdos723BruckRyserCore
