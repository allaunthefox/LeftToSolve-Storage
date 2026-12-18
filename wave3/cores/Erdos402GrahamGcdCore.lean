/-
Copyright 2026 Left to Solve Outside-Audit Pipeline (Wave 3 Problem B).
Zero-Mathlib (Init-only) Lean 4.36.0 formalization of structural theorems,
coercion semantics, Winterle's prime-element theorem, Boyle's theorem,
Szemeredi's prime-cardinality theorem, unconditional small-cardinality cases
(|A| <= 7), equality families, and negative-control counterexamples for
Erdos Problem 402 (Graham's 1970 Greatest Common Divisor Theorem).
-/

namespace Erdos402GrahamGcdCore

/-! ## Section 1: Exact `Rat` vs `Nat`-floor Coercion & Division Semantics -/

/-- Direct kernel proof that `(a / n : Rat)` elaborates in Lean 4 as exact rational
division `(a : Rat) / (n : Rat)`, NOT truncated natural division `((a / n : Nat) : Rat)`. -/
theorem rat_div_elab_eq (a n : Nat) : (a / n : Rat) = (a : Rat) / (n : Rat) := rfl

theorem rat_mul_div_cancel_right {g n : Nat} (hn : 0 < n) :
    ((g : Rat) * (n : Rat)) / (n : Rat) = (g : Rat) := by
  have hn0 : (n : Rat) ≠ 0 := by
    rw [ne_eq, Rat.natCast_eq_zero_iff]
    omega
  rw [Rat.div_def, Rat.mul_assoc, Rat.mul_inv_cancel (n : Rat) hn0, Rat.mul_one]

/-- Exact rational upper bound `(g : Rat) ≤ (a / n : Rat)` is equivalent to `g * n ≤ a`. -/
theorem rat_le_div_iff_mul_le {g a n : Nat} (hn : 0 < n) :
    ((g : Rat) ≤ (a / n : Rat)) ↔ g * n ≤ a := by
  have hn0 : (n : Rat) ≠ 0 := by
    rw [ne_eq, Rat.natCast_eq_zero_iff]
    omega
  have hnn : (0 : Rat) ≤ (n : Rat) := Rat.natCast_nonneg
  constructor
  · intro h
    have h1 : (g : Rat) * (n : Rat) ≤ ((a : Rat) / (n : Rat)) * (n : Rat) :=
      Rat.mul_le_mul_of_nonneg_right h hnn
    rw [Rat.div_mul_cancel hn0, ← Rat.natCast_mul] at h1
    exact Rat.natCast_le_natCast.mp h1
  · intro h
    rcases Rat.le_total (a := (g : Rat)) (b := (a : Rat) / (n : Rat)) with hle | hge
    · exact hle
    · have h1 : ((a : Rat) / (n : Rat)) * (n : Rat) ≤ (g : Rat) * (n : Rat) :=
        Rat.mul_le_mul_of_nonneg_right hge hnn
      rw [Rat.div_mul_cancel hn0, ← Rat.natCast_mul] at h1
      have h2 : a ≤ g * n := Rat.natCast_le_natCast.mp h1
      have heq : a = g * n := by omega
      subst heq
      rw [rat_div_elab_eq, Rat.natCast_mul, rat_mul_div_cancel_right hn]
      exact Rat.le_refl

/-- Exact rational lower bound `(a / n : Rat) ≤ (g : Rat)` (used in `erdos_402.variants.equality`)
is equivalent to `a ≤ g * n`. -/
theorem rat_div_le_iff_le_mul {a n g : Nat} (hn : 0 < n) :
    ((a / n : Rat) ≤ (g : Rat)) ↔ a ≤ g * n := by
  have hn0 : (n : Rat) ≠ 0 := by
    rw [ne_eq, Rat.natCast_eq_zero_iff]
    omega
  have hnn : (0 : Rat) ≤ (n : Rat) := Rat.natCast_nonneg
  constructor
  · intro h
    have h1 : ((a : Rat) / (n : Rat)) * (n : Rat) ≤ (g : Rat) * (n : Rat) :=
      Rat.mul_le_mul_of_nonneg_right h hnn
    rw [Rat.div_mul_cancel hn0, ← Rat.natCast_mul] at h1
    exact Rat.natCast_le_natCast.mp h1
  · intro h
    rcases Rat.le_total (a := (a : Rat) / (n : Rat)) (b := (g : Rat)) with hle | hge
    · exact hle
    · have h1 : (g : Rat) * (n : Rat) ≤ ((a : Rat) / (n : Rat)) * (n : Rat) :=
        Rat.mul_le_mul_of_nonneg_right hge hnn
      rw [Rat.div_mul_cancel hn0, ← Rat.natCast_mul] at h1
      have h2 : g * n ≤ a := Rat.natCast_le_natCast.mp h1
      have heq : a = g * n := by omega
      subst heq
      rw [rat_div_elab_eq, Rat.natCast_mul, rat_mul_div_cancel_right hn]
      exact Rat.le_refl

/-- Truncated `Nat` floor inequality `g ≤ a / n` is ALSO equivalent to `g * n ≤ a` for `0 < n`. -/
theorem nat_le_div_iff_mul_le {g a n : Nat} (hn : 0 < n) :
    g ≤ a / n ↔ g * n ≤ a := by
  constructor
  · intro h
    have h1 : n * g ≤ n * (a / n) := Nat.mul_le_mul_left n h
    have h2 : n * (a / n) + a % n = a := Nat.div_add_mod a n
    rw [Nat.mul_comm n g] at h1
    omega
  · intro h
    have h2 : n * (a / n) + a % n = a := Nat.div_add_mod a n
    have hmod : a % n < n := Nat.mod_lt a hn
    by_cases hlt : a / n < g
    · have hge : a / n + 1 ≤ g := by omega
      have hm : n * (a / n + 1) ≤ n * g := Nat.mul_le_mul_left n hge
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm n g] at hm
      omega
    · omega

/-- Three-way equivalence for Graham's main inequality `a.gcd b ≤ (a / n : Rat)`. -/
theorem graham_ineq_three_way_iff {a b n : Nat} (hn : 0 < n) :
    (((Nat.gcd a b : Rat) ≤ (a / n : Rat)) ↔ Nat.gcd a b * n ≤ a) ∧
    ((Nat.gcd a b ≤ a / n) ↔ Nat.gcd a b * n ≤ a) :=
  ⟨rat_le_div_iff_mul_le hn, nat_le_div_iff_mul_le hn⟩

/-- Divergence witness 1 (`A = [2, 3]`): for the reverse inequality in `erdos_402.variants.equality`,
truncated `Nat` division `(a / 2 : Nat) ≤ a.gcd b` holds for all pairs in `[2, 3]`, whereas
exact `Rat` division `(a / 2 : Rat) ≤ (a.gcd b : Rat)` fails at `(3, 2)`. -/
theorem equality_reverse_diverge_two_three :
    (∀ a ∈ ([2, 3] : List Nat), ∀ b ∈ ([2, 3] : List Nat), a / 2 ≤ Nat.gcd a b) ∧
    ¬ (∀ a ∈ ([2, 3] : List Nat), ∀ b ∈ ([2, 3] : List Nat),
        (a / (2 : Nat) : Rat) ≤ (Nat.gcd a b : Rat)) := by
  constructor
  · decide
  · intro h
    have h32 : ((3 : Nat) / (2 : Nat) : Rat) ≤ (Nat.gcd 3 2 : Rat) :=
      h 3 (by decide) 2 (by decide)
    have hmul : 3 ≤ Nat.gcd 3 2 * 2 := (rat_div_le_iff_le_mul (by decide)).mp h32
    have hgcd : Nat.gcd 3 2 = 1 := by decide
    omega

/-- Divergence witness 2 (`A = [3, 4, 6]`): primitive 3-element non-equality set falsely accepted
by truncated `Nat` floor `(a / 3 : Nat) ≤ a.gcd b` but rejected by exact `Rat` division. -/
theorem equality_reverse_diverge_three_four_six :
    (∀ a ∈ ([3, 4, 6] : List Nat), ∀ b ∈ ([3, 4, 6] : List Nat), a / 3 ≤ Nat.gcd a b) ∧
    ¬ (∀ a ∈ ([3, 4, 6] : List Nat), ∀ b ∈ ([3, 4, 6] : List Nat),
        (a / (3 : Nat) : Rat) ≤ (Nat.gcd a b : Rat)) := by
  constructor
  · decide
  · intro h
    have h43 : ((4 : Nat) / (3 : Nat) : Rat) ≤ (Nat.gcd 4 3 : Rat) :=
      h 4 (by decide) 3 (by decide)
    have hmul : 4 ≤ Nat.gcd 4 3 * 3 := (rat_div_le_iff_le_mul (by decide)).mp h43
    have hgcd : Nat.gcd 4 3 = 1 := by decide
    omega

/-! ## Section 2: Finite Set (`List Nat` + `Nodup`) & GCD Infrastructure -/

def PosList (A : List Nat) : Prop := ∀ x ∈ A, 0 < x

theorem zero_not_mem_iff_posList (A : List Nat) : 0 ∉ A ↔ PosList A := by
  constructor
  · intro h0 x hx
    cases x with
    | zero => exact False.elim (h0 hx)
    | succ k => exact Nat.zero_lt_succ k
  · intro hp h0
    have hlt : 0 < 0 := hp 0 h0
    omega

def eraseFirst (a : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => if x = a then xs else x :: eraseFirst a xs

theorem length_eraseFirst_of_mem {a : Nat} :
    ∀ {ys : List Nat}, a ∈ ys → (eraseFirst a ys).length + 1 = ys.length
  | [], h => nomatch h
  | y :: ys, h => by
    simp only [eraseFirst]
    by_cases hy : y = a
    · simp [hy]
    · simp only [hy, ↓reduceIte, List.length_cons]
      rcases List.mem_cons.mp h with rfl | hmem
      · exact False.elim (hy rfl)
      · have ih := length_eraseFirst_of_mem hmem
        omega

theorem mem_eraseFirst_of_ne {a z : Nat} (hne : z ≠ a) :
    ∀ {ys : List Nat}, z ∈ ys → z ∈ eraseFirst a ys
  | [], h => nomatch h
  | y :: ys, h => by
    simp only [eraseFirst]
    by_cases hy : y = a
    · subst hy
      simp only [↓reduceIte]
      rcases List.mem_cons.mp h with rfl | hmem
      · exact False.elim (hne rfl)
      · exact hmem
    · simp only [hy, ↓reduceIte, List.mem_cons]
      rcases List.mem_cons.mp h with rfl | hmem
      · exact Or.inl rfl
      · exact Or.inr (mem_eraseFirst_of_ne hne hmem)

theorem sub_mem_of_mem_eraseFirst {a z : Nat} :
    ∀ {ys : List Nat}, z ∈ eraseFirst a ys → z ∈ ys
  | [], h => nomatch h
  | y :: ys, h => by
    simp only [eraseFirst] at h
    by_cases hy : y = a
    · simp only [hy, ↓reduceIte] at h
      exact List.mem_cons.mpr (Or.inr h)
    · simp only [hy, ↓reduceIte, List.mem_cons] at h
      rcases h with rfl | hmem
      · exact List.mem_cons_self
      · exact List.mem_cons.mpr (Or.inr (sub_mem_of_mem_eraseFirst hmem))

theorem nodup_eraseFirst (a : Nat) :
    ∀ {ys : List Nat}, ys.Nodup → (eraseFirst a ys).Nodup
  | [], _ => List.Pairwise.nil
  | y :: ys, hnd => by
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hnd
    simp only [eraseFirst]
    by_cases hy : y = a
    · simp only [hy, ↓reduceIte]
      exact htail
    · simp only [hy, ↓reduceIte]
      exact List.pairwise_cons.mpr
        ⟨fun z hz => hhead z (sub_mem_of_mem_eraseFirst hz), nodup_eraseFirst a htail⟩

theorem not_mem_eraseFirst_of_nodup {a : Nat} :
    ∀ {ys : List Nat}, ys.Nodup → a ∉ eraseFirst a ys
  | [], _ => by simp [eraseFirst]
  | y :: ys, hnd => by
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hnd
    simp only [eraseFirst]
    by_cases hy : y = a
    · subst hy
      simp only [↓reduceIte]
      intro hmem
      exact hhead y hmem rfl
    · simp only [hy, ↓reduceIte, List.mem_cons]
      intro h
      rcases h with rfl | hmem
      · exact hy rfl
      · exact not_mem_eraseFirst_of_nodup htail hmem

/-- Fundamental finite pigeonhole / subset-cardinality inequality on `List Nat`. -/
theorem nodup_length_le_of_subset :
    ∀ {xs ys : List Nat}, xs.Nodup → (∀ x ∈ xs, x ∈ ys) → xs.length ≤ ys.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, ys, hnd, hsub => by
    obtain ⟨hneq, hnd_xs⟩ := List.pairwise_cons.mp hnd
    have hx_ys : x ∈ ys := hsub x List.mem_cons_self
    have hlen : (eraseFirst x ys).length + 1 = ys.length := length_eraseFirst_of_mem hx_ys
    have hsub' : ∀ z ∈ xs, z ∈ eraseFirst x ys := by
      intro z hz
      have hzx : z ≠ x := fun h => hneq z hz h.symm
      exact mem_eraseFirst_of_ne hzx (hsub z (List.mem_cons.mpr (Or.inr hz)))
    have ih := nodup_length_le_of_subset hnd_xs hsub'
    simp only [List.length_cons]
    omega

theorem nodup_map_of_injOn {f : Nat → Nat} :
    ∀ {xs : List Nat}, xs.Nodup →
      (∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y) → (xs.map f).Nodup
  | [], _, _ => List.Pairwise.nil
  | x :: xs, hnd, hinj => by
    obtain ⟨hneq, htail⟩ := List.pairwise_cons.mp hnd
    simp only [List.map_cons]
    apply List.pairwise_cons.mpr
    constructor
    · intro z hz heq
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
      have hxy : x = y :=
        hinj x List.mem_cons_self y (List.mem_cons.mpr (Or.inr hy)) heq
      exact hneq y hy hxy
    · exact nodup_map_of_injOn htail (fun a ha b hb =>
        hinj a (List.mem_cons.mpr (Or.inr ha)) b (List.mem_cons.mpr (Or.inr hb)))

theorem nodup_append_of_disjoint :
    ∀ {xs ys : List Nat}, xs.Nodup → ys.Nodup → (∀ x ∈ xs, x ∉ ys) → (xs ++ ys).Nodup
  | [], _, _, hys, _ => hys
  | x :: xs, ys, hxs, hys, hdisj => by
    obtain ⟨hneq, htail⟩ := List.pairwise_cons.mp hxs
    simp only [List.cons_append]
    apply List.pairwise_cons.mpr
    constructor
    · intro z hz heq
      rcases List.mem_append.mp hz with h1 | h2
      · exact hneq z h1 heq
      · rw [heq] at hdisj
        exact hdisj z List.mem_cons_self h2
    · exact nodup_append_of_disjoint htail hys
        (fun a ha => hdisj a (List.mem_cons.mpr (Or.inr ha)))

theorem nodup_filter (p : Nat → Bool) :
    ∀ {xs : List Nat}, xs.Nodup → (xs.filter p).Nodup
  | [], _ => List.Pairwise.nil
  | x :: xs, hnd => by
    obtain ⟨hneq, htail⟩ := List.pairwise_cons.mp hnd
    simp only [List.filter]
    cases hp : p x with
    | false => exact nodup_filter p htail
    | true =>
      apply List.pairwise_cons.mpr
      exact ⟨fun z hz => hneq z (List.mem_filter.mp hz).1, nodup_filter p htail⟩

theorem length_filter_add_not (p : Nat → Bool) :
    ∀ (xs : List Nat), (xs.filter p).length + (xs.filter (fun x => !p x)).length = xs.length
  | [] => rfl
  | x :: xs => by
    have ih := length_filter_add_not p xs
    simp only [List.filter]
    cases p x <;> simp only [Bool.not_false, Bool.not_true, List.length_cons] <;> omega

def icc1 (m : Nat) : List Nat := (List.range m).map (· + 1)

theorem length_icc1 (m : Nat) : (icc1 m).length = m := by
  simp [icc1]

theorem mem_icc1 {x m : Nat} : x ∈ icc1 m ↔ 1 ≤ x ∧ x ≤ m := by
  simp only [icc1, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩
    omega
  · intro ⟨h1, h2⟩
    exact ⟨x - 1, by omega, by omega⟩

theorem nodup_range' : ∀ (s len : Nat), (List.range' s len).Nodup
  | _, 0 => List.Pairwise.nil
  | s, len + 1 => by
    simp only [List.range'_succ]
    apply List.pairwise_cons.mpr
    refine ⟨?_, nodup_range' (s + 1) len⟩
    intro z hz
    have hbounds : s + 1 ≤ z ∧ z < s + 1 + len := by
      simpa [List.mem_range'_1] using hz
    omega

theorem nodup_range (m : Nat) : (List.range m).Nodup := by
  rw [List.range_eq_range']
  exact nodup_range' 0 m

theorem nodup_icc1 (m : Nat) : (icc1 m).Nodup := by
  apply nodup_map_of_injOn (nodup_range m)
  intro x _ y _ h
  omega

def maxList : List Nat → Nat
  | [] => 0
  | x :: xs => if x ≤ maxList xs then maxList xs else x

theorem le_maxList {x : Nat} : ∀ {xs : List Nat}, x ∈ xs → x ≤ maxList xs
  | [], h => nomatch h
  | y :: ys, h => by
    simp only [maxList]
    rcases List.mem_cons.mp h with hxy | hmem
    · subst hxy
      by_cases hx : x ≤ maxList ys <;> simp [hx]
    · have ih := le_maxList hmem
      by_cases hy : y ≤ maxList ys <;> simp [hy] <;> omega

theorem maxList_mem : ∀ {xs : List Nat}, xs ≠ [] → maxList xs ∈ xs
  | [], h => False.elim (h rfl)
  | [x], _ => by
    simp only [maxList]
    by_cases hx : x ≤ 0
    · have hx0 : x = 0 := by omega
      subst hx0
      simp
    · simp [hx]
  | x :: y :: ys, _ => by
    have ih : maxList (y :: ys) ∈ y :: ys := maxList_mem (by simp)
    simp only [maxList] at ih ⊢
    by_cases h : x ≤ (if y ≤ maxList ys then maxList ys else y)
    · simp only [h, ↓reduceIte]
      exact List.mem_cons.mpr (Or.inr ih)
    · simp only [h, ↓reduceIte]
      exact List.mem_cons_self

theorem length_le_maxList {A : List Nat} (hnd : A.Nodup) (hpos : PosList A) :
    A.length ≤ maxList A := by
  have hsub : ∀ x ∈ A, x ∈ icc1 (maxList A) := by
    intro x hx
    exact mem_icc1.mpr ⟨hpos x hx, le_maxList hx⟩
  have hle := nodup_length_le_of_subset hnd hsub
  rw [length_icc1] at hle
  exact hle

def minList : List Nat → Nat
  | [] => 0
  | [x] => x
  | x :: y :: ys => if x ≤ minList (y :: ys) then x else minList (y :: ys)

theorem minList_le {x : Nat} : ∀ {xs : List Nat}, x ∈ xs → minList xs ≤ x
  | [], h => nomatch h
  | [y], h => by
    rcases List.mem_cons.mp h with hxy | h2
    · subst hxy; simp [minList]
    · nomatch h2
  | y :: z :: zs, h => by
    simp only [minList]
    rcases List.mem_cons.mp h with hxy | hmem
    · subst hxy
      by_cases hx : x ≤ minList (z :: zs) <;> simp [hx] <;> omega
    · have ih : minList (z :: zs) ≤ x := minList_le hmem
      by_cases hy : y ≤ minList (z :: zs) <;> simp [hy] <;> omega

theorem minList_mem : ∀ {xs : List Nat}, xs ≠ [] → minList xs ∈ xs
  | [], h => False.elim (h rfl)
  | [x], _ => by simp [minList]
  | x :: y :: ys, _ => by
    have ih : minList (y :: ys) ∈ y :: ys := minList_mem (by simp)
    simp only [minList]
    by_cases h : x ≤ minList (y :: ys)
    · simp only [h, ↓reduceIte]
      exact List.mem_cons_self
    · simp only [h, ↓reduceIte]
      exact List.mem_cons.mpr (Or.inr ih)

def listGcd : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.gcd x (listGcd xs)

theorem listGcd_dvd {x : Nat} : ∀ {xs : List Nat}, x ∈ xs → listGcd xs ∣ x
  | [], h => nomatch h
  | y :: ys, h => by
    simp only [listGcd]
    rcases List.mem_cons.mp h with hxy | hmem
    · subst hxy; exact Nat.gcd_dvd_left x (listGcd ys)
    · exact Nat.dvd_trans (Nat.gcd_dvd_right y (listGcd ys)) (listGcd_dvd hmem)

theorem dvd_listGcd {d : Nat} : ∀ {xs : List Nat}, (∀ x ∈ xs, d ∣ x) → d ∣ listGcd xs
  | [], _ => Nat.dvd_zero d
  | y :: ys, h => by
    simp only [listGcd]
    exact Nat.dvd_gcd (h y List.mem_cons_self)
      (dvd_listGcd (fun z hz => h z (List.mem_cons.mpr (Or.inr hz))))

theorem listGcd_pos {A : List Nat} (hpos : PosList A) (hne : A ≠ []) : 0 < listGcd A := by
  cases A with
  | nil => exact False.elim (hne rfl)
  | cons x xs =>
    simp only [listGcd]
    have hx : 0 < x := hpos x List.mem_cons_self
    have hdvd : Nat.gcd x (listGcd xs) ∣ x := Nat.gcd_dvd_left x (listGcd xs)
    rcases hdvd with ⟨k, hk⟩
    cases hg : Nat.gcd x (listGcd xs) with
    | zero =>
      rw [hg, Nat.zero_mul] at hk
      omega
    | succ m => exact Nat.zero_lt_succ m

/-! ## Section 3: GCD-Scaling Invariance (`d • A`) & Primitive Reduction -/

def HasGrahamBound (A : List Nat) : Prop :=
  ∃ a ∈ A, ∃ b ∈ A, (Nat.gcd a b : Rat) ≤ (a / A.length : Rat)

def HasGrahamBoundNat (A : List Nat) : Prop :=
  ∃ a ∈ A, ∃ b ∈ A, Nat.gcd a b * A.length ≤ a

theorem hasGrahamBound_iff_nat {A : List Nat} (hne : A ≠ []) :
    HasGrahamBound A ↔ HasGrahamBoundNat A := by
  have hlen : 0 < A.length := by
    cases A with
    | nil => exact False.elim (hne rfl)
    | cons _ _ => simp
  constructor
  · rintro ⟨a, ha, b, hb, hle⟩
    exact ⟨a, ha, b, hb, (rat_le_div_iff_mul_le hlen).mp hle⟩
  · rintro ⟨a, ha, b, hb, hle⟩
    exact ⟨a, ha, b, hb, (rat_le_div_iff_mul_le hlen).mpr hle⟩

/-- Exact GCD-scaling invariance `d • A`: scaling every element of `A` by `d > 0`
preserves Graham's inequality in both directions. -/
theorem graham_scale_iff {A : List Nat} (hne : A ≠ []) {d : Nat} (hd : 0 < d) :
    HasGrahamBound (A.map (d * ·)) ↔ HasGrahamBound A := by
  have hne_map : A.map (d * ·) ≠ [] := by
    cases A with
    | nil => exact False.elim (hne rfl)
    | cons _ _ => simp
  rw [hasGrahamBound_iff_nat hne_map, hasGrahamBound_iff_nat hne]
  constructor
  · rintro ⟨da, hda, db, hdb, hle⟩
    rw [List.length_map] at hle
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hda
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hdb
    rw [Nat.gcd_mul_left, Nat.mul_assoc] at hle
    exact ⟨a, ha, b, hb, Nat.le_of_mul_le_mul_left hle hd⟩
  · rintro ⟨a, ha, b, hb, hle⟩
    refine ⟨d * a, List.mem_map.mpr ⟨a, ha, rfl⟩, d * b, List.mem_map.mpr ⟨b, hb, rfl⟩, ?_⟩
    rw [List.length_map, Nat.gcd_mul_left, Nat.mul_assoc]
    exact Nat.mul_le_mul_left d hle

/-- Scaling invariance for the reverse equality condition `(a / |A| : Rat) ≤ a.gcd b`. -/
theorem equality_scale_iff {A : List Nat} (hne : A ≠ []) {d : Nat} (hd : 0 < d) :
    (∀ x ∈ A.map (d * ·), ∀ y ∈ A.map (d * ·),
      (x / (A.map (d * ·)).length : Rat) ≤ (Nat.gcd x y : Rat)) ↔
    (∀ a ∈ A, ∀ b ∈ A, (a / A.length : Rat) ≤ (Nat.gcd a b : Rat)) := by
  have hlen : 0 < A.length := by
    cases A with
    | nil => exact False.elim (hne rfl)
    | cons _ _ => simp
  have hlen_m : 0 < (A.map (d * ·)).length := by
    rw [List.length_map]; exact hlen
  constructor
  · intro h a ha b hb
    have h1 := h (d * a) (List.mem_map.mpr ⟨a, ha, rfl⟩)
      (d * b) (List.mem_map.mpr ⟨b, hb, rfl⟩)
    have h2 : d * a ≤ Nat.gcd (d * a) (d * b) * A.length := by
      have hm := (rat_div_le_iff_le_mul hlen_m).mp h1
      rwa [List.length_map] at hm
    rw [Nat.gcd_mul_left, Nat.mul_assoc] at h2
    exact (rat_div_le_iff_le_mul hlen).mpr (Nat.le_of_mul_le_mul_left h2 hd)
  · intro h x hx y hy
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
    have h1 : a ≤ Nat.gcd a b * A.length := (rat_div_le_iff_le_mul hlen).mp (h a ha b hb)
    apply (rat_div_le_iff_le_mul hlen_m).mpr
    rw [List.length_map, Nat.gcd_mul_left, Nat.mul_assoc]
    exact Nat.mul_le_mul_left d h1

theorem map_mul_div_id {g : Nat} :
    ∀ (xs : List Nat), (∀ x ∈ xs, g ∣ x) → (xs.map (· / g)).map (g * ·) = xs
  | [], _ => rfl
  | x :: xs, hdvd => by
    simp only [List.map_cons]
    rw [Nat.mul_div_cancel' (hdvd x List.mem_cons_self)]
    congr 1
    exact map_mul_div_id xs (fun z hz => hdvd z (List.mem_cons.mpr (Or.inr hz)))

theorem primitive_map_props {A : List Nat} (hnd : A.Nodup) (hpos : PosList A) (hne : A ≠ []) :
    let g := listGcd A
    let B := A.map (· / g)
    0 < g ∧ B.Nodup ∧ PosList B ∧ B ≠ [] ∧ B.length = A.length ∧ listGcd B = 1 ∧
      A = B.map (g * ·) := by
  dsimp only
  have hgpos : 0 < listGcd A := listGcd_pos hpos hne
  have hA_eq : A = (A.map (· / listGcd A)).map (listGcd A * ·) :=
    (map_mul_div_id A (fun x hx => listGcd_dvd hx)).symm
  have hBnd : (A.map (· / listGcd A)).Nodup := by
    apply nodup_map_of_injOn hnd
    intro x hx y hy hxy
    have hgx : listGcd A * (x / listGcd A) = x := Nat.mul_div_cancel' (listGcd_dvd hx)
    have hgy : listGcd A * (y / listGcd A) = y := Nat.mul_div_cancel' (listGcd_dvd hy)
    rw [← hgx, ← hgy, hxy]
  have hBpos : PosList (A.map (· / listGcd A)) := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
    have hgx : listGcd A * (x / listGcd A) = x := Nat.mul_div_cancel' (listGcd_dvd hx)
    have hxpos : 0 < x := hpos x hx
    cases hq : x / listGcd A with
    | zero =>
      rw [hq, Nat.mul_zero] at hgx
      omega
    | succ k => exact Nat.zero_lt_succ k
  have hBne : A.map (· / listGcd A) ≠ [] := by
    cases A with
    | nil => exact False.elim (hne rfl)
    | cons _ _ => simp
  have hBlen : (A.map (· / listGcd A)).length = A.length := List.length_map _
  have hBgcd : listGcd (A.map (· / listGcd A)) = 1 := by
    let B := A.map (· / listGcd A)
    have hdpos : 0 < listGcd B := listGcd_pos hBpos hBne
    have hdg : ∀ x ∈ A, listGcd A * listGcd B ∣ x := by
      intro x hx
      have h1 : listGcd B ∣ x / listGcd A := listGcd_dvd (List.mem_map.mpr ⟨x, hx, rfl⟩)
      obtain ⟨k, hk⟩ := h1
      refine ⟨k, ?_⟩
      have hgx : listGcd A * (x / listGcd A) = x := Nat.mul_div_cancel' (listGcd_dvd hx)
      rw [← hgx, hk, Nat.mul_assoc]
    have hdvd_g : listGcd A * listGcd B ∣ listGcd A := dvd_listGcd hdg
    obtain ⟨m, hm⟩ := hdvd_g
    have h1 : listGcd A * (listGcd B * m) = listGcd A * 1 := by
      rw [← Nat.mul_assoc, ← hm, Nat.mul_one]
    have hbm : listGcd B * m = 1 := Nat.eq_of_mul_eq_mul_left hgpos h1
    cases hB_val : listGcd B with
    | zero => omega
    | succ k =>
      cases k with
      | zero => rfl
      | succ k2 =>
        rw [hB_val] at hbm
        cases m with
        | zero => simp at hbm
        | succ m2 =>
          rw [Nat.add_mul, Nat.mul_add] at hbm
          omega
  exact ⟨hgpos, hBnd, hBpos, hBne, hBlen, hBgcd, hA_eq⟩

/-! ## Section 4: Unit-Element (`1 ∈ A`), Singleton, and Bounded-Ratio Cases -/

theorem graham_of_singleton {A : List Nat} (hlen : A.length = 1) :
    HasGrahamBound A := by
  cases A with
  | nil => simp at hlen
  | cons a rest =>
    cases rest with
    | nil =>
      apply (hasGrahamBound_iff_nat (by simp)).mpr
      refine ⟨a, List.mem_cons_self, a, List.mem_cons_self, ?_⟩
      simp [Nat.gcd_self]
    | cons _ _ => simp at hlen

theorem graham_of_one_mem {A : List Nat} (hnd : A.Nodup) (hpos : PosList A) (h1 : 1 ∈ A) :
    HasGrahamBound A := by
  have hne : A ≠ [] := by
    intro h; subst h; nomatch h1
  apply (hasGrahamBound_iff_nat hne).mpr
  refine ⟨maxList A, maxList_mem hne, 1, h1, ?_⟩
  rw [Nat.gcd_one_right, Nat.one_mul]
  exact length_le_maxList hnd hpos

/-- Bounded-ratio criterion: if `A` has an element `a` and another element `b` such that
`gcd(a, b) * |A| ≤ a` (e.g., `maxList A ≥ |A| * d` for a witness with `gcd ≤ d`), Graham holds. -/
theorem graham_of_bounded_gcd_witness {A : List Nat} (hne : A ≠ [])
    {a b d : Nat} (ha : a ∈ A) (hb : b ∈ A) (hg : Nat.gcd a b ≤ d) (hd : d * A.length ≤ a) :
    HasGrahamBound A := by
  apply (hasGrahamBound_iff_nat hne).mpr
  exact ⟨a, ha, b, hb, Nat.le_trans (Nat.mul_le_mul_right A.length hg) hd⟩

/-! ## Section 5: Primality, `ordCompl`, and Szemeredi's Prime-Cardinality Theorem -/

def IsPrime (p : Nat) : Prop := 2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

theorem IsPrime.pos {p : Nat} (hp : IsPrime p) : 0 < p := by
  have := hp.1; omega

theorem IsPrime.not_dvd_one {p : Nat} (hp : IsPrime p) : ¬ (p ∣ 1) := by
  rintro ⟨k, hk⟩
  have hp2 := hp.1
  cases k with
  | zero => simp at hk
  | succ k' =>
    have : 2 * 1 ≤ p * (k' + 1) := Nat.mul_le_mul hp2 (by omega)
    omega

theorem IsPrime.coprime_of_not_dvd {p a : Nat} (hp : IsPrime p) (hndvd : ¬ p ∣ a) :
    Nat.Coprime p a := by
  unfold Nat.Coprime
  rcases hp.2 (Nat.gcd p a) (Nat.gcd_dvd_left p a) with h1 | hp_eq
  · exact h1
  · exfalso
    apply hndvd
    rw [← hp_eq]
    exact Nat.gcd_dvd_right p a

theorem IsPrime.dvd_mul {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · exact Or.inr ((hp.coprime_of_not_dvd ha).dvd_of_dvd_mul_left h)

/-- Existence of smallest prime divisor `minFac` for every integer `n ≥ 2`. -/
theorem exists_prime_dvd : ∀ (n : Nat), 2 ≤ n → ∃ p : Nat, IsPrime p ∧ p ∣ n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn2
    by_cases hpr : ∀ d : Nat, d ∣ n → d = 1 ∨ d = n
    · exact ⟨n, ⟨hn2, hpr⟩, Nat.dvd_refl n⟩
    · have hex : ∃ d : Nat, d ∣ n ∧ 2 ≤ d ∧ d < n := by
        -- Find a proper divisor directly by scanning `icc1 (n - 1)`
        let propDivs := (icc1 (n - 1)).filter (fun d => decide (2 ≤ d ∧ d ∣ n))
        cases hpd : propDivs with
        | nil =>
          exfalso
          apply hpr
          intro d hdvd
          obtain ⟨k, hk⟩ := hdvd
          cases d with
          | zero =>
            rw [Nat.zero_mul] at hk; omega
          | succ d1 =>
            cases d1 with
            | zero => exact Or.inl rfl
            | succ d2 =>
              have hd_pos : 0 < k := by
                cases k with
                | zero => rw [Nat.mul_zero] at hk; omega
                | succ m => exact Nat.zero_lt_succ m
              have hd_le : d2 + 2 ≤ n := by
                have h1 : (d2 + 2) * 1 ≤ (d2 + 2) * k := Nat.mul_le_mul_left _ hd_pos
                rw [Nat.mul_one, ← hk] at h1
                exact h1
              by_cases hlt : d2 + 2 < n
              · exfalso
                have hmem : d2 + 2 ∈ propDivs := by
                  apply List.mem_filter.mpr
                  refine ⟨mem_icc1.mpr ⟨by omega, by omega⟩, decide_eq_true ⟨by omega, ⟨k, hk⟩⟩⟩
                rw [hpd] at hmem; nomatch hmem
              · exact Or.inr (by omega)
        | cons d ds =>
          have hdm : d ∈ propDivs := by rw [hpd]; exact List.mem_cons_self
          obtain ⟨h1, h2⟩ := List.mem_filter.mp hdm
          obtain ⟨_, hle⟩ := mem_icc1.mp h1
          obtain ⟨hd2, hdvd⟩ := of_decide_eq_true h2
          exact ⟨d, hdvd, hd2, by omega⟩
      obtain ⟨d, hdvd, hd2, hdlt⟩ := hex
      obtain ⟨p, hp, hpd⟩ := ih d hdlt hd2
      exact ⟨p, hp, Nat.dvd_trans hpd hdvd⟩

def stripFuel (p : Nat) : Nat → Nat → Nat
  | 0, a => a
  | fuel + 1, a => if decide (p ∣ a) then stripFuel p fuel (a / p) else a

def ordCompl (p a : Nat) : Nat := stripFuel p a a

theorem stripFuel_spec {p : Nat} (hp : 2 ≤ p) :
    ∀ (fuel a : Nat), 0 < a → a ≤ fuel →
      0 < stripFuel p fuel a ∧ ¬ (p ∣ stripFuel p fuel a) ∧ ∃ k, a = p ^ k * stripFuel p fuel a
  | 0, a, ha, hle => by omega
  | fuel + 1, a, ha, hle => by
    simp only [stripFuel]
    by_cases hdiv : p ∣ a
    · have hdec : decide (p ∣ a) = true := decide_eq_true hdiv
      rw [hdec]
      simp only [↓reduceIte]
      have hmul : p * (a / p) = a := Nat.mul_div_cancel' hdiv
      have hap_pos : 0 < a / p := by
        cases hq : a / p with
        | zero => rw [hq, Nat.mul_zero] at hmul; omega
        | succ m => exact Nat.zero_lt_succ m
      have hap_lt : a / p < a := by
        have h2 : 2 * (a / p) ≤ p * (a / p) := Nat.mul_le_mul_right (a / p) hp
        omega
      obtain ⟨hpos', hnd', k, hk⟩ := stripFuel_spec hp fuel (a / p) hap_pos (by omega)
      refine ⟨hpos', hnd', k + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm (p ^ k) p, Nat.mul_assoc, ← hk, hmul]
    · have hdec : decide (p ∣ a) = false := decide_eq_false hdiv
      rw [hdec]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨ha, hdiv, 0, by simp⟩

theorem ordCompl_spec {p a : Nat} (hp : IsPrime p) (ha : 0 < a) :
    0 < ordCompl p a ∧ ¬ (p ∣ ordCompl p a) ∧ ∃ k, a = p ^ k * ordCompl p a :=
  stripFuel_spec hp.1 a a ha (Nat.le_refl a)

theorem pow_prime_not_dvd_cancel {p u v : Nat} (hp : IsPrime p)
    (hu : ¬ p ∣ u) (hv : ¬ p ∣ v) :
    ∀ (k1 k2 : Nat), p ^ k1 * u = p ^ k2 * v → k1 = k2 ∧ u = v
  | 0, 0, h => by simp at h; exact ⟨rfl, h⟩
  | k1 + 1, 0, h => by
    simp only [Nat.pow_zero, Nat.one_mul, Nat.pow_succ, Nat.mul_comm (p ^ k1) p,
      Nat.mul_assoc] at h
    exact False.elim (hv ⟨p ^ k1 * u, h.symm⟩)
  | 0, k2 + 1, h => by
    simp only [Nat.pow_zero, Nat.one_mul, Nat.pow_succ, Nat.mul_comm (p ^ k2) p,
      Nat.mul_assoc] at h
    exact False.elim (hu ⟨p ^ k2 * v, h⟩)
  | k1 + 1, k2 + 1, h => by
    rw [Nat.pow_succ, Nat.mul_comm (p ^ k1) p, Nat.mul_assoc,
        Nat.pow_succ, Nat.mul_comm (p ^ k2) p, Nat.mul_assoc] at h
    have h' : p ^ k1 * u = p ^ k2 * v := Nat.eq_of_mul_eq_mul_left hp.pos h
    obtain ⟨hk, huv⟩ := pow_prime_not_dvd_cancel hp hu hv k1 k2 h'
    exact ⟨by omega, huv⟩

theorem ordCompl_mul {p a b : Nat} (hp : IsPrime p) (ha : 0 < a) (hb : 0 < b) :
    ordCompl p (a * b) = ordCompl p a * ordCompl p b := by
  obtain ⟨_, hnda, ka, hka⟩ := ordCompl_spec hp ha
  obtain ⟨_, hndb, kb, hkb⟩ := ordCompl_spec hp hb
  have hab : 0 < a * b := Nat.mul_pos ha hb
  obtain ⟨_, hndab, kab, hkab⟩ := ordCompl_spec hp hab
  have hnd_prod : ¬ p ∣ ordCompl p a * ordCompl p b := by
    intro h
    rcases hp.dvd_mul h with h1 | h2
    · exact hnda h1
    · exact hndb h2
  have heq : p ^ kab * ordCompl p (a * b) = p ^ (ka + kb) * (ordCompl p a * ordCompl p b) := by
    rw [← hkab, Nat.pow_add]
    calc
      a * b = (p ^ ka * ordCompl p a) * (p ^ kb * ordCompl p b) := by rw [← hka, ← hkb]
      _ = p ^ ka * (ordCompl p a * (p ^ kb * ordCompl p b)) := by rw [Nat.mul_assoc]
      _ = p ^ ka * (p ^ kb * (ordCompl p a * ordCompl p b)) := by
          rw [← Nat.mul_assoc (ordCompl p a), Nat.mul_comm (ordCompl p a) (p ^ kb), Nat.mul_assoc]
      _ = (p ^ ka * p ^ kb) * (ordCompl p a * ordCompl p b) := by rw [Nat.mul_assoc]
  exact (pow_prime_not_dvd_cancel hp hndab hnd_prod kab (ka + kb) heq).2

theorem ordCompl_eq_self_of_not_dvd {p x : Nat} (hp : IsPrime p) (hx : 0 < x) (hnd : ¬ p ∣ x) :
    ordCompl p x = x := by
  obtain ⟨_, hndo, k, hk⟩ := ordCompl_spec hp hx
  have h1 : p ^ k * ordCompl p x = p ^ 0 * x := by simp [← hk]
  exact (pow_prime_not_dvd_cancel hp hndo hnd k 0 h1).2

theorem mod_cancel_of_coprime {p c x y : Nat} (hp : IsPrime p) (hnd : ¬ p ∣ c)
    (hx : x < p) (hy : y < p) (hmod : (c * x) % p = (c * y) % p) : x = y := by
  by_cases hle : x ≤ y
  · have hdiff : p ∣ c * (y - x) := by
      have h1 : c * y = c * x + c * (y - x) := by
        rw [← Nat.mul_add]
        congr 1
        omega
      have hd1 := Nat.div_add_mod (c * x) p
      have hd2 := Nat.div_add_mod (c * y) p
      have hqle : (c * x) / p ≤ (c * y) / p :=
        Nat.div_le_div_right (Nat.mul_le_mul_left c hle)
      have hmul : p * ((c * y) / p - (c * x) / p) = c * (y - x) := by
        rw [Nat.mul_sub]
        omega
      exact ⟨(c * y) / p - (c * x) / p, hmul.symm⟩
    have hdvd_yx : p ∣ (y - x) := (hp.coprime_of_not_dvd hnd).dvd_of_dvd_mul_left hdiff
    cases hyx : y - x with
    | zero => omega
    | succ d =>
      rw [hyx] at hdvd_yx
      obtain ⟨k, hk⟩ := hdvd_yx
      cases k with
      | zero => simp at hk
      | succ k' =>
        have : p * 1 ≤ p * (k' + 1) := Nat.mul_le_mul_left p (by omega)
        omega
  · have hge : y ≤ x := by omega
    have hdiff : p ∣ c * (x - y) := by
      have h1 : c * x = c * y + c * (x - y) := by
        rw [← Nat.mul_add]
        congr 1
        omega
      have hd1 := Nat.div_add_mod (c * x) p
      have hd2 := Nat.div_add_mod (c * y) p
      have hqle : (c * y) / p ≤ (c * x) / p :=
        Nat.div_le_div_right (Nat.mul_le_mul_left c hge)
      have hmul : p * ((c * x) / p - (c * y) / p) = c * (x - y) := by
        rw [Nat.mul_sub]
        omega
      exact ⟨(c * x) / p - (c * y) / p, hmul.symm⟩
    have hdvd_xy : p ∣ (x - y) := (hp.coprime_of_not_dvd hnd).dvd_of_dvd_mul_left hdiff
    cases hxy : x - y with
    | zero => omega
    | succ d =>
      rw [hxy] at hdvd_xy
      obtain ⟨k, hk⟩ := hdvd_xy
      cases k with
      | zero => simp at hk
      | succ k' =>
        have : p * 1 ≤ p * (k' + 1) := Nat.mul_le_mul_left p (by omega)
        omega

/-- Szemeredi's Prime-Cardinality Theorem (in Velez 1977):
Graham's GCD bound holds unconditionally whenever `|A|` is prime. -/
theorem graham_of_prime_length {A : List Nat} (hnd : A.Nodup) (hpos : PosList A)
    (hp : IsPrime A.length) : HasGrahamBound A := by
  have hne : A ≠ [] := by
    intro h; subst h; simp [IsPrime] at hp
  apply (hasGrahamBound_iff_nat hne).mpr
  by_cases hbad : ∃ a ∈ A, ∃ b ∈ A, Nat.gcd a b * A.length ≤ a
  · exact hbad
  · exfalso
    let color : Nat → Nat := fun a => (ordCompl A.length a) % A.length
    have hinj : ∀ a ∈ A, ∀ b ∈ A, color a = color b → a = b := by
      intro a ha b hb hcol
      have hap : 0 < a := hpos a ha
      have hbp : 0 < b := hpos b hb
      have hga : Nat.gcd a b * (a / Nat.gcd a b) = a :=
        Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
      have hgb : Nat.gcd a b * (b / Nat.gcd a b) = b :=
        Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
      have hgpos : 0 < Nat.gcd a b := by
        cases hg0 : Nat.gcd a b with
        | zero => rw [hg0, Nat.zero_mul] at hga; omega
        | succ m => exact Nat.zero_lt_succ m
      have hxpos : 0 < a / Nat.gcd a b := by
        cases hx0 : a / Nat.gcd a b with
        | zero => rw [hx0, Nat.mul_zero] at hga; omega
        | succ m => exact Nat.zero_lt_succ m
      have hypos : 0 < b / Nat.gcd a b := by
        cases hy0 : b / Nat.gcd a b with
        | zero => rw [hy0, Nat.mul_zero] at hgb; omega
        | succ m => exact Nat.zero_lt_succ m
      have hxlt : a / Nat.gcd a b < A.length := by
        by_cases hlt : a / Nat.gcd a b < A.length
        · exact hlt
        · exfalso
          apply hbad
          refine ⟨a, ha, b, hb, ?_⟩
          have : Nat.gcd a b * A.length ≤ Nat.gcd a b * (a / Nat.gcd a b) :=
            Nat.mul_le_mul_left _ (by omega)
          omega
      have hylt : b / Nat.gcd a b < A.length := by
        by_cases hlt : b / Nat.gcd a b < A.length
        · exact hlt
        · exfalso
          apply hbad
          refine ⟨b, hb, a, ha, ?_⟩
          have : Nat.gcd a b * A.length ≤ Nat.gcd a b * (b / Nat.gcd a b) :=
            Nat.mul_le_mul_left _ (by omega)
          rw [Nat.gcd_comm]
          omega
      have hpx : ¬ A.length ∣ (a / Nat.gcd a b) := by
        rintro ⟨k, hk⟩
        cases k with
        | zero => rw [Nat.mul_zero] at hk; exact Nat.ne_of_gt hxpos hk
        | succ k' =>
          have h1 : A.length * 1 ≤ A.length * (k' + 1) := Nat.mul_le_mul_left _ (by omega)
          rw [Nat.mul_one, ← hk] at h1
          exact Nat.not_le_of_gt hxlt h1
      have hpy : ¬ A.length ∣ (b / Nat.gcd a b) := by
        rintro ⟨k, hk⟩
        cases k with
        | zero => rw [Nat.mul_zero] at hk; exact Nat.ne_of_gt hypos hk
        | succ k' =>
          have h1 : A.length * 1 ≤ A.length * (k' + 1) := Nat.mul_le_mul_left _ (by omega)
          rw [Nat.mul_one, ← hk] at h1
          exact Nat.not_le_of_gt hylt h1
      have hox : ordCompl A.length (a / Nat.gcd a b) = a / Nat.gcd a b :=
        ordCompl_eq_self_of_not_dvd hp hxpos hpx
      have hoy : ordCompl A.length (b / Nat.gcd a b) = b / Nat.gcd a b :=
        ordCompl_eq_self_of_not_dvd hp hypos hpy
      have hoa : ordCompl A.length a = ordCompl A.length (Nat.gcd a b) * (a / Nat.gcd a b) := by
        conv => lhs; rw [← hga]
        rw [ordCompl_mul hp hgpos hxpos, hox]
      have hob : ordCompl A.length b = ordCompl A.length (Nat.gcd a b) * (b / Nat.gcd a b) := by
        conv => lhs; rw [← hgb]
        rw [ordCompl_mul hp hgpos hypos, hoy]
      have hnd_og : ¬ A.length ∣ ordCompl A.length (Nat.gcd a b) :=
        (ordCompl_spec hp hgpos).2.1
      dsimp only [color] at hcol
      rw [hoa, hob] at hcol
      have hxy : a / Nat.gcd a b = b / Nat.gcd a b :=
        mod_cancel_of_coprime hp hnd_og hxlt hylt hcol
      calc
        a = Nat.gcd a b * (a / Nat.gcd a b) := hga.symm
        _ = Nat.gcd a b * (b / Nat.gcd a b) := by rw [hxy]
        _ = b := hgb
    have hmap_nd : (A.map color).Nodup := nodup_map_of_injOn hnd hinj
    have hsub : ∀ z ∈ A.map color, z ∈ icc1 (A.length - 1) := by
      intro z hz
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hz
      dsimp only [color]
      obtain ⟨_, hndo, _⟩ := ordCompl_spec hp (hpos a ha)
      apply mem_icc1.mpr
      have hlt : (ordCompl A.length a) % A.length < A.length := Nat.mod_lt _ hp.pos
      have hnz : (ordCompl A.length a) % A.length ≠ 0 := by
        intro hz0
        apply hndo
        have hd := Nat.div_add_mod (ordCompl A.length a) A.length
        rw [hz0, Nat.add_zero] at hd
        exact ⟨(ordCompl A.length a) / A.length, hd.symm⟩
      omega
    have hle := nodup_length_le_of_subset hmap_nd hsub
    rw [List.length_map, length_icc1] at hle
    have hp2 : 2 ≤ A.length := hp.1
    omega

/-! ## Section 6: Large-Prime Divisor Lemma (`|A| ≤ p`) & Boyle's Theorem (`|A| ≤ 2 * p`) -/

/-- If `gcd(A) = 1` and some element `a ∈ A` has a prime divisor `p ≥ |A|`, Graham's bound holds. -/
theorem graham_of_large_prime_dvd {A : List Nat} (hpos : PosList A) (hne : A ≠ [])
    (hgcd : listGcd A = 1) {a p : Nat} (ha : a ∈ A) (hp : IsPrime p)
    (hpa : p ∣ a) (hcard : A.length ≤ p) : HasGrahamBound A := by
  apply (hasGrahamBound_iff_nat hne).mpr
  have hex_not : ∃ b ∈ A, ¬ p ∣ b := by
    let V := A.filter (fun x => !decide (p ∣ x))
    cases hV : V with
    | nil =>
      exfalso
      have hall : ∀ x ∈ A, p ∣ x := by
        intro x hx
        by_cases hpx : p ∣ x
        · exact hpx
        · have hmem : x ∈ V := by
            apply List.mem_filter.mpr
            exact ⟨hx, by simp [decide_eq_false hpx]⟩
          rw [hV] at hmem
          nomatch hmem
      have hd : p ∣ listGcd A := dvd_listGcd hall
      rw [hgcd] at hd
      exact hp.not_dvd_one hd
    | cons b bs =>
      have hbV : b ∈ V := by rw [hV]; exact List.mem_cons_self
      have hbf := List.mem_filter.mp hbV
      refine ⟨b, hbf.1, ?_⟩
      intro hpb
      have hdec : decide (p ∣ b) = true := decide_eq_true hpb
      rw [hdec] at hbf
      simp at hbf
  obtain ⟨b, hb, hpb⟩ := hex_not
  refine ⟨a, ha, b, hb, ?_⟩
  have hpg : ¬ p ∣ Nat.gcd a b := fun h => hpb (Nat.dvd_trans h (Nat.gcd_dvd_right a b))
  have hcop : Nat.Coprime p (Nat.gcd a b) := hp.coprime_of_not_dvd hpg
  have hmul : p * (a / p) = a := Nat.mul_div_cancel' hpa
  have hdvd_prod : Nat.gcd a b ∣ p * (a / p) := by
    rw [hmul]; exact Nat.gcd_dvd_left a b
  have hcop' : Nat.Coprime (Nat.gcd a b) p := by
    unfold Nat.Coprime
    rw [Nat.gcd_comm]
    exact hcop
  have hdvd_q : Nat.gcd a b ∣ a / p := hcop'.dvd_of_dvd_mul_left hdvd_prod
  obtain ⟨k, hk⟩ := hdvd_q
  have hapos : 0 < a := hpos a ha
  have hqpos : 0 < a / p := by
    cases hq : a / p with
    | zero => rw [hq, Nat.mul_zero] at hmul; omega
    | succ m => exact Nat.zero_lt_succ m
  have hkpos : 0 < k := by
    cases k with
    | zero => rw [Nat.mul_zero] at hk; omega
    | succ m => exact Nat.zero_lt_succ m
  have hgle : Nat.gcd a b ≤ a / p := by
    rw [hk]
    have : Nat.gcd a b * 1 ≤ Nat.gcd a b * k := Nat.mul_le_mul_left _ hkpos
    omega
  calc
    Nat.gcd a b * A.length ≤ Nat.gcd a b * p := Nat.mul_le_mul_left _ hcard
    _ ≤ (a / p) * p := Nat.mul_le_mul_right p hgle
    _ = a := by rw [Nat.mul_comm, hmul]

/-- Boyle's Theorem (1978): If `gcd(A) = 1` and some element `a ∈ A` has a prime divisor `q`
with `|A| ≤ 2 * q`, Graham's GCD bound holds. -/
theorem graham_of_boyle_prime_dvd {A : List Nat} (hnd : A.Nodup) (hpos : PosList A)
    (hne : A ≠ []) (hgcd : listGcd A = 1) {a q : Nat} (ha : a ∈ A) (hq : IsPrime q)
    (hqa : q ∣ a) (hlarge : A.length ≤ 2 * q) : HasGrahamBound A := by
  by_cases hcard : A.length ≤ q
  · exact graham_of_large_prime_dvd hpos hne hgcd ha hq hqa hcard
  · apply (hasGrahamBound_iff_nat hne).mpr
    by_cases hbad : ∃ x ∈ A, ∃ y ∈ A, Nat.gcd x y * A.length ≤ x
    · exact hbad
    · exfalso
      have hqn : q < A.length := by omega
      let C := A.filter (fun x => decide (q ∣ x))
      let V := A.filter (fun x => !decide (q ∣ x))
      let U := C.map (· / q)
      have hpart : C.length + V.length = A.length :=
        length_filter_add_not (fun x => decide (q ∣ x)) A
      have haC : a ∈ C := List.mem_filter.mpr ⟨ha, decide_eq_true hqa⟩
      have hCne : C ≠ [] := by intro h; rw [h] at haC; nomatch haC
      have hUne : U ≠ [] := by
        cases hC : C with
        | nil => exact False.elim (hCne hC)
        | cons _ _ => simp [U, hC]
      have hVne : V ≠ [] := by
        intro hV
        have hall : ∀ x ∈ A, q ∣ x := by
          intro x hx
          by_cases hqx : q ∣ x
          · exact hqx
          · have hm : x ∈ V := by
              apply List.mem_filter.mpr
              exact ⟨hx, by simp [decide_eq_false hqx]⟩
            rw [hV] at hm
            nomatch hm
        have hd : q ∣ listGcd A := dvd_listGcd hall
        rw [hgcd] at hd
        exact hq.not_dvd_one hd
      have hCnd : C.Nodup := nodup_filter _ hnd
      have hVnd : V.Nodup := nodup_filter _ hnd
      have hUnd : U.Nodup := by
        apply nodup_map_of_injOn hCnd
        intro x hx y hy hxy
        have hqx : q ∣ x := of_decide_eq_true (List.mem_filter.mp hx).2
        have hqy : q ∣ y := of_decide_eq_true (List.mem_filter.mp hy).2
        have hx1 := Nat.mul_div_cancel' hqx
        have hy1 := Nat.mul_div_cancel' hqy
        rw [← hx1, ← hy1, hxy]
      have hUlen : U.length = C.length := List.length_map _
      have hcross : ∀ c ∈ C, ∀ v ∈ V, Nat.gcd c v = c / q ∧ (c / q) ∣ v := by
        intro c hc v hv
        have hcA : c ∈ A := (List.mem_filter.mp hc).1
        have hqc : q ∣ c := of_decide_eq_true (List.mem_filter.mp hc).2
        have hvA : v ∈ A := (List.mem_filter.mp hv).1
        have hqv : ¬ q ∣ v := by
          have hv2 := (List.mem_filter.mp hv).2
          intro hdiv
          rw [decide_eq_true hdiv] at hv2
          simp at hv2
        have hcpos : 0 < c := hpos c hcA
        have hqg : ¬ q ∣ Nat.gcd c v := fun h => hqv (Nat.dvd_trans h (Nat.gcd_dvd_right c v))
        have hgm : Nat.gcd c v * (c / Nat.gcd c v) = c :=
          Nat.mul_div_cancel' (Nat.gcd_dvd_left c v)
        have hq_prod : q ∣ Nat.gcd c v * (c / Nat.gcd c v) := by rw [hgm]; exact hqc
        have hq_quot : q ∣ (c / Nat.gcd c v) :=
          (hq.coprime_of_not_dvd hqg).dvd_of_dvd_mul_left hq_prod
        obtain ⟨k, hk⟩ := hq_quot
        have hqpos : 0 < c / Nat.gcd c v := by
          cases h0 : c / Nat.gcd c v with
          | zero => rw [h0, Nat.mul_zero] at hgm; omega
          | succ m => exact Nat.zero_lt_succ m
        have hkpos : 0 < k := by
          cases k with
          | zero => rw [Nat.mul_zero] at hk; omega
          | succ m => exact Nat.zero_lt_succ m
        have hquot_lt : c / Nat.gcd c v < A.length := by
          by_cases hlt : c / Nat.gcd c v < A.length
          · exact hlt
          · exfalso
            apply hbad
            refine ⟨c, hcA, v, hvA, ?_⟩
            have : Nat.gcd c v * A.length ≤ Nat.gcd c v * (c / Nat.gcd c v) :=
              Nat.mul_le_mul_left _ (by omega)
            omega
        have hk1 : k = 1 := by
          cases k with
          | zero => omega
          | succ k' =>
            cases k' with
            | zero => rfl
            | succ k2 =>
              have h2q : q * 2 ≤ q * (k2 + 1 + 1) := Nat.mul_le_mul_left q (by omega)
              omega
        rw [hk1, Nat.mul_one] at hk
        have hcq : q * (c / q) = c := Nat.mul_div_cancel' hqc
        have hgc : q * Nat.gcd c v = c := by rw [← hk, Nat.mul_comm, hgm]
        have hg_eq : Nat.gcd c v = c / q :=
          Nat.eq_of_mul_eq_mul_left hq.pos (hgc.trans hcq.symm)
        exact ⟨hg_eq, hg_eq ▸ Nat.gcd_dvd_right c v⟩
      have hcrossU : ∀ u ∈ U, ∀ v ∈ V,
          u ∣ v ∧ v / u ∈ eraseFirst q (icc1 (A.length - 1)) := by
        intro u hu v hv
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hu
        obtain ⟨hg_eq, hdvd⟩ := hcross c hc v hv
        refine ⟨hdvd, ?_⟩
        have hvA : v ∈ A := (List.mem_filter.mp hv).1
        have hcA : c ∈ A := (List.mem_filter.mp hc).1
        have hqv : ¬ q ∣ v := by
          have hv2 := (List.mem_filter.mp hv).2
          intro hdiv
          rw [decide_eq_true hdiv] at hv2
          simp at hv2
        have hvpos : 0 < v := hpos v hvA
        have hvmul : (c / q) * (v / (c / q)) = v := Nat.mul_div_cancel' hdvd
        have hne_q : v / (c / q) ≠ q := by
          intro heq
          apply hqv
          rw [← hvmul, heq, Nat.mul_comm]
          exact ⟨c / q, rfl⟩
        apply mem_eraseFirst_of_ne hne_q
        apply mem_icc1.mpr
        have hpos_r : 0 < v / (c / q) := by
          cases hr0 : v / (c / q) with
          | zero => rw [hr0, Nat.mul_zero] at hvmul; omega
          | succ m => exact Nat.zero_lt_succ m
        have hlt_r : v / (c / q) < A.length := by
          by_cases hlt : v / (c / q) < A.length
          · exact hlt
          · exfalso
            apply hbad
            refine ⟨v, hvA, c, hcA, ?_⟩
            rw [Nat.gcd_comm, hg_eq]
            have : (c / q) * A.length ≤ (c / q) * (v / (c / q)) :=
              Nat.mul_le_mul_left (c / q) (by omega)
            omega
        omega
      let u0 := minList U
      let v0 := minList V
      have hu0 : u0 ∈ U := minList_mem hUne
      have hv0 : v0 ∈ V := minList_mem hVne
      have hv0pos : 0 < v0 := hpos v0 (List.mem_filter.mp hv0).1
      let S1 := U.map (fun u => v0 / u)
      let Vrest := eraseFirst v0 V
      let S2 := Vrest.map (fun v => v / u0)
      have hS1nd : S1.Nodup := by
        apply nodup_map_of_injOn hUnd
        intro u1 hu1 u2 hu2 heq
        have hd1 : u1 ∣ v0 := (hcrossU u1 hu1 v0 hv0).1
        have hd2 : u2 ∣ v0 := (hcrossU u2 hu2 v0 hv0).1
        have hm1 : (v0 / u1) * u1 = v0 := Nat.div_mul_cancel hd1
        have hm2 : (v0 / u2) * u2 = v0 := Nat.div_mul_cancel hd2
        have hqp : 0 < v0 / u1 := by
          cases hq0 : v0 / u1 with
          | zero => rw [hq0, Nat.zero_mul] at hm1; omega
          | succ m => exact Nat.zero_lt_succ m
        have hqp2 : 0 < v0 / u2 := by rw [← heq]; exact hqp
        rw [heq] at hm1
        exact Nat.eq_of_mul_eq_mul_left hqp2 (hm1.trans hm2.symm)
      have hVrest_nd : Vrest.Nodup := nodup_eraseFirst v0 hVnd
      have hS2nd : S2.Nodup := by
        apply nodup_map_of_injOn hVrest_nd
        intro v1 hv1 v2 hv2 heq
        have hv1V : v1 ∈ V := sub_mem_of_mem_eraseFirst hv1
        have hv2V : v2 ∈ V := sub_mem_of_mem_eraseFirst hv2
        have hd1 : u0 ∣ v1 := (hcrossU u0 hu0 v1 hv1V).1
        have hd2 : u0 ∣ v2 := (hcrossU u0 hu0 v2 hv2V).1
        have hm1 : u0 * (v1 / u0) = v1 := Nat.mul_div_cancel' hd1
        have hm2 : u0 * (v2 / u0) = v2 := Nat.mul_div_cancel' hd2
        rw [← hm1, ← hm2, heq]
      have hdisj : ∀ x ∈ S1, x ∉ S2 := by
        intro x hx1 hx2
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx1
        obtain ⟨v, hv, heq⟩ := List.mem_map.mp hx2
        have hvV : v ∈ V := sub_mem_of_mem_eraseFirst hv
        have hv_ne : v ≠ v0 := by
          intro h; subst h
          exact not_mem_eraseFirst_of_nodup hVnd hv
        have hv0_le : v0 ≤ v := minList_le hvV
        have hv0_lt : v0 < v := by omega
        have hu0_le : u0 ≤ u := minList_le hu
        have hdu : u ∣ v0 := (hcrossU u hu v0 hv0).1
        have hdu0 : u0 ∣ v := (hcrossU u0 hu0 v hvV).1
        have hm_v : u0 * (v / u0) = v := Nat.mul_div_cancel' hdu0
        have hm_v0 : u * (v0 / u) = v0 := Nat.mul_div_cancel' hdu
        have hv_le_v0 : v ≤ v0 := by
          calc
            v = u0 * (v / u0) := hm_v.symm
            _ = u0 * (v0 / u) := by rw [heq]
            _ ≤ u * (v0 / u) := Nat.mul_le_mul_right (v0 / u) hu0_le
            _ = v0 := hm_v0
        omega
      have hRnd : (S1 ++ S2).Nodup := nodup_append_of_disjoint hS1nd hS2nd hdisj
      have hRsub : ∀ x ∈ S1 ++ S2, x ∈ eraseFirst q (icc1 (A.length - 1)) := by
        intro x hx
        rcases List.mem_append.mp hx with hx1 | hx2
        · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx1
          exact (hcrossU u hu v0 hv0).2
        · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx2
          exact (hcrossU u0 hu0 v (sub_mem_of_mem_eraseFirst hv)).2
      have hle_T := nodup_length_le_of_subset hRnd hRsub
      have hq_in : q ∈ icc1 (A.length - 1) :=
        mem_icc1.mpr ⟨by have := hq.1; omega, by omega⟩
      have hTlen : (eraseFirst q (icc1 (A.length - 1))).length + 1 = A.length - 1 := by
        have h := length_eraseFirst_of_mem hq_in
        rw [length_icc1] at h
        exact h
      have hVrest_len : Vrest.length + 1 = V.length := length_eraseFirst_of_mem hv0
      have hS1len : S1.length = U.length := List.length_map _
      have hS2len : S2.length = Vrest.length := List.length_map _
      rw [List.length_append, hS1len, hS2len, hUlen] at hle_T
      have hn2 : 2 ≤ A.length := by have := hq.1; omega
      omega

/-! ## Section 7: Winterle's (1970) Prime-Element Theorem (`p ∈ A ∧ IsPrime p`) -/

def topPowFuel (p m : Nat) : Nat → Nat → Nat
  | 0, u => u
  | fuel + 1, u => if p * u ≤ m then topPowFuel p m fuel (p * u) else u

def topPow (p m u : Nat) : Nat := topPowFuel p m m u

theorem topPowFuel_spec {p m : Nat} (hp : IsPrime p) :
    ∀ (fuel u : Nat), 1 ≤ u → u ≤ m → m - u ≤ fuel →
      1 ≤ topPowFuel p m fuel u ∧ topPowFuel p m fuel u ≤ m ∧
      m < p * topPowFuel p m fuel u ∧ ∃ k, topPowFuel p m fuel u = p ^ k * u
  | 0, u, hu1, hum, hfuel => by
    simp only [topPowFuel]
    have hum_eq : u = m := by omega
    subst hum_eq
    have hp2 := hp.1
    have hgt : u < p * u := by
      have : 2 * u ≤ p * u := Nat.mul_le_mul_right u hp2
      omega
    exact ⟨hu1, Nat.le_refl u, hgt, 0, by simp⟩
  | fuel + 1, u, hu1, hum, hfuel => by
    simp only [topPowFuel]
    by_cases hle : p * u ≤ m
    · simp only [hle, ↓reduceIte]
      have hp2 := hp.1
      have hgt : u < p * u := by
        have : 2 * u ≤ p * u := Nat.mul_le_mul_right u hp2
        omega
      obtain ⟨h1, h2, h3, k, hk⟩ :=
        topPowFuel_spec hp fuel (p * u) (by omega) hle (by omega)
      refine ⟨h1, h2, h3, k + 1, ?_⟩
      rw [hk, Nat.pow_succ, Nat.mul_assoc]
    · simp only [hle, ↓reduceIte]
      exact ⟨hu1, hum, by omega, 0, by simp⟩

theorem topPow_spec {p m u : Nat} (hp : IsPrime p) (hu1 : 1 ≤ u) (hum : u ≤ m) :
    1 ≤ topPow p m u ∧ topPow p m u ≤ m ∧ m < p * topPow p m u ∧
    ∃ k, topPow p m u = p ^ k * u :=
  topPowFuel_spec hp m u hu1 hum (by omega)

theorem topPow_ordCompl_id {p m t : Nat} (hp : IsPrime p) (ht1 : 1 ≤ t) (htm : t ≤ m)
    (hthigh : m < p * t) : topPow p m (ordCompl p t) = t := by
  obtain ⟨hu0, _, kt, hkt⟩ := ordCompl_spec (p := p) (a := t) hp (by omega)
  have hum : ordCompl p t ≤ m := by
    have hpk_pos : 1 ≤ p ^ kt := Nat.pow_pos hp.pos
    have hle_t : 1 * ordCompl p t ≤ p ^ kt * ordCompl p t := Nat.mul_le_mul_right _ hpk_pos
    rw [Nat.one_mul, ← hkt] at hle_t
    omega
  obtain ⟨_, htm', hhigh', ku, hku⟩ := topPow_spec hp (by omega) hum
  by_cases hle : ku ≤ kt
  · by_cases heq : ku = kt
    · rw [hku, heq, ← hkt]
    · exfalso
      have hpow : p ^ kt = p ^ (kt - ku - 1) * (p * p ^ ku) := by
        have hsum : kt = (kt - ku - 1) + (ku + 1) := by omega
        conv => lhs; rw [hsum]
        rw [Nat.pow_add, Nat.pow_succ, Nat.mul_comm (p ^ ku) p]
      have hpos_pre : 1 ≤ p ^ (kt - ku - 1) := Nat.pow_pos hp.pos
      have hge : p * topPow p m (ordCompl p t) ≤ t := by
        have heq_t : t = p ^ (kt - ku - 1) * (p * topPow p m (ordCompl p t)) := by
          rw [hku, ← Nat.mul_assoc p, ← Nat.mul_assoc (p ^ (kt - ku - 1)), ← hpow, ← hkt]
        have hmul_le : 1 * (p * topPow p m (ordCompl p t)) ≤
            p ^ (kt - ku - 1) * (p * topPow p m (ordCompl p t)) :=
          Nat.mul_le_mul_right _ hpos_pre
        rw [Nat.one_mul, ← heq_t] at hmul_le
        exact hmul_le
      omega
  · exfalso
    have hpow : p ^ ku = p ^ (ku - kt - 1) * (p * p ^ kt) := by
      have hsum : ku = (ku - kt - 1) + (kt + 1) := by omega
      conv => lhs; rw [hsum]
      rw [Nat.pow_add, Nat.pow_succ, Nat.mul_comm (p ^ kt) p]
    have hpos_pre : 1 ≤ p ^ (ku - kt - 1) := Nat.pow_pos hp.pos
    have hge : p * t ≤ topPow p m (ordCompl p t) := by
      have heq_tp : topPow p m (ordCompl p t) = p ^ (ku - kt - 1) * (p * t) := by
        rw [hku, hpow, Nat.mul_assoc, Nat.mul_assoc p, ← hkt]
      rw [heq_tp]
      exact Nat.le_mul_of_pos_left _ hpos_pre
    omega

/-- Residue progression `[r, r + p, ..., r + cnt * p]` of length `cnt + 1` vs even/odd pairing:
`resProg r p k` produces `[r, r + p, ..., r + (k - 1) * p]` of exact length `k`. -/
def resProg (r p : Nat) : Nat → List Nat
  | 0 => []
  | k + 1 => r :: resProg (r + p) p k

theorem length_resProg (r p k : Nat) : (resProg r p k).length = k := by
  induction k generalizing r with
  | zero => rfl
  | succ k ih => simp [resProg, ih]

theorem mem_resProg {x : Nat} :
    ∀ (r p k : Nat), x ∈ resProg r p k ↔ ∃ j < k, x = r + j * p
  | _, _, 0 => by simp [resProg]
  | r, p, k + 1 => by
    simp only [resProg, List.mem_cons]
    constructor
    · rintro (rfl | hmem)
      · exact ⟨0, by omega, by simp⟩
      · obtain ⟨j, hj, rfl⟩ := (mem_resProg (r + p) p k).mp hmem
        refine ⟨j + 1, by omega, ?_⟩
        rw [Nat.add_mul, Nat.one_mul]
        omega
    · rintro ⟨j, hj, rfl⟩
      cases j with
      | zero => simp
      | succ j' =>
        apply Or.inr
        apply (mem_resProg (r + p) p k).mpr
        refine ⟨j', by omega, ?_⟩
        rw [Nat.add_mul, Nat.one_mul]
        omega

theorem nodup_resProg {p : Nat} (hp : 0 < p) :
    ∀ (r k : Nat), (resProg r p k).Nodup
  | _, 0 => List.Pairwise.nil
  | r, k + 1 => by
    simp only [resProg]
    apply List.pairwise_cons.mpr
    refine ⟨?_, nodup_resProg hp (r + p) k⟩
    intro z hz heq
    obtain ⟨j, _, rfl⟩ := (mem_resProg (r + p) p k).mp hz
    have : p ≤ p + j * p := Nat.le_add_right p (j * p)
    omega

/-- Even-length progression pairing: if every adjacent `(w, w + p)` satisfies
`(S w → D (w + p)) ∧ (S (w + p) → D w)` and `S` and `D` are disjoint, then `#S ≤ #D`
for any even length `2 * q`. -/
theorem resProg_even_surplus_le_deficit {S D : Nat → Bool} {p : Nat} :
    ∀ (q r : Nat),
      (∀ w ∈ resProg r p (2 * q), S w = true → D w = false) →
      (∀ j < 2 * q - 1,
        (S (r + j * p) = true → D (r + (j + 1) * p) = true) ∧
        (S (r + (j + 1) * p) = true → D (r + j * p) = true)) →
      ((resProg r p (2 * q)).filter S).length ≤ ((resProg r p (2 * q)).filter D).length
  | 0, _, _, _ => by simp [resProg]
  | q + 1, r, hdisj, hadj => by
    have hlen : 2 * (q + 1) = 2 * q + 2 := by omega
    rw [hlen]
    simp only [resProg, List.filter]
    have hp0 := hadj 0 (by omega)
    simp only [Nat.zero_mul, Nat.add_zero, Nat.zero_add, Nat.one_mul] at hp0
    have hdisj' : ∀ w ∈ resProg (r + p + p) p (2 * q), S w = true → D w = false := by
      intro w hw
      apply hdisj w
      rw [hlen]
      exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr hw)))
    have hadj' : ∀ j < 2 * q - 1,
        (S (r + p + p + j * p) = true → D (r + p + p + (j + 1) * p) = true) ∧
        (S (r + p + p + (j + 1) * p) = true → D (r + p + p + j * p) = true) := by
      intro j hj
      have h := hadj (j + 2) (by omega)
      have h2p : 2 * p = p + p := Nat.two_mul p
      have e1 : r + (j + 2) * p = r + p + p + j * p := by
        rw [Nat.add_mul, h2p]; omega
      have e2 : r + (j + 2 + 1) * p = r + p + p + (j + 1) * p := by
        have : j + 2 + 1 = (j + 1) + 2 := by omega
        rw [this, Nat.add_mul, h2p]; omega
      rwa [e1, e2] at h
    have ih := resProg_even_surplus_le_deficit q (r + p + p) hdisj' hadj'
    have hw0_in : r ∈ resProg r p (2 * (q + 1)) := by
      rw [hlen]; exact List.mem_cons_self
    have hw1_in : r + p ∈ resProg r p (2 * (q + 1)) := by
      rw [hlen]; exact List.mem_cons.mpr (Or.inr List.mem_cons_self)
    cases hs0 : S r with
    | true =>
      have hd1 : D (r + p) = true := hp0.1 hs0
      have hd0 : D r = false := hdisj r hw0_in hs0
      have hs1 : S (r + p) = false := by
        cases h1 : S (r + p) with
        | false => rfl
        | true =>
          have := hdisj (r + p) hw1_in h1
          rw [hd1] at this; nomatch this
      simp [hd1, hd0, hs1]
      omega
    | false =>
      cases hs1 : S (r + p) with
      | true =>
        have hd0 : D r = true := hp0.2 hs1
        have hd1 : D (r + p) = false := hdisj (r + p) hw1_in hs1
        simp [hd0, hd1]
        omega
      | false =>
        cases D r <;> cases D (r + p) <;> simp <;> omega

/-- Odd-length (`2 * q + 1`, with `q ≥ 1`) progression pairing: if adjacent elements satisfy
the S/D exclusion rule AND the last two even-indexed elements `r + (2*q - 2)*p` and `r + 2*q*p`
cannot BOTH be in `S`, then `#S ≤ #D`! -/
theorem resProg_odd_surplus_le_deficit {S D : Nat → Bool} {p : Nat} :
    ∀ (q r : Nat), 1 ≤ q →
      (∀ w ∈ resProg r p (2 * q + 1), S w = true → D w = false) →
      (∀ j < 2 * q,
        (S (r + j * p) = true → D (r + (j + 1) * p) = true) ∧
        (S (r + (j + 1) * p) = true → D (r + j * p) = true)) →
      ¬ (S (r + (2 * q - 2) * p) = true ∧ S (r + (2 * q) * p) = true) →
      ((resProg r p (2 * q + 1)).filter S).length ≤ ((resProg r p (2 * q + 1)).filter D).length
  | 0, _, hq, _, _, _ => by omega
  | 1, r, _, hdisj, hadj, hend => by
    -- Length 3: `[r, r + p, r + 2*p]`
    simp only [resProg, List.filter]
    have hp0 := hadj 0 (by omega)
    have hp1 := hadj 1 (by omega)
    simp only [Nat.zero_mul, Nat.add_zero, Nat.zero_add, Nat.one_mul] at hp0 hp1
    have he2 : r + (1 + 1) * p = r + p + p := by rw [Nat.add_mul, Nat.one_mul]; omega
    rw [he2] at hp1
    simp only [Nat.sub_self, Nat.zero_mul, Nat.add_zero] at hend
    have he2' : r + 2 * 1 * p = r + p + p := by omega
    rw [he2'] at hend
    have hm0 : r ∈ resProg r p 3 := List.mem_cons_self
    have hm1 : r + p ∈ resProg r p 3 := List.mem_cons.mpr (Or.inr List.mem_cons_self)
    have hm2 : r + p + p ∈ resProg r p 3 :=
      List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr List.mem_cons_self)))
    cases hs0 : S r with
    | true =>
      have hd1 : D (r + p) = true := hp0.1 hs0
      have hd0 : D r = false := hdisj r hm0 hs0
      have hs1 : S (r + p) = false := by
        cases h : S (r + p) with
        | false => rfl
        | true => have := hdisj (r + p) hm1 h; rw [hd1] at this; nomatch this
      have hs2 : S (r + p + p) = false := by
        cases h : S (r + p + p) with
        | false => rfl
        | true => exact False.elim (hend ⟨hs0, h⟩)
      cases D (r + p + p) <;> simp [hd0, hd1, hs1, hs2]
    | false =>
      cases hs1 : S (r + p) with
      | true =>
        have hd0 : D r = true := hp0.2 hs1
        have hd1 : D (r + p) = false := hdisj (r + p) hm1 hs1
        have hd2 : D (r + p + p) = true := hp1.1 hs1
        have hs2 : S (r + p + p) = false := by
          cases h : S (r + p + p) with
          | false => rfl
          | true => have := hdisj (r + p + p) hm2 h; rw [hd2] at this; nomatch this
        simp [hd0, hd1, hd2, hs2]
      | false =>
        cases hs2 : S (r + p + p) with
        | true =>
          have hd1 : D (r + p) = true := hp1.2 hs2
          have hd2 : D (r + p + p) = false := hdisj (r + p + p) hm2 hs2
          cases D r <;> simp [hd1, hd2]
        | false =>
          cases D r <;> cases D (r + p) <;> cases D (r + p + p) <;> simp
  | q + 2, r, _, hdisj, hadj, hend => by
    -- Peel `r`: if `S r = false`, tail `resProg (r + p) p (2*(q+2))` has EVEN length!
    -- If `S r = true`, `D (r + p) = true` and `resProg (r + p + p) p (2*(q+1) + 1)` has ODD length with same last two evens!
    cases hs0 : S r with
    | false =>
      have hstep : resProg r p (2 * (q + 2) + 1) = r :: resProg (r + p) p (2 * (q + 2)) := rfl
      rw [hstep]
      simp only [List.filter, hs0]
      have hdisj_tail : ∀ w ∈ resProg (r + p) p (2 * (q + 2)), S w = true → D w = false :=
        fun w hw => hdisj w (by rw [hstep]; exact List.mem_cons.mpr (Or.inr hw))
      have hadj_tail : ∀ j < 2 * (q + 2) - 1,
          (S (r + p + j * p) = true → D (r + p + (j + 1) * p) = true) ∧
          (S (r + p + (j + 1) * p) = true → D (r + p + j * p) = true) := by
        intro j hj
        have h := hadj (j + 1) (by omega)
        have e1 : r + (j + 1) * p = r + p + j * p := by rw [Nat.add_mul, Nat.one_mul]; omega
        have e2 : r + (j + 1 + 1) * p = r + p + (j + 1) * p := by
          rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
        rwa [e1, e2] at h
      have hev := resProg_even_surplus_le_deficit (q + 2) (r + p) hdisj_tail hadj_tail
      cases D r <;> simp <;> omega
    | true =>
      have hstep : resProg r p (2 * (q + 2) + 1) =
          r :: (r + p) :: resProg (r + p + p) p (2 * (q + 1) + 1) := rfl
      rw [hstep]
      have hp0 := hadj 0 (by omega)
      simp only [Nat.zero_mul, Nat.add_zero, Nat.zero_add, Nat.one_mul] at hp0
      have hd1 : D (r + p) = true := hp0.1 hs0
      have hd0 : D r = false := hdisj r (by rw [hstep]; exact List.mem_cons_self) hs0
      have hs1 : S (r + p) = false := by
        cases h : S (r + p) with
        | false => rfl
        | true =>
          have := hdisj (r + p)
            (by rw [hstep]; exact List.mem_cons.mpr (Or.inr List.mem_cons_self)) h
          rw [hd1] at this; nomatch this
      have hdisj' : ∀ w ∈ resProg (r + p + p) p (2 * (q + 1) + 1), S w = true → D w = false :=
        fun w hw => hdisj w
          (by rw [hstep]; exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr hw))))
      have h2p : 2 * p = p + p := Nat.two_mul p
      have hadj' : ∀ j < 2 * (q + 1),
          (S (r + p + p + j * p) = true → D (r + p + p + (j + 1) * p) = true) ∧
          (S (r + p + p + (j + 1) * p) = true → D (r + p + p + j * p) = true) := by
        intro j hj
        have h := hadj (j + 2) (by omega)
        have e1 : r + (j + 2) * p = r + p + p + j * p := by rw [Nat.add_mul, h2p]; omega
        have e2 : r + (j + 2 + 1) * p = r + p + p + (j + 1) * p := by
          have : j + 2 + 1 = (j + 1) + 2 := by omega
          rw [this, Nat.add_mul, h2p]; omega
        rwa [e1, e2] at h
      have hend' : ¬ (S (r + p + p + (2 * (q + 1) - 2) * p) = true ∧
          S (r + p + p + (2 * (q + 1)) * p) = true) := by
        have e1 : r + p + p + (2 * (q + 1) - 2) * p = r + (2 * (q + 2) - 2) * p := by
          have : 2 * (q + 2) - 2 = (2 * (q + 1) - 2) + 2 := by omega
          rw [this, Nat.add_mul, h2p]; omega
        have e2 : r + p + p + (2 * (q + 1)) * p = r + (2 * (q + 2)) * p := by
          have : 2 * (q + 2) = 2 * (q + 1) + 2 := by omega
          rw [this, Nat.add_mul, h2p]; omega
        rwa [e1, e2]
      have ih := resProg_odd_surplus_le_deficit (q + 1) (r + p + p) (by omega) hdisj' hadj' hend'
      simp only [List.filter, hs0, hs1, hd0, hd1, List.length_cons]
      omega

/-- Summing `(·.filter S).length ≤ (·.filter D).length` over all residue classes `r ∈ 1..p-1`
by partitioning any list `Y` via `x % p == r`. -/
theorem filter_mod_sum_le {S D : Nat → Bool} {p : Nat} :
    ∀ (rs Y : List Nat),
      (∀ y ∈ Y, y % p ∈ rs) →
      (∀ r ∈ rs,
        ((Y.filter (fun y => y % p == r)).filter S).length ≤
        ((Y.filter (fun y => y % p == r)).filter D).length) →
      (Y.filter S).length ≤ (Y.filter D).length := by
  intro rs
  induction rs with
  | nil =>
    intro Y hcov _
    cases Y with
    | nil => simp
    | cons y _ => nomatch (hcov y List.mem_cons_self)
  | cons r rs ih =>
    intro Y hcov hbound
    let Yrest := Y.filter (fun y => !(y % p == r))
    have hcov_rest : ∀ y ∈ Yrest, y % p ∈ rs := by
      intro y hy
      obtain ⟨hyY, hneq⟩ := List.mem_filter.mp hy
      rcases List.mem_cons.mp (hcov y hyY) with heq | hmem
      · simp [heq] at hneq
      · exact hmem
    have hsplit_len : ∀ (Q : Nat → Bool) (xs : List Nat),
        (xs.filter Q).length =
          ((xs.filter (fun y => y % p == r)).filter Q).length +
          ((xs.filter (fun y => !(y % p == r))).filter Q).length := by
      intro Q xs
      induction xs with
      | nil => rfl
      | cons x xs ihx =>
        simp only [List.filter]
        cases h1 : (x % p == r) <;> cases h2 : Q x <;>
          simp only [Bool.not_true, Bool.not_false, List.filter, h2, List.length_cons] <;> omega
    have hrest_bound : ∀ r' ∈ rs,
        ((Yrest.filter (fun y => y % p == r')).filter S).length ≤
        ((Yrest.filter (fun y => y % p == r')).filter D).length := by
      intro r' hr'
      by_cases hrr : r' = r
      · subst hrr
        have hempty : ∀ xs : List Nat,
            ((xs.filter (fun y => !(y % p == r'))).filter (fun y => y % p == r')) = [] := by
          intro xs
          induction xs with
          | nil => rfl
          | cons x xs ihx =>
            simp only [List.filter]
            cases hbeq : (x % p == r') <;> simp [hbeq, ihx]
        dsimp only [Yrest]
        rw [hempty]
        simp
      · have hsame : ∀ xs : List Nat,
            (xs.filter (fun y => !(y % p == r))).filter (fun y => y % p == r') =
            xs.filter (fun y => y % p == r') := by
          intro xs
          induction xs with
          | nil => rfl
          | cons x xs ihx =>
            simp only [List.filter]
            by_cases h1 : x % p = r
            · have hb1 : (x % p == r) = true := beq_iff_eq.mpr h1
              have hb2 : (x % p == r') = false := beq_false_of_ne (by omega)
              rw [hb1, hb2]
              simp only [Bool.not_true, ihx]
            · have hb1 : (x % p == r) = false := beq_false_of_ne h1
              rw [hb1]
              simp only [Bool.not_false, List.filter]
              cases (x % p == r') <;> simp only [ihx]
        dsimp only [Yrest]
        rw [hsame]
        exact hbound r' (List.mem_cons.mpr (Or.inr hr'))
    have ihr := ih Yrest hcov_rest hrest_bound
    have hr0 := hbound r List.mem_cons_self
    rw [hsplit_len S Y, hsplit_len D Y]
    dsimp only [Yrest] at ihr
    omega

theorem nodup_sublist_perm_filter_len {Q : Nat → Bool} {xs ys : List Nat}
    (hnd_x : xs.Nodup) (hnd_y : ys.Nodup)
    (h1 : ∀ z, z ∈ xs ↔ z ∈ ys) :
    (xs.filter Q).length = (ys.filter Q).length := by
  have hle1 : (xs.filter Q).length ≤ (ys.filter Q).length := by
    apply nodup_length_le_of_subset (nodup_filter Q hnd_x)
    intro z hz
    obtain ⟨hzx, hqz⟩ := List.mem_filter.mp hz
    exact List.mem_filter.mpr ⟨(h1 z).mp hzx, hqz⟩
  have hle2 : (ys.filter Q).length ≤ (xs.filter Q).length := by
    apply nodup_length_le_of_subset (nodup_filter Q hnd_y)
    intro z hz
    obtain ⟨hzy, hqz⟩ := List.mem_filter.mp hz
    exact List.mem_filter.mpr ⟨(h1 z).mpr hzy, hqz⟩
  omega

/-- Winterle's Prime-Element Theorem (1970):
For ANY finite set `A` of positive integers (`A.Nodup`, `PosList A`) containing at least
one prime `p ∈ A`, there exist `a, b ∈ A` such that `(a.gcd b : Rat) ≤ (a / |A| : Rat)`. -/
theorem graham_of_prime_mem {A : List Nat} (hnd : A.Nodup) (hpos : PosList A)
    {p : Nat} (hpA : p ∈ A) (hp : IsPrime p) : HasGrahamBound A := by
  have hne : A ≠ [] := by intro h; subst h; nomatch hpA
  let V := A.filter (fun x => !decide (p ∣ x))
  cases hVempty : V with
  | nil =>
    -- Every element of `A` is a multiple of `p`: `maxList A ≥ |A| * p = |A| * gcd(maxList A, p)`!
    have hall : ∀ x ∈ A, p ∣ x := by
      intro x hx
      by_cases hpx : p ∣ x
      · exact hpx
      · have hm : x ∈ V := List.mem_filter.mpr ⟨hx, by simp [decide_eq_false hpx]⟩
        rw [hVempty] at hm; nomatch hm
    apply (hasGrahamBound_iff_nat hne).mpr
    let C := A.map (· / p)
    have hCnd : C.Nodup := by
      apply nodup_map_of_injOn hnd
      intro x hx y hy hxy
      have hx1 := Nat.mul_div_cancel' (hall x hx)
      have hy1 := Nat.mul_div_cancel' (hall y hy)
      rw [← hx1, ← hy1, hxy]
    have hCpos : PosList C := by
      intro z hz
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
      have hxm := Nat.mul_div_cancel' (hall x hx)
      have hxp := hpos x hx
      cases hq : x / p with
      | zero => rw [hq, Nat.mul_zero] at hxm; omega
      | succ m => exact Nat.zero_lt_succ m
    have hCne : C ≠ [] := by
      cases A with
      | nil => exact False.elim (hne rfl)
      | cons _ _ => simp [C]
    have hmaxC_mem : maxList C ∈ C := maxList_mem hCne
    have hmaxC_ge : A.length ≤ maxList C := by
      have h := length_le_maxList hCnd hCpos
      rwa [List.length_map] at h
    obtain ⟨a, ha, ha_div⟩ := List.mem_map.mp hmaxC_mem
    have ham : p * (a / p) = a := Nat.mul_div_cancel' (hall a ha)
    refine ⟨a, ha, p, hpA, ?_⟩
    have hgcd_ap : Nat.gcd a p = p := by
      obtain ⟨k, hk⟩ := hall a ha
      have h1 : Nat.gcd (p * k) (p * 1) = p * Nat.gcd k 1 := Nat.gcd_mul_left p k 1
      rw [Nat.mul_one, Nat.gcd_one_right, Nat.mul_one] at h1
      rwa [← hk] at h1
    rw [hgcd_ap, ← ham, ha_div]
    exact Nat.mul_le_mul_left p hmaxC_ge
  | cons v0 vs =>
    -- `V` is nonempty (`v0 ∈ A` with `¬ p ∣ v0`), so `listGcd A = 1` automatically!
    have hv0V : v0 ∈ V := by rw [hVempty]; exact List.mem_cons_self
    have hv0A : v0 ∈ A := (List.mem_filter.mp hv0V).1
    have hnp_v0 : ¬ p ∣ v0 := by
      have h2 := (List.mem_filter.mp hv0V).2
      intro hd; rw [decide_eq_true hd] at h2; simp at h2
    have hgcd1 : listGcd A = 1 := by
      rcases hp.2 (listGcd A) (listGcd_dvd hpA) with h1 | hpeq
      · exact h1
      · exfalso
        apply hnp_v0
        rw [← hpeq]
        exact listGcd_dvd hv0A
    by_cases hboyle : A.length ≤ 2 * p
    · exact graham_of_boyle_prime_dvd hnd hpos hne hgcd1 hpA hp (Nat.dvd_refl p) hboyle
    · -- Smooth prime-element case `2 * p < A.length`!
      apply (hasGrahamBound_iff_nat hne).mpr
      by_cases hbad : ∃ a ∈ A, ∃ b ∈ A, Nat.gcd a b * A.length ≤ a
      · exact hbad
      · exfalso
        let n := A.length
        have hn_gt : 2 * p < n := by omega
        let m := n - 1
        have hm_eq : m + 1 = n := by have := hp.1; omega
        let Mp := A.filter (fun x => decide (p ∣ x))
        let C := Mp.map (· / p)
        have hpart : Mp.length + V.length = n :=
          length_filter_add_not (fun x => decide (p ∣ x)) A
        have hClen : C.length = Mp.length := List.length_map _
        have hMp_nd : Mp.Nodup := nodup_filter _ hnd
        have hV_nd : V.Nodup := nodup_filter _ hnd
        have hC_nd : C.Nodup := by
          apply nodup_map_of_injOn hMp_nd
          intro x hx y hy hxy
          have hx1 := Nat.mul_div_cancel' (of_decide_eq_true (List.mem_filter.mp hx).2)
          have hy1 := Nat.mul_div_cancel' (of_decide_eq_true (List.mem_filter.mp hy).2)
          rw [← hx1, ← hy1, hxy]
        -- Comparing every element with `p ∈ A` bounds both `C` and `V` inside `icc1 m`:
        have hC_sub : ∀ c ∈ C, c ∈ icc1 m := by
          intro c hc
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
          have hxA : x ∈ A := (List.mem_filter.mp hx).1
          have hpx : p ∣ x := of_decide_eq_true (List.mem_filter.mp hx).2
          have hxm : p * (x / p) = x := Nat.mul_div_cancel' hpx
          have hxp : 0 < x := hpos x hxA
          have hcpos : 0 < x / p := by
            cases hq : x / p with
            | zero => rw [hq, Nat.mul_zero] at hxm; omega
            | succ k => exact Nat.zero_lt_succ k
          have hgcd_xp : Nat.gcd x p = p := by
            rw [← hxm]
            have h1 : Nat.gcd (p * (x / p)) (p * 1) = p * Nat.gcd (x / p) 1 :=
              Nat.gcd_mul_left p (x / p) 1
            rw [Nat.mul_one, Nat.gcd_one_right, Nat.mul_one] at h1
            exact h1
          have hlt : x / p < n := by
            by_cases h : x / p < n
            · exact h
            · exfalso
              apply hbad
              refine ⟨x, hxA, p, hpA, ?_⟩
              rw [hgcd_xp, ← hxm]
              exact Nat.mul_le_mul_left p (by omega)
          exact mem_icc1.mpr ⟨by omega, by omega⟩
        have hV_sub_Y : ∀ y ∈ V, y ∈ (icc1 m).filter (fun u => !decide (p ∣ u)) := by
          intro y hy
          have hyA : y ∈ A := (List.mem_filter.mp hy).1
          have hpy_b : (!decide (p ∣ y)) = true := (List.mem_filter.mp hy).2
          have hpy : ¬ p ∣ y := by
            intro hd; rw [decide_eq_true hd] at hpy_b; simp at hpy_b
          have hyp : 0 < y := hpos y hyA
          have hgcd_yp : Nat.gcd y p = 1 := by
            rw [Nat.gcd_comm]; exact hp.coprime_of_not_dvd hpy
          have hlt : y < n := by
            by_cases h : y < n
            · exact h
            · exfalso
              apply hbad
              refine ⟨y, hyA, p, hpA, ?_⟩
              rw [hgcd_yp, Nat.one_mul]
              omega
          exact List.mem_filter.mpr ⟨mem_icc1.mpr ⟨by omega, by omega⟩, hpy_b⟩
        -- Split `icc1 m` into `MultP` (multiples of `p`) and `Y` (non-multiples of `p`):
        let MultP := (icc1 m).filter (fun z => decide (p ∣ z))
        let Y := (icc1 m).filter (fun u => !decide (p ∣ u))
        have hY_part : MultP.length + Y.length = m := by
          have h := length_filter_add_not (fun z => decide (p ∣ z)) (icc1 m)
          rwa [length_icc1] at h
        let Clow := C.filter (fun c => decide (p * c ≤ m))
        let Chigh := C.filter (fun c => !decide (p * c ≤ m))
        have hC_part : Clow.length + Chigh.length = C.length :=
          length_filter_add_not (fun c => decide (p * c ≤ m)) C
        have hClow_le : Clow.length ≤ MultP.length := by
          have hmap_nd : (Clow.map (p * ·)).Nodup := by
            apply nodup_map_of_injOn (nodup_filter _ hC_nd)
            intro a _ b _ hab
            exact Nat.eq_of_mul_eq_mul_left hp.pos hab
          have hmap_sub : ∀ z ∈ Clow.map (p * ·), z ∈ MultP := by
            intro z hz
            obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hz
            obtain ⟨hcC, hcle_b⟩ := List.mem_filter.mp hc
            have hcle : p * c ≤ m := of_decide_eq_true hcle_b
            have hc1 : 1 ≤ c := (mem_icc1.mp (hC_sub c hcC)).1
            have hpc1 : 1 ≤ p * c := by
              have := hp.1
              have : 2 * 1 ≤ p * c := Nat.mul_le_mul this hc1
              omega
            exact List.mem_filter.mpr ⟨mem_icc1.mpr ⟨hpc1, hcle⟩, decide_eq_true ⟨c, rfl⟩⟩
          have hle := nodup_length_le_of_subset hmap_nd hmap_sub
          rwa [List.length_map] at hle
        have hChigh_V_ge : Y.length + 1 ≤ Chigh.length + V.length := by omega
        -- Every `t ∈ Chigh` equals `topPow p m u` for a unique `u = ordCompl p t ∈ Y`!
        let inV : Nat → Bool := fun u => decide (u ∈ V)
        let inT : Nat → Bool := fun u => decide (topPow p m u ∈ Chigh)
        have hY_nd : Y.Nodup := nodup_filter _ (nodup_icc1 m)
        have hV_eq_filter : V.length = (Y.filter inV).length := by
          have h1 : V.length ≤ (Y.filter inV).length := by
            apply nodup_length_le_of_subset hV_nd
            intro y hy
            exact List.mem_filter.mpr ⟨hV_sub_Y y hy, decide_eq_true hy⟩
          have h2 : (Y.filter inV).length ≤ V.length := by
            apply nodup_length_le_of_subset (nodup_filter _ hY_nd)
            intro y hy
            exact of_decide_eq_true (List.mem_filter.mp hy).2
          omega
        have hChigh_nd : Chigh.Nodup := nodup_filter _ hC_nd
        have hChigh_le_filter : Chigh.length ≤ (Y.filter inT).length := by
          have hord_nd : (Chigh.map (ordCompl p)).Nodup := by
            apply nodup_map_of_injOn hChigh_nd
            intro t1 ht1 t2 ht2 heq
            obtain ⟨ht1C, hgt1_b⟩ := List.mem_filter.mp ht1
            obtain ⟨ht2C, hgt2_b⟩ := List.mem_filter.mp ht2
            obtain ⟨ht1_1, ht1_m⟩ := mem_icc1.mp (hC_sub t1 ht1C)
            obtain ⟨ht2_1, ht2_m⟩ := mem_icc1.mp (hC_sub t2 ht2C)
            have hgt1 : m < p * t1 := by
              by_cases h : p * t1 ≤ m
              · rw [decide_eq_true h] at hgt1_b; simp at hgt1_b
              · omega
            have hgt2 : m < p * t2 := by
              by_cases h : p * t2 ≤ m
              · rw [decide_eq_true h] at hgt2_b; simp at hgt2_b
              · omega
            have hid1 := topPow_ordCompl_id hp ht1_1 ht1_m hgt1
            have hid2 := topPow_ordCompl_id hp ht2_1 ht2_m hgt2
            rw [← hid1, ← hid2, heq]
          have hord_sub : ∀ u ∈ Chigh.map (ordCompl p), u ∈ Y.filter inT := by
            intro u hu
            obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hu
            obtain ⟨htC, hgt_b⟩ := List.mem_filter.mp ht
            obtain ⟨ht1, htm⟩ := mem_icc1.mp (hC_sub t htC)
            have hgt : m < p * t := by
              by_cases h : p * t ≤ m
              · rw [decide_eq_true h] at hgt_b; simp at hgt_b
              · omega
            obtain ⟨hu_pos, hu_nd, kt, hkt⟩ := ordCompl_spec (p := p) (a := t) hp (by omega)
            have hu_le : ordCompl p t ≤ m := by
              have hpk : 1 ≤ p ^ kt := Nat.pow_pos hp.pos
              have hle_t : 1 * ordCompl p t ≤ p ^ kt * ordCompl p t := Nat.mul_le_mul_right _ hpk
              rw [Nat.one_mul, ← hkt] at hle_t
              omega
            have huY : ordCompl p t ∈ Y :=
              List.mem_filter.mpr ⟨mem_icc1.mpr ⟨by omega, hu_le⟩,
                by simp [decide_eq_false hu_nd]⟩
            have hid : topPow p m (ordCompl p t) = t := topPow_ordCompl_id hp ht1 htm hgt
            exact List.mem_filter.mpr ⟨huY, by simp [inT, hid, ht]⟩
          have hle := nodup_length_le_of_subset hord_nd hord_sub
          rwa [List.length_map] at hle
        -- Define `S u = inV u && inT u` (surplus) and `D u = !inV u && !inT u` (deficit):
        let S : Nat → Bool := fun u => inV u && inT u
        let D : Nat → Bool := fun u => (!inV u) && (!inT u)
        have hcount_id : ∀ (xs : List Nat),
            (xs.filter inV).length + (xs.filter inT).length + (xs.filter D).length =
            xs.length + (xs.filter S).length := by
          intro xs
          induction xs with
          | nil => rfl
          | cons x xs ih =>
            dsimp only [S, D] at ih ⊢
            simp only [List.filter]
            cases h1 : inV x <;> cases h2 : inT x <;>
              simp only [Bool.and_self, Bool.and_false, Bool.false_and, Bool.not_true,
                Bool.not_false, List.length_cons] <;> omega
        have hD_lt_S : (Y.filter D).length < (Y.filter S).length := by
          have hidY := hcount_id Y
          omega
        -- Cross-exclusion rule on `Y`: whenever `u ∈ Y`, `y ∈ V`, and `topPow p m u ∈ Chigh`,
        -- we MUST have `2 ≤ Nat.gcd u y` (hence `Nat.gcd u y ≠ 1`)!
        have hno_coprime : ∀ u ∈ Y, ∀ y ∈ V, inT u = true → Nat.gcd u y ≠ 1 := by
          intro u huY y hyV hinT hcop1
          have htCh : topPow p m u ∈ Chigh := of_decide_eq_true hinT
          have htC : topPow p m u ∈ C := (List.mem_filter.mp htCh).1
          obtain ⟨a, haMp, ha_eq⟩ := List.mem_map.mp htC
          have haA : a ∈ A := (List.mem_filter.mp haMp).1
          have hpa : p ∣ a := of_decide_eq_true (List.mem_filter.mp haMp).2
          have hamul : p * (a / p) = a := Nat.mul_div_cancel' hpa
          rw [ha_eq] at hamul
          obtain ⟨hu_icc, _⟩ := List.mem_filter.mp huY
          obtain ⟨hu1, hum⟩ := mem_icc1.mp hu_icc
          obtain ⟨_, _, hgt_m, ku, hku⟩ := topPow_spec hp hu1 hum
          have hyA : y ∈ A := (List.mem_filter.mp hyV).1
          have hpy_b := (List.mem_filter.mp hyV).2
          have hpy : ¬ p ∣ y := by
            intro hd; rw [decide_eq_true hd] at hpy_b; simp at hpy_b
          -- `a = p^(ku + 1) * u` and `¬ p ∣ y` with `gcd u y = 1` implies `gcd a y = 1`!
          have ha_pow : a = p ^ (ku + 1) * u := by
            rw [← hamul, hku, Nat.pow_succ, Nat.mul_comm (p ^ ku) p, Nat.mul_assoc]
          have hcop_py : Nat.Coprime p y := hp.coprime_of_not_dvd hpy
          have hcop_pows : ∀ e : Nat, Nat.Coprime (p ^ e) y := by
            intro e
            induction e with
            | zero => simp [Nat.Coprime]
            | succ e ihe =>
              rw [Nat.pow_succ, Nat.mul_comm (p ^ e) p]
              unfold Nat.Coprime
              rw [Nat.Coprime.gcd_mul_left_cancel (p ^ e) hcop_py]
              exact ihe
          have hgcd_ay : Nat.gcd a y = 1 := by
            rw [ha_pow, (hcop_pows (ku + 1)).gcd_mul_left_cancel u]
            exact hcop1
          apply hbad
          refine ⟨a, haA, y, hyA, ?_⟩
          rw [hgcd_ay, Nat.one_mul, ← hamul]
          omega
        -- Now verify `(Y.filter S).length ≤ (Y.filter D).length` by partitioning `Y` by `u % p ∈ icc1 (p - 1)`!
        have hY_cov : ∀ y ∈ Y, y % p ∈ icc1 (p - 1) := by
          intro y hy
          obtain ⟨_, hnd_b⟩ := List.mem_filter.mp hy
          have hnd_y : ¬ p ∣ y := by
            intro hd; rw [decide_eq_true hd] at hnd_b; simp at hnd_b
          have hlt : y % p < p := Nat.mod_lt y hp.pos
          have hnz : y % p ≠ 0 := by
            intro hz0
            apply hnd_y
            have hd := Nat.div_add_mod y p
            rw [hz0, Nat.add_zero] at hd
            exact ⟨y / p, hd.symm⟩
          exact mem_icc1.mpr ⟨by omega, by omega⟩
        have hS_le_D : (Y.filter S).length ≤ (Y.filter D).length := by
          apply filter_mod_sum_le (icc1 (p - 1)) Y hY_cov
          intro r hr
          obtain ⟨hr1, hr_ub⟩ := mem_icc1.mp hr
          -- In `1..m`, the elements with `y % p == r` form `resProg r p k` where `k = (m - r) / p + 1 ≥ 2`!
          have hrm : r + p ≤ m := by
            have := hp.1
            omega
          let k := (m - r) / p + 1
          have hk2 : 2 ≤ k := by
            have h1 : p ≤ m - r := by omega
            have h2 : 1 ≤ (m - r) / p := (nat_le_div_iff_mul_le hp.pos).mpr (by omega)
            omega
          let prog := resProg r p k
          have hprog_nd : prog.Nodup := nodup_resProg hp.pos r k
          have hYr_nd : (Y.filter (fun y => y % p == r)).Nodup := nodup_filter _ hY_nd
          have hiff_mem : ∀ z, z ∈ Y.filter (fun y => y % p == r) ↔ z ∈ prog := by
            intro z
            constructor
            · intro hz
              obtain ⟨hzY, hmod_b⟩ := List.mem_filter.mp hz
              have hmod : z % p = r := of_decide_eq_true hmod_b
              obtain ⟨hz1, hzm⟩ := mem_icc1.mp (List.mem_filter.mp hzY).1
              apply (mem_resProg r p k).mpr
              have hd := Nat.div_add_mod z p
              rw [hmod] at hd
              have hzr : r ≤ z := by omega
              have hdiv_le : z / p ≤ (m - r) / p := by
                apply (nat_le_div_iff_mul_le hp.pos).mpr
                rw [Nat.mul_comm]
                omega
              refine ⟨z / p, by dsimp [k]; omega, ?_⟩
              rw [Nat.mul_comm (z / p) p]
              omega
            · intro hz
              obtain ⟨j, hj, rfl⟩ := (mem_resProg r p k).mp hz
              have hj_le : j ≤ (m - r) / p := by dsimp [k] at hj; omega
              have hjp_le : j * p ≤ m - r := (nat_le_div_iff_mul_le hp.pos).mp hj_le
              have hmod_r : (r + j * p) % p = r := by
                rw [Nat.mul_comm j p, Nat.add_mul_mod_self_left]
                exact Nat.mod_eq_of_lt (by omega)
              have hnd_z : ¬ p ∣ (r + j * p) := by
                rintro ⟨q, hq⟩
                have hm0 : (r + j * p) % p = 0 := by
                  rw [hq, Nat.mul_mod_right]
                omega
              apply List.mem_filter.mpr
              refine ⟨List.mem_filter.mpr ⟨mem_icc1.mpr ⟨by omega, by omega⟩,
                by simp [decide_eq_false hnd_z]⟩, ?_⟩
              simp [hmod_r]
          rw [nodup_sublist_perm_filter_len hYr_nd hprog_nd hiff_mem,
              nodup_sublist_perm_filter_len hYr_nd hprog_nd hiff_mem]
          have hdisj_SD : ∀ w, S w = true → D w = false := by
            intro w hsw
            dsimp only [S, D] at hsw ⊢
            cases h1 : inV w <;> simp [h1] at hsw ⊢
          have hadj_prog : ∀ j < k - 1,
              (S (r + j * p) = true → D (r + (j + 1) * p) = true) ∧
              (S (r + (j + 1) * p) = true → D (r + j * p) = true) := by
            intro j hj
            have hw0_prog : r + j * p ∈ prog := (mem_resProg r p k).mpr ⟨j, by omega, rfl⟩
            have hw1_prog : r + (j + 1) * p ∈ prog :=
              (mem_resProg r p k).mpr ⟨j + 1, by omega, rfl⟩
            have hw0_Y : r + j * p ∈ Y := (List.mem_filter.mp ((hiff_mem _).mpr hw0_prog)).1
            have hw1_Y : r + (j + 1) * p ∈ Y := (List.mem_filter.mp ((hiff_mem _).mpr hw1_prog)).1
            have hcop_adj : Nat.gcd (r + j * p) (r + (j + 1) * p) = 1 := by
              have hstep : r + (j + 1) * p = (r + j * p) + p := by
                rw [Nat.add_mul, Nat.one_mul]; omega
              rw [hstep]
              let d := Nat.gcd (r + j * p) (r + j * p + p)
              have hd1 : d ∣ (r + j * p) := Nat.gcd_dvd_left _ _
              have hd2 : d ∣ (r + j * p) + p := Nat.gcd_dvd_right _ _
              obtain ⟨a1, ha1⟩ := hd1
              obtain ⟨a2, ha2⟩ := hd2
              have hle_a : a1 ≤ a2 := by
                by_cases h : a1 ≤ a2
                · exact h
                · have hdpos : 0 < d := by
                    cases hd0 : d with
                    | zero => rw [hd0, Nat.zero_mul] at ha1; omega
                    | succ s => exact Nat.zero_lt_succ s
                  have : d * (a2 + 1) ≤ d * a1 := Nat.mul_le_mul_left d (by omega)
                  rw [Nat.mul_add, Nat.mul_one] at this
                  omega
              have hdp : d ∣ p := ⟨a2 - a1, by rw [Nat.mul_sub]; omega⟩
              rcases hp.2 d hdp with hd_one | hd_p
              · exact hd_one
              · exfalso
                have hnd_w0 : ¬ p ∣ (r + j * p) := by
                  have hb := (List.mem_filter.mp hw0_Y).2
                  intro hdiv; rw [decide_eq_true hdiv] at hb; simp at hb
                apply hnd_w0
                rw [← hd_p] at ha1
                -- wait: hd_p : d = p, so rw [hd_p] at ha1 gives `r + j * p = p * a1`!
                exact ⟨a1, by rw [hd_p] at ha1; exact ha1⟩
            constructor
            · intro hs0
              have hv0_t : inV (r + j * p) = true := by
                dsimp [S] at hs0; cases h : inV (r + j * p) <;> simp_all
              have hw0_V : r + j * p ∈ V := of_decide_eq_true hv0_t
              have hnV1 : inV (r + (j + 1) * p) = false := by
                cases h : inV (r + (j + 1) * p) with
                | false => rfl
                | true =>
                  have hw1_V : r + (j + 1) * p ∈ V := of_decide_eq_true h
                  have ht0 : inT (r + j * p) = true := by
                    dsimp [S] at hs0; cases ht : inT (r + j * p) <;> simp_all
                  exact False.elim (hno_coprime _ hw0_Y _ hw1_V ht0 hcop_adj)
              have hnT1 : inT (r + (j + 1) * p) = false := by
                cases h : inT (r + (j + 1) * p) with
                | false => rfl
                | true =>
                  rw [Nat.gcd_comm] at hcop_adj
                  exact False.elim (hno_coprime _ hw1_Y _ hw0_V h hcop_adj)
              dsimp only [D]
              rw [hnV1, hnT1]
              rfl
            · intro hs1
              have hv1_t : inV (r + (j + 1) * p) = true := by
                dsimp [S] at hs1; cases h : inV (r + (j + 1) * p) <;> simp_all
              have hw1_V : r + (j + 1) * p ∈ V := of_decide_eq_true hv1_t
              have hnV0 : inV (r + j * p) = false := by
                cases h : inV (r + j * p) with
                | false => rfl
                | true =>
                  have hw0_V : r + j * p ∈ V := of_decide_eq_true h
                  have ht1 : inT (r + (j + 1) * p) = true := by
                    dsimp [S] at hs1; cases ht : inT (r + (j + 1) * p) <;> simp_all
                  rw [Nat.gcd_comm] at hcop_adj
                  exact False.elim (hno_coprime _ hw1_Y _ hw0_V ht1 hcop_adj)
              have hnT0 : inT (r + j * p) = false := by
                cases h : inT (r + j * p) with
                | false => rfl
                | true =>
                  exact False.elim (hno_coprime _ hw0_Y _ hw1_V h hcop_adj)
              dsimp only [D]
              rw [hnV0, hnT0]
              rfl
          by_cases hpar : k % 2 = 0
          · have hk_ev : k = 2 * (k / 2) := by omega
            dsimp only [prog]
            rw [hk_ev]
            apply resProg_even_surplus_le_deficit (k / 2) r (fun w _ => hdisj_SD w)
            intro j hj
            exact hadj_prog j (by omega)
          · have hk_odd : k = 2 * (k / 2) + 1 := by omega
            have hq1 : 1 ≤ k / 2 := by omega
            dsimp only [prog]
            rw [hk_odd]
            apply resProg_odd_surplus_le_deficit (k / 2) r hq1 (fun w _ => hdisj_SD w)
              (fun j hj => hadj_prog j (by omega))
            -- Last two even elements `wA = r + (2*q - 2)*p` and `wB = r + 2*q*p` cannot BOTH be in `S`!
            rintro ⟨hsA, hsB⟩
            let q := k / 2
            let wA := r + (2 * q - 2) * p
            let wB := r + (2 * q) * p
            have hwA_prog : wA ∈ prog := (mem_resProg r p k).mpr ⟨2 * q - 2, by omega, rfl⟩
            have hwB_prog : wB ∈ prog := (mem_resProg r p k).mpr ⟨2 * q, by omega, rfl⟩
            have hwB_Y : wB ∈ Y := (List.mem_filter.mp ((hiff_mem _).mpr hwB_prog)).1
            have hvA_t : inV wA = true := by
              dsimp only [S] at hsA
              cases h : inV wA with
              | true => rfl
              | false => rw [h] at hsA; nomatch hsA
            have hwA_V : wA ∈ V := of_decide_eq_true hvA_t
            have hwA_A : wA ∈ A := (List.mem_filter.mp hwA_V).1
            have htB_t : inT wB = true := by
              dsimp only [S] at hsB
              cases h : inT wB with
              | true => rfl
              | false => rw [h, Bool.and_false] at hsB; nomatch hsB
            have htB_Ch : topPow p m wB ∈ Chigh := of_decide_eq_true htB_t
            have htB_C : topPow p m wB ∈ C := (List.mem_filter.mp htB_Ch).1
            obtain ⟨bTop, hbMp, hb_eq⟩ := List.mem_map.mp htB_C
            have hbA : bTop ∈ A := (List.mem_filter.mp hbMp).1
            have hpb : p ∣ bTop := of_decide_eq_true (List.mem_filter.mp hbMp).2
            have hbmul : p * (bTop / p) = bTop := Nat.mul_div_cancel' hpb
            rw [hb_eq] at hbmul
            -- 1) `wB` is the LAST element of `prog`, so `m < wB + p`, i.e., `n ≤ wB + p`!
            have hwB_last : n ≤ wB + p := by
              have h2q : 2 * q = (m - r) / p := by dsimp [q, k] at hk_odd ⊢; omega
              have hmod_mr := Nat.div_add_mod (m - r) p
              have hlt_mr : (m - r) % p < p := Nat.mod_lt (m - r) hp.pos
              rw [← h2q, Nat.mul_comm p (2 * q)] at hmod_mr
              dsimp [wB]
              omega
            -- 2) `wB = wA + 2 * p`, and `¬ p ∣ wA`, so `gcd wB wA ∣ 2`, hence `gcd wB wA ≤ 2`!
            have hdiff2p : wB = wA + 2 * p := by
              have hsub2 : 2 * q = (2 * q - 2) + 2 := by omega
              calc
                wB = r + ((2 * q - 2) + 2) * p := by dsimp [wB]; rw [← hsub2]
                _ = wA + 2 * p := by dsimp [wA]; rw [Nat.add_mul]; omega
            have hgcd_le2 : Nat.gcd wB wA ≤ 2 := by
              let d := Nat.gcd wB wA
              have hdA : d ∣ wA := Nat.gcd_dvd_right wB wA
              have hdB : d ∣ wB := Nat.gcd_dvd_left wB wA
              rw [hdiff2p] at hdB
              obtain ⟨c1, hc1⟩ := hdA
              obtain ⟨c2, hc2⟩ := hdB
              have hle_c : c1 ≤ c2 := by
                by_cases h : c1 ≤ c2
                · exact h
                · have hdpos : 0 < d := by
                    cases hd0 : d with
                    | zero => rw [hd0, Nat.zero_mul] at hc1; omega
                    | succ s => exact Nat.zero_lt_succ s
                  have : d * (c2 + 1) ≤ d * c1 := Nat.mul_le_mul_left d (by omega)
                  rw [Nat.mul_add, Nat.mul_one] at this
                  omega
              have hd2p : d ∣ 2 * p := ⟨c2 - c1, by rw [Nat.mul_sub]; omega⟩
              have hwA_Y : wA ∈ Y := (List.mem_filter.mp ((hiff_mem _).mpr hwA_prog)).1
              have hnd_wA : ¬ p ∣ wA := by
                have hb := (List.mem_filter.mp hwA_Y).2
                intro hdiv; rw [decide_eq_true hdiv] at hb; simp at hb
              have hnp_d : ¬ p ∣ d := fun h => hnd_wA (Nat.dvd_trans h ⟨c1, hc1⟩)
              have hcop_dp : Nat.Coprime d p := by
                unfold Nat.Coprime; rw [Nat.gcd_comm]; exact hp.coprime_of_not_dvd hnp_d
              rw [Nat.mul_comm 2 p] at hd2p
              have hd2 : d ∣ 2 := hcop_dp.dvd_of_dvd_mul_left hd2p
              obtain ⟨u2, hu2⟩ := hd2
              cases u2 with
              | zero => simp at hu2
              | succ u2' =>
                have : d * 1 ≤ d * (u2' + 1) := Nat.mul_le_mul_left d (by omega)
                omega
            -- 3) Also `gcd bTop wA = gcd wB wA ≤ 2` since `bTop = p^(ku + 1) * wB` and `¬ p ∣ wA`!
            obtain ⟨hwB_1, hwB_m⟩ := mem_icc1.mp (List.mem_filter.mp hwB_Y).1
            obtain ⟨_, _, _, kb, hkb⟩ := topPow_spec hp hwB_1 hwB_m
            have hb_pow : bTop = p ^ (kb + 1) * wB := by
              rw [← hbmul, hkb, Nat.pow_succ, Nat.mul_comm (p ^ kb) p, Nat.mul_assoc]
            have hwA_Y : wA ∈ Y := (List.mem_filter.mp ((hiff_mem _).mpr hwA_prog)).1
            have hnd_wA : ¬ p ∣ wA := by
              have hb := (List.mem_filter.mp hwA_Y).2
              intro hdiv; rw [decide_eq_true hdiv] at hb; simp at hb
            have hcop_pwA : Nat.Coprime p wA := hp.coprime_of_not_dvd hnd_wA
            have hcop_powsA : ∀ e : Nat, Nat.Coprime (p ^ e) wA := by
              intro e
              induction e with
              | zero => simp [Nat.Coprime]
              | succ e ihe =>
                rw [Nat.pow_succ, Nat.mul_comm (p ^ e) p]
                unfold Nat.Coprime
                rw [Nat.Coprime.gcd_mul_left_cancel (p ^ e) hcop_pwA]
                exact ihe
            have hgcd_bA : Nat.gcd bTop wA = Nat.gcd wB wA := by
              rw [hb_pow, (hcop_powsA (kb + 1)).gcd_mul_left_cancel wB]
            -- 4) Also `wB ≤ topPow p m wB`, so `p * wB ≤ bTop`, and `n ≥ r + 2*p + 1`!
            have hwB_le_tp : wB ≤ topPow p m wB := by
              have hpk : 1 ≤ p ^ kb := Nat.pow_pos hp.pos
              rw [hkb]
              have : 1 * wB ≤ p ^ kb * wB := Nat.mul_le_mul_right wB hpk
              omega
            have hpwB_le : p * wB ≤ bTop := by
              rw [← hbmul]
              exact Nat.mul_le_mul_left p hwB_le_tp
            have hn_ge_2p : r + 2 * p + 1 ≤ n := by
              have hwB_le_m : wB ≤ m := hwB_m
              have h2q_ge2 : 2 ≤ 2 * q := by omega
              have h2p_le : 2 * p ≤ (2 * q) * p := Nat.mul_le_mul_right p h2q_ge2
              dsimp [wB] at hwB_le_m
              omega
            -- Case split on `p = 2`, `p = 3`, or `p ≥ 4` (`p ≥ 5` prime):
            by_cases hp2_eq : p = 2
            · -- When `p = 2`: `r = 1`, `wA` is odd, so `gcd wB wA = 1`!
              subst hp2_eq
              have hr_eq1 : r = 1 := by omega
              have hwA_odd : wA % 2 = 1 := by
                dsimp [wA]; rw [hr_eq1]; omega
              have hgcd1_odd : Nat.gcd wB wA = 1 := by
                have hd := Nat.gcd_dvd_right wB wA
                cases hg : Nat.gcd wB wA with
                | zero =>
                  rw [hg] at hd; obtain ⟨z, hz⟩ := hd; simp at hz; omega
                | succ g1 =>
                  cases g1 with
                  | zero => rfl
                  | succ g2 =>
                    have hg_eq2 : g2 + 2 = 2 := by omega
                    rw [hg, hg_eq2] at hd
                    obtain ⟨z, hz⟩ := hd
                    omega
              obtain ⟨_, _, hgt_tp, _⟩ := topPow_spec hp hwB_1 hwB_m
              apply hbad
              refine ⟨bTop, hbA, wA, hwA_A, ?_⟩
              rw [hgcd_bA, hgcd1_odd, Nat.one_mul, ← hbmul]
              omega
            · by_cases hp3_eq : p = 3
              · -- When `p = 3`: `n ≥ r + 7 ≥ 8`; if `r = 1`, `w0 = 1 ∈ S` impossible? Wait: here `r = 1` gives `n ≥ 8`; if `n = 8`, `k = (7-1)/3 + 1 = 3`, `wA = 1`! And `1` can NEVER be in `S` (or `wB = 7`: `3 * 7 = 21 ≥ 2 * 8 = 16` ALREADY)!!
                -- EVEN SIMPLER: `3 * wB ≥ 3 * (n - 3) = 3 * n - 9`, and since `n ≥ r + 7 ≥ 8`:
                -- at `n ≥ 9`, `3 * n - 9 ≥ 2 * n`; at `n = 8`, `r = 1` (`wA = 1`, `gcd wB 1 = 1` -> `21 ≥ 8`)!
                subst hp3_eq
                by_cases hn9 : 9 ≤ n
                · have h3wB : 2 * n ≤ 3 * wB := by omega
                  apply hbad
                  refine ⟨bTop, hbA, wA, hwA_A, ?_⟩
                  rw [hgcd_bA]
                  have hgn : Nat.gcd wB wA * n ≤ 2 * n := Nat.mul_le_mul_right n hgcd_le2
                  dsimp only [n] at hgn h3wB
                  omega
                · -- `n = 8`, so `r = 1`, `q = 1`, `wA = 1`, `gcd wB 1 = 1`!
                  have hn8 : n = 8 := by omega
                  have hr1 : r = 1 := by omega
                  have hq_eq1 : q = 1 := by
                    dsimp [q, k]; omega
                  have hwA1 : wA = 1 := by dsimp [wA]; rw [hr1, hq_eq1]
                  apply hbad
                  refine ⟨bTop, hbA, wA, hwA_A, ?_⟩
                  rw [hgcd_bA, hwA1, Nat.gcd_one_right, Nat.one_mul]
                  omega
              · -- `p ≥ 4` (in fact `p ≥ 5`): `n ≥ 2 * p + 2`, so `p * (n - p) > 2 * n` ALWAYS!
                have hp4 : 4 ≤ p := by have := hp.1; omega
                have hpn : 2 * n ≤ p * wB := by
                  -- `wB + p ≥ n` and `n ≥ 2 * p + 2` and `p ≥ 4`:
                  -- `p * wB + p * p ≥ p * n = 2 * n + (p - 2) * n ≥ 2 * n + (p - 2) * (2 * p + 2)`
                  -- and `(p - 2) * (2 * p + 2) = 2 * p * p - 2 * p - 4 ≥ p * p` for `p ≥ 4` (`4*p >= 2*p + 4` since `2*p >= 8 >= 4`)!
                  have h1 : p * n ≤ p * (wB + p) := Nat.mul_le_mul_left p hwB_last
                  rw [Nat.mul_add] at h1
                  have h2 : (p - 2) * (2 * p + 2) ≤ (p - 2) * n :=
                    Nat.mul_le_mul_left (p - 2) (by omega)
                  have h3 : p * p ≤ (p - 2) * (2 * p + 2) := by
                    -- `(p - 2) * (2 * p + 2) = (p - 2) * 2 * p + (p - 2) * 2`
                    have hsub : p = (p - 4) + 4 := by omega
                    rw [hsub]
                    -- Let `d = p - 4`: `(d + 4)*(d + 4) = d*d + 8*d + 16`, while `(d + 2)*(2*d + 10) = 2*d*d + 14*d + 20`!
                    let d := p - 4
                    change (d + 4) * (d + 4) ≤ (d + 4 - 2) * (2 * (d + 4) + 2)
                    have lhs_eq : (d + 4) * (d + 4) = d * d + 8 * d + 16 := by
                      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
                      omega
                    have rhs_eq : (d + 4 - 2) * (2 * (d + 4) + 2) = 2 * (d * d) + 14 * d + 20 := by
                      have e1 : d + 4 - 2 = d + 2 := by omega
                      have e2 : 2 * (d + 4) + 2 = 2 * d + 10 := by omega
                      rw [e1, e2, Nat.add_mul, Nat.mul_add, Nat.mul_add]
                      have e3 : d * (2 * d) = 2 * (d * d) := by
                        rw [← Nat.mul_assoc, Nat.mul_comm d 2, Nat.mul_assoc]
                      omega
                    rw [lhs_eq, rhs_eq]
                    omega
                  have hsplit_pn : p * n = 2 * n + (p - 2) * n := by
                    have hp_add : (p - 2) + 2 = p := by omega
                    conv => lhs; rw [← hp_add, Nat.add_mul]
                    omega
                  omega
                apply hbad
                refine ⟨bTop, hbA, wA, hwA_A, ?_⟩
                rw [hgcd_bA]
                have hgn : Nat.gcd wB wA * n ≤ 2 * n := Nat.mul_le_mul_right n hgcd_le2
                dsimp only [n] at hgn hpn
                omega
        omega

/-! ## Section 8: Unconditional Erdos 402 for All Sets of Cardinality `1 ≤ |A| ≤ 7` -/

theorem isPrime_two : IsPrime 2 := by
  refine ⟨by decide, ?_⟩
  intro d ⟨k, hk⟩
  cases d with
  | zero => simp at hk
  | succ d1 =>
    cases d1 with
    | zero => exact Or.inl rfl
    | succ d2 =>
      cases k with
      | zero => rw [Nat.mul_zero] at hk; omega
      | succ k1 =>
        rw [Nat.add_mul, Nat.mul_add] at hk
        exact Or.inr (by omega)

theorem isPrime_three : IsPrime 3 := by
  refine ⟨by decide, ?_⟩
  intro d ⟨k, hk⟩
  cases d with
  | zero => simp at hk
  | succ d1 =>
    cases d1 with
    | zero => exact Or.inl rfl
    | succ d2 =>
      cases d2 with
      | zero =>
        -- d = 2: 2 * k = 3 impossible!
        omega
      | succ d3 =>
        cases k with
        | zero => rw [Nat.mul_zero] at hk; omega
        | succ k1 =>
          rw [Nat.add_mul, Nat.mul_add] at hk
          exact Or.inr (by omega)

theorem isPrime_five : IsPrime 5 := by
  refine ⟨by decide, ?_⟩
  intro d ⟨k, hk⟩
  match d with
  | 0 => simp at hk
  | 1 => exact Or.inl rfl
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | d' + 5 =>
    cases k with
    | zero => rw [Nat.mul_zero] at hk; omega
    | succ k1 =>
      rw [Nat.add_mul, Nat.mul_add] at hk
      exact Or.inr (by omega)

theorem isPrime_seven : IsPrime 7 := by
  refine ⟨by decide, ?_⟩
  intro d ⟨k, hk⟩
  match d with
  | 0 => simp at hk
  | 1 => exact Or.inl rfl
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => omega
  | d' + 7 =>
    cases k with
    | zero => rw [Nat.mul_zero] at hk; omega
    | succ k1 =>
      rw [Nat.add_mul, Nat.mul_add] at hk
      exact Or.inr (by omega)

/-- Unconditional Erdos 402 (`(a.gcd b : Rat) ≤ (a / |A| : Rat)`) for ALL sets `A`
with `A.Nodup`, `0 ∉ A`, `A ≠ []`, and `A.length ≤ 7`. -/
theorem erdos_402_card_le_seven {A : List Nat} (hnd : A.Nodup) (h0 : 0 ∉ A)
    (hne : A ≠ []) (hle7 : A.length ≤ 7) : HasGrahamBound A := by
  have hpos : PosList A := (zero_not_mem_iff_posList A).mp h0
  have hlen_pos : 0 < A.length := by
    cases A with
    | nil => exact False.elim (hne rfl)
    | cons _ _ => simp
  obtain ⟨hgpos, hBnd, hBpos, hBne, hBlen, hBgcd, hA_eq⟩ := primitive_map_props hnd hpos hne
  let B := A.map (· / listGcd A)
  suffices hB : HasGrahamBound B by
    rw [hA_eq]
    exact (graham_scale_iff hBne hgpos).mpr hB
  match hcard : B.length with
  | 0 =>
    exfalso; rw [hBlen] at hcard; omega
  | 1 => exact graham_of_singleton hcard
  | 2 => exact graham_of_prime_length hBnd hBpos (hcard ▸ isPrime_two)
  | 3 => exact graham_of_prime_length hBnd hBpos (hcard ▸ isPrime_three)
  | 4 =>
    by_cases h1 : 1 ∈ B
    · exact graham_of_one_mem hBnd hBpos h1
    · have hbB : maxList B ∈ B := maxList_mem hBne
      have hbp : 0 < maxList B := hBpos (maxList B) hbB
      have hbne1 : maxList B ≠ 1 := fun heq => h1 (heq ▸ hbB)
      obtain ⟨q, hq, hqb⟩ := exists_prime_dvd (maxList B) (by omega)
      have hq2 := hq.1
      exact graham_of_boyle_prime_dvd hBnd hBpos hBne hBgcd hbB hq hqb (by omega)
  | 5 => exact graham_of_prime_length hBnd hBpos (hcard ▸ isPrime_five)
  | 6 =>
    -- If `1 ∈ B`, done by `graham_of_one_mem`. If `1 ∉ B`, since `listGcd B = 1`, some `b ∈ B`
    -- is NOT divisible by `2`! Since `b ≥ 2` (as `1 ∉ B`), `b` has a prime divisor `q ≠ 2`,
    -- so `q ≥ 3`, hence `6 ≤ 2 * q`, solved by Boyle's Theorem!
    by_cases h1 : 1 ∈ B
    · exact graham_of_one_mem hBnd hBpos h1
    · let OddB := B.filter (fun x => !decide (2 ∣ x))
      cases hOdd : OddB with
      | nil =>
        exfalso
        have hall2 : ∀ x ∈ B, 2 ∣ x := by
          intro x hx
          by_cases h2x : 2 ∣ x
          · exact h2x
          · have hm : x ∈ OddB := List.mem_filter.mpr ⟨hx, by simp [decide_eq_false h2x]⟩
            rw [hOdd] at hm; nomatch hm
        have hd2 : 2 ∣ listGcd B := dvd_listGcd hall2
        rw [hBgcd] at hd2
        exact isPrime_two.not_dvd_one hd2
      | cons b bs =>
        have hbOdd : b ∈ OddB := by rw [hOdd]; exact List.mem_cons_self
        have hbB : b ∈ B := (List.mem_filter.mp hbOdd).1
        have hnot2 : ¬ 2 ∣ b := by
          have h2 := (List.mem_filter.mp hbOdd).2
          intro hd; rw [decide_eq_true hd] at h2; simp at h2
        have hbp : 0 < b := hBpos b hbB
        have hbne1 : b ≠ 1 := fun heq => h1 (heq ▸ hbB)
        obtain ⟨q, hq, hqb⟩ := exists_prime_dvd b (by omega)
        have hq_ne2 : q ≠ 2 := fun heq => hnot2 (heq ▸ hqb)
        have hq3 : 3 ≤ q := by have := hq.1; omega
        exact graham_of_boyle_prime_dvd hBnd hBpos hBne hBgcd hbB hq hqb (by omega)
  | 7 => exact graham_of_prime_length hBnd hBpos (hcard ▸ isPrime_seven)
  | k + 8 =>
    exfalso; rw [hBlen] at hcard; omega

/-! ## Section 9: Exact Equality Families & Negative-Control Counterexamples -/

/-- Symbolic theorem for ALL `n ≥ 1`: `[1, 2, ..., n]` (`icc1 n`) satisfies the reverse bound
`(a / n : Rat) ≤ (a.gcd b : Rat)` for all `a, b ∈ icc1 n` AND achieves exact equality at `(n, 1)`. -/
theorem icc1_achieves_exact_equality {n : Nat} (hn : 1 ≤ n) :
    (∀ a ∈ icc1 n, ∀ b ∈ icc1 n, (a / (icc1 n).length : Rat) ≤ (Nat.gcd a b : Rat)) ∧
    (∃ a ∈ icc1 n, ∃ b ∈ icc1 n, (Nat.gcd a b : Rat) = (a / (icc1 n).length : Rat)) := by
  rw [length_icc1]
  constructor
  · intro a ha b hb
    obtain ⟨ha1, han⟩ := mem_icc1.mp ha
    obtain ⟨hb1, _⟩ := mem_icc1.mp hb
    apply (rat_div_le_iff_le_mul (by omega)).mpr
    have hgpos : 1 ≤ Nat.gcd a b := by
      have hd : Nat.gcd a b ∣ a := Nat.gcd_dvd_left a b
      obtain ⟨k, hk⟩ := hd
      cases hg : Nat.gcd a b with
      | zero => rw [hg, Nat.zero_mul] at hk; omega
      | succ m => omega
    have hgn : 1 * n ≤ Nat.gcd a b * n := Nat.mul_le_mul_right n hgpos
    omega
  · refine ⟨n, mem_icc1.mpr ⟨hn, Nat.le_refl n⟩, 1, mem_icc1.mpr ⟨Nat.le_refl 1, hn⟩, ?_⟩
    rw [Nat.gcd_one_right, rat_div_elab_eq]
    have h1n : ((1 : Nat) : Rat) * (n : Rat) = (n : Rat) := by
      rw [← Rat.natCast_mul, Nat.one_mul]
    have hdiv := rat_mul_div_cancel_right (g := 1) (n := n) (by omega)
    rw [h1n] at hdiv
    exact hdiv.symm

/-- Exact equality verification for the dual set `[2, 3, 6]` (`n = 3, L = 6`),
the dual set `[3, 4, 6, 12]` (`n = 4, L = 12`), and the sporadic self-dual set `[2, 3, 4, 6]`. -/
theorem dual_and_sporadic_exact_equality :
    (∀ a ∈ ([2, 3, 6] : List Nat), ∀ b ∈ ([2, 3, 6] : List Nat),
      (a / (3 : Nat) : Rat) ≤ (Nat.gcd a b : Rat)) ∧
    (∀ a ∈ ([3, 4, 6, 12] : List Nat), ∀ b ∈ ([3, 4, 6, 12] : List Nat),
      (a / (4 : Nat) : Rat) ≤ (Nat.gcd a b : Rat)) ∧
    (∀ a ∈ ([2, 3, 4, 6] : List Nat), ∀ b ∈ ([2, 3, 4, 6] : List Nat),
      (a / (4 : Nat) : Rat) ≤ (Nat.gcd a b : Rat)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a ha b hb
    apply (rat_div_le_iff_le_mul (by decide)).mpr
    revert a b; decide
  · intro a ha b hb
    apply (rat_div_le_iff_le_mul (by decide)).mpr
    revert a b; decide
  · intro a ha b hb
    apply (rat_div_le_iff_le_mul (by decide)).mpr
    revert a b; decide

/-- Non-equality verification on `[6, 10, 15]` (`|A| = 3`, `gcd(A) = 1`): attains `15 / gcd(15,6) = 5 > 3`. -/
theorem non_equality_6_10_15 :
    listGcd [6, 10, 15] = 1 ∧
    ¬ (∀ a ∈ ([6, 10, 15] : List Nat), ∀ b ∈ ([6, 10, 15] : List Nat),
        (a / (3 : Nat) : Rat) ≤ (Nat.gcd a b : Rat)) := by
  refine ⟨by decide, ?_⟩
  intro h
  have h15_6 := (rat_div_le_iff_le_mul (by decide)).mp (h 15 (by decide) 6 (by decide))
  have hg : Nat.gcd 15 6 = 3 := by decide
  omega

/-- NC1 (`0 ∈ A` boundary counterexample):
(a) In the ratio-sup formulation `a / a.gcd b ≥ |A|`, `A = [0, 2]` fails (`max = 1 < 2`).
(b) In the distinct-pair formulation `a ≠ b ∧ (a.gcd b : Rat) ≤ (a / |A| : Rat)`, `A = [0, 2]` fails. -/
theorem nc1_zero_mem_counterexample :
    (∀ a ∈ ([0, 2] : List Nat), ∀ b ∈ ([0, 2] : List Nat), a / Nat.gcd a b < 2) ∧
    ¬ (∃ a ∈ ([0, 2] : List Nat), ∃ b ∈ ([0, 2] : List Nat),
        a ≠ b ∧ (Nat.gcd a b : Rat) ≤ (a / (2 : Nat) : Rat)) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨a, ha, b, hb, hne, hle⟩
  have hmul : Nat.gcd a b * 2 ≤ a := (rat_le_div_iff_mul_le (by decide)).mp hle
  clear hle
  revert a b; decide

/-- NC2a (Strict `<` vs `≤` falsified for ALL `n ≥ 1` on `icc1 n = [1, ..., n]`):
No pair `(a, b) ∈ icc1 n × icc1 n` ever satisfies `(a.gcd b : Rat) < (a / n : Rat)`. -/
theorem nc2_strict_lt_false_all_icc1 {n : Nat} (hn : 1 ≤ n) :
    ¬ (∃ a ∈ icc1 n, ∃ b ∈ icc1 n, (Nat.gcd a b : Rat) < (a / (icc1 n).length : Rat)) := by
  rintro ⟨a, ha, b, hb, hlt⟩
  have hge := (icc1_achieves_exact_equality hn).1 a ha b hb
  exact (Rat.not_le.mpr hlt) hge

/-- NC2b (Strict `<` falsified on scaled dual `[10, 15, 30]` = `{2p, 3p, 6p}` at `p = 5`
and sporadic self-dual `[2, 3, 4, 6]`). -/
theorem nc2_strict_lt_false_scaled_and_sporadic :
    ¬ (∃ a ∈ ([10, 15, 30] : List Nat), ∃ b ∈ ([10, 15, 30] : List Nat),
        (Nat.gcd a b : Rat) < (a / (3 : Nat) : Rat)) ∧
    ¬ (∃ a ∈ ([2, 3, 4, 6] : List Nat), ∃ b ∈ ([2, 3, 4, 6] : List Nat),
        (Nat.gcd a b : Rat) < (a / (4 : Nat) : Rat)) := by
  constructor
  · rintro ⟨a, ha, b, hb, hlt⟩
    have hnot : ¬ ((a / (3 : Nat) : Rat) ≤ (Nat.gcd a b : Rat)) := Rat.not_le.mpr hlt
    apply hnot
    apply (rat_div_le_iff_le_mul (by decide)).mpr
    clear hlt hnot
    revert a b; decide
  · rintro ⟨a, ha, b, hb, hlt⟩
    have hnot : ¬ ((a / (4 : Nat) : Rat) ≤ (Nat.gcd a b : Rat)) := Rat.not_le.mpr hlt
    exact hnot (dual_and_sporadic_exact_equality.2.2 a ha b hb)

/-- NC4 (False `a = max(A)` strengthening): on `A = [2, 3, 4, 6]`, `maxList A = 6`
fails `(Nat.gcd 6 b : Rat) ≤ (6 / 4 : Rat)` against EVERY `b ∈ A`! -/
theorem nc4_max_element_witness_false :
    maxList [2, 3, 4, 6] = 6 ∧
    ¬ (∃ b ∈ ([2, 3, 4, 6] : List Nat), (Nat.gcd 6 b : Rat) ≤ ((6 : Nat) / (4 : Nat) : Rat)) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨b, hb, hle⟩
  have hmul : Nat.gcd 6 b * 4 ≤ 6 := (rat_le_div_iff_mul_le (by decide)).mp hle
  clear hle
  revert b; decide

/-- NC5 (False symmetric `min(a, b)` strengthening): on `A = [1, 2]`, no pair satisfies
`(a.gcd b : Rat) ≤ (Nat.min a b / |A| : Rat)`. -/
theorem nc5_symmetric_min_false :
    ¬ (∃ a ∈ ([1, 2] : List Nat), ∃ b ∈ ([1, 2] : List Nat),
        (Nat.gcd a b : Rat) ≤ (Nat.min a b / (2 : Nat) : Rat)) := by
  rintro ⟨a, ha, b, hb, hle⟩
  have hmul : Nat.gcd a b * 2 ≤ Nat.min a b := (rat_le_div_iff_mul_le (by decide)).mp hle
  clear hle
  revert a b; decide

/-- NC6 (Live LeftToSolve `R1.H2.R1.H1` false-step refutation, Issue #158922):
`A = [1, 2, 4, 8, 16]` is `(5/2)`-smooth (`p = 2`, `2 * 2 < 5`), primitive, and positive,
yet NO diagonal pair `(a, a)` satisfies `(a.gcd a : Rat) ≤ (a / 5 : Rat)`. -/
theorem nc6_live_r1_h2_r1_h1_false :
    ([1, 2, 4, 8, 16] : List Nat).Nodup ∧
    0 ∉ ([1, 2, 4, 8, 16] : List Nat) ∧
    listGcd [1, 2, 4, 8, 16] = 1 ∧
    ¬ (∃ a ∈ ([1, 2, 4, 8, 16] : List Nat),
        (Nat.gcd a a : Rat) ≤ (a / (5 : Nat) : Rat)) := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  rintro ⟨a, ha, hle⟩
  have hmul : Nat.gcd a a * 5 ≤ a := (rat_le_div_iff_mul_le (by decide)).mp hle
  clear hle
  revert a; decide

/-- NC8 (Nodup / distinctness necessity): multiset `[2, 2]` violates Graham's bound. -/
theorem nc8_nodup_required :
    ¬ HasGrahamBound [2, 2] := by
  rintro ⟨a, ha, b, hb, hle⟩
  have hmul : Nat.gcd a b * 2 ≤ a := (rat_le_div_iff_mul_le (by decide)).mp hle
  clear hle
  revert a b; decide

end Erdos402GrahamGcdCore
