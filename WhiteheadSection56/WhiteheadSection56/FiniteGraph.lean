/-!
# Zero-Mathlib Constructive Finite Sets, Sums, Extremals, and Graph Connectivity

Pure `Init`-only foundation for the standalone Lean 4 (`v4.37.0-rc2`) formalization
of Sections 5 and 6 of Bartholdi–Ionin–Kuzminskiy–Mikhailov,
*On the Whitehead asphericity conjecture* (`arXiv:2612.22493v1`).
-/

namespace WhiteheadSection56

/-- Finite subset inclusion on `{0, ..., N - 1}`. -/
def Subset (N : Nat) (A B : Nat → Bool) : Prop :=
  ∀ x, x < N → A x = true → B x = true

/-- Finite set extensional equality on `{0, ..., N - 1}`. -/
def SetEq (N : Nat) (A B : Nat → Bool) : Prop :=
  ∀ x, x < N → A x = B x

/-- Nonemptiness of a finite set on `{0, ..., N - 1}`. -/
def NonemptySet (N : Nat) (A : Nat → Bool) : Prop :=
  ∃ x, x < N ∧ A x = true

/-- Pointwise intersection of boolean predicates. -/
def interSet (A B : Nat → Bool) (x : Nat) : Bool :=
  A x && B x

/-- Pointwise set difference `A \ B` of boolean predicates. -/
def diffSet (A B : Nat → Bool) (x : Nat) : Bool :=
  A x && !(B x)

/-- Erase a single element `v` from `A`. -/
def eraseSet (v : Nat) (A : Nat → Bool) (x : Nat) : Bool :=
  !(x == v) && A x

/-- Singleton predicate `{v}`. -/
def singletonSet (v : Nat) (x : Nat) : Bool :=
  x == v

/-- Full universe predicate. -/
def fullSet (_ : Nat) : Bool :=
  true

/-- Exact cardinality `|{x < N : S x = true}|`. -/
def card : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | n + 1, S => card n S + (if S n then 1 else 0)

/-- Exact finite sum `∑_{i < N} f i`. -/
def sumFin : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumFin n f + f n

/-- Computable existential check over `{0, ..., N - 1}`. -/
def anyFin : Nat → (Nat → Bool) → Bool
  | 0, _ => false
  | n + 1, p => anyFin n p || p n

/-- Computable universal check over `{0, ..., N - 1}`. -/
def allFin : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n + 1, p => allFin n p && p n

/-- Constructive witness finder returning the smallest `x < N` with `p x = true`. -/
def findFin : Nat → (Nat → Bool) → Option Nat
  | 0, _ => none
  | n + 1, p =>
    match findFin n p with
    | some x => some x
    | none => if p n then some n else none

/-- Equivalence of `anyFin` with bounded existential quantification. -/
theorem anyFin_iff (N : Nat) (p : Nat → Bool) :
    anyFin N p = true ↔ ∃ x, x < N ∧ p x = true := by
  induction N with
  | zero =>
    simp [anyFin]
  | succ n ih =>
    simp only [anyFin, Bool.or_eq_true, ih]
    constructor
    · intro h
      cases h with
      | inl h1 =>
        rcases h1 with ⟨x, hx, hpx⟩
        exact ⟨x, Nat.lt_succ_of_lt hx, hpx⟩
      | inr h2 =>
        exact ⟨n, Nat.lt_succ_self n, h2⟩
    · rintro ⟨x, hx, hpx⟩
      by_cases hxn : x < n
      · exact Or.inl ⟨x, hxn, hpx⟩
      · have hxe : x = n := by omega
        rw [hxe] at hpx
        exact Or.inr hpx

/-- Equivalence of `anyFin = false` with bounded universal falsity. -/
theorem anyFin_eq_false_iff (N : Nat) (p : Nat → Bool) :
    anyFin N p = false ↔ ∀ x, x < N → p x = false := by
  induction N with
  | zero =>
    simp [anyFin]
  | succ n ih =>
    simp only [anyFin, Bool.or_eq_false_iff, ih]
    constructor
    · rintro ⟨h1, h2⟩ x hx
      by_cases hxn : x < n
      · exact h1 x hxn
      · have hxe : x = n := by omega
        rw [hxe]
        exact h2
    · intro h
      exact ⟨fun x hx => h x (Nat.lt_succ_of_lt hx), h n (Nat.lt_succ_self n)⟩

/-- Equivalence of `allFin` with bounded universal quantification. -/
theorem allFin_iff (N : Nat) (p : Nat → Bool) :
    allFin N p = true ↔ ∀ x, x < N → p x = true := by
  induction N with
  | zero =>
    simp [allFin]
  | succ n ih =>
    simp only [allFin, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ x hx
      by_cases hxn : x < n
      · exact h1 x hxn
      · have hxe : x = n := by omega
        rw [hxe]
        exact h2
    · intro h
      exact ⟨fun x hx => h x (Nat.lt_succ_of_lt hx), h n (Nat.lt_succ_self n)⟩

/-- Pointwise equal predicates have identical cardinality on `{0, ..., N - 1}`. -/
theorem card_congr {N : Nat} {A B : Nat → Bool} (h : SetEq N A B) :
    card N A = card N B := by
  induction N with
  | zero => rfl
  | succ n ih =>
    have ih' := ih (fun x hx => h x (Nat.lt_succ_of_lt hx))
    have hn := h n (Nat.lt_succ_self n)
    simp [card, ih', hn]

/-- The empty predicate has cardinality zero. -/
theorem card_empty (N : Nat) : card N (fun _ => false) = 0 := by
  induction N with
  | zero => rfl
  | succ n ih => simp [card, ih]

/-- Full predicate has cardinality `N`. -/
theorem card_fullSet (N : Nat) : card N fullSet = N := by
  induction N with
  | zero => rfl
  | succ n ih => simp [card, fullSet, ih]

/-- Every subset of `{0, ..., N - 1}` has cardinality at most `N`. -/
theorem card_le_bound (N : Nat) (S : Nat → Bool) : card N S ≤ N := by
  induction N with
  | zero => simp [card]
  | succ n ih =>
    simp only [card]
    cases S n <;> simp <;> omega

/-- Monotonicity of finite set cardinality under `Subset`. -/
theorem card_le_of_subset {N : Nat} {A B : Nat → Bool} (h : Subset N A B) :
    card N A ≤ card N B := by
  induction N with
  | zero => simp [card]
  | succ n ih =>
    have ih' := ih (fun x hx hax => h x (Nat.lt_succ_of_lt hx) hax)
    simp only [card]
    cases han : A n with
    | false =>
      cases B n <;> simp <;> omega
    | true =>
      have hbn : B n = true := h n (Nat.lt_succ_self n) han
      simp [hbn]
      omega

/-- Strict monotonicity of finite set cardinality under strict inclusion. -/
theorem card_lt_of_subset_strict {N : Nat} {A B : Nat → Bool}
    (h : Subset N A B) {v : Nat} (hv : v < N) (hb : B v = true) (ha : A v = false) :
    card N A < card N B := by
  induction N with
  | zero => omega
  | succ n ih =>
    simp only [card]
    by_cases hvn : v < n
    · have hlt := ih (fun x hx hax => h x (Nat.lt_succ_of_lt hx) hax) hvn
      cases han : A n with
      | false =>
        cases B n <;> simp <;> omega
      | true =>
        have hbn : B n = true := h n (Nat.lt_succ_self n) han
        simp [hbn]
        omega
    · have hve : v = n := by omega
      have hle := card_le_of_subset (N := n) (fun x hx hax => h x (Nat.lt_succ_of_lt hx) hax)
      rw [hve] at ha hb
      simp [ha, hb]
      omega

/-- A nonempty finite set has positive cardinality. -/
theorem card_pos_of_nonempty {N : Nat} {S : Nat → Bool} (h : NonemptySet N S) :
    0 < card N S := by
  rcases h with ⟨x, hx, hsx⟩
  have hlt := card_lt_of_subset_strict (N := N) (A := fun _ => false) (B := S)
    (fun _ _ hf => Bool.noConfusion hf) hx hsx rfl
  have hz := card_empty N
  omega

/-- A finite set of positive cardinality is nonempty. -/
theorem nonempty_of_card_pos {N : Nat} {S : Nat → Bool} (h : 0 < card N S) :
    NonemptySet N S := by
  induction N with
  | zero => simp [card] at h
  | succ n ih =>
    rw [card] at h
    cases hsn : S n with
    | true =>
      exact ⟨n, Nat.lt_succ_self n, hsn⟩
    | false =>
      rw [hsn] at h
      simp at h
      rcases ih h with ⟨x, hx, hsx⟩
      exact ⟨x, Nat.lt_succ_of_lt hx, hsx⟩

/-- Characterization of membership in `eraseSet v S`. -/
theorem eraseSet_apply (v : Nat) (S : Nat → Bool) (x : Nat) :
    eraseSet v S x = true ↔ x ≠ v ∧ S x = true := by
  simp [eraseSet]

/-- Erasing an absent element preserves cardinality. -/
theorem card_erase_of_not_mem {N v : Nat} {S : Nat → Bool} (hv : S v = false) :
    card N (eraseSet v S) = card N S := by
  apply card_congr
  intro x _
  by_cases hxv : x = v
  · rw [hxv]
    simp [eraseSet, hv]
  · simp [eraseSet, hxv]

/-- Erasing a present element reduces cardinality by `1`. -/
theorem card_erase_add_one {N v : Nat} {S : Nat → Bool} (hv : v < N) (hS : S v = true) :
    card N (eraseSet v S) + 1 = card N S := by
  induction N with
  | zero => omega
  | succ n ih =>
    by_cases hvn : v < n
    · have ih' := ih hvn
      have hne : n ≠ v := by omega
      have her : eraseSet v S n = S n := by simp [eraseSet, hne]
      simp only [card, her]
      cases S n <;> simp <;> omega
    · have hve : v = n := by omega
      have hsame : card n (eraseSet v S) = card n S := by
        apply card_congr
        intro x hx
        have hne : x ≠ v := by omega
        simp [eraseSet, hne]
      have hern : eraseSet v S n = false := by
        rw [← hve]
        simp [eraseSet]
      have hSn : S n = true := by
        rw [← hve]
        exact hS
      simp [card, hsame, hern, hSn]

/-- Erasing two distinct present elements reduces cardinality by `2`. -/
theorem card_erase_two_add_two {N u v : Nat} {S : Nat → Bool}
    (hu : u < N) (hv : v < N) (hne : u ≠ v) (hSu : S u = true) (hSv : S v = true) :
    card N (eraseSet v (eraseSet u S)) + 2 = card N S := by
  have hv' : eraseSet u S v = true := by
    simp [eraseSet, Ne.symm hne, hSv]
  have h1 := card_erase_add_one hv hv'
  have h2 := card_erase_add_one hu hSu
  omega

/-- Constructive minimum of `f : Nat → Nat` on a nonempty finite set `S`. -/
theorem exists_min_on_set {N : Nat} {S : Nat → Bool} (f : Nat → Nat)
    (hne : NonemptySet N S) :
    ∃ m, m < N ∧ S m = true ∧ ∀ y, y < N → S y = true → f m ≤ f y := by
  induction N with
  | zero =>
    rcases hne with ⟨x, hx, _⟩
    omega
  | succ n ih =>
    by_cases hprev : anyFin n S = true
    · rcases (anyFin_iff n S).mp hprev with ⟨w, hw, hSw⟩
      rcases ih ⟨w, hw, hSw⟩ with ⟨m, hm, hSm, hmin⟩
      by_cases hSn : S n = true
      · by_cases hle : f m ≤ f n
        · refine ⟨m, Nat.lt_succ_of_lt hm, hSm, ?_⟩
          intro y hy hSy
          by_cases hyn : y < n
          · exact hmin y hyn hSy
          · have hye : y = n := by omega
            rw [hye]
            exact hle
        · refine ⟨n, Nat.lt_succ_self n, hSn, ?_⟩
          intro y hy hSy
          by_cases hyn : y < n
          · have hmy := hmin y hyn hSy
            omega
          · have hye : y = n := by omega
            rw [hye]
            exact Nat.le_refl _
      · refine ⟨m, Nat.lt_succ_of_lt hm, hSm, ?_⟩
        intro y hy hSy
        by_cases hyn : y < n
        · exact hmin y hyn hSy
        · have hye : y = n := by omega
          rw [hye] at hSy
          exact False.elim (hSn hSy)
    · have hallFalse := (anyFin_eq_false_iff n S).mp (Bool.eq_false_iff.mpr hprev)
      rcases hne with ⟨x, hx, hSx⟩
      by_cases hxn : x < n
      · have hf := hallFalse x hxn
        rw [hf] at hSx
        cases hSx
      · have hxe : x = n := by omega
        rw [hxe] at hSx
        refine ⟨n, Nat.lt_succ_self n, hSx, ?_⟩
        intro y hy hSy
        by_cases hyn : y < n
        · have hf := hallFalse y hyn
          rw [hf] at hSy
          cases hSy
        · have hye : y = n := by omega
          rw [hye]
          exact Nat.le_refl _

/-- Constructive maximum of `f : Nat → Nat` on a nonempty finite set `S`. -/
theorem exists_max_on_set {N : Nat} {S : Nat → Bool} (f : Nat → Nat)
    (hne : NonemptySet N S) :
    ∃ m, m < N ∧ S m = true ∧ ∀ y, y < N → S y = true → f y ≤ f m := by
  induction N with
  | zero =>
    rcases hne with ⟨x, hx, _⟩
    omega
  | succ n ih =>
    by_cases hprev : anyFin n S = true
    · rcases (anyFin_iff n S).mp hprev with ⟨w, hw, hSw⟩
      rcases ih ⟨w, hw, hSw⟩ with ⟨m, hm, hSm, hmax⟩
      by_cases hSn : S n = true
      · by_cases hle : f n ≤ f m
        · refine ⟨m, Nat.lt_succ_of_lt hm, hSm, ?_⟩
          intro y hy hSy
          by_cases hyn : y < n
          · exact hmax y hyn hSy
          · have hye : y = n := by omega
            rw [hye]
            exact hle
        · refine ⟨n, Nat.lt_succ_self n, hSn, ?_⟩
          intro y hy hSy
          by_cases hyn : y < n
          · have hmy := hmax y hyn hSy
            omega
          · have hye : y = n := by omega
            rw [hye]
            exact Nat.le_refl _
      · refine ⟨m, Nat.lt_succ_of_lt hm, hSm, ?_⟩
        intro y hy hSy
        by_cases hyn : y < n
        · exact hmax y hyn hSy
        · have hye : y = n := by omega
          rw [hye] at hSy
          exact False.elim (hSn hSy)
    · have hallFalse := (anyFin_eq_false_iff n S).mp (Bool.eq_false_iff.mpr hprev)
      rcases hne with ⟨x, hx, hSx⟩
      by_cases hxn : x < n
      · have hf := hallFalse x hxn
        rw [hf] at hSx
        cases hSx
      · have hxe : x = n := by omega
        rw [hxe] at hSx
        refine ⟨n, Nat.lt_succ_self n, hSx, ?_⟩
        intro y hy hSy
        by_cases hyn : y < n
        · have hf := hallFalse y hyn
          rw [hf] at hSy
          cases hSy
        · have hye : y = n := by omega
          rw [hye]
          exact Nat.le_refl _

/-! ## Finite Sum Identities -/

/-- Pointwise congruence for `sumFin`. -/
theorem sumFin_congr {N : Nat} {f g : Nat → Nat} (h : ∀ i, i < N → f i = g i) :
    sumFin N f = sumFin N g := by
  induction N with
  | zero => rfl
  | succ n ih =>
    rw [sumFin, sumFin, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

/-- Pointwise monotonicity for `sumFin`. -/
theorem sumFin_le_sumFin {N : Nat} {f g : Nat → Nat} (h : ∀ i, i < N → f i ≤ g i) :
    sumFin N f ≤ sumFin N g := by
  induction N with
  | zero => simp [sumFin]
  | succ n ih =>
    have ih' := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have hn := h n (Nat.lt_succ_self n)
    simp only [sumFin]
    omega

/-- Linearity of `sumFin` over addition. -/
theorem sumFin_add (N : Nat) (f g : Nat → Nat) :
    sumFin N (fun i => f i + g i) = sumFin N f + sumFin N g := by
  induction N with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin, ih]
    omega

/-- Constant factor pull-out for `sumFin`. -/
theorem sumFin_const_mul (N c : Nat) (f : Nat → Nat) :
    sumFin N (fun i => c * f i) = c * sumFin N f := by
  induction N with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin, ih, Nat.mul_add]

/-- Sum of a constant function over `{0, ..., N - 1}`. -/
theorem sumFin_const (N c : Nat) :
    sumFin N (fun _ => c) = N * c := by
  induction N with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin, ih, Nat.add_mul, Nat.one_mul]

/-- Sum of a `0/1` indicator equals set cardinality. -/
theorem sumFin_indicator_eq_card (N : Nat) (S : Nat → Bool) :
    sumFin N (fun i => if S i then 1 else 0) = card N S := by
  induction N with
  | zero => rfl
  | succ n ih =>
    simp [sumFin, card, ih]

/-- Finite Fubini theorem: swapping order of summation over `M × N`. -/
theorem sumFin_swap (M N : Nat) (h : Nat → Nat → Nat) :
    sumFin M (fun i => sumFin N (fun j => h i j)) =
      sumFin N (fun j => sumFin M (fun i => h i j)) := by
  induction M with
  | zero =>
    have hz : sumFin N (fun _ => 0) = 0 := by
      simpa using sumFin_const N 0
    simpa [sumFin] using hz.symm
  | succ m ih =>
    simp only [sumFin, ih]
    rw [← sumFin_add N (fun j => sumFin m (fun i => h i j)) (fun j => h m j)]

/-- Single-index Kronecker delta sum over `{0, ..., V - 1}`. -/
theorem sumFin_single_hit (V target val : Nat) (ht : target < V) :
    sumFin V (fun v => if (target == v) = true then val else 0) = val := by
  induction V with
  | zero => omega
  | succ n ih =>
    rw [sumFin]
    by_cases htn : target < n
    · have hne : (target == n) = false := beq_false_of_ne (by omega)
      rw [ih htn, hne]
      simp
    · have hte : target = n := by omega
      have hz : sumFin n (fun v => if (target == v) = true then val else 0) = 0 := by
        have h0 : sumFin n (fun v => if (target == v) = true then val else 0) =
            sumFin n (fun _ => 0) := by
          apply sumFin_congr
          intro v hv
          have hne : (target == v) = false := beq_false_of_ne (by omega)
          rw [hne]
          simp
        rw [h0, sumFin_const]
        simp
      have heq : (target == n) = true := beq_iff_eq.mpr hte
      rw [hz, heq]
      simp

/-- Partitioning a finite set `S` on `{0, ..., K - 1}` into fibers of `owner : Nat → Nat` (`< V`). -/
theorem sumFin_fiber_card (K V : Nat) (S : Nat → Bool) (owner : Nat → Nat)
    (hown : ∀ s, s < K → S s = true → owner s < V) :
    sumFin V (fun v => card K (fun s => S s && (owner s == v))) = card K S := by
  induction K with
  | zero =>
    have h0 : sumFin V (fun v => card 0 (fun s => S s && (owner s == v))) =
        sumFin V (fun _ => 0) := by
      apply sumFin_congr
      intro _ _
      rfl
    rw [h0, sumFin_const]
    simp [card]
  | succ k ih =>
    have ih' := ih (fun s hs hSs => hown s (Nat.lt_succ_of_lt hs) hSs)
    have hstep :
        sumFin V (fun v => card (k + 1) (fun s => S s && (owner s == v))) =
          sumFin V (fun v => card k (fun s => S s && (owner s == v))) +
          sumFin V (fun v => if (S k && (owner k == v)) = true then 1 else 0) := by
      rw [← sumFin_add]
      apply sumFin_congr
      intro _ _
      rfl
    rw [hstep, ih', card]
    cases hSk : S k with
    | true =>
      have hkV : owner k < V := hown k (Nat.lt_succ_self k) hSk
      have hrew :
          sumFin V (fun v => if (true && (owner k == v)) = true then 1 else 0) =
            sumFin V (fun v => if (owner k == v) = true then 1 else 0) := by
        apply sumFin_congr
        intro v _
        cases owner k == v <;> rfl
      rw [hrew, sumFin_single_hit V (owner k) 1 hkV]
      simp
    | false =>
      have hrew :
          sumFin V (fun v => if (false && (owner k == v)) = true then 1 else 0) =
            sumFin V (fun _ => 0) := by
        apply sumFin_congr
        intro _ _
        rfl
      rw [hrew, sumFin_const]
      simp

/-! ## Induced Graph Walks, Clopen-Cut Connectedness, and Constructive Components -/

/-- Symmetry of a finite graph adjacency matrix on `{0, ..., N - 1}`. -/
def SymmGraph (N : Nat) (G : Nat → Nat → Bool) : Prop :=
  ∀ x y, x < N → y < N → G x y = G y x

/-- Explicit finite walk inside `G[T]` from `u` to `v`. -/
inductive IsWalkIn (N : Nat) (G : Nat → Nat → Bool) (T : Nat → Bool) :
    Nat → Nat → List Nat → Prop where
  /-- Zero-step trivial walk at a vertex `u ∈ T`. -/
  | nil {u : Nat} : u < N → T u = true → IsWalkIn N G T u u []
  /-- Prepend an edge `(u, w)` inside `G[T]` to a walk from `w` to `v`. -/
  | cons {u w v : Nat} {rest : List Nat} :
      u < N → T u = true → G u w = true → IsWalkIn N G T w v rest →
      IsWalkIn N G T u v (w :: rest)

/-- Target vertex of a valid walk lies below `N`. -/
theorem IsWalkIn.target_lt {N : Nat} {G : Nat → Nat → Bool} {T : Nat → Bool}
    {u v : Nat} {p : List Nat} (h : IsWalkIn N G T u v p) : v < N := by
  induction h with
  | nil hu _ => exact hu
  | cons _ _ _ _ ih => exact ih

/-- Target vertex of a valid walk belongs to `T`. -/
theorem IsWalkIn.target_mem {N : Nat} {G : Nat → Nat → Bool} {T : Nat → Bool}
    {u v : Nat} {p : List Nat} (h : IsWalkIn N G T u v p) : T v = true := by
  induction h with
  | nil _ hTu => exact hTu
  | cons _ _ _ _ ih => exact ih

/-- Start vertex of a valid walk lies below `N`. -/
theorem IsWalkIn.start_lt {N : Nat} {G : Nat → Nat → Bool} {T : Nat → Bool}
    {u v : Nat} {p : List Nat} (h : IsWalkIn N G T u v p) : u < N := by
  cases h with
  | nil hu _ => exact hu
  | cons hu _ _ _ => exact hu

/-- Start vertex of a valid walk belongs to `T`. -/
theorem IsWalkIn.start_mem {N : Nat} {G : Nat → Nat → Bool} {T : Nat → Bool}
    {u v : Nat} {p : List Nat} (h : IsWalkIn N G T u v p) : T u = true := by
  cases h with
  | nil _ hTu => exact hTu
  | cons _ hTu _ _ => exact hTu

/-- Concatenation of two walks inside `G[T]`. -/
theorem IsWalkIn.append {N : Nat} {G : Nat → Nat → Bool} {T : Nat → Bool}
    {u w v : Nat} {p1 p2 : List Nat}
    (h1 : IsWalkIn N G T u w p1) (h2 : IsWalkIn N G T w v p2) :
    IsWalkIn N G T u v (p1 ++ p2) := by
  induction h1 with
  | nil _ _ => simpa using h2
  | cons hu hTu hGuw _ ih =>
    exact IsWalkIn.cons hu hTu hGuw (ih h2)

/-- Extend a walk at its end by one step `(w, v)` in `G[T]`. -/
theorem IsWalkIn.snoc {N : Nat} {G : Nat → Nat → Bool} {T : Nat → Bool}
    {u w v : Nat} {p : List Nat}
    (h1 : IsWalkIn N G T u w p) (hv : v < N) (hTv : T v = true) (hGwv : G w v = true) :
    IsWalkIn N G T u v (p ++ [v]) :=
  h1.append (IsWalkIn.cons h1.target_lt h1.target_mem hGwv (IsWalkIn.nil hv hTv))

/-- Reversal of a walk in a symmetric graph `G`. -/
theorem IsWalkIn.symm {N : Nat} {G : Nat → Nat → Bool} {T : Nat → Bool}
    (hsym : SymmGraph N G) {u v : Nat} {p : List Nat}
    (h : IsWalkIn N G T u v p) : ∃ q, IsWalkIn N G T v u q := by
  induction h with
  | nil hu hTu => exact ⟨[], IsWalkIn.nil hu hTu⟩
  | @cons u w v rest hu hTu hGuw hrest ih =>
    rcases ih with ⟨q, hq⟩
    have hw : w < N := hrest.start_lt
    have hGwu : G w u = true := by
      rw [hsym w u hw hu]
      exact hGuw
    exact ⟨q ++ [u], hq.snoc hu hTu hGwu⟩

/-- Monotonicity of walks under enlarging edges and vertex subsets. -/
theorem IsWalkIn.mono {N : Nat} {G H : Nat → Nat → Bool} {S T : Nat → Bool}
    (hGH : ∀ x y, x < N → y < N → G x y = true → H x y = true)
    (hST : Subset N S T)
    {u v : Nat} {p : List Nat} (hw : IsWalkIn N G S u v p) :
    IsWalkIn N H T u v p := by
  induction hw with
  | @nil a ha hSa => exact IsWalkIn.nil ha (hST a ha hSa)
  | @cons a w b rest ha hSa hGaw hrest ih =>
    have hw_lt : w < N := hrest.start_lt
    exact IsWalkIn.cons ha (hST a ha hSa) (hGH a w ha hw_lt hGaw) ih

/-- Paper Section 5 path-connectedness: any two vertices of `T` are joined by a path in `G[T]`. -/
def PathConnected (N : Nat) (G : Nat → Nat → Bool) (T : Nat → Bool) : Prop :=
  ∀ u v, u < N → v < N → T u = true → T v = true → ∃ p, IsWalkIn N G T u v p

/-- Clopen-cut formulation of induced connectedness (vacuously true when `T` is empty). -/
def Connected (N : Nat) (G : Nat → Nat → Bool) (T : Nat → Bool) : Prop :=
  ∀ A : Nat → Bool,
    NonemptySet N (interSet T A) →
    (∀ x y, x < N → y < N → T x = true → A x = true → T y = true → G x y = true → A y = true) →
    Subset N T A

/-- One BFS frontier-expansion step inside `G[T]`. -/
def reachStep (N : Nat) (G : Nat → Nat → Bool) (T R : Nat → Bool) (y : Nat) : Bool :=
  R y || (T y && anyFin N (fun x => T x && R x && G x y))

/-- Iterated reachability closure inside `G[T]`. -/
def reachIter (N : Nat) (G : Nat → Nat → Bool) (T : Nat → Bool) :
    Nat → (Nat → Bool) → (Nat → Bool)
  | 0, R => R
  | k + 1, R => reachIter N G T k (reachStep N G T R)

/-- Constructive reachable set from `u` inside `G[T]`. -/
def reachFrom (N : Nat) (G : Nat → Nat → Bool) (T : Nat → Bool) (u : Nat) : Nat → Bool :=
  reachIter N G T N (fun y => T y && (y == u))

/-- `reachStep` is extensive (`R ⊆ reachStep R`). -/
theorem subset_reachStep (N : Nat) (G : Nat → Nat → Bool) (T R : Nat → Bool) :
    Subset N R (reachStep N G T R) := by
  intro x _ hRx
  simp [reachStep, hRx]

/-- `reachStep` preserves containment in `T`. -/
theorem reachStep_subset_T {N : Nat} {G : Nat → Nat → Bool} {T R : Nat → Bool}
    (hR : Subset N R T) : Subset N (reachStep N G T R) T := by
  intro y hy hstep
  simp only [reachStep, Bool.or_eq_true, Bool.and_eq_true] at hstep
  cases hstep with
  | inl hRy => exact hR y hy hRy
  | inr h2 => exact h2.1

/-- `reachIter` is extensive (`R ⊆ reachIter k R`). -/
theorem reachIter_mono (N : Nat) (G : Nat → Nat → Bool) (T : Nat → Bool)
    (k : Nat) (R : Nat → Bool) :
    Subset N R (reachIter N G T k R) := by
  induction k generalizing R with
  | zero => intro x _ hx; exact hx
  | succ k ih =>
    intro x hx hRx
    exact ih (reachStep N G T R) x hx (subset_reachStep N G T R x hx hRx)

/-- Pointwise congruence of `reachStep` on `{0, ..., N - 1}`. -/
theorem reachStep_congr {N : Nat} {G : Nat → Nat → Bool} {T R1 R2 : Nat → Bool}
    (h : SetEq N R1 R2) :
    SetEq N (reachStep N G T R1) (reachStep N G T R2) := by
  intro y hy
  have hany : anyFin N (fun x => T x && R1 x && G x y) =
      anyFin N (fun x => T x && R2 x && G x y) := by
    by_cases ha : anyFin N (fun x => T x && R1 x && G x y) = true
    · rcases (anyFin_iff N _).mp ha with ⟨x, hx, hc⟩
      have hsub : (T x && R2 x && G x y) = true := by
        rw [← h x hx]
        exact hc
      rw [ha, (anyFin_iff N _).mpr ⟨x, hx, hsub⟩]
    · have haf := Bool.eq_false_iff.mpr ha
      rw [haf]
      symm
      apply (anyFin_eq_false_iff N _).mpr
      intro x hx
      have hfx := (anyFin_eq_false_iff N _).mp haf x hx
      rw [← h x hx]
      exact hfx
  unfold reachStep
  rw [h y hy, hany]

/-- Once `reachStep` reaches a fixed point, all subsequent iterations preserve it. -/
theorem reachIter_closed_of_fixed (N : Nat) (G : Nat → Nat → Bool) (T : Nat → Bool)
    (k : Nat) (R : Nat → Bool) (hfix : SetEq N (reachStep N G T R) R) :
    SetEq N (reachIter N G T k R) R := by
  induction k generalizing R with
  | zero => intro x _; rfl
  | succ k ih =>
    have hfixNext : SetEq N (reachStep N G T (reachStep N G T R)) (reachStep N G T R) := by
      have h1 := reachStep_congr (G := G) (T := T) hfix
      intro y hy
      rw [h1 y hy]
    intro x hx
    rw [reachIter, ih (reachStep N G T R) hfixNext x hx, hfix x hx]

/-- By finite cardinality pigeonhole, `N` steps stabilize `reachIter`. -/
theorem reachIter_stabilizes (N : Nat) (G : Nat → Nat → Bool) (T : Nat → Bool) :
    ∀ k (R : Nat → Bool), card N R + k ≥ N →
      SetEq N (reachStep N G T (reachIter N G T k R)) (reachIter N G T k R) := by
  intro k
  induction k with
  | zero =>
    intro R hcard
    have hle := card_le_bound N R
    intro y hy
    by_cases hRy : R y = true
    · simp [reachIter, reachStep, hRy]
    · have hRyf : R y = false := Bool.eq_false_iff.mpr hRy
      by_cases hstep : reachStep N G T R y = true
      · have hlt := card_lt_of_subset_strict (subset_reachStep N G T R) hy hstep hRyf
        have hle2 := card_le_bound N (reachStep N G T R)
        omega
      · have hsf : reachStep N G T R y = false := Bool.eq_false_iff.mpr hstep
        simp [reachIter, hsf, hRyf]
  | succ k ih =>
    intro R hcard
    by_cases hchg : anyFin N (fun y => !(R y) && reachStep N G T R y) = true
    · rcases (anyFin_iff N _).mp hchg with ⟨y, hy, hnew⟩
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnew
      have hlt := card_lt_of_subset_strict (subset_reachStep N G T R) hy hnew.2 hnew.1
      exact ih (reachStep N G T R) (by omega)
    · have hno := (anyFin_eq_false_iff N _).mp (Bool.eq_false_iff.mpr hchg)
      have hfix : SetEq N (reachStep N G T R) R := by
        intro y hy
        by_cases hRy : R y = true
        · simp [reachStep, hRy]
        · have hRyf : R y = false := Bool.eq_false_iff.mpr hRy
          have hy0 := hno y hy
          simp [hRyf] at hy0
          rw [hy0, hRyf]
      have hiterEq := reachIter_closed_of_fixed N G T (k + 1) R hfix
      have hcong := reachStep_congr (G := G) (T := T) hiterEq
      intro y hy
      rw [hcong y hy, hfix y hy, hiterEq y hy]

/-- `reachFrom` is closed under `G`-edges inside `T`. -/
theorem reachFrom_closed (N : Nat) (G : Nat → Nat → Bool) (T : Nat → Bool) (u : Nat) :
    ∀ x y, x < N → y < N →
      T x = true → reachFrom N G T u x = true → T y = true → G x y = true →
      reachFrom N G T u y = true := by
  intro x y hx hy hTx hRx hTy hGxy
  have hstab := reachIter_stabilizes N G T N (fun z => T z && (z == u)) (by omega) y hy
  unfold reachFrom at hRx ⊢
  rw [← hstab]
  simp only [reachStep, Bool.or_eq_true, Bool.and_eq_true]
  apply Or.inr
  refine ⟨hTy, (anyFin_iff N _).mpr ⟨x, hx, ?_⟩⟩
  rw [hTx, hRx, hGxy]
  rfl

/-- Reflexivity of `reachFrom` at `u ∈ T`. -/
theorem reachFrom_self {N u : Nat} (G : Nat → Nat → Bool) (T : Nat → Bool)
    (hu : u < N) (hTu : T u = true) :
    reachFrom N G T u u = true := by
  apply reachIter_mono N G T N (fun z => T z && (z == u)) u hu
  simp [hTu]

/-- `reachFrom` is contained in `T`. -/
theorem reachFrom_subset_T (N : Nat) (G : Nat → Nat → Bool) (T : Nat → Bool) (u : Nat) :
    Subset N (reachFrom N G T u) T := by
  unfold reachFrom
  have hbase : Subset N (fun z => T z && (z == u)) T := by
    intro z _ hz
    simp only [Bool.and_eq_true] at hz
    exact hz.1
  have hgen : ∀ k (R : Nat → Bool), Subset N R T → Subset N (reachIter N G T k R) T := by
    intro k
    induction k with
    | zero => intro R hR; exact hR
    | succ k ih => intro R hR; exact ih (reachStep N G T R) (reachStep_subset_T hR)
  exact hgen N _ hbase

/-- Every vertex in `reachFrom` is joined from `u` by an explicit walk in `G[T]`. -/
theorem reachFrom_sound_walk {N u : Nat} {G : Nat → Nat → Bool} {T : Nat → Bool}
    (hu : u < N) (hTu : T u = true) :
    ∀ y, y < N → reachFrom N G T u y = true → ∃ p, IsWalkIn N G T u y p := by
  unfold reachFrom
  have hbase : ∀ y, y < N → (T y && (y == u)) = true → ∃ p, IsWalkIn N G T u y p := by
    intro y _ hy
    simp only [Bool.and_eq_true, beq_iff_eq] at hy
    rcases hy with ⟨_, rfl⟩
    exact ⟨[], IsWalkIn.nil hu hTu⟩
  have hgen : ∀ k (R : Nat → Bool),
      (∀ y, y < N → R y = true → ∃ p, IsWalkIn N G T u y p) →
      (∀ y, y < N → reachIter N G T k R y = true → ∃ p, IsWalkIn N G T u y p) := by
    intro k
    induction k with
    | zero => intro R hR; exact hR
    | succ k ih =>
      intro R hR
      apply ih (reachStep N G T R)
      intro y hy hstep
      simp only [reachStep, Bool.or_eq_true, Bool.and_eq_true] at hstep
      cases hstep with
      | inl hRy => exact hR y hy hRy
      | inr h2 =>
        rcases h2 with ⟨hTy, hany⟩
        rcases (anyFin_iff N _).mp hany with ⟨x, hx, hcond⟩
        simp only [Bool.and_eq_true] at hcond
        rcases hcond with ⟨⟨_, hRx⟩, hGxy⟩
        rcases hR x hx hRx with ⟨p, hp⟩
        exact ⟨p ++ [y], hp.snoc hy hTy hGxy⟩
  exact hgen N _ hbase

/-- Every walk from `u` to `v` in `G[T]` places `v` in `reachFrom`. -/
theorem reachFrom_complete_walk {N : Nat} {G : Nat → Nat → Bool} {T : Nat → Bool}
    {u v : Nat} {p : List Nat} (hw : IsWalkIn N G T u v p) :
    reachFrom N G T u v = true := by
  have hgen : ∀ {x y : Nat} {q : List Nat},
      IsWalkIn N G T x y q → reachFrom N G T u x = true → reachFrom N G T u y = true := by
    intro x y q hwalk
    induction hwalk with
    | nil _ _ => intro hx; exact hx
    | @cons x w y rest hx hTx hGxw hrest ih =>
      intro hRx
      have hw_lt : w < N := hrest.start_lt
      have hTw : T w = true := hrest.start_mem
      have hRw := reachFrom_closed N G T u x w hx hw_lt hTx hRx hTw hGxw
      exact ih hRw
  exact hgen hw (reachFrom_self G T hw.start_lt hw.start_mem)

/-- Exact equivalence between paper path-connectedness and clopen-cut connectedness. -/
theorem pathConnected_iff_connected (N : Nat) (G : Nat → Nat → Bool) (T : Nat → Bool) :
    PathConnected N G T ↔ Connected N G T := by
  constructor
  · intro hpath A hne hclosed z hz hTz
    rcases hne with ⟨a, ha, hTA⟩
    simp only [interSet, Bool.and_eq_true] at hTA
    rcases hpath a z ha hz hTA.1 hTz with ⟨p, hp⟩
    have hwalk : ∀ {x y : Nat} {q : List Nat},
        IsWalkIn N G T x y q → A x = true → A y = true := by
      intro x y q hw
      induction hw with
      | nil _ _ => intro hAx; exact hAx
      | @cons x w y rest hx hTx hGxw hrest ih =>
        intro hAx
        exact ih (hclosed x w hx hrest.start_lt hTx hAx hrest.start_mem hGxw)
    exact hwalk hp hTA.2
  · intro hconn u v hu hv hTu hTv
    have hne : NonemptySet N (interSet T (reachFrom N G T u)) :=
      ⟨u, hu, by simp [interSet, hTu, reachFrom_self G T hu hTu]⟩
    have hsub := hconn (reachFrom N G T u) hne (reachFrom_closed N G T u) v hv hTv
    exact reachFrom_sound_walk hu hTu v hv hsub

/-- Computable boolean connectedness oracle for `G[T]` on `{0, ..., N - 1}`. -/
def isConnectedBool (N : Nat) (G : Nat → Nat → Bool) (T : Nat → Bool) : Bool :=
  match findFin N T with
  | none => true
  | some u => allFin N (fun v => !(T v) || reachFrom N G T u v)

/-- Soundness of `findFin = some u`. -/
theorem findFin_some {N : Nat} {p : Nat → Bool} {u : Nat} (h : findFin N p = some u) :
    u < N ∧ p u = true := by
  induction N generalizing u with
  | zero => simp [findFin] at h
  | succ n ih =>
    simp only [findFin] at h
    cases hfn : findFin n p with
    | some x =>
      rw [hfn] at h
      injection h with hxu
      rw [← hxu]
      rcases ih hfn with ⟨hx, hpx⟩
      exact ⟨Nat.lt_succ_of_lt hx, hpx⟩
    | none =>
      rw [hfn] at h
      cases hpn : p n with
      | true =>
        simp [hpn] at h
        rw [← h]
        exact ⟨Nat.lt_succ_self n, hpn⟩
      | false =>
        simp [hpn] at h

/-- Soundness of `findFin = none`. -/
theorem findFin_none {N : Nat} {p : Nat → Bool} (h : findFin N p = none) :
    ∀ x, x < N → p x = false := by
  induction N with
  | zero => intro _ hx; omega
  | succ n ih =>
    simp only [findFin] at h
    cases hfn : findFin n p with
    | some x =>
      rw [hfn] at h
      cases h
    | none =>
      rw [hfn] at h
      cases hpn : p n with
      | true =>
        simp [hpn] at h
      | false =>
        intro x hx
        by_cases hxn : x < n
        · exact ih hfn x hxn
        · have hxe : x = n := by omega
          rw [hxe]
          exact hpn

/-- Soundness and completeness of the boolean connectedness oracle `isConnectedBool`. -/
theorem isConnectedBool_iff (N : Nat) (G : Nat → Nat → Bool) (T : Nat → Bool)
    (hsym : SymmGraph N G) :
    isConnectedBool N G T = true ↔ Connected N G T := by
  rw [← pathConnected_iff_connected]
  unfold isConnectedBool
  cases hf : findFin N T with
  | none =>
    have hempty := findFin_none hf
    simp only [true_iff]
    intro u _ hu _ hTu _
    rw [hempty u hu] at hTu
    cases hTu
  | some u =>
    rcases findFin_some hf with ⟨hu, hTu⟩
    rw [allFin_iff]
    constructor
    · intro hall x y hx hy hTx hTy
      have hux : reachFrom N G T u x = true := by
        have h1 := hall x hx
        simp [hTx] at h1
        exact h1
      have huy : reachFrom N G T u y = true := by
        have h2 := hall y hy
        simp [hTy] at h2
        exact h2
      rcases reachFrom_sound_walk hu hTu x hx hux with ⟨px, hpx⟩
      rcases reachFrom_sound_walk hu hTu y hy huy with ⟨py, hpy⟩
      rcases hpx.symm hsym with ⟨qx, hqx⟩
      exact ⟨qx ++ py, hqx.append hpy⟩
    · intro hpath v hv
      by_cases hTv : T v = true
      · rcases hpath u v hu hv hTu hTv with ⟨p, hp⟩
        have hrv := reachFrom_complete_walk hp
        simp [hTv, hrv]
      · have hTvf := Bool.eq_false_iff.mpr hTv
        simp [hTvf]

/-- Constructive extraction of a nonempty clopen subset of `T` avoiding any specified vertex `b`
whenever `isConnectedBool N G T = false`. -/
theorem exists_clopen_avoiding_of_not_connected {N : Nat} {G : Nat → Nat → Bool}
    {T : Nat → Bool} (hsym : SymmGraph N G)
    (hbad : isConnectedBool N G T = false) (b : Nat) :
    ∃ W : Nat → Bool,
      Subset N W T ∧
      NonemptySet N W ∧
      (b < N → W b = false) ∧
      (∀ x y, x < N → y < N → W x = true → T y = true → G x y = true → W y = true) := by
  unfold isConnectedBool at hbad
  cases hf : findFin N T with
  | none =>
    rw [hf] at hbad
    cases hbad
  | some u =>
    rw [hf] at hbad
    simp only at hbad
    rcases findFin_some hf with ⟨hu, hTu⟩
    let R := reachFrom N G T u
    have hRsub : Subset N R T := reachFrom_subset_T N G T u
    have hRu : R u = true := reachFrom_self G T hu hTu
    have hRclosed : ∀ x y, x < N → y < N → R x = true → T y = true → G x y = true → R y = true :=
      fun x y hx hy hRx hTy hGxy => reachFrom_closed N G T u x y hx hy (hRsub x hx hRx) hRx hTy hGxy
    have hnotAll : ¬ (∀ v, v < N → (!(T v) || R v) = true) := by
      intro hall
      have ht := (allFin_iff N (fun v => !(T v) || R v)).mpr hall
      change allFin N (fun v => !(T v) || reachFrom N G T u v) = true at ht
      rw [ht] at hbad
      cases hbad
    have hexMiss : ∃ v, v < N ∧ T v = true ∧ R v = false := by
      have hany : anyFin N (fun v => T v && !(R v)) = true := by
        by_cases ha : anyFin N (fun v => T v && !(R v)) = true
        · exact ha
        · have haf := (anyFin_eq_false_iff N _).mp (Bool.eq_false_iff.mpr ha)
          apply False.elim (hnotAll _)
          intro v hv
          have hv0 := haf v hv
          cases hTv : T v <;> cases hRv : R v <;> simp_all
      rcases (anyFin_iff N _).mp hany with ⟨v, hv, hcond⟩
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
      exact ⟨v, hv, hcond.1, hcond.2⟩
    rcases hexMiss with ⟨v, hv, hTv, hRv⟩
    by_cases hRb : b < N ∧ R b = true
    · refine ⟨diffSet T R, ?_, ⟨v, hv, by simp [diffSet, hTv, hRv]⟩, ?_, ?_⟩
      · intro x _ hx
        simp only [diffSet, Bool.and_eq_true] at hx
        exact hx.1
      · intro _
        simp [diffSet, hRb.2]
      · intro x y hx hy hWx hTy hGxy
        simp only [diffSet, Bool.and_eq_true, Bool.not_eq_true'] at hWx ⊢
        refine ⟨hTy, ?_⟩
        by_cases hRy : R y = true
        · have hGyx : G y x = true := by
            rw [hsym y x hy hx]
            exact hGxy
          have hRx := hRclosed y x hy hx hRy hWx.1 hGyx
          rw [hRx] at hWx
          cases hWx.2
        · exact Bool.eq_false_iff.mpr hRy
    · refine ⟨R, hRsub, ⟨u, hu, hRu⟩, ?_, hRclosed⟩
      intro hb
      by_cases hRb' : R b = true
      · exact False.elim (hRb ⟨hb, hRb'⟩)
      · exact Bool.eq_false_iff.mpr hRb'

/-- Connected component of vertex `x` in `G` on `{0, ..., N - 1}`. -/
def compOf (N : Nat) (G : Nat → Nat → Bool) (x : Nat) : Nat → Bool :=
  reachFrom N G fullSet x

/-- Every vertex belongs to its own connected component. -/
theorem compOf_self {N x : Nat} (G : Nat → Nat → Bool) (hx : x < N) :
    compOf N G x x = true :=
  reachFrom_self G fullSet hx rfl

/-- Every connected component of a symmetric graph is connected. -/
theorem compOf_connected {N x : Nat} {G : Nat → Nat → Bool}
    (hsym : SymmGraph N G) (hx : x < N) :
    Connected N G (compOf N G x) := by
  rw [← pathConnected_iff_connected]
  intro u v hu hv hCu hCv
  rcases reachFrom_sound_walk (T := fullSet) hx rfl u hu hCu with ⟨pu, hpu⟩
  rcases reachFrom_sound_walk (T := fullSet) hx rfl v hv hCv with ⟨pv, hpv⟩
  have liftWalk : ∀ {a b : Nat} {q : List Nat},
      IsWalkIn N G fullSet a b q → compOf N G x a = true → IsWalkIn N G (compOf N G x) a b q := by
    intro a b q hw
    induction hw with
    | nil ha _ => intro hCa; exact IsWalkIn.nil ha hCa
    | @cons a w b rest ha _ hGaw hrest ih =>
      intro hCa
      have hw_lt : w < N := hrest.start_lt
      have hCw : compOf N G x w = true :=
        reachFrom_closed N G fullSet x a w ha hw_lt rfl hCa rfl hGaw
      exact IsWalkIn.cons ha hCa hGaw (ih hCw)
  have hwalk_xu : IsWalkIn N G (compOf N G x) x u pu := liftWalk hpu (compOf_self G hx)
  have hwalk_xv : IsWalkIn N G (compOf N G x) x v pv := liftWalk hpv (compOf_self G hx)
  rcases hwalk_xu.symm hsym with ⟨qu, hqu⟩
  exact ⟨qu ++ pv, hqu.append hwalk_xv⟩

/-- Two overlapping connected components of a symmetric graph coincide on `{0, ..., N - 1}`. -/
theorem compOf_eq_of_overlap {N a b z : Nat} {G : Nat → Nat → Bool}
    (hsym : SymmGraph N G) (ha : a < N) (hb : b < N) (hz : z < N)
    (hza : compOf N G a z = true) (hzb : compOf N G b z = true) :
    SetEq N (compOf N G a) (compOf N G b) := by
  rcases reachFrom_sound_walk (T := fullSet) ha rfl z hz hza with ⟨paz, hpaz⟩
  rcases reachFrom_sound_walk (T := fullSet) hb rfl z hz hzb with ⟨pbz, hpbz⟩
  rcases hpaz.symm hsym with ⟨pza, hpza⟩
  rcases hpbz.symm hsym with ⟨pzb, hpzb⟩
  have hba : IsWalkIn N G fullSet b a (pbz ++ pza) := hpbz.append hpza
  have hab : IsWalkIn N G fullSet a b (paz ++ pzb) := hpaz.append hpzb
  intro y hy
  by_cases hya : compOf N G a y = true
  · rcases reachFrom_sound_walk (T := fullSet) ha rfl y hy hya with ⟨pay, hpay⟩
    have hby : compOf N G b y = true := reachFrom_complete_walk (hba.append hpay)
    rw [hya, hby]
  · have hyaf := Bool.eq_false_iff.mpr hya
    by_cases hyb : compOf N G b y = true
    · rcases reachFrom_sound_walk (T := fullSet) hb rfl y hy hyb with ⟨pby, hpby⟩
      have hay : compOf N G a y = true := reachFrom_complete_walk (hab.append hpby)
      exact False.elim (hya hay)
    · have hybf := Bool.eq_false_iff.mpr hyb
      rw [hyaf, hybf]

/-- Monotonicity of connected components under subgraph inclusion. -/
theorem compOf_mono {N x : Nat} {G H : Nat → Nat → Bool}
    (hx : x < N)
    (hsub : ∀ a b, a < N → b < N → G a b = true → H a b = true) :
    Subset N (compOf N G x) (compOf N H x) := by
  intro y hy hGy
  rcases reachFrom_sound_walk (T := fullSet) hx rfl y hy hGy with ⟨p, hp⟩
  have hpH : IsWalkIn N H fullSet x y p :=
    hp.mono hsub (fun z _ hz => hz)
  exact reachFrom_complete_walk hpH

/-- Closure of `compOf` under edges of `G`. -/
theorem compOf_closed {N x : Nat} {G : Nat → Nat → Bool} :
    ∀ u v, u < N → v < N → compOf N G x u = true → G u v = true → compOf N G x v = true := by
  intro u v hu hv hCu hGuv
  exact reachFrom_closed N G fullSet x u v hu hv rfl hCu rfl hGuv

end WhiteheadSection56
