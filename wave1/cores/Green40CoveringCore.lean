/-
Copyright 2026 Formal Verification Audit.
Zero-Mathlib (`Init`-only) Lean 4 formalization of discrete binary covering codes,
direct-sum covering submultiplicativity, sphere-covering lower bounds,
and exact certified small-(n, r) witnesses for Ben Green's Open Problem 40.

Strict verification invariants:
  - Zero Mathlib imports (`Init` only).
  - Zero `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `partial`, macros, or metaprogramming.
-/

namespace Green40CoveringCore

/-- Length-indexed binary vector representing an element of `𝔽₂ n`. -/
inductive Vec : Nat → Type where
  | nil : Vec 0
  | cons {n : Nat} : Bool → Vec n → Vec (n + 1)
  deriving DecidableEq

/-- First bit of a non-empty binary vector. -/
def headVec {n : Nat} : Vec (n + 1) → Bool
  | .cons b _ => b

/-- Tail of a non-empty binary vector. -/
def tailVec {n : Nat} : Vec (n + 1) → Vec n
  | .cons _ xs => xs

theorem etaVec {n : Nat} (z : Vec (n + 1)) : .cons (headVec z) (tailVec z) = z := by
  cases z
  rfl

/-- The zero vector in `𝔽₂ n`. -/
def zeroVec : (n : Nat) → Vec n
  | 0 => .nil
  | n + 1 => .cons false (zeroVec n)

/-- Coordinatewise XOR (`+` and `-` on `𝔽₂ n`). -/
def xorVec : {n : Nat} → Vec n → Vec n → Vec n
  | 0, .nil, .nil => .nil
  | _ + 1, .cons a xs, .cons b ys => .cons (xor a b) (xorVec xs ys)

/-- Hamming weight (`hammingNorm`) of a binary vector. -/
def weight : {n : Nat} → Vec n → Nat
  | 0, .nil => 0
  | _ + 1, .cons b xs => (if b then 1 else 0) + weight xs

/-- Hamming distance (`hammingDist`) between two binary vectors. -/
def dist {n : Nat} (x y : Vec n) : Nat :=
  weight (xorVec x y)

/-- Definitional concatenation `Vec m → Vec n → Vec (n + m)` (`n + 0 = n`, `n + (m + 1) = (n + m) + 1`). -/
def catVec {n : Nat} : {m : Nat} → Vec m → Vec n → Vec (n + m)
  | 0, .nil, y => y
  | _ + 1, .cons b xs, y => .cons b (catVec xs y)

/-- Prefix of length `m` extracted from `Vec (n + m)`. -/
def leftCat {n : Nat} : (m : Nat) → Vec (n + m) → Vec m
  | 0, _ => .nil
  | m + 1, z => .cons (headVec z) (leftCat m (tailVec z))

/-- Suffix of length `n` extracted from `Vec (n + m)`. -/
def rightCat {n : Nat} : (m : Nat) → Vec (n + m) → Vec n
  | 0, z => z
  | m + 1, z => rightCat m (tailVec z)

theorem catVec_left_right {n m : Nat} (z : Vec (n + m)) :
    catVec (leftCat m z) (rightCat m z) = z := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp [leftCat, rightCat, catVec, ih (tailVec z), etaVec z]

theorem weight_catVec {n m : Nat} (x : Vec m) (y : Vec n) :
    weight (catVec x y) = weight x + weight y := by
  induction x with
  | nil =>
    simp [catVec, weight]
  | cons b xs ih =>
    simp [catVec, weight, ih, Nat.add_assoc]

theorem xorVec_catVec {n m : Nat} (x₁ x₂ : Vec m) (y₁ y₂ : Vec n) :
    xorVec (catVec x₁ y₁) (catVec x₂ y₂) = catVec (xorVec x₁ x₂) (xorVec y₁ y₂) := by
  induction x₁ with
  | nil =>
    cases x₂
    rfl
  | cons a xs₁ ih =>
    cases x₂ with
    | cons b xs₂ =>
      simp [catVec, xorVec, ih]

theorem dist_catVec {n m : Nat} (x₁ x₂ : Vec m) (y₁ y₂ : Vec n) :
    dist (catVec x₁ y₁) (catVec x₂ y₂) = dist x₁ x₂ + dist y₁ y₂ := by
  unfold dist
  rw [xorVec_catVec, weight_catVec]

/-! ### Boolean XOR and Metric Identities -/

private theorem bool_xor_self (b : Bool) : xor b b = false := by
  cases b <;> rfl

private theorem bool_xor_comm (a b : Bool) : xor a b = xor b a := by
  cases a <;> cases b <;> rfl

private theorem bool_xor_assoc (a b c : Bool) : xor (xor a b) c = xor a (xor b c) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem bool_xor_cancel_left (c x : Bool) : xor c (xor c x) = x := by
  cases c <;> cases x <;> rfl

private theorem bool_bit_triangle (a b c : Bool) :
    (if xor a c then 1 else 0) ≤ (if xor a b then 1 else 0) + (if xor b c then 1 else 0) := by
  cases a <;> cases b <;> cases c <;> decide

theorem xorVec_self {n : Nat} (x : Vec n) : xorVec x x = zeroVec n := by
  induction x with
  | nil => rfl
  | cons b xs ih =>
    simp [xorVec, zeroVec, ih]

theorem xorVec_comm {n : Nat} (x y : Vec n) : xorVec x y = xorVec y x := by
  induction x with
  | nil => cases y; rfl
  | cons a xs ih =>
    cases y with
    | cons b ys =>
      simp [xorVec, bool_xor_comm, ih]

theorem xorVec_assoc {n : Nat} (x y z : Vec n) :
    xorVec (xorVec x y) z = xorVec x (xorVec y z) := by
  induction x with
  | nil => cases y; cases z; rfl
  | cons a xs ih =>
    cases y with
    | cons b ys =>
      cases z with
      | cons c zs =>
        simp [xorVec, ih]

theorem xorVec_cancel_left {n : Nat} (c x : Vec n) : xorVec c (xorVec c x) = x := by
  induction c with
  | nil => cases x; rfl
  | cons b cs ih =>
    cases x with
    | cons a xs =>
      simp [xorVec, ih]

theorem weight_zeroVec (n : Nat) : weight (zeroVec n) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [zeroVec, weight, ih]

theorem dist_self {n : Nat} (x : Vec n) : dist x x = 0 := by
  unfold dist
  rw [xorVec_self, weight_zeroVec]

theorem dist_comm {n : Nat} (x y : Vec n) : dist x y = dist y x := by
  unfold dist
  rw [xorVec_comm]

theorem dist_triangle {n : Nat} (x y z : Vec n) :
    dist x z ≤ dist x y + dist y z := by
  induction x with
  | nil =>
    cases y; cases z
    decide
  | cons a xs ih =>
    cases y with
    | cons b ys =>
      cases z with
      | cons c zs =>
        simp only [dist, xorVec, weight]
        have hbit := bool_bit_triangle a b c
        have hrec := ih ys zs
        simp only [dist] at hrec
        omega

/-! ### Complete Hypercube Enumeration & Nodup Pigeonhole -/

/-- Enumerates all `2^n` vectors in `𝔽₂ n`. -/
def allVecs : (n : Nat) → List (Vec n)
  | 0 => [.nil]
  | n + 1 => (allVecs n).map (.cons false) ++ (allVecs n).map (.cons true)

theorem length_allVecs (n : Nat) : (allVecs n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [allVecs, ih, Nat.pow_succ]
    omega

theorem mem_allVecs {n : Nat} (x : Vec n) : x ∈ allVecs n := by
  induction x with
  | nil => simp [allVecs]
  | cons b xs ih =>
    cases b <;> simp [allVecs, ih]

/-- Elementary duplicate-free list predicate (`Init`-only). -/
inductive Nodup {α : Type} : List α → Prop where
  | nil : Nodup []
  | cons {x : α} {xs : List α} : x ∉ xs → Nodup xs → Nodup (x :: xs)

private theorem nodup_map_of_inj {α β : Type} (f : α → β)
    (hinj : ∀ a₁ a₂, f a₁ = f a₂ → a₁ = a₂) :
    {xs : List α} → Nodup xs → Nodup (xs.map f)
  | [], .nil => .nil
  | x :: xs, .cons hnot hnd => by
    refine .cons ?_ (nodup_map_of_inj f hinj hnd)
    intro hmem
    rw [List.mem_map] at hmem
    obtain ⟨y, hy, hfy⟩ := hmem
    have hxy := hinj y x hfy
    subst hxy
    exact hnot hy

private theorem nodup_append {α : Type} :
    {xs ys : List α} → Nodup xs → Nodup ys → (∀ z, z ∈ xs → z ∉ ys) → Nodup (xs ++ ys)
  | [], _, .nil, hy, _ => hy
  | x :: xs, ys, .cons hx hnd, hy, hdisj => by
    refine .cons ?_ (nodup_append hnd hy (fun z hz => hdisj z (List.mem_cons_of_mem x hz)))
    intro hmem
    cases List.mem_append.mp hmem with
    | inl h1 => exact hx h1
    | inr h2 => exact hdisj x (List.mem_cons_self ..) h2

theorem nodup_allVecs (n : Nat) : Nodup (allVecs n) := by
  induction n with
  | zero =>
    exact .cons (by simp) .nil
  | succ n ih =>
    simp only [allVecs]
    refine nodup_append
      (nodup_map_of_inj (Vec.cons false) (fun a b h => by injection h) ih)
      (nodup_map_of_inj (Vec.cons true) (fun a b h => by injection h) ih)
      ?_
    intro z hz1 hz2
    rw [List.mem_map] at hz1 hz2
    obtain ⟨u, _, hu⟩ := hz1
    obtain ⟨v, _, hv⟩ := hz2
    rw [← hu] at hv
    nomatch hv

private def eraseFirst {α : Type} [DecidableEq α] (a : α) : List α → List α
  | [] => []
  | x :: xs => if x = a then xs else x :: eraseFirst a xs

private theorem length_eraseFirst_of_mem {α : Type} [DecidableEq α] (a : α) :
    {ys : List α} → a ∈ ys → (eraseFirst a ys).length + 1 = ys.length
  | [], h => by cases h
  | x :: xs, h => by
    unfold eraseFirst
    by_cases hxa : x = a
    · simp [hxa]
    · simp only [hxa, ↓reduceIte, List.length_cons]
      cases List.mem_cons.mp h with
      | inl heq => exact absurd heq.symm hxa
      | inr hmem =>
        have ih := length_eraseFirst_of_mem a hmem
        omega

private theorem mem_eraseFirst_of_ne {α : Type} [DecidableEq α] {a z : α} (hne : z ≠ a) :
    {ys : List α} → z ∈ ys → z ∈ eraseFirst a ys
  | [], h => h
  | x :: xs, h => by
    unfold eraseFirst
    by_cases hxa : x = a
    · subst hxa
      simp only [↓reduceIte]
      cases List.mem_cons.mp h with
      | inl heq => exact absurd heq hne
      | inr hmem => exact hmem
    · simp only [hxa, ↓reduceIte]
      cases List.mem_cons.mp h with
      | inl heq => subst heq; exact List.mem_cons_self ..
      | inr hmem => exact List.mem_cons_of_mem x (mem_eraseFirst_of_ne hne hmem)

/-- Constructive Pigeonhole Principle: a duplicate-free sublist of `ys` has length `≤ ys.length`. -/
theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    {xs ys : List α} → Nodup xs → (∀ z, z ∈ xs → z ∈ ys) → xs.length ≤ ys.length
  | [], _, .nil, _ => Nat.zero_le _
  | x :: xs, ys, .cons hnot hnd, hsub => by
    have hx : x ∈ ys := hsub x (List.mem_cons_self ..)
    have hlen := length_eraseFirst_of_mem x hx
    have hsub' : ∀ z, z ∈ xs → z ∈ eraseFirst x ys := by
      intro z hz
      have hne : z ≠ x := fun heq => by subst heq; exact hnot hz
      exact mem_eraseFirst_of_ne hne (hsub z (List.mem_cons_of_mem x hz))
    have ih := nodup_length_le_of_subset hnd hsub'
    simp only [List.length_cons]
    omega

/-! ### Covering Codes, Hamming Balls, and Sphere-Covering Lower Bound -/

/-- List of all vectors in the radius-`r` Hamming ball `B(0, r)` in `𝔽₂ n`. -/
def ballVecs (n r : Nat) : List (Vec n) :=
  (allVecs n).filter (fun v => decide (weight v ≤ r))

theorem mem_ballVecs_iff {n r : Nat} (v : Vec n) :
    v ∈ ballVecs n r ↔ weight v ≤ r := by
  simp [ballVecs, mem_allVecs]

/-- Propositional covering-code property `C + B(0, r) = 𝔽₂ n`. -/
def IsCovering {n : Nat} (r : Nat) (C : List (Vec n)) : Prop :=
  ∀ x : Vec n, ∃ c, c ∈ C ∧ dist x c ≤ r

/-- Computable boolean decision procedure for `IsCovering r C`. -/
def isCoveringBool {n : Nat} (r : Nat) (C : List (Vec n)) : Bool :=
  (allVecs n).all (fun x => C.any (fun c => decide (dist x c ≤ r)))

theorem isCovering_iff_bool {n : Nat} (r : Nat) (C : List (Vec n)) :
    isCoveringBool r C = true ↔ IsCovering r C := by
  unfold isCoveringBool IsCovering
  simp only [List.all_eq_true, List.any_eq_true, decide_eq_true_eq]
  constructor
  · intro h x
    exact h x (mem_allVecs x)
  · intro h x _
    exact h x

private theorem length_flatMap_const {α β : Type} (k : Nat) :
    (xs : List α) → (f : α → List β) → (∀ x, x ∈ xs → (f x).length = k) →
    (xs.flatMap f).length = xs.length * k
  | [], _, _ => by simp
  | x :: xs, f, h => by
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have hx := h x (List.mem_cons_self ..)
    have hxs := length_flatMap_const k xs f (fun y hy => h y (List.mem_cons_of_mem x hy))
    rw [hx, hxs, Nat.succ_mul, Nat.add_comm]

/-- Sphere-Covering Lower Bound: any radius-`r` covering code `C ⊆ 𝔽₂ n` satisfies
    `2 ^ n ≤ |C| * |B(n, r)|`. -/
theorem sphere_covering_lower_bound {n r : Nat} (C : List (Vec n)) (hcov : IsCovering r C) :
    2 ^ n ≤ C.length * (ballVecs n r).length := by
  let coverList := C.flatMap (fun c => (ballVecs n r).map (xorVec c))
  have hsub : ∀ x : Vec n, x ∈ allVecs n → x ∈ coverList := by
    intro x _
    obtain ⟨c, hc, hdist⟩ := hcov x
    rw [List.mem_flatMap]
    refine ⟨c, hc, ?_⟩
    rw [List.mem_map]
    refine ⟨xorVec c x, ?_, xorVec_cancel_left c x⟩
    rw [mem_ballVecs_iff]
    unfold dist at hdist
    rw [xorVec_comm]
    exact hdist
  have hle := nodup_length_le_of_subset (nodup_allVecs n) hsub
  have hflat : coverList.length = C.length * (ballVecs n r).length := by
    refine length_flatMap_const (ballVecs n r).length C
      (fun c => (ballVecs n r).map (xorVec c)) ?_
    intro c _
    exact List.length_map _
  rw [length_allVecs, hflat] at hle
  exact hle

/-! ### Direct-Sum Covering Construction & Submultiplicative Density Law -/

/-- Direct sum `C₁ ⊕ C₂ ⊆ 𝔽₂ (n + m)` of covering codes `C₁ ⊆ 𝔽₂ m` and `C₂ ⊆ 𝔽₂ n`. -/
def directSum {n m : Nat} (C₁ : List (Vec m)) (C₂ : List (Vec n)) : List (Vec (n + m)) :=
  C₁.flatMap (fun c₁ => C₂.map (fun c₂ => catVec c₁ c₂))

theorem length_directSum {n m : Nat} (C₁ : List (Vec m)) (C₂ : List (Vec n)) :
    (directSum C₁ C₂).length = C₁.length * C₂.length := by
  unfold directSum
  refine length_flatMap_const C₂.length C₁ (fun c₁ => C₂.map (fun c₂ => catVec c₁ c₂)) ?_
  intro _ _
  exact List.length_map _

theorem mem_directSum {n m : Nat} {C₁ : List (Vec m)} {C₂ : List (Vec n)}
    {c₁ : Vec m} {c₂ : Vec n} (h₁ : c₁ ∈ C₁) (h₂ : c₂ ∈ C₂) :
    catVec c₁ c₂ ∈ directSum C₁ C₂ := by
  unfold directSum
  rw [List.mem_flatMap]
  refine ⟨c₁, h₁, ?_⟩
  rw [List.mem_map]
  exact ⟨c₂, h₂, rfl⟩

/-- Direct-Sum Covering Theorem: `C₁` covers `(𝔽₂ m, r₁)` and `C₂` covers `(𝔽₂ n, r₂)`
    implies `C₁ ⊕ C₂` covers `(𝔽₂ (n + m), r₁ + r₂)`. -/
theorem directSum_isCovering {n m r₁ r₂ : Nat}
    {C₁ : List (Vec m)} {C₂ : List (Vec n)}
    (h₁ : IsCovering r₁ C₁) (h₂ : IsCovering r₂ C₂) :
    IsCovering (r₁ + r₂) (directSum C₁ C₂) := by
  intro z
  obtain ⟨c₁, hc₁, hd₁⟩ := h₁ (leftCat m z)
  obtain ⟨c₂, hc₂, hd₂⟩ := h₂ (rightCat m z)
  refine ⟨catVec c₁ c₂, mem_directSum hc₁ hc₂, ?_⟩
  have hz : z = catVec (leftCat m z) (rightCat m z) := (catVec_left_right z).symm
  rw [hz, dist_catVec]
  omega

/-- Iterated `k`-fold direct sum `C^{⊕ k} ⊆ 𝔽₂ (n * k)` (algebraic core of `f(r) ≤ r^r / r!`). -/
def iterDirectSum {n : Nat} : (k : Nat) → List (Vec n) → List (Vec (n * k))
  | 0, _ => [.nil]
  | k + 1, C => directSum C (iterDirectSum k C)

theorem length_iterDirectSum {n : Nat} (k : Nat) (C : List (Vec n)) :
    (iterDirectSum k C).length = C.length ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold iterDirectSum
    rw [length_directSum, ih, Nat.pow_succ, Nat.mul_comm]

theorem iterDirectSum_isCovering {n r : Nat} (k : Nat) {C : List (Vec n)}
    (hC : IsCovering r C) : IsCovering (r * k) (iterDirectSum k C) := by
  induction k with
  | zero =>
    intro x
    cases x
    exact ⟨.nil, List.mem_cons_self .., Nat.zero_le _⟩
  | succ k ih =>
    unfold iterDirectSum
    have hr : r * (k + 1) = r + r * k := by rw [Nat.mul_succ, Nat.add_comm]
    rw [hr]
    exact directSum_isCovering hC ih

/-- Exact Cross-Multiplied Covering-Density Submultiplicativity Inequality:
    if `|C₁| * V₁ * B₁ ≤ A₁ * 2^m` and `|C₂| * V₂ * B₂ ≤ A₂ * 2^n`, then for any combined
    ball volume `V₁₂`, `|C₁ ⊕ C₂| * V₁₂ * ((V₁ * B₁) * (V₂ * B₂)) ≤ (A₁ * A₂ * V₁₂) * 2^(n + m)`. -/
theorem directSum_density_submultiplicative {n m : Nat}
    (C₁ : List (Vec m)) (C₂ : List (Vec n))
    (V₁ V₂ V₁₂ A₁ B₁ A₂ B₂ : Nat)
    (hd₁ : C₁.length * V₁ * B₁ ≤ A₁ * (2 ^ m))
    (hd₂ : C₂.length * V₂ * B₂ ≤ A₂ * (2 ^ n)) :
    (directSum C₁ C₂).length * V₁₂ * ((V₁ * B₁) * (V₂ * B₂)) ≤
      (A₁ * A₂ * V₁₂) * (2 ^ (n + m)) := by
  rw [length_directSum, Nat.pow_add]
  have hmul : (C₁.length * V₁ * B₁) * (C₂.length * V₂ * B₂) ≤
      (A₁ * 2 ^ m) * (A₂ * 2 ^ n) := Nat.mul_le_mul hd₁ hd₂
  have hscaled : ((C₁.length * V₁ * B₁) * (C₂.length * V₂ * B₂)) * V₁₂ ≤
      ((A₁ * 2 ^ m) * (A₂ * 2 ^ n)) * V₁₂ := Nat.mul_le_mul_right V₁₂ hmul
  have lhs_eq :
      (C₁.length * C₂.length) * V₁₂ * ((V₁ * B₁) * (V₂ * B₂)) =
        ((C₁.length * V₁ * B₁) * (C₂.length * V₂ * B₂)) * V₁₂ := by
    simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  have rhs_eq :
      (A₁ * A₂ * V₁₂) * (2 ^ n * 2 ^ m) =
        ((A₁ * 2 ^ m) * (A₂ * 2 ^ n)) * V₁₂ := by
    simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  rw [lhs_eq, rhs_eq]
  exact hscaled

/-! ### Kernel-Certified Small-(n, r) Optimal Witnesses & Negative Control (`decide` Only) -/

/-- Helper constructor converting a bitmask `m` into `Vec n`. -/
def ofMask : (n : Nat) → Nat → Vec n
  | 0, _ => .nil
  | n + 1, m => .cons (m % 2 == 1) (ofMask n (m / 2))

/-- Perfect `[3, 1, 3]_2 1` binary Hamming/repetition code: `K(3, 1) = 2`, density `2 * 4 / 8 = 1`. -/
def hamming3 : List (Vec 3) :=
  [0b000, 0b111].map (ofMask 3)

theorem hamming3_isCovering : IsCovering 1 hamming3 :=
  (isCovering_iff_bool 1 hamming3).mp (by decide)

theorem hamming3_optimal (C : List (Vec 3)) (hC : IsCovering 1 C) : 2 ≤ C.length := by
  have h := sphere_covering_lower_bound C hC
  have hb : (ballVecs 3 1).length = 4 := by decide
  rw [hb] at h
  omega

/-- Nearly-perfect `(4, 4)_1` covering code (`NP1CC`): `K(4, 1) = 4`, meeting van Wee's bound. -/
def npcc4 : List (Vec 4) :=
  [0b0000, 0b0111, 0b1000, 0b1111].map (ofMask 4)

theorem npcc4_isCovering : IsCovering 1 npcc4 :=
  (isCovering_iff_bool 1 npcc4).mp (by decide)

/-- Optimal `(5, 7)_1` binary covering code (`K(5, 1) = 7 > 6 = ceil(32 / 6)`). -/
def opt5_1 : List (Vec 5) :=
  [0, 1, 2, 15, 23, 27, 28].map (ofMask 5)

theorem opt5_1_isCovering : IsCovering 1 opt5_1 :=
  (isCovering_iff_bool 1 opt5_1).mp (by decide)

/-- Perfect-density `(5, 2)_2` binary covering code: `K(5, 2) = 2`, density `2 * 16 / 32 = 1`. -/
def opt5_2 : List (Vec 5) :=
  [0b00000, 0b11111].map (ofMask 5)

theorem opt5_2_isCovering : IsCovering 2 opt5_2 :=
  (isCovering_iff_bool 2 opt5_2).mp (by decide)

theorem opt5_2_optimal (C : List (Vec 5)) (hC : IsCovering 2 C) : 2 ≤ C.length := by
  have h := sphere_covering_lower_bound C hC
  have hb : (ballVecs 5 2).length = 16 := by decide
  rw [hb] at h
  omega

/-- van-Wee-tight `(6, 4)_2` binary covering code (`K(6, 2) = 4 > K_sphere(6, 2) = 3`). -/
def vw6_2 : List (Vec 6) :=
  [0b000000, 0b000111, 0b111000, 0b111111].map (ofMask 6)

theorem vw6_2_isCovering : IsCovering 2 vw6_2 :=
  (isCovering_iff_bool 2 vw6_2).mp (by decide)

/-- Perfect `[7, 4, 3]_2 1` binary Hamming code (`K(7, 1) = 16`, `|B(7, 1)| = 8`, density `1`). -/
def hamming7 : List (Vec 7) :=
  [0, 23, 43, 60, 77, 90, 102, 113, 127, 104, 84, 67, 50, 37, 25, 14].map (ofMask 7)

theorem hamming7_length : hamming7.length = 16 := by decide

theorem ball7_1_length : (ballVecs 7 1).length = 8 := by decide

theorem hamming7_isCovering : IsCovering 1 hamming7 :=
  (isCovering_iff_bool 1 hamming7).mp (by decide)

theorem hamming7_optimal (C : List (Vec 7)) (hC : IsCovering 1 C) : 16 ≤ C.length := by
  have h := sphere_covering_lower_bound C hC
  rw [ball7_1_length] at h
  omega

/-- Direct-sum radius-2 covering code `H_3 ⊕ H_3 ⊆ 𝔽₂ 14` of size `256` proved without enumerating `2^14`. -/
theorem hamming7_pair_isCovering : IsCovering 2 (directSum hamming7 hamming7) :=
  directSum_isCovering hamming7_isCovering hamming7_isCovering

/-- Negative Control: removing one codeword from the `[7, 4, 3]_2 1` Hamming code destroys covering. -/
theorem hamming7_drop1_not_covering : ¬ IsCovering 1 (hamming7.drop 1) := by
  intro hcov
  have hb : isCoveringBool 1 (hamming7.drop 1) = true :=
    (isCovering_iff_bool 1 (hamming7.drop 1)).mpr hcov
  have hfalse : isCoveringBool 1 (hamming7.drop 1) = false := by decide
  rw [hb] at hfalse
  cases hfalse

end Green40CoveringCore
