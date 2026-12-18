/-
Copyright 2026 Formal Conjectures Audit Suite.
Zero-Mathlib (`Init`-only) Lean 4 formalization of the verifiable algebraic core
and negative controls for `Green31.green_31.variants.abelian`.

Rules enforced:
- `Init`-only (zero external imports).
- 0 `sorry`, 0 `admit`, 0 `axiom`, 0 `native_decide`, 0 macros/metaprogramming.
-/

namespace Green31AbelianCore

/-- Minimal `Init`-only additive commutative group interface. -/
structure AbelianGroup (G : Type u) where
  add : G → G → G
  zero : G
  neg : G → G
  add_assoc : ∀ a b c : G, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : G, add a b = add b a
  zero_add : ∀ a : G, add zero a = a
  neg_add_cancel : ∀ a : G, add (neg a) a = zero

namespace AbelianGroup

theorem add_zero (grp : AbelianGroup G) (a : G) : grp.add a grp.zero = a := by
  rw [grp.add_comm, grp.zero_add]

theorem add_neg_cancel (grp : AbelianGroup G) (a : G) : grp.add a (grp.neg a) = grp.zero := by
  rw [grp.add_comm, grp.neg_add_cancel]

theorem add_left_cancel (grp : AbelianGroup G) {a b c : G}
    (h : grp.add a b = grp.add a c) : b = c := by
  have h1 : grp.add (grp.neg a) (grp.add a b) = grp.add (grp.neg a) (grp.add a c) :=
    congrArg (grp.add (grp.neg a)) h
  rw [← grp.add_assoc, ← grp.add_assoc, grp.neg_add_cancel, grp.zero_add, grp.zero_add] at h1
  exact h1

theorem add_right_cancel (grp : AbelianGroup G) {a b c : G}
    (h : grp.add b a = grp.add c a) : b = c := by
  apply grp.add_left_cancel (a := a)
  rw [grp.add_comm a b, grp.add_comm a c]
  exact h

theorem eq_of_char2_add_eq_zero (grp : AbelianGroup G)
    (h2 : ∀ x : G, grp.add x x = grp.zero) {a b : G}
    (h : grp.add a b = grp.zero) : a = b := by
  apply grp.add_left_cancel (a := a)
  rw [h, h2 a]

end AbelianGroup

/-- Direct product of two additive commutative groups. -/
def prodAbelianGroup (g1 : AbelianGroup G1) (g2 : AbelianGroup G2) : AbelianGroup (G1 × G2) where
  add p q := (g1.add p.1 q.1, g2.add p.2 q.2)
  zero := (g1.zero, g2.zero)
  neg p := (g1.neg p.1, g2.neg p.2)
  add_assoc a b c := Prod.ext (g1.add_assoc a.1 b.1 c.1) (g2.add_assoc a.2 b.2 c.2)
  add_comm a b := Prod.ext (g1.add_comm a.1 b.1) (g2.add_comm a.2 b.2)
  zero_add a := Prod.ext (g1.zero_add a.1) (g2.zero_add a.2)
  neg_add_cancel a := Prod.ext (g1.neg_add_cancel a.1) (g2.neg_add_cancel a.2)

/-- Babai-Sos Sidon set of the first kind, matching `Green31.IsGroupSidon` verbatim. -/
def IsGroupSidon (grp : AbelianGroup G) (S : G → Prop) : Prop :=
  ∀ ⦃a b c d : G⦄, S a → S b → S c → S d → grp.add a b = grp.add c d →
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) ∨ (a = b ∧ c = d)

/-- Exact integer-squared form of `0.01 * sqrt(|G|) <= |S|`: `|G| <= 10000 * |S|^2`. -/
def GreenBoundNat (cardG cardS : Nat) : Prop :=
  cardG ≤ 10000 * (cardS * cardS)

/-!
## Part (a): Singleton `IsGroupSidon` Closing All `|G| <= 10000` + Off-By-One Control
-/

theorem isGroupSidon_singleton (grp : AbelianGroup G) (g : G) :
    IsGroupSidon grp (fun x => x = g) := by
  intro a b c d ha hb hc hd _
  subst ha; subst hb; subst hc; subst hd
  exact Or.inl ⟨rfl, rfl⟩

theorem singleton_closes_le_10000 (grp : AbelianGroup G) (cardG : Nat) (hle : cardG ≤ 10000) :
    ∃ S : List G, S.Nodup ∧ S.length = 1 ∧
      IsGroupSidon grp (fun x => x ∈ S) ∧ GreenBoundNat cardG S.length := by
  refine ⟨[grp.zero], ?_, rfl, ?_, ?_⟩
  · exact List.Pairwise.cons (fun _ h => nomatch h) List.Pairwise.nil
  · intro a b c d ha hb hc hd _
    have ha0 : a = grp.zero := by
      cases ha with
      | head => rfl
      | tail _ h => nomatch h
    have hb0 : b = grp.zero := by
      cases hb with
      | head => rfl
      | tail _ h => nomatch h
    have hc0 : c = grp.zero := by
      cases hc with
      | head => rfl
      | tail _ h => nomatch h
    have hd0 : d = grp.zero := by
      cases hd with
      | head => rfl
      | tail _ h => nomatch h
    exact Or.inl ⟨ha0.trans hc0.symm, hb0.trans hd0.symm⟩
  · unfold GreenBoundNat
    simpa using hle

/-- Negative control NC-6: singleton `|S| = 1` fails `10000 * |S|^2 >= |G|` at `|G| = 10001`. -/
theorem singleton_fails_10001 : ¬ GreenBoundNat 10001 1 := by
  unfold GreenBoundNat
  decide

/-!
## Part (b): Characteristic-2 `4`-Distinct-Sum Characterization & Product Rectangle Control
-/

def PairwiseDistinct4 {G : Type u} (a b c d : G) : Prop :=
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d

theorem char2_add_eq_iff_sum4_zero (grp : AbelianGroup G)
    (h2 : ∀ x : G, grp.add x x = grp.zero) (a b c d : G) :
    grp.add a b = grp.add c d ↔ grp.add (grp.add a b) (grp.add c d) = grp.zero := by
  constructor
  · intro h
    rw [h, h2 (grp.add c d)]
  · intro h
    apply grp.add_right_cancel (a := grp.add c d)
    rw [h, h2 (grp.add c d)]

/-- Full iff characterization in exponent-2 abelian groups:
`S` is `IsGroupSidon` iff no 4 pairwise distinct elements of `S` sum to `0`. -/
theorem char2_isGroupSidon_iff_no_four_distinct_zero_sum (grp : AbelianGroup G)
    (h2 : ∀ x : G, grp.add x x = grp.zero) (S : G → Prop) :
    IsGroupSidon grp S ↔
      ¬ ∃ a b c d : G, S a ∧ S b ∧ S c ∧ S d ∧
        PairwiseDistinct4 a b c d ∧ grp.add (grp.add a b) (grp.add c d) = grp.zero := by
  constructor
  · intro hSidon ⟨a, b, c, d, ha, hb, hc, hd, hdist, hzero⟩
    have heq : grp.add a b = grp.add c d :=
      (char2_add_eq_iff_sum4_zero grp h2 a b c d).mpr hzero
    rcases hSidon ha hb hc hd heq with ⟨hac, _⟩ | ⟨had, _⟩ | ⟨hab, _⟩
    · exact hdist.2.1 hac
    · exact hdist.2.2.1 had
    · exact hdist.1 hab
  · intro hNo4 a b c d ha hb hc hd heq
    by_cases hab : a = b
    · subst hab
      rw [h2 a] at heq
      have hcd : c = d := grp.eq_of_char2_add_eq_zero h2 heq.symm
      exact Or.inr (Or.inr ⟨rfl, hcd⟩)
    · by_cases hac : a = c
      · subst hac
        have hbd : b = d := grp.add_left_cancel heq
        exact Or.inl ⟨rfl, hbd⟩
      · by_cases had : a = d
        · subst had
          rw [grp.add_comm c a] at heq
          have hbc : b = c := grp.add_left_cancel heq
          exact Or.inr (Or.inl ⟨rfl, hbc⟩)
        · by_cases hbc : b = c
          · subst hbc
            rw [grp.add_comm a b] at heq
            have had' : a = d := grp.add_left_cancel heq
            exact Or.inr (Or.inl ⟨had', rfl⟩)
          · by_cases hbd : b = d
            · subst hbd
              have hac' : a = c := grp.add_right_cancel heq
              exact Or.inl ⟨hac', rfl⟩
            · by_cases hcd : c = d
              · subst hcd
                rw [h2 c] at heq
                have hab' : a = b := grp.eq_of_char2_add_eq_zero h2 heq
                exact False.elim (hab hab')
              · exfalso
                apply hNo4
                refine ⟨a, b, c, d, ha, hb, hc, hd, ⟨hab, hac, had, hbc, hbd, hcd⟩, ?_⟩
                exact (char2_add_eq_iff_sum4_zero grp h2 a b c d).mp heq

/-- Negative control NC-3: Naive Cartesian product `S1 × S2` is NEVER `IsGroupSidon`
whenever `|S1| >= 2` and `|S2| >= 2` (mixed-swap rectangle `(a1,b1)+(a2,b2) = (a1,b2)+(a2,b1)`). -/
theorem not_isGroupSidon_prod_of_two_distinct
    (g1 : AbelianGroup G1) (g2 : AbelianGroup G2)
    {S1 : G1 → Prop} {S2 : G2 → Prop}
    {a1 a2 : G1} {b1 b2 : G2}
    (ha1 : S1 a1) (ha2 : S1 a2) (hab : a1 ≠ a2)
    (hb1 : S2 b1) (hb2 : S2 b2) (hbb : b1 ≠ b2) :
    ¬ IsGroupSidon (prodAbelianGroup g1 g2) (fun p => S1 p.1 ∧ S2 p.2) := by
  intro hSidon
  have hsum :
      (prodAbelianGroup g1 g2).add (a1, b1) (a2, b2) =
      (prodAbelianGroup g1 g2).add (a1, b2) (a2, b1) := by
    show (g1.add a1 a2, g2.add b1 b2) = (g1.add a1 a2, g2.add b2 b1)
    rw [g2.add_comm b1 b2]
  have hmem11 : S1 a1 ∧ S2 b1 := ⟨ha1, hb1⟩
  have hmem22 : S1 a2 ∧ S2 b2 := ⟨ha2, hb2⟩
  have hmem12 : S1 a1 ∧ S2 b2 := ⟨ha1, hb2⟩
  have hmem21 : S1 a2 ∧ S2 b1 := ⟨ha2, hb1⟩
  rcases hSidon hmem11 hmem22 hmem12 hmem21 hsum with ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨h3, _⟩
  · exact hbb (congrArg Prod.snd h1)
  · exact hab (congrArg Prod.fst h2)
  · exact hab (congrArg Prod.fst h3)

/-!
## Part (c): Characteristic-2 Fields, Universal Cubic BCH `{(x, x^3)}`, Frobenius Failure,
and Explicit `GF(2)`, `GF(4)`, `GF(8)` Bitvector Certifications
-/

structure Char2Field (F : Type u) where
  add : F → F → F
  zero : F
  mul : F → F → F
  one : F
  inv : F → F
  add_assoc : ∀ a b c : F, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : F, add a b = add b a
  zero_add : ∀ a : F, add zero a = a
  add_self : ∀ a : F, add a a = zero
  mul_assoc : ∀ a b c : F, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : F, mul a b = mul b a
  one_mul : ∀ a : F, mul one a = a
  left_distrib : ∀ a b c : F, mul a (add b c) = add (mul a b) (mul a c)
  zero_ne_one : zero ≠ one
  mul_inv_cancel : ∀ a : F, a ≠ zero → mul a (inv a) = one

namespace Char2Field

def toAbelianGroup (f : Char2Field F) : AbelianGroup F where
  add := f.add
  zero := f.zero
  neg x := x
  add_assoc := f.add_assoc
  add_comm := f.add_comm
  zero_add := f.zero_add
  neg_add_cancel := f.add_self

def pairGroup (f : Char2Field F) : AbelianGroup (F × F) :=
  prodAbelianGroup f.toAbelianGroup f.toAbelianGroup

def sq (f : Char2Field F) (x : F) : F := f.mul x x

def cube (f : Char2Field F) (x : F) : F := f.mul (f.mul x x) x

theorem add_zero (f : Char2Field F) (a : F) : f.add a f.zero = a :=
  f.toAbelianGroup.add_zero a

theorem mul_one (f : Char2Field F) (a : F) : f.mul a f.one = a := by
  rw [f.mul_comm, f.one_mul]

theorem right_distrib (f : Char2Field F) (a b c : F) :
    f.mul (f.add a b) c = f.add (f.mul a c) (f.mul b c) := by
  rw [f.mul_comm (f.add a b) c, f.left_distrib, f.mul_comm c a, f.mul_comm c b]

theorem mul_zero (f : Char2Field F) (a : F) : f.mul a f.zero = f.zero := by
  have h : f.add (f.mul a f.zero) (f.mul a f.zero) = f.add (f.mul a f.zero) f.zero := by
    rw [← f.left_distrib, f.add_zero, f.add_zero]
  exact f.toAbelianGroup.add_left_cancel h

theorem zero_mul (f : Char2Field F) (a : F) : f.mul f.zero a = f.zero := by
  rw [f.mul_comm, f.mul_zero]

theorem mul_right_cancel_nonzero (f : Char2Field F) {a b s : F}
    (hs : s ≠ f.zero) (h : f.mul a s = f.mul b s) : a = b := by
  have h1 : f.mul (f.mul a s) (f.inv s) = f.mul (f.mul b s) (f.inv s) :=
    congrArg (fun t => f.mul t (f.inv s)) h
  rw [f.mul_assoc, f.mul_assoc, f.mul_inv_cancel s hs, f.mul_one, f.mul_one] at h1
  exact h1

theorem mul_eq_zero (f : Char2Field F) {a b : F} (h : f.mul a b = f.zero) :
    a = f.zero ∨ b = f.zero := by
  by_cases hb : b = f.zero
  · exact Or.inr hb
  · left
    apply f.mul_right_cancel_nonzero hb
    rw [h, f.zero_mul]

/-- Frobenius linearity `(a + b)^2 = a^2 + b^2` in characteristic 2. -/
theorem sq_add (f : Char2Field F) (a b : F) :
    f.sq (f.add a b) = f.add (f.sq a) (f.sq b) := by
  unfold sq
  rw [f.left_distrib, f.right_distrib, f.right_distrib, f.mul_comm b a]
  rw [f.add_assoc (f.mul a a), ← f.add_assoc (f.mul a b) (f.mul a b), f.add_self (f.mul a b), f.zero_add]

/-- Four-term additive middle swap `(x + u) + (v + y) = (x + y) + (u + v)`. -/
theorem add_four_swap (f : Char2Field F) (x u v y : F) :
    f.add (f.add x u) (f.add v y) = f.add (f.add x y) (f.add u v) := by
  rw [f.add_assoc x u (f.add v y)]
  rw [f.add_comm v y]
  rw [← f.add_assoc u y v]
  rw [f.add_comm u y]
  rw [f.add_assoc y u v]
  rw [← f.add_assoc x y (f.add u v)]

/-- Binomial cube identity in characteristic 2: `(a + b)^3 = (a^3 + b^3) + (a * b) * (a + b)`. -/
theorem cube_add (f : Char2Field F) (a b : F) :
    f.cube (f.add a b) =
      f.add (f.add (f.cube a) (f.cube b)) (f.mul (f.mul a b) (f.add a b)) := by
  have hsq : f.mul (f.add a b) (f.add a b) = f.add (f.mul a a) (f.mul b b) := f.sq_add a b
  unfold cube
  rw [hsq, f.right_distrib, f.left_distrib (f.mul a a), f.left_distrib (f.mul b b)]
  have hmid1 : f.mul (f.mul a a) b = f.mul (f.mul a b) a :=
    calc f.mul (f.mul a a) b = f.mul a (f.mul a b) := f.mul_assoc a a b
      _ = f.mul (f.mul a b) a := f.mul_comm a (f.mul a b)
  have hmid2 : f.mul (f.mul b b) a = f.mul (f.mul a b) b :=
    calc f.mul (f.mul b b) a = f.mul a (f.mul b b) := f.mul_comm (f.mul b b) a
      _ = f.mul (f.mul a b) b := (f.mul_assoc a b b).symm
  rw [hmid1, hmid2]
  rw [f.add_four_swap (f.mul (f.mul a a) a) (f.mul (f.mul a b) a)
        (f.mul (f.mul a b) b) (f.mul (f.mul b b) b)]
  rw [← f.left_distrib (f.mul a b) a b]

/-- Vieta root recovery in characteristic 2:
`a + b = c + d` and `a * b = c * d` imply `(a = c ∧ b = d) ∨ (a = d ∧ b = c)`. -/
theorem sum_prod_recover (f : Char2Field F) {a b c d : F}
    (hsum : f.add a b = f.add c d) (hprod : f.mul a b = f.mul c d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have hfac : f.mul (f.add a c) (f.add a d) = f.zero := by
    rw [f.left_distrib (f.add a c) a d, f.right_distrib a c a, f.right_distrib a c d]
    have hcd : f.mul c d = f.mul a b := hprod.symm
    rw [hcd]
    have h1 : f.add (f.mul c a) (f.mul a d) = f.add (f.mul a c) (f.mul a d) := by
      rw [f.mul_comm c a]
    rw [f.add_assoc (f.mul a a) (f.mul c a) (f.add (f.mul a d) (f.mul a b))]
    rw [← f.add_assoc (f.mul c a) (f.mul a d) (f.mul a b)]
    rw [h1, ← f.left_distrib a c d, ← hsum]
    rw [← f.left_distrib a (f.add a b) b]
    rw [f.add_assoc a b b, f.add_self b, f.add_zero a]
    exact f.add_self (f.mul a a)
  rcases f.mul_eq_zero hfac with hac0 | had0
  · have hac : a = c := f.toAbelianGroup.eq_of_char2_add_eq_zero f.add_self hac0
    subst hac
    have hbd : b = d := f.toAbelianGroup.add_left_cancel hsum
    exact Or.inl ⟨rfl, hbd⟩
  · have had : a = d := f.toAbelianGroup.eq_of_char2_add_eq_zero f.add_self had0
    subst had
    rw [f.add_comm c a] at hsum
    have hbc : b = c := f.toAbelianGroup.add_left_cancel hsum
    exact Or.inr ⟨rfl, hbc⟩

/-- Graph map `x ↦ (x, x^3)` is always injective for every `Char2Field F` (even when `x ↦ x^3` is not). -/
theorem cubic_graph_injective (f : Char2Field F) :
    ∀ x y : F, (x, f.cube x) = (y, f.cube y) → x = y := by
  intro x y h
  exact congrArg Prod.fst h

/-- Universal Cubic BCH Theorem: For EVERY characteristic-2 field `F`,
`S = {(x, x^3) : x ∈ F} ⊆ F × F` is `IsGroupSidon`. -/
theorem isGroupSidon_cubic_graph (f : Char2Field F) :
    IsGroupSidon f.pairGroup (fun p : F × F => p.2 = f.cube p.1) := by
  intro p1 p2 p3 p4 hp1 hp2 hp3 hp4 hsum
  rcases p1 with ⟨a, a3⟩
  rcases p2 with ⟨b, b3⟩
  rcases p3 with ⟨c, c3⟩
  rcases p4 with ⟨d, d3⟩
  dsimp at hp1 hp2 hp3 hp4
  subst hp1; subst hp2; subst hp3; subst hp4
  have hs1 : f.add a b = f.add c d := congrArg Prod.fst hsum
  have hs3 : f.add (f.cube a) (f.cube b) = f.add (f.cube c) (f.cube d) := congrArg Prod.snd hsum
  by_cases hzero : f.add a b = f.zero
  · have hab : a = b := f.toAbelianGroup.eq_of_char2_add_eq_zero f.add_self hzero
    have hcd0 : f.add c d = f.zero := hs1.symm.trans hzero
    have hcd : c = d := f.toAbelianGroup.eq_of_char2_add_eq_zero f.add_self hcd0
    subst hab; subst hcd
    exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  · have hcube_eq : f.cube (f.add a b) = f.cube (f.add c d) := congrArg f.cube hs1
    rw [f.cube_add a b, f.cube_add c d, hs3, hs1] at hcube_eq
    have hmul_s : f.mul (f.mul a b) (f.add c d) = f.mul (f.mul c d) (f.add c d) :=
      f.toAbelianGroup.add_left_cancel hcube_eq
    have hcd_ne : f.add c d ≠ f.zero := by
      intro hcd0
      exact hzero (hs1.trans hcd0)
    have hprod : f.mul a b = f.mul c d := f.mul_right_cancel_nonzero hcd_ne hmul_s
    rcases f.sum_prod_recover hs1 hprod with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)

/-- Negative control NC-1 (Universal): For EVERY characteristic-2 field `F` containing
an element `alpha ∉ {0, 1}` (i.e. `|F| >= 4`, `k >= 2`), the Frobenius parabola
`{(x, x^2) : x ∈ F} ⊆ F × F` FAILS `IsGroupSidon`! -/
theorem not_isGroupSidon_frobenius_graph (f : Char2Field F)
    (alpha : F) (h0 : alpha ≠ f.zero) (h1 : alpha ≠ f.one) :
    ¬ IsGroupSidon f.pairGroup (fun p : F × F => p.2 = f.sq p.1) := by
  intro hSidon
  let p0 : F × F := (f.zero, f.sq f.zero)
  let p1 : F × F := (f.one, f.sq f.one)
  let pa : F × F := (alpha, f.sq alpha)
  let pb : F × F := (f.add f.one alpha, f.sq (f.add f.one alpha))
  have hsum1 : f.add f.zero (f.add f.one alpha) = f.add f.one alpha := f.zero_add _
  have hsum2 : f.add (f.sq f.zero) (f.sq (f.add f.one alpha)) = f.add (f.sq f.one) (f.sq alpha) := by
    have hz2 : f.sq f.zero = f.zero := f.mul_zero f.zero
    rw [hz2, f.zero_add, f.sq_add f.one alpha]
  have hp_eq : f.pairGroup.add p0 pb = f.pairGroup.add p1 pa :=
    Prod.ext hsum1 hsum2
  rcases hSidon (a := p0) (b := pb) (c := p1) (d := pa) rfl rfl rfl rfl hp_eq with
    ⟨hc, _⟩ | ⟨hd, _⟩ | ⟨hb, _⟩
  · exact f.zero_ne_one (congrArg Prod.fst hc)
  · exact h0 (congrArg Prod.fst hd).symm
  · have h1a_zero : f.add f.one alpha = f.zero := (congrArg Prod.fst hb).symm
    have ha_eq_1 : alpha = f.one :=
      (f.toAbelianGroup.eq_of_char2_add_eq_zero f.add_self h1a_zero).symm
    exact h1 ha_eq_1

end Char2Field

/-!
## Concrete Certified Bitvector Finite Fields `GF(2)` (`BitVec 1`), `GF(4)` (`BitVec 2`),
and `GF(8)` (`BitVec 3`)
-/

def gf2Field : Char2Field (BitVec 1) where
  add a b := a ^^^ b
  zero := 0#1
  mul a b := a &&& b
  one := 1#1
  inv x := x
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_self := by decide
  mul_assoc := by decide
  mul_comm := by decide
  one_mul := by decide
  left_distrib := by decide
  zero_ne_one := by decide
  mul_inv_cancel := by decide

/-- Bitvector multiplication in `GF(4) = F_2[x] / (x^2 + x + 1)` over `BitVec 2`. -/
def gf4Step (a : BitVec 2) : BitVec 2 :=
  if a.msb then (a <<< 1) ^^^ 3#2 else a <<< 1

def gf4Mul (a b : BitVec 2) : BitVec 2 :=
  let p0 := if b.getLsbD 0 then a else 0#2
  let p1 := if b.getLsbD 1 then gf4Step a else 0#2
  p0 ^^^ p1

def gf4Inv (x : BitVec 2) : BitVec 2 :=
  gf4Mul x x

def gf4Field : Char2Field (BitVec 2) where
  add a b := a ^^^ b
  zero := 0#2
  mul := gf4Mul
  one := 1#2
  inv := gf4Inv
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_self := by decide
  mul_assoc := by decide
  mul_comm := by decide
  one_mul := by decide
  left_distrib := by decide
  zero_ne_one := by decide
  mul_inv_cancel := by decide

/-- Bitvector multiplication in `GF(8) = F_2[x] / (x^3 + x + 1)` over `BitVec 3`. -/
def gf8Step (a : BitVec 3) : BitVec 3 :=
  if a.msb then (a <<< 1) ^^^ 3#3 else a <<< 1

def gf8Mul (a b : BitVec 3) : BitVec 3 :=
  let a1 := gf8Step a
  let a2 := gf8Step a1
  let p0 := if b.getLsbD 0 then a else 0#3
  let p1 := if b.getLsbD 1 then a1 else 0#3
  let p2 := if b.getLsbD 2 then a2 else 0#3
  p0 ^^^ p1 ^^^ p2

/-- In `GF(8)`, `x^{-1} = x^6 = x^2 * x^4` for all `x != 0`. -/
def gf8Inv (x : BitVec 3) : BitVec 3 :=
  let x2 := gf8Mul x x
  let x4 := gf8Mul x2 x2
  gf8Mul x2 x4

def gf8Field : Char2Field (BitVec 3) where
  add a b := a ^^^ b
  zero := 0#3
  mul := gf8Mul
  one := 1#3
  inv := gf8Inv
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_self := by decide
  mul_assoc := by decide
  mul_comm := by decide
  one_mul := by decide
  left_distrib := by decide
  zero_ne_one := by decide
  mul_inv_cancel := by decide

/-- Concrete cubic BCH `IsGroupSidon` instantiations for `GF(2)`, `GF(4)`, `GF(8)`. -/
theorem gf2_cubic_isGroupSidon :
    IsGroupSidon gf2Field.pairGroup (fun p => p.2 = gf2Field.cube p.1) :=
  gf2Field.isGroupSidon_cubic_graph

theorem gf4_cubic_isGroupSidon :
    IsGroupSidon gf4Field.pairGroup (fun p => p.2 = gf4Field.cube p.1) :=
  gf4Field.isGroupSidon_cubic_graph

theorem gf8_cubic_isGroupSidon :
    IsGroupSidon gf8Field.pairGroup (fun p => p.2 = gf8Field.cube p.1) :=
  gf8Field.isGroupSidon_cubic_graph

/-- Cube-map injectivity dichotomy:
- `k = 1` (`GF(2)`): `x ↦ x^3` IS injective (`gcd(3, 2^1 - 1) = 1`).
- `k = 2` (`GF(4)`): `x ↦ x^3` is NOT injective (`gcd(3, 2^2 - 1) = 3`), yet `{(x, x^3)}` IS `IsGroupSidon`!
- `k = 3` (`GF(8)`): `x ↦ x^3` IS injective (`gcd(3, 2^3 - 1) = 1`). -/
theorem gf2_cube_injective : ∀ x y : BitVec 1, gf2Field.cube x = gf2Field.cube y → x = y := by
  decide

theorem gf4_cube_not_injective :
    ¬ (∀ x y : BitVec 2, gf4Field.cube x = gf4Field.cube y → x = y) := by
  decide

theorem gf8_cube_injective : ∀ x y : BitVec 3, gf8Field.cube x = gf8Field.cube y → x = y := by
  decide

/-- Concrete Frobenius negative controls on `GF(4)` (`k = 2`) and `GF(8)` (`k = 3`). -/
theorem gf4_frobenius_not_isGroupSidon :
    ¬ IsGroupSidon gf4Field.pairGroup (fun p => p.2 = gf4Field.sq p.1) :=
  gf4Field.not_isGroupSidon_frobenius_graph 2#2 (by decide) (by decide)

theorem gf8_frobenius_not_isGroupSidon :
    ¬ IsGroupSidon gf8Field.pairGroup (fun p => p.2 = gf8Field.sq p.1) :=
  gf8Field.not_isGroupSidon_frobenius_graph 2#3 (by decide) (by decide)

end Green31AbelianCore
