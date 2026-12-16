/-
  LaverMetatheoryCore/StageTruthCut.lean
  Zero-Mathlib (`Init`-only) Lean 4 formalization of Section 13 (`transfer.tex`) of
  `Rogerhu12/math-preprints` (`laver-tables/lt-n-huge-en.tex`):
  - Expanded set-theoretic syntax in Negation Normal Form (`NNFForm`) with unary `j` (`Term`);
  - Cut-free refutation trees (`RefTree`) with context retention, fresh existential
    eigenvariables, `d`-bounded `j`-nesting in universal term instantiations, and
    complementary literal leaves (§13.1);
  - Finite rank chains `A_0 ⊆ A_1 ⊆ ... ⊆ A_{h+1}` (`RankChain`) and the depth-indexed
    stage-truth predicate `LStage` (`L_i`, §13.2);
  - Substitution law (`LStage_subst`), monotonicity (`LStage_mono : L_i ⇒ L_{i+1}`),
    and Root-to-Leaf Refutation Soundness (`refTree_root_unsat`: no cut-free refutation
    tree of height `≤ h` can have all root formulas pass `L_0`);
  - Pure Elementary Chain Soundness (`pure_truth_imp_LStage`: truth in `A_{i+1}` implies `L_i`),
    Pure Elementarity Axiom Soundness (`elementarity_biconditional_passes_LStage`),
    Bounded-`j` Formula Soundness (`bounded_truth_imp_LStage`), and
    Bounded Separation with `j` Soundness (`bounded_separation_passes_LStage`).
-/

namespace LaverMetatheoryCore

universe u

/-! ### Terms and Negation-Normal-Form Formulas in `{=, ∈, j}` -/

/-- Terms in the language `{=, ∈, j}`: variables `var v` and iterates of `j` (`appJ t`). -/
inductive Term : Type where
  | var : Nat → Term
  | appJ : Term → Term

namespace Term

/-- Nesting depth of `j` in a term (`transfer.tex`, lines 97–98). -/
def jDepth : Term → Nat
  | var _ => 0
  | appJ t => t.jDepth + 1

/-- Whether variable `x` occurs in term `t`. -/
def hasVar (t : Term) (x : Nat) : Bool :=
  match t with
  | var v => v == x
  | appJ sub => sub.hasVar x

/-- Substitute term `s` for variable `x` in `t`. -/
def subst (t : Term) (x : Nat) (s : Term) : Term :=
  match t with
  | var v => if v == x then s else var v
  | appJ sub => appJ (sub.subst x s)

theorem subst_not_hasVar {x : Nat} {s : Term} :
    ∀ t : Term, t.hasVar x = false → t.subst x s = t
  | var v, h => by
    change (if v == x then s else var v) = var v
    have hv : (v == x) = false := h
    rw [hv]
    rfl
  | appJ sub, h => by
    have hsub : sub.hasVar x = false := h
    change appJ (sub.subst x s) = appJ sub
    rw [subst_not_hasVar sub hsub]

end Term

/-- Update variable assignment `σ` at `x` with value `val`. -/
def update {U : Type u} (σ : Nat → U) (x : Nat) (val : U) : Nat → U :=
  fun v => if v = x then val else σ v

theorem update_same {U : Type u} (σ : Nat → U) (x : Nat) (val : U) :
    update σ x val x = val := by
  simp [update]

theorem update_noteq {U : Type u} (σ : Nat → U) {x v : Nat} (val : U) (h : v ≠ x) :
    update σ x val v = σ v := by
  simp [update, h]

/-- Evaluate a term `t` in a structure with unary function `jMap` under assignment `σ`. -/
def evalTerm {U : Type u} (jMap : U → U) (σ : Nat → U) : Term → U
  | Term.var v => σ v
  | Term.appJ t => jMap (evalTerm jMap σ t)

theorem evalTerm_congr {U : Type u} (jMap : U → U) {σ₁ σ₂ : Nat → U} :
    ∀ (t : Term), (∀ v : Nat, t.hasVar v = true → σ₁ v = σ₂ v) →
      evalTerm jMap σ₁ t = evalTerm jMap σ₂ t
  | Term.var v, h => h v (by simp [Term.hasVar])
  | Term.appJ t, h => congrArg jMap (evalTerm_congr jMap t h)

theorem evalTerm_subst {U : Type u} (jMap : U → U) (σ : Nat → U) (x : Nat) (s : Term) :
    ∀ t : Term, evalTerm jMap σ (t.subst x s) = evalTerm jMap (update σ x (evalTerm jMap σ s)) t
  | Term.var v => by
    by_cases h : v = x
    · subst h
      change evalTerm jMap σ (if (v == v) = true then s else Term.var v) =
        update σ v (evalTerm jMap σ s) v
      simp [update]
    · have hbeq : (v == x) = false := beq_false_of_ne h
      change evalTerm jMap σ (if (v == x) = true then s else Term.var v) =
        update σ x (evalTerm jMap σ s) v
      rw [hbeq, update_noteq σ _ h]
      rfl
  | Term.appJ t => by
    change jMap (evalTerm jMap σ (t.subst x s)) =
      jMap (evalTerm jMap (update σ x (evalTerm jMap σ s)) t)
    exact congrArg jMap (evalTerm_subst jMap σ x s t)

/-- Negation-normal-form formulas of `{=, ∈, j}` (`transfer.tex`, lines 33–40). -/
inductive NNFForm : Type where
  | eqPos : Term → Term → NNFForm
  | eqNeg : Term → Term → NNFForm
  | memPos : Term → Term → NNFForm
  | memNeg : Term → Term → NNFForm
  | conj : NNFForm → NNFForm → NNFForm
  | disj : NNFForm → NNFForm → NNFForm
  | ex : Nat → NNFForm → NNFForm
  | all : Nat → NNFForm → NNFForm

namespace NNFForm

/-- Predicate testing whether an NNF formula is a literal. -/
def isLiteral : NNFForm → Bool
  | eqPos _ _ => true
  | eqNeg _ _ => true
  | memPos _ _ => true
  | memNeg _ _ => true
  | _ => false

/-- Syntactic De Morgan dual in NNF (`transfer.tex`, line 49). -/
def dual : NNFForm → NNFForm
  | eqPos t₁ t₂ => eqNeg t₁ t₂
  | eqNeg t₁ t₂ => eqPos t₁ t₂
  | memPos t₁ t₂ => memNeg t₁ t₂
  | memNeg t₁ t₂ => memPos t₁ t₂
  | conj F₁ F₂ => disj F₁.dual F₂.dual
  | disj F₁ F₂ => conj F₁.dual F₂.dual
  | ex x B => all x B.dual
  | all x B => ex x B.dual

theorem dual_dual : ∀ F : NNFForm, F.dual.dual = F
  | eqPos _ _ => rfl
  | eqNeg _ _ => rfl
  | memPos _ _ => rfl
  | memNeg _ _ => rfl
  | conj F₁ F₂ => by dsimp [dual]; rw [dual_dual F₁, dual_dual F₂]
  | disj F₁ F₂ => by dsimp [dual]; rw [dual_dual F₁, dual_dual F₂]
  | ex _ B => by dsimp [dual]; rw [dual_dual B]
  | all _ B => by dsimp [dual]; rw [dual_dual B]

/-- Free-variable test on `NNFForm`. -/
def hasFree (F : NNFForm) (v : Nat) : Bool :=
  match F with
  | eqPos t₁ t₂ => t₁.hasVar v || t₂.hasVar v
  | eqNeg t₁ t₂ => t₁.hasVar v || t₂.hasVar v
  | memPos t₁ t₂ => t₁.hasVar v || t₂.hasVar v
  | memNeg t₁ t₂ => t₁.hasVar v || t₂.hasVar v
  | conj F₁ F₂ => F₁.hasFree v || F₂.hasFree v
  | disj F₁ F₂ => F₁.hasFree v || F₂.hasFree v
  | ex x B => if v == x then false else B.hasFree v
  | all x B => if v == x then false else B.hasFree v

theorem hasFree_dual (v : Nat) : ∀ F : NNFForm, F.dual.hasFree v = F.hasFree v
  | eqPos _ _ => rfl
  | eqNeg _ _ => rfl
  | memPos _ _ => rfl
  | memNeg _ _ => rfl
  | conj F₁ F₂ => by dsimp [dual, hasFree]; rw [hasFree_dual v F₁, hasFree_dual v F₂]
  | disj F₁ F₂ => by dsimp [dual, hasFree]; rw [hasFree_dual v F₁, hasFree_dual v F₂]
  | ex _ B => by dsimp [dual, hasFree]; rw [hasFree_dual v B]
  | all _ B => by dsimp [dual, hasFree]; rw [hasFree_dual v B]

/-- Whether `s` is free for `x` in `F`. -/
def freeFor (F : NNFForm) (x : Nat) (s : Term) : Bool :=
  match F with
  | eqPos _ _ => true
  | eqNeg _ _ => true
  | memPos _ _ => true
  | memNeg _ _ => true
  | conj F₁ F₂ => F₁.freeFor x s && F₂.freeFor x s
  | disj F₁ F₂ => F₁.freeFor x s && F₂.freeFor x s
  | ex y B => if y == x then true else if !(B.hasFree x) then true else !(s.hasVar y) && B.freeFor x s
  | all y B => if y == x then true else if !(B.hasFree x) then true else !(s.hasVar y) && B.freeFor x s

/-- Substitution of term `s` for free occurrences of `x` in `F`. -/
def subst (F : NNFForm) (x : Nat) (s : Term) : NNFForm :=
  match F with
  | eqPos t₁ t₂ => eqPos (t₁.subst x s) (t₂.subst x s)
  | eqNeg t₁ t₂ => eqNeg (t₁.subst x s) (t₂.subst x s)
  | memPos t₁ t₂ => memPos (t₁.subst x s) (t₂.subst x s)
  | memNeg t₁ t₂ => memNeg (t₁.subst x s) (t₂.subst x s)
  | conj F₁ F₂ => conj (F₁.subst x s) (F₂.subst x s)
  | disj F₁ F₂ => disj (F₁.subst x s) (F₂.subst x s)
  | ex y B => if y == x then ex y B else ex y (B.subst x s)
  | all y B => if y == x then all y B else all y (B.subst x s)

theorem subst_not_hasFree {x : Nat} {s : Term} :
    ∀ F : NNFForm, F.hasFree x = false → F.subst x s = F
  | eqPos t₁ t₂, h => by
    dsimp [hasFree] at h
    have h1 : t₁.hasVar x = false := by cases ht : t₁.hasVar x <;> simp_all
    have h2 : t₂.hasVar x = false := by cases ht : t₂.hasVar x <;> simp_all
    dsimp [subst]
    rw [Term.subst_not_hasVar t₁ h1, Term.subst_not_hasVar t₂ h2]
  | eqNeg t₁ t₂, h => by
    dsimp [hasFree] at h
    have h1 : t₁.hasVar x = false := by cases ht : t₁.hasVar x <;> simp_all
    have h2 : t₂.hasVar x = false := by cases ht : t₂.hasVar x <;> simp_all
    dsimp [subst]
    rw [Term.subst_not_hasVar t₁ h1, Term.subst_not_hasVar t₂ h2]
  | memPos t₁ t₂, h => by
    dsimp [hasFree] at h
    have h1 : t₁.hasVar x = false := by cases ht : t₁.hasVar x <;> simp_all
    have h2 : t₂.hasVar x = false := by cases ht : t₂.hasVar x <;> simp_all
    dsimp [subst]
    rw [Term.subst_not_hasVar t₁ h1, Term.subst_not_hasVar t₂ h2]
  | memNeg t₁ t₂, h => by
    dsimp [hasFree] at h
    have h1 : t₁.hasVar x = false := by cases ht : t₁.hasVar x <;> simp_all
    have h2 : t₂.hasVar x = false := by cases ht : t₂.hasVar x <;> simp_all
    dsimp [subst]
    rw [Term.subst_not_hasVar t₁ h1, Term.subst_not_hasVar t₂ h2]
  | conj F₁ F₂, h => by
    dsimp [hasFree] at h
    have h1 : F₁.hasFree x = false := by cases ha : F₁.hasFree x <;> simp_all
    have h2 : F₂.hasFree x = false := by cases hb : F₂.hasFree x <;> simp_all
    dsimp [subst]
    rw [subst_not_hasFree F₁ h1, subst_not_hasFree F₂ h2]
  | disj F₁ F₂, h => by
    dsimp [hasFree] at h
    have h1 : F₁.hasFree x = false := by cases ha : F₁.hasFree x <;> simp_all
    have h2 : F₂.hasFree x = false := by cases hb : F₂.hasFree x <;> simp_all
    dsimp [subst]
    rw [subst_not_hasFree F₁ h1, subst_not_hasFree F₂ h2]
  | ex y B, h => by
    dsimp [subst]
    by_cases hyx : y = x
    · subst hyx; simp
    · have hbeq : (y == x) = false := beq_false_of_ne hyx
      have hbeq' : (x == y) = false := beq_false_of_ne (Ne.symm hyx)
      rw [hbeq]
      dsimp [hasFree] at h
      rw [hbeq'] at h
      have hB : B.hasFree x = false := h
      rw [subst_not_hasFree B hB]
      rfl
  | all y B, h => by
    dsimp [subst]
    by_cases hyx : y = x
    · subst hyx; simp
    · have hbeq : (y == x) = false := beq_false_of_ne hyx
      have hbeq' : (x == y) = false := beq_false_of_ne (Ne.symm hyx)
      rw [hbeq]
      dsimp [hasFree] at h
      rw [hbeq'] at h
      have hB : B.hasFree x = false := h
      rw [subst_not_hasFree B hB]
      rfl

/-- Maximum `j`-nesting depth across all terms in `F`. -/
def maxJDepth : NNFForm → Nat
  | eqPos t₁ t₂ => Nat.max t₁.jDepth t₂.jDepth
  | eqNeg t₁ t₂ => Nat.max t₁.jDepth t₂.jDepth
  | memPos t₁ t₂ => Nat.max t₁.jDepth t₂.jDepth
  | memNeg t₁ t₂ => Nat.max t₁.jDepth t₂.jDepth
  | conj F₁ F₂ => Nat.max F₁.maxJDepth F₂.maxJDepth
  | disj F₁ F₂ => Nat.max F₁.maxJDepth F₂.maxJDepth
  | ex _ B => B.maxJDepth
  | all _ B => B.maxJDepth

/-- Pure formulas of `{=, ∈}` contain zero occurrences of `j` (`maxJDepth = 0`). -/
def isPure (F : NNFForm) : Bool :=
  F.maxJDepth == 0

end NNFForm

/-- Standard full-structure evaluation of `NNFForm` in `(U, mem, jMap)`. -/
def evalForm {U : Type u} (mem : U → U → Prop) (jMap : U → U) :
    NNFForm → (Nat → U) → Prop
  | NNFForm.eqPos t₁ t₂, σ => evalTerm jMap σ t₁ = evalTerm jMap σ t₂
  | NNFForm.eqNeg t₁ t₂, σ => evalTerm jMap σ t₁ ≠ evalTerm jMap σ t₂
  | NNFForm.memPos t₁ t₂, σ => mem (evalTerm jMap σ t₁) (evalTerm jMap σ t₂)
  | NNFForm.memNeg t₁ t₂, σ => ¬ mem (evalTerm jMap σ t₁) (evalTerm jMap σ t₂)
  | NNFForm.conj F₁ F₂, σ => evalForm mem jMap F₁ σ ∧ evalForm mem jMap F₂ σ
  | NNFForm.disj F₁ F₂, σ => evalForm mem jMap F₁ σ ∨ evalForm mem jMap F₂ σ
  | NNFForm.ex x B, σ => ∃ w : U, evalForm mem jMap B (update σ x w)
  | NNFForm.all x B, σ => ∀ w : U, evalForm mem jMap B (update σ x w)

theorem evalForm_dual_iff {U : Type u} (mem : U → U → Prop) (jMap : U → U) :
    ∀ (F : NNFForm) (σ : Nat → U), evalForm mem jMap F.dual σ ↔ ¬ evalForm mem jMap F σ
  | NNFForm.eqPos _ _, _ => Iff.rfl
  | NNFForm.eqNeg _ _, _ => ⟨fun h hne => hne h, fun h => Classical.byContradiction (fun hn => h hn)⟩
  | NNFForm.memPos _ _, _ => Iff.rfl
  | NNFForm.memNeg _ _, _ => ⟨fun h hne => hne h, fun h => Classical.byContradiction (fun hn => h hn)⟩
  | NNFForm.conj F₁ F₂, σ => by
    dsimp [NNFForm.dual, evalForm]
    rw [evalForm_dual_iff mem jMap F₁ σ, evalForm_dual_iff mem jMap F₂ σ]
    constructor
    · rintro (hna | hnb) ⟨ha, hb⟩
      · exact hna ha
      · exact hnb hb
    · intro hnab
      by_cases ha : evalForm mem jMap F₁ σ
      · exact Or.inr (fun hb => hnab ⟨ha, hb⟩)
      · exact Or.inl ha
  | NNFForm.disj F₁ F₂, σ => by
    dsimp [NNFForm.dual, evalForm]
    rw [evalForm_dual_iff mem jMap F₁ σ, evalForm_dual_iff mem jMap F₂ σ]
    exact ⟨fun ⟨hna, hnb⟩ h => h.elim hna hnb,
      fun h => ⟨fun ha => h (Or.inl ha), fun hb => h (Or.inr hb)⟩⟩
  | NNFForm.ex x B, σ => by
    dsimp [NNFForm.dual, evalForm]
    constructor
    · intro hall ⟨w, hw⟩
      exact (evalForm_dual_iff mem jMap B (update σ x w)).mp (hall w) hw
    · intro hnex w
      exact (evalForm_dual_iff mem jMap B (update σ x w)).mpr (fun hw => hnex ⟨w, hw⟩)
  | NNFForm.all x B, σ => by
    dsimp [NNFForm.dual, evalForm]
    constructor
    · rintro ⟨w, hw⟩ hall
      exact (evalForm_dual_iff mem jMap B (update σ x w)).mp hw (hall w)
    · intro hnall
      refine Classical.byContradiction (fun hno => hnall (fun w => ?_))
      refine Classical.byContradiction (fun hnw => hno ⟨w, ?_⟩)
      exact (evalForm_dual_iff mem jMap B (update σ x w)).mpr hnw

/-! ### Cut-Free Refutation Trees (`transfer.tex` §13.1) -/

/-- Cut-free refutation trees retaining the formula list `Γ`, with `j`-nesting depth of
    all universal instantiating terms bounded by `d` (`transfer.tex`, lines 33–41, 97–98). -/
inductive RefTree (d : Nat) : List NNFForm → Type where
  | leaf (Γ : List NNFForm) (L : NNFForm) :
      L.isLiteral = true → L ∈ Γ → L.dual ∈ Γ → RefTree d Γ
  | conjStep (Γ : List NNFForm) (F₁ F₂ : NNFForm) :
      NNFForm.conj F₁ F₂ ∈ Γ → RefTree d (F₁ :: F₂ :: Γ) → RefTree d Γ
  | disjStep (Γ : List NNFForm) (F₁ F₂ : NNFForm) :
      NNFForm.disj F₁ F₂ ∈ Γ → RefTree d (F₁ :: Γ) → RefTree d (F₂ :: Γ) → RefTree d Γ
  | exStep (Γ : List NNFForm) (x : Nat) (B : NNFForm) (y : Nat) :
      NNFForm.ex x B ∈ Γ →
      (∀ F : NNFForm, F ∈ Γ → F.hasFree y = false) →
      B.freeFor x (Term.var y) = true →
      RefTree d (B.subst x (Term.var y) :: Γ) →
      RefTree d Γ
  | allStep (Γ : List NNFForm) (x : Nat) (B : NNFForm) (t : Term) :
      NNFForm.all x B ∈ Γ →
      t.jDepth ≤ d →
      B.freeFor x t = true →
      RefTree d (B.subst x t :: Γ) →
      RefTree d Γ

namespace RefTree

/-- Height in edges of a cut-free refutation tree (`transfer.tex`, line 97). -/
def height {d : Nat} {Γ : List NNFForm} : RefTree d Γ → Nat
  | leaf .. => 0
  | conjStep _ _ _ _ c => c.height + 1
  | disjStep _ _ _ _ l r => Nat.max l.height r.height + 1
  | exStep _ _ _ _ _ _ _ c => c.height + 1
  | allStep _ _ _ _ _ _ _ c => c.height + 1

end RefTree

/-! ### Finite Rank Chain `A_0 ⊆ ... ⊆ A_{h+1}` and Depth-Indexed Stage Truth `L_i` -/

/-- Finite chain of transitive rank domains `A 0 ⊆ A 1 ⊆ ... ⊆ A (h + 1)` inside an
    expanded structure `(U, mem, jMap)` where terms of `j`-depth `≤ d` map `A i` into
    `A (i + 1)` for all `i ≤ h` (`transfer.tex`, lines 99–110). -/
structure RankChain (U : Type u) (h d : Nat) where
  mem : U → U → Prop
  jMap : U → U
  A : Nat → U → Prop
  emp : U
  emp_in_A0 : A 0 emp
  A_mono : ∀ {i k : Nat} {x : U}, i ≤ k → k ≤ h + 1 → A i x → A k x
  A_trans : ∀ {i : Nat} {x y : U}, i ≤ h + 1 → A i x → mem y x → A i y
  term_step : ∀ {i : Nat} (t : Term) (σ : Nat → U),
    i ≤ h → t.jDepth ≤ d →
    (∀ v : Nat, t.hasVar v = true → A i (σ v)) →
    A (i + 1) (evalTerm jMap σ t)

namespace RankChain

/-- Depth-indexed truth test `L_i` (`transfer.tex`, lines 112–123):
    `L_{h+1}` (and any `i > h`) holds unconditionally; for `i ≤ h`, literals use actual truth,
    `∃ x B` witnesses in `A_{i+1}` at stage `i + 1`, and `∀ x B` tests all `k ∈ [i, h]` and `x ∈ A_k`. -/
def LStage {U : Type u} {h d : Nat} (C : RankChain U h d) (i : Nat)
    (F : NNFForm) (σ : Nat → U) : Prop :=
  match F with
  | NNFForm.eqPos t₁ t₂ =>
      if i ≤ h then evalTerm C.jMap σ t₁ = evalTerm C.jMap σ t₂ else True
  | NNFForm.eqNeg t₁ t₂ =>
      if i ≤ h then evalTerm C.jMap σ t₁ ≠ evalTerm C.jMap σ t₂ else True
  | NNFForm.memPos t₁ t₂ =>
      if i ≤ h then C.mem (evalTerm C.jMap σ t₁) (evalTerm C.jMap σ t₂) else True
  | NNFForm.memNeg t₁ t₂ =>
      if i ≤ h then ¬ C.mem (evalTerm C.jMap σ t₁) (evalTerm C.jMap σ t₂) else True
  | NNFForm.conj F₁ F₂ =>
      if i ≤ h then LStage C i F₁ σ ∧ LStage C i F₂ σ else True
  | NNFForm.disj F₁ F₂ =>
      if i ≤ h then LStage C i F₁ σ ∨ LStage C i F₂ σ else True
  | NNFForm.ex x B =>
      if i ≤ h then ∃ w : U, C.A (i + 1) w ∧ LStage C (i + 1) B (update σ x w) else True
  | NNFForm.all x B =>
      if i ≤ h then
        ∀ k : Nat, i ≤ k → k ≤ h → ∀ w : U, C.A k w → LStage C k B (update σ x w)
      else True

theorem LStage_gt_h {U : Type u} {h d : Nat} (C : RankChain U h d)
    {i : Nat} (hi : ¬ (i ≤ h)) (F : NNFForm) (σ : Nat → U) :
    C.LStage i F σ := by
  cases F <;> simp [LStage, hi]

/-- `LStage` depends only on the assignment values at free variables of `F`. -/
theorem LStage_congr {U : Type u} {h d : Nat} (C : RankChain U h d) :
    ∀ (F : NNFForm) (i : Nat) {σ₁ σ₂ : Nat → U},
      (∀ v : Nat, F.hasFree v = true → σ₁ v = σ₂ v) →
      (C.LStage i F σ₁ ↔ C.LStage i F σ₂)
  | NNFForm.eqPos t₁ t₂, i, σ₁, σ₂, hfg => by
    dsimp [LStage]
    by_cases hi : i ≤ h
    · simp only [hi, ite_true]
      have e1 : evalTerm C.jMap σ₁ t₁ = evalTerm C.jMap σ₂ t₁ :=
        evalTerm_congr C.jMap t₁ (fun v hv => hfg v (by simp [NNFForm.hasFree, hv]))
      have e2 : evalTerm C.jMap σ₁ t₂ = evalTerm C.jMap σ₂ t₂ :=
        evalTerm_congr C.jMap t₂ (fun v hv => hfg v (by simp [NNFForm.hasFree, hv]))
      rw [e1, e2]
    · simp [hi]
  | NNFForm.eqNeg t₁ t₂, i, σ₁, σ₂, hfg => by
    dsimp [LStage]
    by_cases hi : i ≤ h
    · simp only [hi, ite_true]
      have e1 : evalTerm C.jMap σ₁ t₁ = evalTerm C.jMap σ₂ t₁ :=
        evalTerm_congr C.jMap t₁ (fun v hv => hfg v (by simp [NNFForm.hasFree, hv]))
      have e2 : evalTerm C.jMap σ₁ t₂ = evalTerm C.jMap σ₂ t₂ :=
        evalTerm_congr C.jMap t₂ (fun v hv => hfg v (by simp [NNFForm.hasFree, hv]))
      rw [e1, e2]
    · simp [hi]
  | NNFForm.memPos t₁ t₂, i, σ₁, σ₂, hfg => by
    dsimp [LStage]
    by_cases hi : i ≤ h
    · simp only [hi, ite_true]
      have e1 : evalTerm C.jMap σ₁ t₁ = evalTerm C.jMap σ₂ t₁ :=
        evalTerm_congr C.jMap t₁ (fun v hv => hfg v (by simp [NNFForm.hasFree, hv]))
      have e2 : evalTerm C.jMap σ₁ t₂ = evalTerm C.jMap σ₂ t₂ :=
        evalTerm_congr C.jMap t₂ (fun v hv => hfg v (by simp [NNFForm.hasFree, hv]))
      rw [e1, e2]
    · simp [hi]
  | NNFForm.memNeg t₁ t₂, i, σ₁, σ₂, hfg => by
    dsimp [LStage]
    by_cases hi : i ≤ h
    · simp only [hi, ite_true]
      have e1 : evalTerm C.jMap σ₁ t₁ = evalTerm C.jMap σ₂ t₁ :=
        evalTerm_congr C.jMap t₁ (fun v hv => hfg v (by simp [NNFForm.hasFree, hv]))
      have e2 : evalTerm C.jMap σ₁ t₂ = evalTerm C.jMap σ₂ t₂ :=
        evalTerm_congr C.jMap t₂ (fun v hv => hfg v (by simp [NNFForm.hasFree, hv]))
      rw [e1, e2]
    · simp [hi]
  | NNFForm.conj F₁ F₂, i, σ₁, σ₂, hfg => by
    dsimp [LStage]
    by_cases hi : i ≤ h
    · simp only [hi, ite_true]
      have ihA := LStage_congr C F₁ i (fun v hv => hfg v (by simp [NNFForm.hasFree, hv]))
      have ihB := LStage_congr C F₂ i (fun v hv => hfg v (by simp [NNFForm.hasFree, hv]))
      rw [ihA, ihB]
    · simp [hi]
  | NNFForm.disj F₁ F₂, i, σ₁, σ₂, hfg => by
    dsimp [LStage]
    by_cases hi : i ≤ h
    · simp only [hi, ite_true]
      have ihA := LStage_congr C F₁ i (fun v hv => hfg v (by simp [NNFForm.hasFree, hv]))
      have ihB := LStage_congr C F₂ i (fun v hv => hfg v (by simp [NNFForm.hasFree, hv]))
      rw [ihA, ihB]
    · simp [hi]
  | NNFForm.ex x B, i, σ₁, σ₂, hfg => by
    dsimp [LStage]
    by_cases hi : i ≤ h
    · simp only [hi, ite_true]
      have hsub : ∀ w : U, C.LStage (i + 1) B (update σ₁ x w) ↔ C.LStage (i + 1) B (update σ₂ x w) := by
        intro w
        apply LStage_congr C B (i + 1)
        intro v hv
        by_cases hvx : v = x
        · subst hvx; simp [update]
        · rw [update_noteq _ _ hvx, update_noteq _ _ hvx]
          apply hfg v
          dsimp [NNFForm.hasFree]
          rw [beq_false_of_ne hvx]
          exact hv
      exact ⟨fun ⟨w, hwA, hwB⟩ => ⟨w, hwA, (hsub w).mp hwB⟩,
        fun ⟨w, hwA, hwB⟩ => ⟨w, hwA, (hsub w).mpr hwB⟩⟩
    · simp [hi]
  | NNFForm.all x B, i, σ₁, σ₂, hfg => by
    dsimp [LStage]
    by_cases hi : i ≤ h
    · simp only [hi, ite_true]
      have hsub : ∀ (k : Nat) (w : U),
          C.LStage k B (update σ₁ x w) ↔ C.LStage k B (update σ₂ x w) := by
        intro k w
        apply LStage_congr C B k
        intro v hv
        by_cases hvx : v = x
        · subst hvx; simp [update]
        · rw [update_noteq _ _ hvx, update_noteq _ _ hvx]
          apply hfg v
          dsimp [NNFForm.hasFree]
          rw [beq_false_of_ne hvx]
          exact hv
      exact ⟨fun hall k hik hkh w hw => (hsub k w).mp (hall k hik hkh w hw),
        fun hall k hik hkh w hw => (hsub k w).mpr (hall k hik hkh w hw)⟩
    · simp [hi]

/-- Term-substitution law for `LStage` (`transfer.tex`, lines 124–125). -/
theorem LStage_subst {U : Type u} {h d : Nat} (C : RankChain U h d)
    (x : Nat) (s : Term) :
    ∀ (F : NNFForm), F.freeFor x s = true →
      ∀ (i : Nat) (σ : Nat → U),
        C.LStage i (F.subst x s) σ ↔ C.LStage i F (update σ x (evalTerm C.jMap σ s))
  | NNFForm.eqPos t₁ t₂, _, i, σ => by
    dsimp [NNFForm.subst, LStage]
    by_cases hi : i ≤ h <;> simp [hi, evalTerm_subst]
  | NNFForm.eqNeg t₁ t₂, _, i, σ => by
    dsimp [NNFForm.subst, LStage]
    by_cases hi : i ≤ h <;> simp [hi, evalTerm_subst]
  | NNFForm.memPos t₁ t₂, _, i, σ => by
    dsimp [NNFForm.subst, LStage]
    by_cases hi : i ≤ h <;> simp [hi, evalTerm_subst]
  | NNFForm.memNeg t₁ t₂, _, i, σ => by
    dsimp [NNFForm.subst, LStage]
    by_cases hi : i ≤ h <;> simp [hi, evalTerm_subst]
  | NNFForm.conj F₁ F₂, hfree, i, σ => by
    dsimp [NNFForm.freeFor] at hfree
    have hA : F₁.freeFor x s = true := by cases ha : F₁.freeFor x s <;> simp_all
    have hB : F₂.freeFor x s = true := by cases hb : F₂.freeFor x s <;> simp_all
    dsimp [NNFForm.subst, LStage]
    by_cases hi : i ≤ h
    · simp only [hi, ite_true]
      rw [LStage_subst C x s F₁ hA i σ, LStage_subst C x s F₂ hB i σ]
    · simp [hi]
  | NNFForm.disj F₁ F₂, hfree, i, σ => by
    dsimp [NNFForm.freeFor] at hfree
    have hA : F₁.freeFor x s = true := by cases ha : F₁.freeFor x s <;> simp_all
    have hB : F₂.freeFor x s = true := by cases hb : F₂.freeFor x s <;> simp_all
    dsimp [NNFForm.subst, LStage]
    by_cases hi : i ≤ h
    · simp only [hi, ite_true]
      rw [LStage_subst C x s F₁ hA i σ, LStage_subst C x s F₂ hB i σ]
    · simp [hi]
  | NNFForm.ex y B, hfree, i, σ => by
    by_cases hyx : y = x
    · subst hyx
      have hiff : C.LStage i (NNFForm.ex y B) σ ↔
          C.LStage i (NNFForm.ex y B) (update σ y (evalTerm C.jMap σ s)) := by
        apply LStage_congr C (NNFForm.ex y B) i
        intro v hv
        dsimp [NNFForm.hasFree] at hv
        have hvne : v ≠ y := by intro heq; subst heq; simp at hv
        rw [update_noteq _ _ hvne]
      dsimp [NNFForm.subst]
      simp only [beq_self_eq_true, ite_true]
      exact hiff
    · have hbeq : (y == x) = false := beq_false_of_ne hyx
      dsimp [NNFForm.freeFor] at hfree
      rw [hbeq] at hfree
      by_cases hhas : B.hasFree x = false
      · have hsub_eq : (NNFForm.ex y B).subst x s = NNFForm.ex y B := by
          dsimp [NNFForm.subst]; rw [hbeq]; rw [NNFForm.subst_not_hasFree B hhas]; rfl
        rw [hsub_eq]
        apply LStage_congr C (NNFForm.ex y B) i
        intro v hv
        have hvne : v ≠ x := by
          intro heq; subst heq
          dsimp [NNFForm.hasFree] at hv
          rw [beq_false_of_ne (Ne.symm hyx)] at hv
          simp [hhas] at hv
        rw [update_noteq _ _ hvne]
      · have hhas_true : B.hasFree x = true := by cases hb : B.hasFree x <;> simp_all
        rw [hhas_true] at hfree
        have hs_noy : s.hasVar y = false := by cases hs : s.hasVar y <;> simp_all
        have hBfree : B.freeFor x s = true := by cases hb : B.freeFor x s <;> simp_all
        have hsub_eq : (NNFForm.ex y B).subst x s = NNFForm.ex y (B.subst x s) := by
          dsimp [NNFForm.subst]; rw [hbeq]; rfl
        rw [hsub_eq]
        dsimp [LStage]
        by_cases hi : i ≤ h
        · simp only [hi, ite_true]
          have hinner : ∀ w : U,
              C.LStage (i + 1) (B.subst x s) (update σ y w) ↔
              C.LStage (i + 1) B (update (update σ x (evalTerm C.jMap σ s)) y w) := by
            intro w
            rw [LStage_subst C x s B hBfree (i + 1) (update σ y w)]
            apply LStage_congr C B (i + 1)
            intro v _
            have hs_eq : evalTerm C.jMap (update σ y w) s = evalTerm C.jMap σ s :=
              evalTerm_congr C.jMap s (fun u hu => by
                have hune : u ≠ y := by intro heq; subst heq; simp [hs_noy] at hu
                exact update_noteq σ w hune)
            rw [hs_eq]
            by_cases hvx : v = x
            · rw [hvx]
              have hne_xy : x ≠ y := Ne.symm hyx
              rw [update_same, update_noteq _ _ hne_xy, update_same]
            · rw [update_noteq _ _ hvx]
              by_cases hvy : v = y
              · subst hvy; rw [update_same, update_same]
              · rw [update_noteq _ _ hvy, update_noteq _ _ hvy, update_noteq _ _ hvx]
          exact ⟨fun ⟨w, hwA, hwB⟩ => ⟨w, hwA, (hinner w).mp hwB⟩,
            fun ⟨w, hwA, hwB⟩ => ⟨w, hwA, (hinner w).mpr hwB⟩⟩
        · simp [hi]
  | NNFForm.all y B, hfree, i, σ => by
    by_cases hyx : y = x
    · subst hyx
      have hiff : C.LStage i (NNFForm.all y B) σ ↔
          C.LStage i (NNFForm.all y B) (update σ y (evalTerm C.jMap σ s)) := by
        apply LStage_congr C (NNFForm.all y B) i
        intro v hv
        dsimp [NNFForm.hasFree] at hv
        have hvne : v ≠ y := by intro heq; subst heq; simp at hv
        rw [update_noteq _ _ hvne]
      dsimp [NNFForm.subst]
      simp only [beq_self_eq_true, ite_true]
      exact hiff
    · have hbeq : (y == x) = false := beq_false_of_ne hyx
      dsimp [NNFForm.freeFor] at hfree
      rw [hbeq] at hfree
      by_cases hhas : B.hasFree x = false
      · have hsub_eq : (NNFForm.all y B).subst x s = NNFForm.all y B := by
          dsimp [NNFForm.subst]; rw [hbeq]; rw [NNFForm.subst_not_hasFree B hhas]; rfl
        rw [hsub_eq]
        apply LStage_congr C (NNFForm.all y B) i
        intro v hv
        have hvne : v ≠ x := by
          intro heq; subst heq
          dsimp [NNFForm.hasFree] at hv
          rw [beq_false_of_ne (Ne.symm hyx)] at hv
          simp [hhas] at hv
        rw [update_noteq _ _ hvne]
      · have hhas_true : B.hasFree x = true := by cases hb : B.hasFree x <;> simp_all
        rw [hhas_true] at hfree
        have hs_noy : s.hasVar y = false := by cases hs : s.hasVar y <;> simp_all
        have hBfree : B.freeFor x s = true := by cases hb : B.freeFor x s <;> simp_all
        have hsub_eq : (NNFForm.all y B).subst x s = NNFForm.all y (B.subst x s) := by
          dsimp [NNFForm.subst]; rw [hbeq]; rfl
        rw [hsub_eq]
        dsimp [LStage]
        by_cases hi : i ≤ h
        · simp only [hi, ite_true]
          have hinner : ∀ (k : Nat) (w : U),
              C.LStage k (B.subst x s) (update σ y w) ↔
              C.LStage k B (update (update σ x (evalTerm C.jMap σ s)) y w) := by
            intro k w
            rw [LStage_subst C x s B hBfree k (update σ y w)]
            apply LStage_congr C B k
            intro v _
            have hs_eq : evalTerm C.jMap (update σ y w) s = evalTerm C.jMap σ s :=
              evalTerm_congr C.jMap s (fun u hu => by
                have hune : u ≠ y := by intro heq; subst heq; simp [hs_noy] at hu
                exact update_noteq σ w hune)
            rw [hs_eq]
            by_cases hvx : v = x
            · rw [hvx]
              have hne_xy : x ≠ y := Ne.symm hyx
              rw [update_same, update_noteq _ _ hne_xy, update_same]
            · rw [update_noteq _ _ hvx]
              by_cases hvy : v = y
              · subst hvy; rw [update_same, update_same]
              · rw [update_noteq _ _ hvy, update_noteq _ _ hvy, update_noteq _ _ hvx]
          exact ⟨fun hall k hik hkh w hw => (hinner k w).mp (hall k hik hkh w hw),
            fun hall k hik hkh w hw => (hinner k w).mpr (hall k hik hkh w hw)⟩
        · simp [hi]

/-- Monotonicity of `LStage`: `i ≤ i' → L_i(F) → L_{i'}(F)` (`transfer.tex`, lines 126–127). -/
theorem LStage_mono {U : Type u} {h d : Nat} (C : RankChain U h d) :
    ∀ (F : NNFForm) {i i' : Nat} (σ : Nat → U),
      i ≤ i' → C.LStage i F σ → C.LStage i' F σ
  | NNFForm.eqPos t₁ t₂, i, i', σ, hii', hL => by
    dsimp [LStage] at hL ⊢
    by_cases hi' : i' ≤ h
    · have hi : i ≤ h := Nat.le_trans hii' hi'
      simp only [hi, ite_true] at hL; simp only [hi', ite_true]; exact hL
    · simp [hi']
  | NNFForm.eqNeg t₁ t₂, i, i', σ, hii', hL => by
    dsimp [LStage] at hL ⊢
    by_cases hi' : i' ≤ h
    · have hi : i ≤ h := Nat.le_trans hii' hi'
      simp only [hi, ite_true] at hL; simp only [hi', ite_true]; exact hL
    · simp [hi']
  | NNFForm.memPos t₁ t₂, i, i', σ, hii', hL => by
    dsimp [LStage] at hL ⊢
    by_cases hi' : i' ≤ h
    · have hi : i ≤ h := Nat.le_trans hii' hi'
      simp only [hi, ite_true] at hL; simp only [hi', ite_true]; exact hL
    · simp [hi']
  | NNFForm.memNeg t₁ t₂, i, i', σ, hii', hL => by
    dsimp [LStage] at hL ⊢
    by_cases hi' : i' ≤ h
    · have hi : i ≤ h := Nat.le_trans hii' hi'
      simp only [hi, ite_true] at hL; simp only [hi', ite_true]; exact hL
    · simp [hi']
  | NNFForm.conj F₁ F₂, i, i', σ, hii', hL => by
    dsimp [LStage] at hL ⊢
    by_cases hi' : i' ≤ h
    · have hi : i ≤ h := Nat.le_trans hii' hi'
      simp only [hi, ite_true] at hL; simp only [hi', ite_true]
      exact ⟨LStage_mono C F₁ σ hii' hL.1, LStage_mono C F₂ σ hii' hL.2⟩
    · simp [hi']
  | NNFForm.disj F₁ F₂, i, i', σ, hii', hL => by
    dsimp [LStage] at hL ⊢
    by_cases hi' : i' ≤ h
    · have hi : i ≤ h := Nat.le_trans hii' hi'
      simp only [hi, ite_true] at hL; simp only [hi', ite_true]
      exact hL.elim (fun hA => Or.inl (LStage_mono C F₁ σ hii' hA))
        (fun hB => Or.inr (LStage_mono C F₂ σ hii' hB))
    · simp [hi']
  | NNFForm.ex x B, i, i', σ, hii', hL => by
    dsimp [LStage] at hL ⊢
    by_cases hi' : i' ≤ h
    · have hi : i ≤ h := Nat.le_trans hii' hi'
      simp only [hi, ite_true] at hL; simp only [hi', ite_true]
      obtain ⟨w, hwA, hwB⟩ := hL
      refine ⟨w, C.A_mono (by omega) (by omega) hwA,
        LStage_mono C B (update σ x w) (by omega) hwB⟩
    · simp [hi']
  | NNFForm.all x B, i, i', σ, hii', hL => by
    dsimp [LStage] at hL ⊢
    by_cases hi' : i' ≤ h
    · have hi : i ≤ h := Nat.le_trans hii' hi'
      simp only [hi, ite_true] at hL; simp only [hi', ite_true]
      intro k hi'k hkh w hw
      exact hL k (Nat.le_trans hii' hi'k) hkh w hw
    · simp [hi']

/-- Complementary literals cannot both pass `L_i` when `i ≤ h` (`transfer.tex`, lines 136–138). -/
theorem literal_dual_clash {U : Type u} {h d : Nat} (C : RankChain U h d)
    {i : Nat} (hi : i ≤ h) {L : NNFForm}
    (hlit : L.isLiteral = true) (σ : Nat → U)
    (h1 : C.LStage i L σ) (h2 : C.LStage i L.dual σ) : False := by
  cases L with
  | eqPos t₁ t₂ =>
    dsimp [NNFForm.dual, LStage] at h1 h2; simp only [hi, ite_true] at h1 h2; exact h2 h1
  | eqNeg t₁ t₂ =>
    dsimp [NNFForm.dual, LStage] at h1 h2; simp only [hi, ite_true] at h1 h2; exact h1 h2
  | memPos t₁ t₂ =>
    dsimp [NNFForm.dual, LStage] at h1 h2; simp only [hi, ite_true] at h1 h2; exact h2 h1
  | memNeg t₁ t₂ =>
    dsimp [NNFForm.dual, LStage] at h1 h2; simp only [hi, ite_true] at h1 h2; exact h1 h2
  | conj _ _ => cases hlit
  | disj _ _ => cases hlit
  | ex _ _ => cases hlit
  | all _ _ => cases hlit

/-- Root-to-leaf descent soundness (`transfer.tex`, lines 129–138):
    At any depth `i` with `i + T.height ≤ h`, if `σ` takes values in `A_i`, then
    not all formulas in `Γ` can pass `L_i`. -/
theorem refTree_no_pass {U : Type u} {h d : Nat} (C : RankChain U h d)
    {Γ : List NNFForm} (T : RefTree d Γ) :
    ∀ {i : Nat} (σ : Nat → U),
      i + T.height ≤ h →
      (∀ v : Nat, C.A i (σ v)) →
      (∀ F : NNFForm, F ∈ Γ → C.LStage i F σ) →
      False := by
  induction T with
  | leaf Γ L hlit hL hdual =>
    intro i σ hbound _ hpass
    have hi : i ≤ h := by dsimp [RefTree.height] at hbound; omega
    exact C.literal_dual_clash hi hlit σ (hpass L hL) (hpass L.dual hdual)
  | conjStep Γ F₁ F₂ hmem child ih =>
    intro i σ hbound hσ hpass
    dsimp [RefTree.height] at hbound
    have hi : i ≤ h := by omega
    have hAB : C.LStage i (NNFForm.conj F₁ F₂) σ := hpass (NNFForm.conj F₁ F₂) hmem
    dsimp [LStage] at hAB
    simp only [hi, ite_true] at hAB
    apply @ih (i + 1) σ (by omega)
    · intro v; exact C.A_mono (by omega) (by omega) (hσ v)
    · intro F hF
      rcases List.mem_cons.mp hF with hEq1 | hF1
      · rw [hEq1]; exact C.LStage_mono F₁ σ (by omega) hAB.1
      · rcases List.mem_cons.mp hF1 with hEq2 | hF2
        · rw [hEq2]; exact C.LStage_mono F₂ σ (by omega) hAB.2
        · exact C.LStage_mono F σ (by omega) (hpass F hF2)
  | disjStep Γ F₁ F₂ hmem left right ihL ihR =>
    intro i σ hbound hσ hpass
    dsimp [RefTree.height] at hbound
    have hi : i ≤ h := by omega
    have hleL : left.height ≤ Nat.max left.height right.height := Nat.le_max_left _ _
    have hleR : right.height ≤ Nat.max left.height right.height := Nat.le_max_right _ _
    have hAB : C.LStage i (NNFForm.disj F₁ F₂) σ := hpass (NNFForm.disj F₁ F₂) hmem
    dsimp [LStage] at hAB
    simp only [hi, ite_true] at hAB
    rcases hAB with hF₁ | hF₂
    · apply @ihL (i + 1) σ (by omega)
      · intro v; exact C.A_mono (by omega) (by omega) (hσ v)
      · intro F hF
        rcases List.mem_cons.mp hF with hEq | hF'
        · rw [hEq]; exact C.LStage_mono F₁ σ (by omega) hF₁
        · exact C.LStage_mono F σ (by omega) (hpass F hF')
    · apply @ihR (i + 1) σ (by omega)
      · intro v; exact C.A_mono (by omega) (by omega) (hσ v)
      · intro F hF
        rcases List.mem_cons.mp hF with hEq | hF'
        · rw [hEq]; exact C.LStage_mono F₂ σ (by omega) hF₂
        · exact C.LStage_mono F σ (by omega) (hpass F hF')
  | exStep Γ x B y hmem hfresh hfree child ih =>
    intro i σ hbound hσ hpass
    dsimp [RefTree.height] at hbound
    have hi : i ≤ h := by omega
    have hex : C.LStage i (NNFForm.ex x B) σ := hpass (NNFForm.ex x B) hmem
    dsimp [LStage] at hex
    simp only [hi, ite_true] at hex
    obtain ⟨w, hwA, hwB⟩ := hex
    let σ' : Nat → U := update σ y w
    apply @ih (i + 1) σ' (by omega)
    · intro v
      by_cases hvy : v = y
      · subst hvy; dsimp [σ']; rw [update_same]; exact hwA
      · dsimp [σ']; rw [update_noteq _ _ hvy]
        exact C.A_mono (by omega) (by omega) (hσ v)
    · intro F hF
      rcases List.mem_cons.mp hF with rfl | hF'
      · apply (C.LStage_subst x (Term.var y) B hfree (i + 1) σ').mpr
        have heval : evalTerm C.jMap σ' (Term.var y) = w := by
          dsimp [evalTerm, σ']; exact update_same σ y w
        rw [heval]
        refine (C.LStage_congr B (i + 1) ?_).mp hwB
        intro v hv
        by_cases hvx : v = x
        · subst hvx; rw [update_same, update_same]
        · rw [update_noteq _ _ hvx, update_noteq _ _ hvx]
          have hney : v ≠ y := by
            intro hvy; subst hvy
            have hfy : (NNFForm.ex x B).hasFree v = false := hfresh (NNFForm.ex x B) hmem
            dsimp [NNFForm.hasFree] at hfy
            rw [beq_false_of_ne hvx] at hfy
            simp [hv] at hfy
          dsimp [σ']
          rw [update_noteq _ _ hney]
      · have hFy : F.hasFree y = false := hfresh F hF'
        have hFσ' : C.LStage i F σ' := by
          refine (C.LStage_congr F i ?_).mp (hpass F hF')
          intro v hv
          have hney : v ≠ y := by intro heq; subst heq; simp [hFy] at hv
          dsimp [σ']
          rw [update_noteq _ _ hney]
        exact C.LStage_mono F σ' (by omega) hFσ'
  | allStep Γ x B t hmem hdepth hfree child ih =>
    intro i σ hbound hσ hpass
    dsimp [RefTree.height] at hbound
    have hi : i ≤ h := by omega
    have hi1 : i + 1 ≤ h := by omega
    have hall : C.LStage i (NNFForm.all x B) σ := hpass (NNFForm.all x B) hmem
    dsimp [LStage] at hall
    simp only [hi, ite_true] at hall
    have htA : C.A (i + 1) (evalTerm C.jMap σ t) :=
      C.term_step t σ hi hdepth (fun v _ => hσ v)
    have hinst : C.LStage (i + 1) B (update σ x (evalTerm C.jMap σ t)) :=
      hall (i + 1) (by omega) hi1 (evalTerm C.jMap σ t) htA
    have hsub : C.LStage (i + 1) (B.subst x t) σ :=
      (C.LStage_subst x t B hfree (i + 1) σ).mpr hinst
    apply @ih (i + 1) σ (by omega)
    · intro v; exact C.A_mono (by omega) (by omega) (hσ v)
    · intro F hF
      rcases List.mem_cons.mp hF with rfl | hF'
      · exact hsub
      · exact C.LStage_mono F σ (by omega) (hpass F hF')

/-- Root Refutation Soundness (`transfer.tex`, lines 129–138):
    If `T` is a cut-free refutation of `Γ` of height `≤ h`, then the root list `Γ`
    cannot pass `L_0` under the empty-set default assignment `fun _ => C.emp`. -/
theorem refTree_root_unsat {U : Type u} {h d : Nat} (C : RankChain U h d)
    {Γ : List NNFForm} (T : RefTree d Γ) (hh : T.height ≤ h) :
    ¬ (∀ F : NNFForm, F ∈ Γ → C.LStage 0 F (fun _ => C.emp)) := by
  intro hpass
  exact C.refTree_no_pass T (i := 0) (fun _ => C.emp) (by omega) (fun _ => C.emp_in_A0) hpass

/-! ### Pure Elementary Chain Soundness (`transfer.tex`, lines 140–153) -/

/-- Relativized pure truth in rank `A_k`. -/
def PureTruth {U : Type u} {h d : Nat} (C : RankChain U h d) (k : Nat)
    (F : NNFForm) (σ : Nat → U) : Prop :=
  match F with
  | NNFForm.eqPos t₁ t₂ => evalTerm C.jMap σ t₁ = evalTerm C.jMap σ t₂
  | NNFForm.eqNeg t₁ t₂ => evalTerm C.jMap σ t₁ ≠ evalTerm C.jMap σ t₂
  | NNFForm.memPos t₁ t₂ => C.mem (evalTerm C.jMap σ t₁) (evalTerm C.jMap σ t₂)
  | NNFForm.memNeg t₁ t₂ => ¬ C.mem (evalTerm C.jMap σ t₁) (evalTerm C.jMap σ t₂)
  | NNFForm.conj F₁ F₂ => PureTruth C k F₁ σ ∧ PureTruth C k F₂ σ
  | NNFForm.disj F₁ F₂ => PureTruth C k F₁ σ ∨ PureTruth C k F₂ σ
  | NNFForm.ex x B => ∃ w : U, C.A k w ∧ PureTruth C k B (update σ x w)
  | NNFForm.all x B => ∀ w : U, C.A k w → PureTruth C k B (update σ x w)

/-- Elementary chain assumption `A_0 ≺ A_1 ≺ ... ≺ A_{h+1}` for pure formulas. -/
def IsPureElemChain {U : Type u} {h d : Nat} (C : RankChain U h d) : Prop :=
  ∀ (k : Nat) (F : NNFForm) (σ : Nat → U),
    k ≤ h →
    F.isPure = true →
    (∀ v : Nat, F.hasFree v = true → C.A k (σ v)) →
    (C.PureTruth k F σ ↔ C.PureTruth (k + 1) F σ)

/-- Multi-step pure elementarity `A_{k₁} ≺ A_{k₂}` for `k₁ ≤ k₂ ≤ h + 1`. -/
theorem PureTruth_step {U : Type u} {h d : Nat} (C : RankChain U h d)
    (helem : C.IsPureElemChain)
    {k₁ k₂ : Nat} (hle : k₁ ≤ k₂) (hk₂ : k₂ ≤ h + 1)
    (F : NNFForm) (hpure : F.isPure = true) (σ : Nat → U)
    (hσ : ∀ v : Nat, F.hasFree v = true → C.A k₁ (σ v)) :
    C.PureTruth k₁ F σ ↔ C.PureTruth k₂ F σ := by
  induction k₂ with
  | zero =>
    have hk0 : k₁ = 0 := by omega
    subst hk0
    exact Iff.rfl
  | succ k ih =>
    by_cases hkeq : k₁ = k + 1
    · subst hkeq; exact Iff.rfl
    · have hk₁le : k₁ ≤ k := by omega
      have ih1 := ih hk₁le (by omega)
      have hσk : ∀ v : Nat, F.hasFree v = true → C.A k (σ v) :=
        fun v hv => C.A_mono hk₁le (by omega) (hσ v hv)
      exact Iff.trans ih1 (helem k F σ (by omega) hpure hσk)

theorem maxJDepth_eq_zero_of_max {a b : Nat} (h : Nat.max a b = 0) : a = 0 ∧ b = 0 := by
  have ha : a ≤ Nat.max a b := Nat.le_max_left a b
  have hb : b ≤ Nat.max a b := Nat.le_max_right a b
  omega

theorem isPure_conj_left {F₁ F₂ : NNFForm} (h : (NNFForm.conj F₁ F₂).isPure = true) :
    F₁.isPure = true := by
  dsimp [NNFForm.isPure, NNFForm.maxJDepth] at h ⊢
  have h0 : Nat.max F₁.maxJDepth F₂.maxJDepth = 0 := eq_of_beq h
  exact beq_iff_eq.mpr (maxJDepth_eq_zero_of_max h0).1

theorem isPure_conj_right {F₁ F₂ : NNFForm} (h : (NNFForm.conj F₁ F₂).isPure = true) :
    F₂.isPure = true := by
  dsimp [NNFForm.isPure, NNFForm.maxJDepth] at h ⊢
  have h0 : Nat.max F₁.maxJDepth F₂.maxJDepth = 0 := eq_of_beq h
  exact beq_iff_eq.mpr (maxJDepth_eq_zero_of_max h0).2

theorem isPure_disj_left {F₁ F₂ : NNFForm} (h : (NNFForm.disj F₁ F₂).isPure = true) :
    F₁.isPure = true := by
  dsimp [NNFForm.isPure, NNFForm.maxJDepth] at h ⊢
  have h0 : Nat.max F₁.maxJDepth F₂.maxJDepth = 0 := eq_of_beq h
  exact beq_iff_eq.mpr (maxJDepth_eq_zero_of_max h0).1

theorem isPure_disj_right {F₁ F₂ : NNFForm} (h : (NNFForm.disj F₁ F₂).isPure = true) :
    F₂.isPure = true := by
  dsimp [NNFForm.isPure, NNFForm.maxJDepth] at h ⊢
  have h0 : Nat.max F₁.maxJDepth F₂.maxJDepth = 0 := eq_of_beq h
  exact beq_iff_eq.mpr (maxJDepth_eq_zero_of_max h0).2

/-- Pure Elementary Chain Soundness (`transfer.tex`, lines 140–146):
    For any pure NNF formula `F`, stage `i ≤ h`, and parameters `σ` in `A_{i+1}`,
    relativized truth `PureTruth (i + 1) F σ` in `A_{i+1}` implies `LStage i F σ`! -/
theorem pure_truth_imp_LStage {U : Type u} {h d : Nat} (C : RankChain U h d)
    (helem : C.IsPureElemChain) :
    ∀ (F : NNFForm), F.isPure = true →
      ∀ {i : Nat}, i ≤ h → ∀ (σ : Nat → U),
        (∀ v : Nat, F.hasFree v = true → C.A (i + 1) (σ v)) →
        C.PureTruth (i + 1) F σ →
        C.LStage i F σ
  | NNFForm.eqPos t₁ t₂, _, i, hi, σ, _, hpt => by
    dsimp [LStage, PureTruth] at hpt ⊢; simp [hi, hpt]
  | NNFForm.eqNeg t₁ t₂, _, i, hi, σ, _, hpt => by
    dsimp [LStage, PureTruth] at hpt ⊢; simp [hi, hpt]
  | NNFForm.memPos t₁ t₂, _, i, hi, σ, _, hpt => by
    dsimp [LStage, PureTruth] at hpt ⊢; simp [hi, hpt]
  | NNFForm.memNeg t₁ t₂, _, i, hi, σ, _, hpt => by
    dsimp [LStage, PureTruth] at hpt ⊢; simp [hi, hpt]
  | NNFForm.conj F₁ F₂, hpure, i, hi, σ, hσ, hpt => by
    have hpA : F₁.isPure = true := isPure_conj_left hpure
    have hpB : F₂.isPure = true := isPure_conj_right hpure
    dsimp [LStage, PureTruth] at hpt ⊢
    simp only [hi, ite_true]
    refine ⟨pure_truth_imp_LStage C helem F₁ hpA hi σ
      (fun v hv => hσ v (by simp [NNFForm.hasFree, hv])) hpt.1,
      pure_truth_imp_LStage C helem F₂ hpB hi σ
      (fun v hv => hσ v (by simp [NNFForm.hasFree, hv])) hpt.2⟩
  | NNFForm.disj F₁ F₂, hpure, i, hi, σ, hσ, hpt => by
    have hpA : F₁.isPure = true := isPure_disj_left hpure
    have hpB : F₂.isPure = true := isPure_disj_right hpure
    dsimp [LStage, PureTruth] at hpt ⊢
    simp only [hi, ite_true]
    exact hpt.elim
      (fun hA => Or.inl (pure_truth_imp_LStage C helem F₁ hpA hi σ
        (fun v hv => hσ v (by simp [NNFForm.hasFree, hv])) hA))
      (fun hB => Or.inr (pure_truth_imp_LStage C helem F₂ hpB hi σ
        (fun v hv => hσ v (by simp [NNFForm.hasFree, hv])) hB))
  | NNFForm.ex x B, hpure, i, hi, σ, hσ, hpt => by
    have hpB : B.isPure = true := hpure
    dsimp [LStage, PureTruth] at hpt ⊢
    simp only [hi, ite_true]
    obtain ⟨w, hwA, hwB⟩ := hpt
    refine ⟨w, hwA, ?_⟩
    by_cases hi1 : i + 1 ≤ h
    · have hσw : ∀ v : Nat, B.hasFree v = true → C.A (i + 1) (update σ x w v) := by
        intro v hv
        by_cases hvx : v = x
        · subst hvx; rw [update_same]; exact hwA
        · rw [update_noteq _ _ hvx]
          apply hσ v
          dsimp [NNFForm.hasFree]; rw [beq_false_of_ne hvx]; exact hv
      have hpt2 : C.PureTruth (i + 2) B (update σ x w) :=
        (helem (i + 1) B (update σ x w) hi1 hpB hσw).mp hwB
      have hσw2 : ∀ v : Nat, B.hasFree v = true → C.A (i + 2) (update σ x w v) :=
        fun v hv => C.A_mono (by omega) (by omega) (hσw v hv)
      exact pure_truth_imp_LStage C helem B hpB hi1 (update σ x w) hσw2 hpt2
    · exact C.LStage_gt_h hi1 B (update σ x w)
  | NNFForm.all x B, hpure, i, hi, σ, hσ, hpt => by
    have hpB : B.isPure = true := hpure
    dsimp [LStage]
    simp only [hi, ite_true]
    intro k hik hkh w hwAk
    have hpt_k1 : C.PureTruth (k + 1) (NNFForm.all x B) σ :=
      (C.PureTruth_step helem (by omega : i + 1 ≤ k + 1) (by omega : k + 1 ≤ h + 1)
        (NNFForm.all x B) hpure σ hσ).mp hpt
    have hwAk1 : C.A (k + 1) w := C.A_mono (by omega) (by omega) hwAk
    have hBw : C.PureTruth (k + 1) B (update σ x w) := hpt_k1 w hwAk1
    have hσwk1 : ∀ v : Nat, B.hasFree v = true → C.A (k + 1) (update σ x w v) := by
      intro v hv
      by_cases hvx : v = x
      · subst hvx; rw [update_same]; exact hwAk1
      · rw [update_noteq _ _ hvx]
        have hvi1 : C.A (i + 1) (σ v) := by
          apply hσ v; dsimp [NNFForm.hasFree]; rw [beq_false_of_ne hvx]; exact hv
        exact C.A_mono (by omega) (by omega) hvi1
    exact pure_truth_imp_LStage C helem B hpB hkh (update σ x w) hσwk1 hBw

theorem PureTruth_dual_iff {U : Type u} {h d : Nat} (C : RankChain U h d) (k : Nat) :
    ∀ (F : NNFForm) (σ : Nat → U), C.PureTruth k F.dual σ ↔ ¬ C.PureTruth k F σ
  | NNFForm.eqPos _ _, _ => Iff.rfl
  | NNFForm.eqNeg _ _, _ => ⟨fun h hne => hne h, fun h => Classical.byContradiction (fun hn => h hn)⟩
  | NNFForm.memPos _ _, _ => Iff.rfl
  | NNFForm.memNeg _ _, _ => ⟨fun h hne => hne h, fun h => Classical.byContradiction (fun hn => h hn)⟩
  | NNFForm.conj F₁ F₂, σ => by
    dsimp [NNFForm.dual, PureTruth]
    rw [PureTruth_dual_iff C k F₁ σ, PureTruth_dual_iff C k F₂ σ]
    constructor
    · rintro (hna | hnb) ⟨ha, hb⟩
      · exact hna ha
      · exact hnb hb
    · intro hnab
      by_cases ha : C.PureTruth k F₁ σ
      · exact Or.inr (fun hb => hnab ⟨ha, hb⟩)
      · exact Or.inl ha
  | NNFForm.disj F₁ F₂, σ => by
    dsimp [NNFForm.dual, PureTruth]
    rw [PureTruth_dual_iff C k F₁ σ, PureTruth_dual_iff C k F₂ σ]
    exact ⟨fun ⟨hna, hnb⟩ h => h.elim hna hnb,
      fun h => ⟨fun ha => h (Or.inl ha), fun hb => h (Or.inr hb)⟩⟩
  | NNFForm.ex x B, σ => by
    dsimp [NNFForm.dual, PureTruth]
    constructor
    · intro hall ⟨w, hwA, hwB⟩
      exact (PureTruth_dual_iff C k B (update σ x w)).mp (hall w hwA) hwB
    · intro hnex w hwA
      exact (PureTruth_dual_iff C k B (update σ x w)).mpr (fun hwB => hnex ⟨w, hwA, hwB⟩)
  | NNFForm.all x B, σ => by
    dsimp [NNFForm.dual, PureTruth]
    constructor
    · rintro ⟨w, hwA, hwB⟩ hall
      exact (PureTruth_dual_iff C k B (update σ x w)).mp hwB (hall w hwA)
    · intro hnall
      refine Classical.byContradiction (fun hno => hnall (fun w hwA => ?_))
      refine Classical.byContradiction (fun hnw => hno ⟨w, hwA, ?_⟩)
      exact (PureTruth_dual_iff C k B (update σ x w)).mpr hnw

theorem isPure_dual : ∀ F : NNFForm, F.dual.isPure = F.isPure := by
  suffices hmax : ∀ F : NNFForm, F.dual.maxJDepth = F.maxJDepth by
    intro F; dsimp [NNFForm.isPure]; rw [hmax F]
  intro F
  induction F with
  | eqPos _ _ => rfl
  | eqNeg _ _ => rfl
  | memPos _ _ => rfl
  | memNeg _ _ => rfl
  | conj F₁ F₂ ihA ihB => dsimp [NNFForm.dual, NNFForm.maxJDepth]; rw [ihA, ihB]
  | disj F₁ F₂ ihA ihB => dsimp [NNFForm.dual, NNFForm.maxJDepth]; rw [ihA, ihB]
  | ex _ B ihB => dsimp [NNFForm.dual, NNFForm.maxJDepth]; exact ihB
  | all _ B ihB => dsimp [NNFForm.dual, NNFForm.maxJDepth]; exact ihB

/-- Pure Elementarity Axiom Soundness (`transfer.tex`, lines 147–153). -/
theorem elementarity_biconditional_passes_LStage
    {U : Type u} {h d : Nat} (C : RankChain U h d)
    (helem : C.IsPureElemChain)
    {i : Nat} (hi : i ≤ h)
    (φ φj : NNFForm) (hpure : φ.isPure = true)
    (σ : Nat → U)
    (hσ : ∀ v : Nat, φ.hasFree v = true → C.A i (σ v))
    (hjA : ∀ v : Nat, φ.hasFree v = true → C.A (i + 1) (C.jMap (σ v)))
    (hφj_pos : C.LStage i φ (fun v => C.jMap (σ v)) → C.LStage i φj σ)
    (hφj_neg : C.LStage i φ.dual (fun v => C.jMap (σ v)) → C.LStage i φj.dual σ)
    (hj_elem : C.PureTruth (i + 1) φ σ ↔ C.PureTruth (i + 1) φ (fun v => C.jMap (σ v))) :
    C.LStage i (NNFForm.conj (NNFForm.disj φ.dual φj) (NNFForm.disj φj.dual φ)) σ := by
  dsimp [LStage]
  simp only [hi, ite_true]
  have hσ1 : ∀ v : Nat, φ.hasFree v = true → C.A (i + 1) (σ v) :=
    fun v hv => C.A_mono (by omega) (by omega) (hσ v hv)
  by_cases hpt : C.PureTruth (i + 1) φ σ
  · have hpt_j : C.PureTruth (i + 1) φ (fun v => C.jMap (σ v)) := hj_elem.mp hpt
    have hLφ : C.LStage i φ σ := C.pure_truth_imp_LStage helem φ hpure hi σ hσ1 hpt
    have hLφ_j : C.LStage i φ (fun v => C.jMap (σ v)) :=
      C.pure_truth_imp_LStage helem φ hpure hi (fun v => C.jMap (σ v)) hjA hpt_j
    exact ⟨Or.inr (hφj_pos hLφ_j), Or.inr hLφ⟩
  · have hpt_neg : C.PureTruth (i + 1) φ.dual σ :=
      (C.PureTruth_dual_iff (i + 1) φ σ).mpr hpt
    have hpt_j_neg : C.PureTruth (i + 1) φ.dual (fun v => C.jMap (σ v)) :=
      (C.PureTruth_dual_iff (i + 1) φ (fun v => C.jMap (σ v))).mpr (fun h => hpt (hj_elem.mpr h))
    have hpure_dual : φ.dual.isPure = true := by rw [isPure_dual]; exact hpure
    have hσ1_dual : ∀ v : Nat, φ.dual.hasFree v = true → C.A (i + 1) (σ v) := by
      intro v hv; rw [NNFForm.hasFree_dual] at hv; exact hσ1 v hv
    have hjA_dual : ∀ v : Nat, φ.dual.hasFree v = true → C.A (i + 1) (C.jMap (σ v)) := by
      intro v hv; rw [NNFForm.hasFree_dual] at hv; exact hjA v hv
    have hLφ_neg : C.LStage i φ.dual σ :=
      C.pure_truth_imp_LStage helem φ.dual hpure_dual hi σ hσ1_dual hpt_neg
    have hLφ_j_neg : C.LStage i φ.dual (fun v => C.jMap (σ v)) :=
      C.pure_truth_imp_LStage helem φ.dual hpure_dual hi (fun v => C.jMap (σ v)) hjA_dual hpt_j_neg
    exact ⟨Or.inl hLφ_neg, Or.inl (hφj_neg hLφ_j_neg)⟩

/-! ### Bounded Formulas with `j` and Bounded Separation (`transfer.tex`, lines 155–169) -/

/-- Inductive characterization of `d`-bounded NNF formulas in `{=, ∈, j}`
    (`conventions.tex`, lines 14–17; `transfer.tex`, lines 155–163). -/
inductive IsBoundedJ (d : Nat) : NNFForm → Prop where
  | eqPos (t₁ t₂ : Term) :
      t₁.jDepth ≤ d → t₂.jDepth ≤ d → IsBoundedJ d (NNFForm.eqPos t₁ t₂)
  | eqNeg (t₁ t₂ : Term) :
      t₁.jDepth ≤ d → t₂.jDepth ≤ d → IsBoundedJ d (NNFForm.eqNeg t₁ t₂)
  | memPos (t₁ t₂ : Term) :
      t₁.jDepth ≤ d → t₂.jDepth ≤ d → IsBoundedJ d (NNFForm.memPos t₁ t₂)
  | memNeg (t₁ t₂ : Term) :
      t₁.jDepth ≤ d → t₂.jDepth ≤ d → IsBoundedJ d (NNFForm.memNeg t₁ t₂)
  | conj {F₁ F₂ : NNFForm} :
      IsBoundedJ d F₁ → IsBoundedJ d F₂ → IsBoundedJ d (NNFForm.conj F₁ F₂)
  | disj {F₁ F₂ : NNFForm} :
      IsBoundedJ d F₁ → IsBoundedJ d F₂ → IsBoundedJ d (NNFForm.disj F₁ F₂)
  | bex (x : Nat) (t : Term) {B : NNFForm} :
      t.jDepth ≤ d → t.hasVar x = false → IsBoundedJ d B →
      IsBoundedJ d (NNFForm.ex x (NNFForm.conj (NNFForm.memPos (Term.var x) t) B))
  | ball (x : Nat) (t : Term) {B : NNFForm} :
      t.jDepth ≤ d → t.hasVar x = false → IsBoundedJ d B →
      IsBoundedJ d (NNFForm.all x (NNFForm.disj (NNFForm.memNeg (Term.var x) t) B))

theorem IsBoundedJ.dual {d : Nat} {F : NNFForm} (hbd : IsBoundedJ d F) :
    IsBoundedJ d F.dual := by
  induction hbd with
  | eqPos t₁ t₂ h1 h2 => exact IsBoundedJ.eqNeg t₁ t₂ h1 h2
  | eqNeg t₁ t₂ h1 h2 => exact IsBoundedJ.eqPos t₁ t₂ h1 h2
  | memPos t₁ t₂ h1 h2 => exact IsBoundedJ.memNeg t₁ t₂ h1 h2
  | memNeg t₁ t₂ h1 h2 => exact IsBoundedJ.memPos t₁ t₂ h1 h2
  | conj _ _ ihA ihB => exact IsBoundedJ.disj ihA ihB
  | disj _ _ ihA ihB => exact IsBoundedJ.conj ihA ihB
  | bex x t htd hxno _ ihB => exact IsBoundedJ.ball x t htd hxno ihB
  | ball x t htd hxno _ ihB => exact IsBoundedJ.bex x t htd hxno ihB

/-- Bounded-`j` Formula Soundness (`transfer.tex`, lines 155–161):
    For any `d`-bounded formula `F` with `j`, stage `i`, and assignment `σ` mapping
    free variables of `F` into `A_i` (when `i ≤ h`), actual truth `evalForm C.mem C.jMap F σ`
    implies `C.LStage i F σ`! -/
theorem bounded_truth_imp_LStage {U : Type u} {h d : Nat} (C : RankChain U h d)
    {F : NNFForm} (hbd : IsBoundedJ d F) :
    ∀ (i : Nat) (σ : Nat → U),
      (i ≤ h → ∀ v : Nat, F.hasFree v = true → C.A i (σ v)) →
      evalForm C.mem C.jMap F σ →
      C.LStage i F σ := by
  induction hbd with
  | eqPos t₁ t₂ _ _ =>
    intro i σ _ hev; dsimp [LStage, evalForm] at hev ⊢; by_cases hi : i ≤ h <;> simp [hi, hev]
  | eqNeg t₁ t₂ _ _ =>
    intro i σ _ hev; dsimp [LStage, evalForm] at hev ⊢; by_cases hi : i ≤ h <;> simp [hi, hev]
  | memPos t₁ t₂ _ _ =>
    intro i σ _ hev; dsimp [LStage, evalForm] at hev ⊢; by_cases hi : i ≤ h <;> simp [hi, hev]
  | memNeg t₁ t₂ _ _ =>
    intro i σ _ hev; dsimp [LStage, evalForm] at hev ⊢; by_cases hi : i ≤ h <;> simp [hi, hev]
  | conj _ _ ihA ihB =>
    intro i σ hσ hev
    by_cases hi : i ≤ h
    · dsimp [LStage, evalForm] at hev ⊢
      simp only [hi, ite_true]
      exact ⟨ihA i σ (fun _ v hv => hσ hi v (by simp [NNFForm.hasFree, hv])) hev.1,
        ihB i σ (fun _ v hv => hσ hi v (by simp [NNFForm.hasFree, hv])) hev.2⟩
    · exact C.LStage_gt_h hi _ σ
  | disj _ _ ihA ihB =>
    intro i σ hσ hev
    by_cases hi : i ≤ h
    · dsimp [LStage, evalForm] at hev ⊢
      simp only [hi, ite_true]
      exact hev.elim
        (fun hA => Or.inl (ihA i σ (fun _ v hv => hσ hi v (by simp [NNFForm.hasFree, hv])) hA))
        (fun hB => Or.inr (ihB i σ (fun _ v hv => hσ hi v (by simp [NNFForm.hasFree, hv])) hB))
    · exact C.LStage_gt_h hi _ σ
  | @bex x t B htd hxno _ ihB =>
    intro i σ hσ hev
    by_cases hi : i ≤ h
    · dsimp [evalForm] at hev
      obtain ⟨w, hmem_wt, hevB⟩ := hev
      have hwx : evalTerm C.jMap (update σ x w) (Term.var x) = w := update_same σ x w
      rw [hwx] at hmem_wt
      have ht_eq : evalTerm C.jMap (update σ x w) t = evalTerm C.jMap σ t :=
        evalTerm_congr C.jMap t (fun v hv => by
          have hvne : v ≠ x := by intro heq; subst heq; simp [hxno] at hv
          exact update_noteq σ w hvne)
      have ht_in_Ai1 : C.A (i + 1) (evalTerm C.jMap σ t) := by
        apply C.term_step t σ hi htd
        intro v hv
        apply hσ hi v
        have hvne : v ≠ x := by intro heq; subst heq; simp [hxno] at hv
        dsimp [NNFForm.hasFree, Term.hasVar]
        rw [beq_false_of_ne hvne]
        simp [hv]
      have hw_in_Ai1 : C.A (i + 1) w :=
        C.A_trans (by omega) ht_in_Ai1 (ht_eq ▸ hmem_wt)
      dsimp [LStage]
      simp only [hi, ite_true]
      refine ⟨w, hw_in_Ai1, ?_⟩
      by_cases hi1 : i + 1 ≤ h
      · simp only [hi1, ite_true]
        have hmem_lit : C.mem (evalTerm C.jMap (update σ x w) (Term.var x))
            (evalTerm C.jMap (update σ x w) t) := by
          rw [hwx]; exact hmem_wt
        refine ⟨hmem_lit, ihB (i + 1) (update σ x w) ?_ hevB⟩
        intro _ v hv
        by_cases hvx : v = x
        · subst hvx; rw [update_same]; exact hw_in_Ai1
        · rw [update_noteq _ _ hvx]
          have hvi : C.A i (σ v) := by
            apply hσ hi v
            dsimp [NNFForm.hasFree, Term.hasVar]
            rw [beq_false_of_ne hvx]
            simp [hv]
          exact C.A_mono (by omega) (by omega) hvi
      · simp [hi1]
    · exact C.LStage_gt_h hi _ σ
  | @ball x t B htd hxno _ ihB =>
    intro i σ hσ hev
    by_cases hi : i ≤ h
    · dsimp [LStage]
      simp only [hi, ite_true]
      intro k hik hkh w hwAk
      simp only [hkh, ite_true]
      by_cases hmem_wt : C.mem (evalTerm C.jMap (update σ x w) (Term.var x))
          (evalTerm C.jMap (update σ x w) t)
      · right
        have hev_inst : ¬ C.mem (evalTerm C.jMap (update σ x w) (Term.var x))
            (evalTerm C.jMap (update σ x w) t) ∨
            evalForm C.mem C.jMap B (update σ x w) := hev w
        rcases hev_inst with hnot | hevB
        · exact False.elim (hnot hmem_wt)
        · apply ihB k (update σ x w) _ hevB
          intro _ v hv
          by_cases hvx : v = x
          · subst hvx; rw [update_same]; exact hwAk
          · rw [update_noteq _ _ hvx]
            have hvi : C.A i (σ v) := by
              apply hσ hi v
              dsimp [NNFForm.hasFree, Term.hasVar]
              rw [beq_false_of_ne hvx]
              simp [hv]
            exact C.A_mono hik (by omega) hvi
      · exact Or.inl hmem_wt
    · exact C.LStage_gt_h hi _ σ

/-- Bounded Separation with `j` passes `LStage i` (`transfer.tex`, lines 164–169). -/
theorem bounded_separation_passes_LStage
    {U : Type u} {h d : Nat} (C : RankChain U h d)
    {θ : NNFForm} (hbd : IsBoundedJ d θ)
    (va vb vz : Nat) (hab : vz ≠ va) (hbz : vz ≠ vb) (hba : vb ≠ va)
    (hb_fresh : θ.hasFree vb = false)
    {i : Nat} (σ : Nat → U)
    (hparams : i ≤ h → ∀ v : Nat, v ≠ vz → θ.hasFree v = true → C.A i (σ v))
    (hsep : i ≤ h → ∃ b : U, C.A i b ∧
      ∀ u : U, C.mem u b ↔ (C.mem u (σ va) ∧ evalForm C.mem C.jMap θ (update σ vz u))) :
    C.LStage i
      (NNFForm.ex vb
        (NNFForm.all vz
          (NNFForm.conj
            (NNFForm.disj (NNFForm.memNeg (Term.var vz) (Term.var vb))
              (NNFForm.conj (NNFForm.memPos (Term.var vz) (Term.var va)) θ))
            (NNFForm.disj
              (NNFForm.disj (NNFForm.memNeg (Term.var vz) (Term.var va)) θ.dual)
              (NNFForm.memPos (Term.var vz) (Term.var vb)))))) σ := by
  by_cases hi : i ≤ h
  · obtain ⟨b, hbAi, hb_iff⟩ := hsep hi
    dsimp [LStage]
    simp only [hi, ite_true]
    refine ⟨b, C.A_mono (by omega) (by omega) hbAi, ?_⟩
    by_cases hi1 : i + 1 ≤ h
    · simp only [hi1, ite_true]
      intro k _ hkh u huAk
      simp only [hkh, ite_true]
      let σ₂ : Nat → U := update (update σ vb b) vz u
      have hσ₂_z : evalTerm C.jMap σ₂ (Term.var vz) = u := update_same _ vz u
      have hσ₂_b : evalTerm C.jMap σ₂ (Term.var vb) = b := by
        dsimp [evalTerm, σ₂]; rw [update_noteq _ _ hbz.symm, update_same]
      have hσ₂_a : evalTerm C.jMap σ₂ (Term.var va) = σ va := by
        dsimp [evalTerm, σ₂]
        rw [update_noteq _ _ (Ne.symm hab), update_noteq _ _ (Ne.symm hba)]
      change ((¬ C.mem (evalTerm C.jMap σ₂ (Term.var vz)) (evalTerm C.jMap σ₂ (Term.var vb))) ∨
          (C.mem (evalTerm C.jMap σ₂ (Term.var vz)) (evalTerm C.jMap σ₂ (Term.var va)) ∧
            C.LStage k θ σ₂)) ∧
        (((¬ C.mem (evalTerm C.jMap σ₂ (Term.var vz)) (evalTerm C.jMap σ₂ (Term.var va))) ∨
            C.LStage k θ.dual σ₂) ∨
          C.mem (evalTerm C.jMap σ₂ (Term.var vz)) (evalTerm C.jMap σ₂ (Term.var vb)))
      rw [hσ₂_z, hσ₂_b, hσ₂_a]
      have hσ₂_θ_A : ∀ v : Nat, θ.hasFree v = true → C.A k (σ₂ v) := by
        intro v hv
        by_cases hvz : v = vz
        · subst hvz; dsimp [σ₂]; rw [update_same]; exact huAk
        · have hvnb : v ≠ vb := by intro heq; subst heq; simp [hb_fresh] at hv
          dsimp [σ₂]
          rw [update_noteq _ _ hvz, update_noteq _ _ hvnb]
          exact C.A_mono (by omega : i ≤ k) (by omega : k ≤ h + 1) (hparams hi v hvz hv)
      have heval_eq : evalForm C.mem C.jMap θ σ₂ ↔ evalForm C.mem C.jMap θ (update σ vz u) := by
        suffices hcongr : ∀ (F : NNFForm) (τ₁ τ₂ : Nat → U),
            (∀ v : Nat, F.hasFree v = true → τ₁ v = τ₂ v) →
            (evalForm C.mem C.jMap F τ₁ ↔ evalForm C.mem C.jMap F τ₂) by
          apply hcongr θ σ₂ (update σ vz u)
          intro v hv
          by_cases hvz : v = vz
          · subst hvz; dsimp [σ₂]; rw [update_same, update_same]
          · have hvnb : v ≠ vb := by intro heq; subst heq; simp [hb_fresh] at hv
            dsimp [σ₂]
            rw [update_noteq _ _ hvz, update_noteq _ _ hvnb, update_noteq _ _ hvz]
        intro F
        induction F with
        | eqPos t₁ t₂ =>
          intro τ₁ τ₂ hfg; dsimp [evalForm]
          rw [evalTerm_congr C.jMap t₁ (fun v hv => hfg v (by simp [NNFForm.hasFree, hv])),
              evalTerm_congr C.jMap t₂ (fun v hv => hfg v (by simp [NNFForm.hasFree, hv]))]
        | eqNeg t₁ t₂ =>
          intro τ₁ τ₂ hfg; dsimp [evalForm]
          rw [evalTerm_congr C.jMap t₁ (fun v hv => hfg v (by simp [NNFForm.hasFree, hv])),
              evalTerm_congr C.jMap t₂ (fun v hv => hfg v (by simp [NNFForm.hasFree, hv]))]
        | memPos t₁ t₂ =>
          intro τ₁ τ₂ hfg; dsimp [evalForm]
          rw [evalTerm_congr C.jMap t₁ (fun v hv => hfg v (by simp [NNFForm.hasFree, hv])),
              evalTerm_congr C.jMap t₂ (fun v hv => hfg v (by simp [NNFForm.hasFree, hv]))]
        | memNeg t₁ t₂ =>
          intro τ₁ τ₂ hfg; dsimp [evalForm]
          rw [evalTerm_congr C.jMap t₁ (fun v hv => hfg v (by simp [NNFForm.hasFree, hv])),
              evalTerm_congr C.jMap t₂ (fun v hv => hfg v (by simp [NNFForm.hasFree, hv]))]
        | conj F₁ F₂ ihA ihB =>
          intro τ₁ τ₂ hfg; dsimp [evalForm]
          rw [ihA τ₁ τ₂ (fun v hv => hfg v (by simp [NNFForm.hasFree, hv])),
              ihB τ₁ τ₂ (fun v hv => hfg v (by simp [NNFForm.hasFree, hv]))]
        | disj F₁ F₂ ihA ihB =>
          intro τ₁ τ₂ hfg; dsimp [evalForm]
          rw [ihA τ₁ τ₂ (fun v hv => hfg v (by simp [NNFForm.hasFree, hv])),
              ihB τ₁ τ₂ (fun v hv => hfg v (by simp [NNFForm.hasFree, hv]))]
        | ex x B ihB =>
          intro τ₁ τ₂ hfg; dsimp [evalForm]
          have hsub : ∀ w : U, evalForm C.mem C.jMap B (update τ₁ x w) ↔
              evalForm C.mem C.jMap B (update τ₂ x w) := by
            intro w; apply ihB; intro v hv
            by_cases hvx : v = x
            · subst hvx; rw [update_same, update_same]
            · rw [update_noteq _ _ hvx, update_noteq _ _ hvx]
              apply hfg v; dsimp [NNFForm.hasFree]; rw [beq_false_of_ne hvx]; exact hv
          exact ⟨fun ⟨w, hw⟩ => ⟨w, (hsub w).mp hw⟩, fun ⟨w, hw⟩ => ⟨w, (hsub w).mpr hw⟩⟩
        | all x B ihB =>
          intro τ₁ τ₂ hfg; dsimp [evalForm]
          have hsub : ∀ w : U, evalForm C.mem C.jMap B (update τ₁ x w) ↔
              evalForm C.mem C.jMap B (update τ₂ x w) := by
            intro w; apply ihB; intro v hv
            by_cases hvx : v = x
            · subst hvx; rw [update_same, update_same]
            · rw [update_noteq _ _ hvx, update_noteq _ _ hvx]
              apply hfg v; dsimp [NNFForm.hasFree]; rw [beq_false_of_ne hvx]; exact hv
          exact ⟨fun hall w => (hsub w).mp (hall w), fun hall w => (hsub w).mpr (hall w)⟩
      by_cases hub : C.mem u b
      · obtain ⟨hua, hev⟩ := (hb_iff u).mp hub
        have hev₂ : evalForm C.mem C.jMap θ σ₂ := heval_eq.mpr hev
        have hLθ : C.LStage k θ σ₂ :=
          C.bounded_truth_imp_LStage hbd k σ₂ (fun _ => hσ₂_θ_A) hev₂
        exact ⟨Or.inr ⟨hua, hLθ⟩, Or.inr hub⟩
      · refine ⟨Or.inl hub, ?_⟩
        by_cases hua : C.mem u (σ va)
        · have hnev : ¬ evalForm C.mem C.jMap θ (update σ vz u) :=
            fun hev => hub ((hb_iff u).mpr ⟨hua, hev⟩)
          have hev_dual : evalForm C.mem C.jMap θ.dual σ₂ :=
            (evalForm_dual_iff C.mem C.jMap θ σ₂).mpr (fun h => hnev (heval_eq.mp h))
          have hσ₂_dual_A : ∀ v : Nat, θ.dual.hasFree v = true → C.A k (σ₂ v) := by
            intro v hv; rw [NNFForm.hasFree_dual] at hv; exact hσ₂_θ_A v hv
          have hLdual : C.LStage k θ.dual σ₂ :=
            C.bounded_truth_imp_LStage hbd.dual k σ₂ (fun _ => hσ₂_dual_A) hev_dual
          exact Or.inl (Or.inr hLdual)
        · exact Or.inl (Or.inl hua)
    · simp [hi1]
  · exact C.LStage_gt_h hi _ σ

end RankChain

/-! ### Concrete Non-Vacuity Witness for `RankChain` and `RefTree` -/

namespace StageTruthDemo

/-- Concrete finite-ordinal rank chain on `Nat` (`x ∈ y ↔ x < y`, `jMap x = x + 1`,
    `A i x ↔ x < 2 + i * (d + 1)`) witnessing `RankChain Nat h d`. -/
def natRankChain (h d : Nat) : RankChain Nat h d where
  mem := fun x y => x < y
  jMap := fun x => x + 1
  A := fun i x => x < 2 + i * (d + 1)
  emp := 0
  emp_in_A0 := by omega
  A_mono := by
    intro i k x hik _ hx
    have hmul : i * (d + 1) ≤ k * (d + 1) := Nat.mul_le_mul_right (d + 1) hik
    omega
  A_trans := by
    intro i x y _ hx hyx
    omega
  term_step := by
    intro i t σ _ htd hσ
    have hval : ∀ s : Term, (∀ v : Nat, s.hasVar v = true → σ v < 2 + i * (d + 1)) →
        evalTerm (fun x => x + 1) σ s < 2 + i * (d + 1) + s.jDepth := by
      intro s
      induction s with
      | var v =>
        intro hs
        have hv : σ v < 2 + i * (d + 1) := hs v (by simp [Term.hasVar])
        dsimp [evalTerm, Term.jDepth]
        omega
      | appJ s ih =>
        intro hs
        have hprev := ih hs
        dsimp [evalTerm, Term.jDepth]
        omega
    have hlt := hval t hσ
    have hmul : (i + 1) * (d + 1) = i * (d + 1) + (d + 1) := Nat.succ_mul i (d + 1)
    omega

abbrev demoFex : NNFForm :=
  NNFForm.ex 0 (NNFForm.eqPos (Term.appJ (Term.var 0)) (Term.var 0))

abbrev demoFall : NNFForm :=
  NNFForm.all 1 (NNFForm.eqNeg (Term.appJ (Term.var 1)) (Term.var 1))

abbrev demoRoot : NNFForm :=
  NNFForm.conj demoFex demoFall

/-- Concrete cut-free refutation tree of height 3 refuting `∃ x (j(x) = x) ∧ ∀ y (j(y) ≠ y)`
    and witnessing `refTree_root_unsat` on `natRankChain 3 1`. -/
def sampleRefTree : RefTree 1 [demoRoot] :=
  let Lpos := NNFForm.eqPos (Term.appJ (Term.var 2)) (Term.var 2)
  let Lneg := NNFForm.eqNeg (Term.appJ (Term.var 2)) (Term.var 2)
  RefTree.conjStep [demoRoot] demoFex demoFall (List.Mem.head _)
    (RefTree.exStep [demoFex, demoFall, demoRoot] 0
      (NNFForm.eqPos (Term.appJ (Term.var 0)) (Term.var 0)) 2
      (List.Mem.head _)
      (by
        intro F hF
        rcases List.mem_cons.mp hF with rfl | h1
        · rfl
        · rcases List.mem_cons.mp h1 with rfl | h2
          · rfl
          · rcases List.mem_cons.mp h2 with rfl | h3
            · rfl
            · cases h3)
      rfl
      (RefTree.allStep [Lpos, demoFex, demoFall, demoRoot] 1
        (NNFForm.eqNeg (Term.appJ (Term.var 1)) (Term.var 1)) (Term.var 2)
        (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
        (Nat.zero_le 1)
        rfl
        (RefTree.leaf [Lneg, Lpos, demoFex, demoFall, demoRoot] Lpos
          rfl
          (List.Mem.tail _ (List.Mem.head _))
          (List.Mem.head _))))

theorem sampleRefTree_height : sampleRefTree.height = 3 := rfl

theorem sampleRefTree_unsat :
    ¬ (∀ F : NNFForm, F ∈ [demoRoot] → (natRankChain 3 1).LStage 0 F (fun _ => 0)) :=
  (natRankChain 3 1).refTree_root_unsat sampleRefTree (by rw [sampleRefTree_height]; exact Nat.le_refl 3)

end StageTruthDemo

end LaverMetatheoryCore
