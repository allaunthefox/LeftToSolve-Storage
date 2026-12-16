/-
  LaverChoicelessForcing/WoodinCollapse.lean
  Section 15.1 (lines 3052–3067) & Section 15.2 `Lemma 15.1` (lines 3068–3148)
  of `lt-n-huge-en.tex`:
  - Canonical lexicographical well-ordering `lexLt` on `d × ν` (irreflexivity, transitivity,
    trichotomy, and constructive `Acc`-based well-foundedness `lexLt_wf`);
  - Uniqueness of canonical well-order collapse (`canonical_wellOrder_collapse_unique`);
  - Woodin partial-function collapse `R(d, ν)` with fibre rank constraint `t(u, v) ∈ V_{v+1}`
    and domain size `< d`, ordered by reverse extension (`t' ≤ t ↔ t ⊆ t'`);
  - Choiceless `< d`-sized pairwise-compatible union (`woodin_union_is_condition`);
  - Column density (`woodin_column_dense_extend`) and generic rank injection into `d`
    via least row occurrence (`woodin_generic_injects_rank`);
  - Column-splitting isomorphism `R(d, κ₁) ≅ R(d, δ) × T_{[δ, κ₁)}` (`woodin_split_iso`),
    pointwise fixation of `R(d, δ)` (`woodin_left_factor_fixed`), earliest-name well-ordering
    (`wellOrder_from_earliest_name`), regularity preservation (`lemma15_1_preserves_delta_regular`),
    and the `Lemma 15.1` `d`-step self-jump Dependent Choice transfer (`lemma15_1_self_jump_transfer`).
  All theorems are proved strictly constructively (`[]` zero axioms).
-/
import LaverChoicelessForcing.DependentChoice

namespace LaverChoicelessForcing

universe u u₁ v w

/-! ## 1. Constructive Order Comparison and Canonical Lexicographical Well-Ordering -/

/-- Type-valued trichotomy comparison for well-ordered ordinals. -/
inductive OrderCmp {α : Type u} (lt : α → α → Prop) (x y : α) : Type u where
  | lt (h : lt x y)
  | eq (h : x = y)
  | gt (h : lt y x)

/-- Canonical lexicographical strict order on `A × B` (`d × ν`). -/
def lexLt {A : Type u} {B : Type u₁} (ltA : A → A → Prop) (ltB : B → B → Prop)
    (p q : A × B) : Prop :=
  ltA p.1 q.1 ∨ (p.1 = q.1 ∧ ltB p.2 q.2)

/-- Irreflexivity of `lexLt` (`[]` zero axioms). -/
theorem lexLt_irrefl {A : Type u} {B : Type u₁}
    {ltA : A → A → Prop} {ltB : B → B → Prop}
    (hIrreflA : ∀ a : A, ¬ ltA a a) (hIrreflB : ∀ b : B, ¬ ltB b b) :
    ∀ p : A × B, ¬ lexLt ltA ltB p p := by
  intro p h
  cases h with
  | inl ha => exact hIrreflA p.1 ha
  | inr hb => exact hIrreflB p.2 hb.2

/-- Transitivity of `lexLt` (`[]` zero axioms). -/
theorem lexLt_trans {A : Type u} {B : Type u₁}
    {ltA : A → A → Prop} {ltB : B → B → Prop}
    (hTransA : ∀ {a₁ a₂ a₃ : A}, ltA a₁ a₂ → ltA a₂ a₃ → ltA a₁ a₃)
    (hTransB : ∀ {b₁ b₂ b₃ : B}, ltB b₁ b₂ → ltB b₂ b₃ → ltB b₁ b₃) :
    ∀ {p q r : A × B}, lexLt ltA ltB p q → lexLt ltA ltB q r → lexLt ltA ltB p r := by
  intro p q r hpq hqr
  cases hpq with
  | inl hpq1 =>
    cases hqr with
    | inl hqr1 => exact Or.inl (hTransA hpq1 hqr1)
    | inr hqr2 => exact Or.inl (hqr2.1 ▸ hpq1)
  | inr hpq2 =>
    cases hqr with
    | inl hqr1 => exact Or.inl (hpq2.1.symm ▸ hqr1)
    | inr hqr2 => exact Or.inr ⟨hpq2.1.trans hqr2.1, hTransB hpq2.2 hqr2.2⟩

/-- Trichotomy of `lexLt` (`[]` zero axioms). -/
theorem lexLt_trichotomous {A : Type u} {B : Type u₁}
    {ltA : A → A → Prop} {ltB : B → B → Prop}
    (hTriA : ∀ a₁ a₂ : A, ltA a₁ a₂ ∨ a₁ = a₂ ∨ ltA a₂ a₁)
    (hTriB : ∀ b₁ b₂ : B, ltB b₁ b₂ ∨ b₁ = b₂ ∨ ltB b₂ b₁) :
    ∀ p q : A × B, lexLt ltA ltB p q ∨ p = q ∨ lexLt ltA ltB q p := by
  intro p q
  cases p with
  | mk a₁ b₁ =>
    cases q with
    | mk a₂ b₂ =>
      cases hTriA a₁ a₂ with
      | inl hltA => exact Or.inl (Or.inl hltA)
      | inr hrestA =>
        cases hrestA with
        | inr hgtA => exact Or.inr (Or.inr (Or.inl hgtA))
        | inl heqA =>
          subst heqA
          cases hTriB b₁ b₂ with
          | inl hltB => exact Or.inl (Or.inr ⟨rfl, hltB⟩)
          | inr hrestB =>
            cases hrestB with
            | inl heqB =>
              subst heqB
              exact Or.inr (Or.inl rfl)
            | inr hgtB =>
              exact Or.inr (Or.inr (Or.inr ⟨rfl, hgtB⟩))

/-- Direct `Acc` induction establishing accessibility of `(a, b)` under `lexLt` (`[]` zero axioms). -/
theorem lexLt_acc {A : Type u} {B : Type u₁}
    {ltA : A → A → Prop} {ltB : B → B → Prop}
    (wfB : WellFounded ltB) {a : A} (ha : Acc ltA a) :
    ∀ b : B, Acc ltB b → Acc (lexLt ltA ltB) (a, b) := by
  induction ha with
  | intro a₀ _ iha =>
    intro b hb
    induction hb with
    | intro b₀ _ ihb =>
      apply Acc.intro (a₀, b₀)
      intro y hy
      cases y with
      | mk a' b' =>
        cases hy with
        | inl hltA =>
          exact iha a' hltA b' (wfB.apply b')
        | inr hEqLtB =>
          dsimp at hEqLtB
          cases hEqLtB with
          | intro hEqA hltB =>
            rw [hEqA]
            exact ihb b' hltB

/-- **Well-foundedness of canonical lexicographical order `lexLt`** (`[]` zero axioms). -/
theorem lexLt_wf {A : Type u} {B : Type u₁}
    {ltA : A → A → Prop} {ltB : B → B → Prop}
    (wfA : WellFounded ltA) (wfB : WellFounded ltB) :
    WellFounded (lexLt ltA ltB) :=
  WellFounded.intro (fun p =>
    match p with
    | (a, b) => lexLt_acc wfB (wfA.apply a) b (wfB.apply b))

/-- Canonical `StrictWellOrder` on `A × B` induced by `woA` and `woB`. -/
def lexStrictWellOrder {A : Type u} {B : Type u₁}
    (woA : StrictWellOrder A) (woB : StrictWellOrder B) : StrictWellOrder (A × B) where
  lt := lexLt woA.lt woB.lt
  isIrrefl := lexLt_irrefl woA.isIrrefl woB.isIrrefl
  isTrans := @lexLt_trans A B woA.lt woB.lt (@woA.isTrans) (@woB.isTrans)
  trichotomous := lexLt_trichotomous woA.trichotomous woB.trichotomous
  wf := lexLt_wf woA.wf woB.wf

/-- Constructive `OrderCmp` on `A × B` from `OrderCmp` on `A` and `B`. -/
def lexOrderCmp {A : Type u} {B : Type u₁}
    {ltA : A → A → Prop} {ltB : B → B → Prop}
    (cmpA : ∀ a₁ a₂ : A, OrderCmp ltA a₁ a₂)
    (cmpB : ∀ b₁ b₂ : B, OrderCmp ltB b₁ b₂)
    (p q : A × B) : OrderCmp (lexLt ltA ltB) p q :=
  match p, q with
  | (a₁, b₁), (a₂, b₂) =>
    match cmpA a₁ a₂ with
    | OrderCmp.lt h => OrderCmp.lt (Or.inl h)
    | OrderCmp.gt h => OrderCmp.gt (Or.inl h)
    | OrderCmp.eq ha =>
      match cmpB b₁ b₂ with
      | OrderCmp.lt hb => OrderCmp.lt (Or.inr ⟨ha, hb⟩)
      | OrderCmp.gt hb => OrderCmp.gt (Or.inr ⟨ha.symm, hb⟩)
      | OrderCmp.eq hb => OrderCmp.eq (by cases ha; cases hb; rfl)

/-! ## 2. Uniqueness of Canonical Well-Order Collapse (`lines 3060–3063`) -/

/-- **Uniqueness of canonical well-order collapse** (`lt-n-huge-en.tex`, line 3063:
    "without choosing enumerations"):
    Any two surjective strictly order-preserving collapses of `(S, woS)` onto initial segments
    of `(T, woT)` assign the exact same ordinal rank `(f x).1 = (g x).1` to every `x : S`.
    Proved directly via `Acc.rec` (`[]` zero axioms). -/
theorem canonical_wellOrder_collapse_unique {S : Type u} {T : Type u₁}
    (woS : StrictWellOrder S) (woT : StrictWellOrder T)
    {μ₁ μ₂ : T}
    (f : S → Seg woT.lt μ₁) (g : S → Seg woT.lt μ₂)
    (hfMono : ∀ x y : S, woS.lt x y → woT.lt (f x).1 (f y).1)
    (hgMono : ∀ x y : S, woS.lt x y → woT.lt (g x).1 (g y).1)
    (hfOnto : ∀ z : Seg woT.lt μ₁, ∃ x : S, f x = z)
    (hgOnto : ∀ z : Seg woT.lt μ₂, ∃ x : S, g x = z) :
    ∀ x : S, (f x).1 = (g x).1 := by
  have hAccEq : ∀ x : S, Acc woS.lt x → (f x).1 = (g x).1 := by
    intro x hAcc
    induction hAcc with
    | intro x₀ _ ih =>
      cases woT.trichotomous (f x₀).1 (g x₀).1 with
      | inl hfg =>
        have hLtμ₂ : woT.lt (f x₀).1 μ₂ := woT.isTrans hfg (g x₀).2
        refine Exists.elim (hgOnto ⟨(f x₀).1, hLtμ₂⟩) ?_
        intro y hy
        have hgyEq : (g y).1 = (f x₀).1 := congrArg Subtype.val hy
        have hgyLt : woT.lt (g y).1 (g x₀).1 := by
          rw [hgyEq]
          exact hfg
        have hyLtX : woS.lt y x₀ := by
          cases woS.trichotomous y x₀ with
          | inl hlt => exact hlt
          | inr hrest =>
            cases hrest with
            | inl heq =>
              subst heq
              exact False.elim (woT.isIrrefl (g y).1 hgyLt)
            | inr hgt =>
              exact False.elim (woT.asymm hgyLt (hgMono x₀ y hgt))
        have hEqY : (f y).1 = (g y).1 := ih y hyLtX
        have hfyEqFx : (f y).1 = (f x₀).1 := hEqY.trans hgyEq
        exact False.elim (woT.isIrrefl (f x₀).1 (hfyEqFx ▸ hfMono y x₀ hyLtX))
      | inr hrest =>
        cases hrest with
        | inl heq => exact heq
        | inr hgf =>
          have hLtμ₁ : woT.lt (g x₀).1 μ₁ := woT.isTrans hgf (f x₀).2
          refine Exists.elim (hfOnto ⟨(g x₀).1, hLtμ₁⟩) ?_
          intro y hy
          have hfyEq : (f y).1 = (g x₀).1 := congrArg Subtype.val hy
          have hfyLt : woT.lt (f y).1 (f x₀).1 := by
            rw [hfyEq]
            exact hgf
          have hyLtX : woS.lt y x₀ := by
            cases woS.trichotomous y x₀ with
            | inl hlt => exact hlt
            | inr hrest2 =>
              cases hrest2 with
              | inl heq =>
                subst heq
                exact False.elim (woT.isIrrefl (f y).1 hfyLt)
              | inr hgt =>
                exact False.elim (woT.asymm hfyLt (hfMono x₀ y hgt))
          have hEqY : (f y).1 = (g y).1 := ih y hyLtX
          have hgyEqGx : (g y).1 = (g x₀).1 := hEqY.symm.trans hfyEq
          exact False.elim (woT.isIrrefl (g x₀).1 (hgyEqGx ▸ hgMono y x₀ hyLtX))
  intro x
  exact hAccEq x (woS.wf.apply x)

/-! ## 3. Infinite Regular Cardinal Frame and Woodin Collapse `R(d, ν)` (`lines 3052–3066`) -/

/-- Pure-ZF infinite regular cardinal structure on `D` (whose inhabitants represent ordinals `< d`). -/
structure RegularCardinalFrame {D : Type u} (woD : StrictWellOrder D) where
  cmpD : ∀ u₁ u₂ : D, OrderCmp woD.lt u₁ u₂
  zeroD : D
  zero_le : ∀ u : D, leOfLt woD.lt zeroD u
  succD : D → D
  lt_succD : ∀ u : D, woD.lt u (succD u)
  leastWitness : ∀ (P : D → Prop), (∃ u : D, P u) →
    { u : D // P u ∧ ∀ w : D, woD.lt w u → ¬ P w }
  regBound : ∀ (κ : D) (f : Seg woD.lt κ → D),
    ∃ μ : D, ∀ i : Seg woD.lt κ, leOfLt woD.lt (f i) μ
  squareInj : ∀ (κ μ : D),
    ∃ (θ : D) (pair : Seg woD.lt κ × Seg woD.lt μ → Seg woD.lt θ),
      ∀ a b : Seg woD.lt κ × Seg woD.lt μ, pair a = pair b → a = b
  cardinalComplementNonempty :
    ∀ (S : D → Prop) (μ : D) (inj : (u : D) → S u → Seg woD.lt μ),
      (∀ u₁ u₂ : D, ∀ h₁ : S u₁, ∀ h₂ : S u₂, inj u₁ h₁ = inj u₂ h₂ → u₁ = u₂) →
      ∃ u : D, ¬ S u

/-- Domain size strictly below `d`: `Dom ⊆ D × N` injects into `Seg woD.lt μ` for some `μ < d`. -/
def DomSmall {D : Type u} {N : Type u₁} (woD : StrictWellOrder D)
    (Dom : D × N → Prop) : Prop :=
  ∃ (μ : D) (rk : (p : D × N) → Dom p → Seg woD.lt μ),
    ∀ (p₁ p₂ : D × N) (h₁ : Dom p₁) (h₂ : Dom p₂),
      rk p₁ h₁ = rk p₂ h₂ → p₁ = p₂

/-- A condition `t ∈ R(d, ν)` (`lt-n-huge-en.tex`, lines 3053–3057):
    partial function `t : d × ν ⇀ V_ν` with `|dom t| < d` and `t(u, v) ∈ V_{v+1}`. -/
structure WoodinCond {D : Type u} {N : Type u₁} {V : Type w}
    (woD : StrictWellOrder D) (inSuccRank : N → V → Prop) where
  graph : D × N → V → Prop
  singleValued : ∀ (p : D × N) (y₁ y₂ : V), graph p y₁ → graph p y₂ → y₁ = y₂
  fibreBound : ∀ (u : D) (v : N) (y : V), graph (u, v) y → inSuccRank v y
  domSmall : DomSmall woD (fun p => ∃ y : V, graph p y)

/-- Domain membership `(u, v) ∈ dom t`. -/
def WoodinCond.inDom {D : Type u} {N : Type u₁} {V : Type w}
    {woD : StrictWellOrder D} {inSuccRank : N → V → Prop}
    (t : WoodinCond woD inSuccRank) (p : D × N) : Prop :=
  ∃ y : V, t.graph p y

/-- Empty Woodin collapse condition `∅ ∈ R(d, ν)`. -/
def WoodinCond.empty {D : Type u} {N : Type u₁} {V : Type w}
    {woD : StrictWellOrder D} (zeroD : D) (inSuccRank : N → V → Prop) :
    WoodinCond woD inSuccRank where
  graph := fun _ _ => False
  singleValued := fun _ _ _ h₁ _ => False.elim h₁
  fibreBound := fun _ _ _ h => False.elim h
  domSmall := ⟨zeroD, fun _ hp => False.elim (Exists.elim hp (fun _ h => h)), fun _ _ hp₁ _ _ => False.elim (Exists.elim hp₁ (fun _ h => h))⟩

/-- Reverse-extension forcing order on `R(d, ν)` (`lt-n-huge-en.tex`, line 3058):
    `t' ≤ t` iff `t ⊆ t'`. -/
def CondLe {D : Type u} {N : Type u₁} {V : Type w}
    {woD : StrictWellOrder D} {inSuccRank : N → V → Prop}
    (t' t : WoodinCond woD inSuccRank) : Prop :=
  ∀ (p : D × N) (y : V), t.graph p y → t'.graph p y

theorem condLe_refl {D : Type u} {N : Type u₁} {V : Type w}
    {woD : StrictWellOrder D} {inSuccRank : N → V → Prop}
    (t : WoodinCond woD inSuccRank) : CondLe t t :=
  fun _ _ h => h

theorem condLe_trans {D : Type u} {N : Type u₁} {V : Type w}
    {woD : StrictWellOrder D} {inSuccRank : N → V → Prop}
    {t₁ t₂ t₃ : WoodinCond woD inSuccRank}
    (h₁₂ : CondLe t₁ t₂) (h₂₃ : CondLe t₂ t₃) : CondLe t₁ t₃ :=
  fun p y h => h₁₂ p y (h₂₃ p y h)

/-- `R(d, ν)` as a `ForcingPreorder`. -/
def woodinForcingPreorder {D : Type u} {N : Type u₁} {V : Type w}
    (woD : StrictWellOrder D) (inSuccRank : N → V → Prop) :
    ForcingPreorder (WoodinCond woD inSuccRank) where
  le := CondLe
  le_refl := condLe_refl
  le_trans := condLe_trans

/-- Pairwise compatibility of two conditions `t₁, t₂ ∈ R(d, ν)`. -/
def CondCompatible {D : Type u} {N : Type u₁} {V : Type w}
    {woD : StrictWellOrder D} {inSuccRank : N → V → Prop}
    (t₁ t₂ : WoodinCond woD inSuccRank) : Prop :=
  ∀ (p : D × N) (y₁ y₂ : V), t₁.graph p y₁ → t₂.graph p y₂ → y₁ = y₂

theorem compatible_of_common_lower_bound {D : Type u} {N : Type u₁} {V : Type w}
    {woD : StrictWellOrder D} {inSuccRank : N → V → Prop}
    {s t₁ t₂ : WoodinCond woD inSuccRank}
    (hs₁ : CondLe s t₁) (hs₂ : CondLe s t₂) : CondCompatible t₁ t₂ := by
  intro p y₁ y₂ h₁ h₂
  exact s.singleValued p y₁ y₂ (hs₁ p y₁ h₁) (hs₂ p y₂ h₂)

/-! ## 4. Choiceless Well-Ordered Family Union (`woodin_union_is_condition`, lines 3058–3063) -/

/-- A Woodin collapse condition equipped with its canonical ambient `lexLt`-preserving rank map
    into an initial segment `otp < d` (`lt-n-huge-en.tex`, lines 3060–3061). -/
structure LexRankedWoodinCond {D : Type u} {N : Type u₁} {V : Type w}
    (woD : StrictWellOrder D) (woN : StrictWellOrder N)
    (inSuccRank : N → V → Prop) where
  graph : D × N → V → Prop
  singleValued : ∀ (p : D × N) (y₁ y₂ : V), graph p y₁ → graph p y₂ → y₁ = y₂
  fibreBound : ∀ (u : D) (v : N) (y : V), graph (u, v) y → inSuccRank v y
  otp : D
  lexRank : (p : D × N) → (∃ y : V, graph p y) → Seg woD.lt otp
  lexRank_strictMono :
    ∀ (p₁ p₂ : D × N) (h₁ : ∃ y : V, graph p₁ y) (h₂ : ∃ y : V, graph p₂ y),
      lexLt woD.lt woN.lt p₁ p₂ → woD.lt (lexRank p₁ h₁).1 (lexRank p₂ h₂).1

/-- Strict `lexLt`-monotonicity automatically forces injectivity of `lexRank` (`[]` zero axioms). -/
theorem LexRankedWoodinCond.lexRank_injective {D : Type u} {N : Type u₁} {V : Type w}
    {woD : StrictWellOrder D} {woN : StrictWellOrder N} {inSuccRank : N → V → Prop}
    (t : LexRankedWoodinCond woD woN inSuccRank) :
    ∀ (p₁ p₂ : D × N) (h₁ : ∃ y : V, t.graph p₁ y) (h₂ : ∃ y : V, t.graph p₂ y),
      t.lexRank p₁ h₁ = t.lexRank p₂ h₂ → p₁ = p₂ := by
  intro p₁ p₂ h₁ h₂ hEq
  cases lexLt_trichotomous woD.trichotomous woN.trichotomous p₁ p₂ with
  | inl hlt =>
    have hRkLt := t.lexRank_strictMono p₁ p₂ h₁ h₂ hlt
    rw [hEq] at hRkLt
    exact False.elim (woD.isIrrefl _ hRkLt)
  | inr hrest =>
    cases hrest with
    | inl heq => exact heq
    | inr hgt =>
      have hRkGt := t.lexRank_strictMono p₂ p₁ h₂ h₁ hgt
      rw [hEq] at hRkGt
      exact False.elim (woD.isIrrefl _ hRkGt)

/-- Underlying `WoodinCond` of a `LexRankedWoodinCond`. -/
def LexRankedWoodinCond.toWoodinCond {D : Type u} {N : Type u₁} {V : Type w}
    {woD : StrictWellOrder D} {woN : StrictWellOrder N} {inSuccRank : N → V → Prop}
    (t : LexRankedWoodinCond woD woN inSuccRank) : WoodinCond woD inSuccRank where
  graph := t.graph
  singleValued := t.singleValued
  fibreBound := t.fibreBound
  domSmall := ⟨t.otp, t.lexRank, t.lexRank_injective⟩

/-- Graph of the union of a `< d`-indexed family `fam : Seg woD.lt κ → LexRankedWoodinCond ...`. -/
def woodinFamilyUnionGraph {D : Type u} {N : Type u₁} {V : Type w}
    {woD : StrictWellOrder D} {woN : StrictWellOrder N} {inSuccRank : N → V → Prop}
    {κ : D} (fam : Seg woD.lt κ → LexRankedWoodinCond woD woN inSuccRank)
    (p : D × N) (y : V) : Prop :=
  ∃ i : Seg woD.lt κ, (fam i).graph p y

/-- **Choiceless well-ordered union of `< d` pairwise-compatible Woodin collapse conditions**
    (`lt-n-huge-en.tex`, lines 3058–3063):
    For any `< d`-indexed pairwise-compatible family `fam : Seg woD.lt κ → LexRankedWoodinCond ...`,
    the union `woodinFamilyUnionGraph fam` is a valid condition `u ∈ R(d, ν)` extending every
    `fam i` (`CondLe u (fam i).toWoodinCond`), constructed via joint regularity bounding +
    least witnessing index + cardinal square law with ZERO choice of enumerations (`[]` zero axioms). -/
theorem woodin_union_is_condition {D : Type u} {N : Type u₁} {V : Type w}
    (woD : StrictWellOrder D) (woN : StrictWellOrder N)
    (reg : RegularCardinalFrame woD)
    (inSuccRank : N → V → Prop)
    {κ : D}
    (fam : Seg woD.lt κ → LexRankedWoodinCond woD woN inSuccRank)
    (hCompat : ∀ i₁ i₂ : Seg woD.lt κ,
      CondCompatible (fam i₁).toWoodinCond (fam i₂).toWoodinCond) :
    ∃ u : WoodinCond woD inSuccRank,
      (∀ (p : D × N) (y : V), u.graph p y ↔ woodinFamilyUnionGraph fam p y) ∧
      (∀ i : Seg woD.lt κ, CondLe u (fam i).toWoodinCond) := by
  have hSV : ∀ (p : D × N) (y₁ y₂ : V),
      woodinFamilyUnionGraph fam p y₁ → woodinFamilyUnionGraph fam p y₂ → y₁ = y₂ := by
    intro p y₁ y₂ h₁ h₂
    refine Exists.elim h₁ ?_
    intro i₁ hi₁
    refine Exists.elim h₂ ?_
    intro i₂ hi₂
    exact hCompat i₁ i₂ p y₁ y₂ hi₁ hi₂
  have hFibre : ∀ (u₀ : D) (v₀ : N) (y : V),
      woodinFamilyUnionGraph fam (u₀, v₀) y → inSuccRank v₀ y := by
    intro u₀ v₀ y h
    refine Exists.elim h ?_
    intro i hi
    exact (fam i).fibreBound u₀ v₀ y hi
  refine Exists.elim (reg.regBound κ (fun i => (fam i).otp)) ?_
  intro μ hμ
  refine Exists.elim (reg.squareInj κ μ) ?_
  intro θ hexSq
  refine Exists.elim hexSq ?_
  intro sq hSqInj
  have hDomSmall : DomSmall woD (fun p => ∃ y : V, woodinFamilyUnionGraph fam p y) := by
    let hasAt : D × N → D → Prop :=
      fun p idx => ∃ (hIdx : woD.lt idx κ) (y : V), (fam ⟨idx, hIdx⟩).graph p y
    have hHasAt : ∀ (p : D × N), (∃ y : V, woodinFamilyUnionGraph fam p y) →
        ∃ idx : D, hasAt p idx := by
      intro p hp
      refine Exists.elim hp ?_
      intro y hy
      refine Exists.elim hy ?_
      intro i hi
      exact ⟨i.1, i.2, y, hi⟩
    let rkUnion : (p : D × N) → (∃ y : V, woodinFamilyUnionGraph fam p y) → Seg woD.lt θ :=
      fun p hp =>
        let lw := reg.leastWitness (hasAt p) (hHasAt p hp)
        have hIdxLt : woD.lt lw.1 κ :=
          Exists.elim lw.2.1 (fun hLt _ => hLt)
        let iStar : Seg woD.lt κ := ⟨lw.1, hIdxLt⟩
        have hInFam : ∃ y : V, (fam iStar).graph p y :=
          Exists.elim lw.2.1 (fun _ hexY =>
            Exists.elim hexY (fun y hy => ⟨y, hy⟩))
        let localRk : Seg woD.lt (fam iStar).otp := (fam iStar).lexRank p hInFam
        let liftedRk : Seg woD.lt μ := ⟨localRk.1, woD.lt_of_lt_of_le localRk.2 (hμ iStar)⟩
        sq (iStar, liftedRk)
    refine ⟨θ, rkUnion, ?_⟩
    intro p₁ p₂ h₁ h₂ hEqRk
    have hPairEq := hSqInj _ _ hEqRk
    let lw₁ := reg.leastWitness (hasAt p₁) (hHasAt p₁ h₁)
    let lw₂ := reg.leastWitness (hasAt p₂) (hHasAt p₂ h₂)
    have hIdxEq : lw₁.1 = lw₂.1 :=
      congrArg (fun pr : Seg woD.lt κ × Seg woD.lt μ => pr.1.1) hPairEq
    have hRkValEq :
        (let hLt₁ : woD.lt lw₁.1 κ := Exists.elim lw₁.2.1 (fun h _ => h)
         let i₁ : Seg woD.lt κ := ⟨lw₁.1, hLt₁⟩
         let hIn₁ : ∃ y : V, (fam i₁).graph p₁ y :=
           Exists.elim lw₁.2.1 (fun _ hexY => Exists.elim hexY (fun y hy => ⟨y, hy⟩))
         ((fam i₁).lexRank p₁ hIn₁).1) =
        (let hLt₂ : woD.lt lw₂.1 κ := Exists.elim lw₂.2.1 (fun h _ => h)
         let i₂ : Seg woD.lt κ := ⟨lw₂.1, hLt₂⟩
         let hIn₂ : ∃ y : V, (fam i₂).graph p₂ y :=
           Exists.elim lw₂.2.1 (fun _ hexY => Exists.elim hexY (fun y hy => ⟨y, hy⟩))
         ((fam i₂).lexRank p₂ hIn₂).1) :=
      congrArg (fun pr : Seg woD.lt κ × Seg woD.lt μ => pr.2.1) hPairEq
    have hLt₁ : woD.lt lw₁.1 κ := Exists.elim lw₁.2.1 (fun h _ => h)
    have hLt₂ : woD.lt lw₂.1 κ := Exists.elim lw₂.2.1 (fun h _ => h)
    have hIn₁ : ∃ y : V, (fam ⟨lw₁.1, hLt₁⟩).graph p₁ y :=
      Exists.elim lw₁.2.1 (fun _ hexY => Exists.elim hexY (fun y hy => ⟨y, hy⟩))
    have hIn₂ : ∃ y : V, (fam ⟨lw₂.1, hLt₂⟩).graph p₂ y :=
      Exists.elim lw₂.2.1 (fun _ hexY => Exists.elim hexY (fun y hy => ⟨y, hy⟩))
    have hSameSeg :
        ∀ (j₁ j₂ : Seg woD.lt κ) (hj : j₁ = j₂)
          (ha : ∃ y : V, (fam j₁).graph p₁ y)
          (hb : ∃ y : V, (fam j₂).graph p₂ y),
          ((fam j₁).lexRank p₁ ha).1 = ((fam j₂).lexRank p₂ hb).1 → p₁ = p₂ := by
      intro j₁ j₂ hj ha hb hVal
      subst hj
      exact (fam j₁).lexRank_injective p₁ p₂ ha hb (Subtype.ext hVal)
    exact hSameSeg ⟨lw₁.1, hLt₁⟩ ⟨lw₂.1, hLt₂⟩ (Subtype.ext hIdxEq) hIn₁ hIn₂ hRkValEq
  let uCond : WoodinCond woD inSuccRank :=
    { graph := woodinFamilyUnionGraph fam
      singleValued := hSV
      fibreBound := hFibre
      domSmall := hDomSmall }
  refine ⟨uCond, (fun _ _ => Iff.rfl), ?_⟩
  intro i p y hpy
  exact ⟨i, hpy⟩

/-! ## 5. Column Density and Generic Rank Injection (`lines 3064–3066`) -/

/-- Constructive equality decision on `D × N` from `cmpD` and `cmpN`. -/
def decEqPair {D : Type u} {N : Type u₁}
    {woD : StrictWellOrder D} {woN : StrictWellOrder N}
    (cmpD : ∀ u₁ u₂ : D, OrderCmp woD.lt u₁ u₂)
    (cmpN : ∀ v₁ v₂ : N, OrderCmp woN.lt v₁ v₂)
    (p q : D × N) : PLift (p = q) ⊕ PLift (p ≠ q) :=
  match p, q with
  | (u₁, v₁), (u₂, v₂) =>
    match cmpD u₁ u₂ with
    | OrderCmp.lt h => Sum.inr ⟨fun hEq => woD.ne_of_lt h (congrArg Prod.fst hEq)⟩
    | OrderCmp.gt h => Sum.inr ⟨fun hEq => woD.ne_of_lt h (congrArg Prod.fst hEq).symm⟩
    | OrderCmp.eq hu =>
      match cmpN v₁ v₂ with
      | OrderCmp.lt h => Sum.inr ⟨fun hEq => woN.ne_of_lt h (congrArg Prod.snd hEq)⟩
      | OrderCmp.gt h => Sum.inr ⟨fun hEq => woN.ne_of_lt h (congrArg Prod.snd hEq).symm⟩
      | OrderCmp.eq hv => Sum.inl ⟨by cases hu; cases hv; rfl⟩

/-- **Column density in `R(d, ν)` via least free row** (`lt-n-huge-en.tex`, lines 3064–3066):
    For every condition `t ∈ R(d, ν)`, every column `a < ν`, and every `x ∈ V_{a+1}`,
    because `|dom t| < d`, there is a least free row `u₀ < d` (`¬ t.inDom (u₀, a)` and every
    `w < u₀` satisfies `¬ ¬ t.inDom (w, a)`), and adjoining `((u₀, a), x)` produces a legal
    condition `t' ∈ R(d, ν)` with `CondLe t' t` and `t'.graph (u₀, a) x` (`[]` zero axioms). -/
theorem woodin_column_dense_extend {D : Type u} {N : Type u₁} {V : Type w}
    (woD : StrictWellOrder D) (woN : StrictWellOrder N)
    (reg : RegularCardinalFrame woD)
    (cmpN : ∀ v₁ v₂ : N, OrderCmp woN.lt v₁ v₂)
    (inSuccRank : N → V → Prop)
    (t : WoodinCond woD inSuccRank) (a : N) (x : V) (hx : inSuccRank a x) :
    ∃ (u₀ : D) (t' : WoodinCond woD inSuccRank),
      (¬ t.inDom (u₀, a)) ∧
      (∀ w : D, woD.lt w u₀ → ¬ ¬ t.inDom (w, a)) ∧
      CondLe t' t ∧
      t'.graph (u₀, a) x := by
  refine Exists.elim t.domSmall ?_
  intro μ hexRk
  refine Exists.elim hexRk ?_
  intro rk hRkInj
  let colOcc : D → Prop := fun u => t.inDom (u, a)
  let colInj : (u : D) → colOcc u → Seg woD.lt μ := fun u hu => rk (u, a) hu
  have hColInj : ∀ u₁ u₂ : D, ∀ h₁ : colOcc u₁, ∀ h₂ : colOcc u₂,
      colInj u₁ h₁ = colInj u₂ h₂ → u₁ = u₂ := by
    intro u₁ u₂ h₁ h₂ hEq
    exact congrArg Prod.fst (hRkInj (u₁, a) (u₂, a) h₁ h₂ hEq)
  have hFreeExists : ∃ u : D, ¬ colOcc u :=
    reg.cardinalComplementNonempty colOcc μ colInj hColInj
  let lw := reg.leastWitness (fun u => ¬ colOcc u) hFreeExists
  let u₀ : D := lw.1
  have hu₀Free : ¬ t.inDom (u₀, a) := lw.2.1
  have hu₀Least : ∀ w : D, woD.lt w u₀ → ¬ ¬ t.inDom (w, a) := lw.2.2
  let newGraph : D × N → V → Prop :=
    fun p y => t.graph p y ∨ (p = (u₀, a) ∧ y = x)
  have hNewSV : ∀ (p : D × N) (y₁ y₂ : V),
      newGraph p y₁ → newGraph p y₂ → y₁ = y₂ := by
    intro p y₁ y₂ h₁ h₂
    cases h₁ with
    | inl ht₁ =>
      cases h₂ with
      | inl ht₂ => exact t.singleValued p y₁ y₂ ht₁ ht₂
      | inr hEq₂ =>
        rw [hEq₂.1] at ht₁
        exact False.elim (hu₀Free ⟨y₁, ht₁⟩)
    | inr hEq₁ =>
      cases h₂ with
      | inl ht₂ =>
        rw [hEq₁.1] at ht₂
        exact False.elim (hu₀Free ⟨y₂, ht₂⟩)
      | inr hEq₂ =>
        exact hEq₁.2.trans hEq₂.2.symm
  have hNewFibre : ∀ (u : D) (v : N) (y : V),
      newGraph (u, v) y → inSuccRank v y := by
    intro u v y h
    cases h with
    | inl ht => exact t.fibreBound u v y ht
    | inr hEq =>
      have hvEq : v = a := congrArg Prod.snd hEq.1
      rw [hvEq, hEq.2]
      exact hx
  have hNewSmall : DomSmall woD (fun p => ∃ y : V, newGraph p y) := by
    let μ' : D := reg.succD μ
    have extractInT : ∀ (p : D × N), (∃ y : V, newGraph p y) → p ≠ (u₀, a) → t.inDom p :=
      fun p hp hNe =>
        Exists.elim hp (fun y hy =>
          match hy with
          | Or.inl ht => ⟨y, ht⟩
          | Or.inr hEq => False.elim (hNe hEq.1))
    let rk' : (p : D × N) → (∃ y : V, newGraph p y) → Seg woD.lt μ' :=
      fun p hp =>
        match decEqPair reg.cmpD cmpN p (u₀, a) with
        | Sum.inl _ => ⟨μ, reg.lt_succD μ⟩
        | Sum.inr hNe =>
          let r₀ := rk p (extractInT p hp hNe.down)
          ⟨r₀.1, woD.isTrans r₀.2 (reg.lt_succD μ)⟩
    refine ⟨μ', rk', ?_⟩
    intro p₁ p₂ h₁ h₂
    dsimp [rk']
    cases decEqPair reg.cmpD cmpN p₁ (u₀, a) with
    | inl hEq₁ =>
      cases decEqPair reg.cmpD cmpN p₂ (u₀, a) with
      | inl hEq₂ =>
        intro _
        exact hEq₁.down.trans hEq₂.down.symm
      | inr hNe₂ =>
        intro hBad
        have hValBad : μ = (rk p₂ (extractInT p₂ h₂ hNe₂.down)).1 := congrArg Subtype.val hBad
        have hLtμ : woD.lt (rk p₂ (extractInT p₂ h₂ hNe₂.down)).1 μ :=
          (rk p₂ (extractInT p₂ h₂ hNe₂.down)).2
        rw [← hValBad] at hLtμ
        exact False.elim (woD.isIrrefl μ hLtμ)
    | inr hNe₁ =>
      cases decEqPair reg.cmpD cmpN p₂ (u₀, a) with
      | inl _ =>
        intro hBad
        have hValBad : (rk p₁ (extractInT p₁ h₁ hNe₁.down)).1 = μ := congrArg Subtype.val hBad
        have hLtμ : woD.lt (rk p₁ (extractInT p₁ h₁ hNe₁.down)).1 μ :=
          (rk p₁ (extractInT p₁ h₁ hNe₁.down)).2
        rw [hValBad] at hLtμ
        exact False.elim (woD.isIrrefl μ hLtμ)
      | inr hNe₂ =>
        intro hSubEq
        have hValEq : (rk p₁ (extractInT p₁ h₁ hNe₁.down)).1 = (rk p₂ (extractInT p₂ h₂ hNe₂.down)).1 :=
          congrArg (fun z : Seg woD.lt μ' => z.1) hSubEq
        have hOrigEq : rk p₁ (extractInT p₁ h₁ hNe₁.down) = rk p₂ (extractInT p₂ h₂ hNe₂.down) :=
          Subtype.ext hValEq
        exact hRkInj p₁ p₂ (extractInT p₁ h₁ hNe₁.down) (extractInT p₂ h₂ hNe₂.down) hOrigEq
  let t' : WoodinCond woD inSuccRank :=
    { graph := newGraph
      singleValued := hNewSV
      fibreBound := hNewFibre
      domSmall := hNewSmall }
  exact ⟨u₀, t', hu₀Free, hu₀Least, (fun _ _ h => Or.inl h), Or.inr ⟨rfl, rfl⟩⟩

/-- **Generic rank injection into `d` via least row occurrence**
    (`lt-n-huge-en.tex`, lines 3064–3066):
    Given any pairwise-compatible filter `G ⊆ R(d, ν)` meeting the column-`a` dense sets for all
    `x ∈ V_{a+1}`, sending each `x` to the least `u < d` with `∃ t ∈ G, t(u, a) = x` defines a
    choiceless injection `{y : V // inSuccRank a y} ↪ D` (`[]` zero axioms). -/
theorem woodin_generic_injects_rank {D : Type u} {N : Type u₁} {V : Type w}
    (woD : StrictWellOrder D)
    (reg : RegularCardinalFrame woD)
    (inSuccRank : N → V → Prop)
    (G : WoodinCond woD inSuccRank → Prop)
    (hGCompat : ∀ t₁ t₂ : WoodinCond woD inSuccRank, G t₁ → G t₂ → CondCompatible t₁ t₂)
    (a : N)
    (hMeetsCol : ∀ x : { y : V // inSuccRank a y },
      ∃ (u : D) (t : WoodinCond woD inSuccRank), G t ∧ t.graph (u, a) x.1) :
    ∃ inj : { y : V // inSuccRank a y } → D,
      ∀ x₁ x₂ : { y : V // inSuccRank a y }, inj x₁ = inj x₂ → x₁ = x₂ := by
  let occursAt : { y : V // inSuccRank a y } → D → Prop :=
    fun x u => ∃ t : WoodinCond woD inSuccRank, G t ∧ t.graph (u, a) x.1
  let inj : { y : V // inSuccRank a y } → D :=
    fun x => (reg.leastWitness (occursAt x) (hMeetsCol x)).1
  refine ⟨inj, ?_⟩
  intro x₁ x₂ hEq
  have h₁ : occursAt x₁ (inj x₁) := (reg.leastWitness (occursAt x₁) (hMeetsCol x₁)).2.1
  have h₂ : occursAt x₂ (inj x₂) := (reg.leastWitness (occursAt x₂) (hMeetsCol x₂)).2.1
  refine Exists.elim h₁ ?_
  intro t₁ ht₁
  refine Exists.elim h₂ ?_
  intro t₂ ht₂
  rw [hEq] at ht₁
  apply Subtype.ext
  exact hGCompat t₁ t₂ ht₁.1 ht₂.1 (inj x₂, a) x₁.1 x₂.1 ht₁.2 ht₂.2

/-! ## 6. Column-Splitting Isomorphism `R(d, κ₁) ≅ R(d, δ) × T_{[δ, κ₁)}` (`lines 3093–3102`) -/

/-- Left-factor condition in `R(d, δ)`: condition in `R(d, κ₁)` supported strictly on columns `< δ`. -/
structure LeftWoodinCond {D : Type u} {K₁ : Type u₁} {V : Type w}
    (woD : StrictWellOrder D) (woK : StrictWellOrder K₁)
    (inSuccRank : K₁ → V → Prop) (δ : K₁) where
  cond : WoodinCond woD inSuccRank
  col_lt_δ : ∀ (u : D) (v : K₁) (y : V), cond.graph (u, v) y → woK.lt v δ

/-- Tail-factor condition in `T_{[δ, κ₁)}`: condition in `R(d, κ₁)` supported on columns `≥ δ`. -/
structure TailWoodinCond {D : Type u} {K₁ : Type u₁} {V : Type w}
    (woD : StrictWellOrder D) (woK : StrictWellOrder K₁)
    (inSuccRank : K₁ → V → Prop) (δ : K₁) where
  cond : WoodinCond woD inSuccRank
  δ_le_col : ∀ (u : D) (v : K₁) (y : V), cond.graph (u, v) y → leOfLt woK.lt δ v

/-- Restrict `t ∈ R(d, κ₁)` to columns `< δ` (`R(d, δ)`). -/
def projLeftCond {D : Type u} {K₁ : Type u₁} {V : Type w}
    {woD : StrictWellOrder D} (woK : StrictWellOrder K₁)
    {inSuccRank : K₁ → V → Prop} (δ : K₁)
    (t : WoodinCond woD inSuccRank) : LeftWoodinCond woD woK inSuccRank δ where
  cond :=
    { graph := fun p y => woK.lt p.2 δ ∧ t.graph p y
      singleValued := fun p y₁ y₂ h₁ h₂ => t.singleValued p y₁ y₂ h₁.2 h₂.2
      fibreBound := fun u v y h => t.fibreBound u v y h.2
      domSmall :=
        Exists.elim t.domSmall (fun μ hexRk =>
          Exists.elim hexRk (fun rk hInj =>
            ⟨μ,
             fun p hp => rk p (Exists.elim hp (fun y hy => ⟨y, hy.2⟩)),
             fun p₁ p₂ _ _ hEq => hInj p₁ p₂ _ _ hEq⟩)) }
  col_lt_δ := fun _ _ _ h => h.1

/-- Restrict `t ∈ R(d, κ₁)` to columns `≥ δ` (`T_{[δ, κ₁)}`). -/
def projTailCond {D : Type u} {K₁ : Type u₁} {V : Type w}
    {woD : StrictWellOrder D} (woK : StrictWellOrder K₁)
    {inSuccRank : K₁ → V → Prop} (δ : K₁)
    (t : WoodinCond woD inSuccRank) : TailWoodinCond woD woK inSuccRank δ where
  cond :=
    { graph := fun p y => leOfLt woK.lt δ p.2 ∧ t.graph p y
      singleValued := fun p y₁ y₂ h₁ h₂ => t.singleValued p y₁ y₂ h₁.2 h₂.2
      fibreBound := fun u v y h => t.fibreBound u v y h.2
      domSmall :=
        Exists.elim t.domSmall (fun μ hexRk =>
          Exists.elim hexRk (fun rk hInj =>
            ⟨μ,
             fun p hp => rk p (Exists.elim hp (fun y hy => ⟨y, hy.2⟩)),
             fun p₁ p₂ _ _ hEq => hInj p₁ p₂ _ _ hEq⟩)) }
  δ_le_col := fun _ _ _ h => h.1

/-- Recombine `(tL, tR) ∈ R(d, δ) × T_{[δ, κ₁)}` into a single condition in `R(d, κ₁)`
    without `Classical.choice` (`[]` zero axioms). -/
theorem joinWoodinCond_exists {D : Type u} {K₁ : Type u₁} {V : Type w}
    (woD : StrictWellOrder D) (woK : StrictWellOrder K₁)
    (reg : RegularCardinalFrame woD)
    (cmpK : ∀ v₁ v₂ : K₁, OrderCmp woK.lt v₁ v₂)
    {inSuccRank : K₁ → V → Prop} (δ : K₁)
    (tL : LeftWoodinCond woD woK inSuccRank δ)
    (tR : TailWoodinCond woD woK inSuccRank δ) :
    ∃ t : WoodinCond woD inSuccRank,
      ∀ (p : D × K₁) (y : V), t.graph p y ↔ (tL.cond.graph p y ∨ tR.cond.graph p y) := by
  let gJoin : D × K₁ → V → Prop := fun p y => tL.cond.graph p y ∨ tR.cond.graph p y
  have hSV : ∀ (p : D × K₁) (y₁ y₂ : V), gJoin p y₁ → gJoin p y₂ → y₁ = y₂ := by
    intro p y₁ y₂ h₁ h₂
    cases h₁ with
    | inl hL₁ =>
      cases h₂ with
      | inl hL₂ => exact tL.cond.singleValued p y₁ y₂ hL₁ hL₂
      | inr hR₂ =>
        have hLt : woK.lt p.2 δ := tL.col_lt_δ p.1 p.2 y₁ hL₁
        have hGe : leOfLt woK.lt δ p.2 := tR.δ_le_col p.1 p.2 y₂ hR₂
        exact False.elim (woK.isIrrefl p.2 (woK.lt_of_lt_of_le hLt hGe))
    | inr hR₁ =>
      cases h₂ with
      | inl hL₂ =>
        have hLt : woK.lt p.2 δ := tL.col_lt_δ p.1 p.2 y₂ hL₂
        have hGe : leOfLt woK.lt δ p.2 := tR.δ_le_col p.1 p.2 y₁ hR₁
        exact False.elim (woK.isIrrefl p.2 (woK.lt_of_lt_of_le hLt hGe))
      | inr hR₂ => exact tR.cond.singleValued p y₁ y₂ hR₁ hR₂
  have hFibre : ∀ (u : D) (v : K₁) (y : V), gJoin (u, v) y → inSuccRank v y := by
    intro u v y h
    cases h with
    | inl hL => exact tL.cond.fibreBound u v y hL
    | inr hR => exact tR.cond.fibreBound u v y hR
  refine Exists.elim tL.cond.domSmall ?_
  intro μL hexL
  refine Exists.elim hexL ?_
  intro rkL hInjL
  refine Exists.elim tR.cond.domSmall ?_
  intro μR hexR
  refine Exists.elim hexR ?_
  intro rkR hInjR
  let z₀ : D := reg.zeroD
  let z₁ : D := reg.succD z₀
  let z₂ : D := reg.succD z₁
  have hz₀_lt_z₂ : woD.lt z₀ z₂ := woD.isTrans (reg.lt_succD z₀) (reg.lt_succD z₁)
  have hz₁_lt_z₂ : woD.lt z₁ z₂ := reg.lt_succD z₁
  let μMax : D :=
    match reg.cmpD μL μR with
    | OrderCmp.lt _ => μR
    | OrderCmp.eq _ => μR
    | OrderCmp.gt _ => μL
  have hμL_le : leOfLt woD.lt μL μMax := by
    dsimp [μMax]
    cases reg.cmpD μL μR with
    | lt h => exact Or.inl h
    | eq h => exact Or.inr h
    | gt _ => exact Or.inr rfl
  have hμR_le : leOfLt woD.lt μR μMax := by
    dsimp [μMax]
    cases reg.cmpD μL μR with
    | lt _ => exact Or.inr rfl
    | eq _ => exact Or.inr rfl
    | gt h => exact Or.inl h
  refine Exists.elim (reg.squareInj z₂ μMax) ?_
  intro θ hexSq
  refine Exists.elim hexSq ?_
  intro sq hSqInj
  have hSmall : DomSmall woD (fun p => ∃ y : V, gJoin p y) := by
    let rkJoin : (p : D × K₁) → (∃ y : V, gJoin p y) → Seg woD.lt θ :=
      fun p hp =>
        match cmpK p.2 δ with
        | OrderCmp.lt hLt =>
          have hInL : tL.cond.inDom p :=
            Exists.elim hp (fun y hy =>
              match hy with
              | Or.inl hL => ⟨y, hL⟩
              | Or.inr hR =>
                False.elim (woK.isIrrefl p.2
                  (woK.lt_of_lt_of_le hLt (tR.δ_le_col p.1 p.2 y hR))))
          let rL := rkL p hInL
          sq (⟨z₀, hz₀_lt_z₂⟩, ⟨rL.1, woD.lt_of_lt_of_le rL.2 hμL_le⟩)
        | OrderCmp.eq hEq =>
          have hInR : tR.cond.inDom p :=
            Exists.elim hp (fun y hy =>
              match hy with
              | Or.inr hR => ⟨y, hR⟩
              | Or.inl hL =>
                have hLt := tL.col_lt_δ p.1 p.2 y hL
                False.elim (woK.ne_of_lt hLt hEq))
          let rR := rkR p hInR
          sq (⟨z₁, hz₁_lt_z₂⟩, ⟨rR.1, woD.lt_of_lt_of_le rR.2 hμR_le⟩)
        | OrderCmp.gt hGt =>
          have hInR : tR.cond.inDom p :=
            Exists.elim hp (fun y hy =>
              match hy with
              | Or.inr hR => ⟨y, hR⟩
              | Or.inl hL =>
                False.elim (woK.asymm hGt (tL.col_lt_δ p.1 p.2 y hL)))
          let rR := rkR p hInR
          sq (⟨z₁, hz₁_lt_z₂⟩, ⟨rR.1, woD.lt_of_lt_of_le rR.2 hμR_le⟩)
    refine ⟨θ, rkJoin, ?_⟩
    intro p₁ p₂ h₁ h₂ hEqRk
    have hTagNe : z₀ ≠ z₁ := woD.ne_of_lt (reg.lt_succD z₀)
    dsimp [rkJoin] at hEqRk
    revert hEqRk
    cases cmpK p₁.2 δ with
    | lt _ =>
      cases cmpK p₂.2 δ with
      | lt _ =>
        intro hSqEq
        have hPair := hSqInj _ _ hSqEq
        have hValEq : (rkL p₁ _).1 = (rkL p₂ _).1 :=
          congrArg (fun pr : Seg woD.lt z₂ × Seg woD.lt μMax => pr.2.1) hPair
        exact hInjL p₁ p₂ _ _ (Subtype.ext hValEq)
      | eq _ =>
        intro hSqEq
        have hPair := hSqInj _ _ hSqEq
        exact False.elim (hTagNe (congrArg (fun pr : Seg woD.lt z₂ × Seg woD.lt μMax => pr.1.1) hPair))
      | gt _ =>
        intro hSqEq
        have hPair := hSqInj _ _ hSqEq
        exact False.elim (hTagNe (congrArg (fun pr : Seg woD.lt z₂ × Seg woD.lt μMax => pr.1.1) hPair))
    | eq _ =>
      cases cmpK p₂.2 δ with
      | lt _ =>
        intro hSqEq
        have hPair := hSqInj _ _ hSqEq
        exact False.elim (hTagNe (congrArg (fun pr : Seg woD.lt z₂ × Seg woD.lt μMax => pr.1.1) hPair).symm)
      | eq _ =>
        intro hSqEq
        have hPair := hSqInj _ _ hSqEq
        have hValEq : (rkR p₁ _).1 = (rkR p₂ _).1 :=
          congrArg (fun pr : Seg woD.lt z₂ × Seg woD.lt μMax => pr.2.1) hPair
        exact hInjR p₁ p₂ _ _ (Subtype.ext hValEq)
      | gt _ =>
        intro hSqEq
        have hPair := hSqInj _ _ hSqEq
        have hValEq : (rkR p₁ _).1 = (rkR p₂ _).1 :=
          congrArg (fun pr : Seg woD.lt z₂ × Seg woD.lt μMax => pr.2.1) hPair
        exact hInjR p₁ p₂ _ _ (Subtype.ext hValEq)
    | gt _ =>
      cases cmpK p₂.2 δ with
      | lt _ =>
        intro hSqEq
        have hPair := hSqInj _ _ hSqEq
        exact False.elim (hTagNe (congrArg (fun pr : Seg woD.lt z₂ × Seg woD.lt μMax => pr.1.1) hPair).symm)
      | eq _ =>
        intro hSqEq
        have hPair := hSqInj _ _ hSqEq
        have hValEq : (rkR p₁ _).1 = (rkR p₂ _).1 :=
          congrArg (fun pr : Seg woD.lt z₂ × Seg woD.lt μMax => pr.2.1) hPair
        exact hInjR p₁ p₂ _ _ (Subtype.ext hValEq)
      | gt _ =>
        intro hSqEq
        have hPair := hSqInj _ _ hSqEq
        have hValEq : (rkR p₁ _).1 = (rkR p₂ _).1 :=
          congrArg (fun pr : Seg woD.lt z₂ × Seg woD.lt μMax => pr.2.1) hPair
        exact hInjR p₁ p₂ _ _ (Subtype.ext hValEq)
  exact ⟨{ graph := gJoin, singleValued := hSV, fibreBound := hFibre, domSmall := hSmall },
         fun _ _ => Iff.rfl⟩

/-- **Column-splitting order & compatibility isomorphism `R(d, κ₁) ≅ R(d, δ) × T_{[δ, κ₁)}`**
    (`lt-n-huge-en.tex`, Equation (15.1) / lines 3093–3096) (`[]` zero axioms). -/
theorem woodin_split_iso {D : Type u} {K₁ : Type u₁} {V : Type w}
    (woD : StrictWellOrder D) (woK : StrictWellOrder K₁)
    (inSuccRank : K₁ → V → Prop) (δ : K₁) :
    (∀ (t : WoodinCond woD inSuccRank) (p : D × K₁) (y : V),
      t.graph p y ↔
        ((projLeftCond woK δ t).cond.graph p y ∨ (projTailCond woK δ t).cond.graph p y)) ∧
    (∀ (t' t : WoodinCond woD inSuccRank),
      CondLe t' t ↔
        (CondLe (projLeftCond woK δ t').cond (projLeftCond woK δ t).cond ∧
         CondLe (projTailCond woK δ t').cond (projTailCond woK δ t).cond)) ∧
    (∀ (t₁ t₂ : WoodinCond woD inSuccRank),
      CondCompatible t₁ t₂ ↔
        (CondCompatible (projLeftCond woK δ t₁).cond (projLeftCond woK δ t₂).cond ∧
         CondCompatible (projTailCond woK δ t₁).cond (projTailCond woK δ t₂).cond)) := by
  have hDecomp : ∀ (t : WoodinCond woD inSuccRank) (p : D × K₁) (y : V),
      t.graph p y ↔
        ((projLeftCond woK δ t).cond.graph p y ∨ (projTailCond woK δ t).cond.graph p y) := by
    intro t p y
    constructor
    · intro h
      cases woK.trichotomous p.2 δ with
      | inl hlt => exact Or.inl ⟨hlt, h⟩
      | inr hrest =>
        cases hrest with
        | inl heq => exact Or.inr ⟨Or.inr heq.symm, h⟩
        | inr hgt => exact Or.inr ⟨Or.inl hgt, h⟩
    · intro h
      cases h with
      | inl hL => exact hL.2
      | inr hR => exact hR.2
  refine ⟨hDecomp, ?_, ?_⟩
  · intro t' t
    constructor
    · intro hLe
      exact ⟨fun p y h => ⟨h.1, hLe p y h.2⟩, fun p y h => ⟨h.1, hLe p y h.2⟩⟩
    · intro hBoth p y h
      cases (hDecomp t p y).mp h with
      | inl hL => exact (hBoth.1 p y hL).2
      | inr hR => exact (hBoth.2 p y hR).2
  · intro t₁ t₂
    constructor
    · intro hCompat
      exact ⟨fun p y₁ y₂ h₁ h₂ => hCompat p y₁ y₂ h₁.2 h₂.2,
             fun p y₁ y₂ h₁ h₂ => hCompat p y₁ y₂ h₁.2 h₂.2⟩
    · intro hBoth p y₁ y₂ h₁ h₂
      cases woK.trichotomous p.2 δ with
      | inl hlt =>
        exact hBoth.1 p y₁ y₂ ⟨hlt, h₁⟩ ⟨hlt, h₂⟩
      | inr hrest =>
        cases hrest with
        | inl heq =>
          exact hBoth.2 p y₁ y₂ ⟨Or.inr heq.symm, h₁⟩ ⟨Or.inr heq.symm, h₂⟩
        | inr hgt =>
          exact hBoth.2 p y₁ y₂ ⟨Or.inl hgt, h₁⟩ ⟨Or.inl hgt, h₂⟩

/-- **Pointwise fixation of `R(d, δ)`** (`lt-n-huge-en.tex`, lines 3098–3101) (`[]` zero axioms). -/
theorem woodin_left_factor_fixed {D : Type u} {K₁ : Type u₁} {V : Type w}
    {woD : StrictWellOrder D} {woK : StrictWellOrder K₁}
    {inSuccRank : K₁ → V → Prop} {δ : K₁}
    (inRankDelta : V → Prop)
    (hSubDelta : ∀ (v : K₁) (y : V), woK.lt v δ → inSuccRank v y → inRankDelta y)
    (hD : D → D) (hK : K₁ → K₁) (hV : V → V)
    (hFixD : ∀ u : D, hD u = u)
    (hFixK : ∀ v : K₁, woK.lt v δ → hK v = v)
    (hFixV : ∀ y : V, inRankDelta y → hV y = y)
    (tL : LeftWoodinCond woD woK inSuccRank δ) :
    ∀ (u : D) (v : K₁) (y : V),
      tL.cond.graph (u, v) y →
      (hD u, hK v) = (u, v) ∧ hV y = y := by
  intro u v y hGraph
  have hvLt : woK.lt v δ := tL.col_lt_δ u v y hGraph
  have hySub : inRankDelta y := hSubDelta v y hvLt (tL.cond.fibreBound u v y hGraph)
  refine ⟨?_, hFixV y hySub⟩
  rw [hFixD u, hFixK v hvLt]

/-! ## 7. `Lemma 15.1` Self-Jump Factorization and `d`-Step DC Transfer (`lines 3114–3148`) -/

/-- **Earliest-name well-ordering of a set `X`** (`lt-n-huge-en.tex`, lines 3121–3125) (`[]` zero axioms). -/
theorem wellOrder_from_earliest_name {Idx : Type u} {X : Type v}
    (woIdx : StrictWellOrder Idx)
    (leastIdx : ∀ (P : Idx → Prop), (∃ i : Idx, P i) →
      { i : Idx // P i ∧ ∀ j : Idx, woIdx.lt j i → ¬ P j })
    (namesValue : Idx → X → Prop)
    (namesUnique : ∀ (i : Idx) (x₁ x₂ : X), namesValue i x₁ → namesValue i x₂ → x₁ = x₂)
    (surjX : ∀ x : X, ∃ i : Idx, namesValue i x) :
    ∃ (earliest : X → Idx),
      (∀ x₁ x₂ : X, earliest x₁ = earliest x₂ → x₁ = x₂) ∧
      (∀ (S : X → Prop), (∃ x : X, S x) →
        ∃ iMin : Idx, (∃ x : X, S x ∧ earliest x = iMin) ∧
          ∀ (x : X), S x → ¬ woIdx.lt (earliest x) iMin) := by
  let earliest : X → Idx := fun x => (leastIdx (fun i => namesValue i x) (surjX x)).1
  have hEarliestSpec : ∀ x : X, namesValue (earliest x) x :=
    fun x => (leastIdx (fun i => namesValue i x) (surjX x)).2.1
  have hInj : ∀ x₁ x₂ : X, earliest x₁ = earliest x₂ → x₁ = x₂ := by
    intro x₁ x₂ hEq
    have h₁ := hEarliestSpec x₁
    rw [hEq] at h₁
    exact namesUnique (earliest x₂) x₁ x₂ h₁ (hEarliestSpec x₂)
  refine ⟨earliest, hInj, ?_⟩
  intro S hSne
  let hasS : Idx → Prop := fun i => ∃ x : X, S x ∧ earliest x = i
  have hHasSne : ∃ i : Idx, hasS i :=
    Exists.elim hSne (fun x hx => ⟨earliest x, x, hx, rfl⟩)
  let lw := leastIdx hasS hHasSne
  refine ⟨lw.1, lw.2.1, ?_⟩
  intro x hx hLt
  exact lw.2.2 (earliest x) hLt ⟨x, hx, rfl⟩

/-- **`Lemma 15.1` regularity preservation of `δ`** (`lt-n-huge-en.tex`, lines 3114–3116) (`[]` zero axioms). -/
theorem lemma15_1_preserves_delta_regular {Ord : Type u}
    (wo : StrictWellOrder Ord) {δ κ₁ μ : Ord}
    (hμLt : wo.lt μ δ) (hδLt : wo.lt δ κ₁)
    (f : Seg wo.lt μ → Seg wo.lt δ)
    (imgF : Seg wo.lt μ → Seg wo.lt κ₁)
    (hFixEntries : ∀ i : Seg wo.lt μ, (imgF i).1 = (f i).1)
    (hElemCofinal : IsCofinalMap wo f → IsCofinalMap wo imgF) :
    ¬ IsCofinalMap wo f := by
  intro hCofL
  have hCofR : IsCofinalMap wo imgF := hElemCofinal hCofL
  let _ := hμLt
  refine Exists.elim (hCofR ⟨δ, hδLt⟩) ?_
  intro i hi
  rw [hFixEntries i] at hi
  exact wo.isIrrefl δ (wo.lt_of_le_of_lt hi (f i).2)

/-- Certified earliest-allowed-value prefix node up to stage `u < η` on the right (`C[H][g × k]`). -/
structure EarliestNode {D : Type u} {Idx : Type u₁} {X : Type v}
    (woD : StrictWellOrder D) (woIdx : StrictWellOrder Idx)
    (enumX : Idx → X) {η : D} (ruleL : HistoryRule woD.lt η X) (u : Seg woD.lt η) where
  hist_idx : Seg woD.lt u.1 → Idx
  idx : Idx
  hist_step : ∀ z : Seg woD.lt u.1,
    ruleL.step ⟨z.1, woD.isTrans z.2 u.2⟩
      (restrictSegLt woD z.2 (fun w => enumX (hist_idx w)))
      (enumX (hist_idx z))
  hist_least : ∀ (z : Seg woD.lt u.1) (j : Idx),
    woIdx.lt j (hist_idx z) →
    ¬ ruleL.step ⟨z.1, woD.isTrans z.2 u.2⟩
        (restrictSegLt woD z.2 (fun w => enumX (hist_idx w)))
        (enumX j)
  idx_step : ruleL.step u (fun w => enumX (hist_idx w)) (enumX idx)
  idx_least : ∀ j : Idx, woIdx.lt j idx →
    ¬ ruleL.step u (fun w => enumX (hist_idx w)) (enumX j)

/-- Uniqueness of earliest-allowed indices across any two `EarliestNode`s (`[]` zero axioms). -/
theorem EarliestNode.coherent_hist {D : Type u} {Idx : Type u₁} {X : Type v}
    {woD : StrictWellOrder D} {woIdx : StrictWellOrder Idx}
    {enumX : Idx → X} {η : D} {ruleL : HistoryRule woD.lt η X}
    {u₁ u₂ : Seg woD.lt η}
    (N₁ : EarliestNode woD woIdx enumX ruleL u₁)
    (N₂ : EarliestNode woD woIdx enumX ruleL u₂) :
    (∀ (z : D) (hz₁ : woD.lt z u₁.1) (hz₂ : woD.lt z u₂.1),
      N₁.hist_idx ⟨z, hz₁⟩ = N₂.hist_idx ⟨z, hz₂⟩) ∧
    (∀ (hz : woD.lt u₁.1 u₂.1), N₁.idx = N₂.hist_idx ⟨u₁.1, hz⟩) := by
  have hCommon : ∀ z : D, Acc woD.lt z →
      ∀ (hz₁ : woD.lt z u₁.1) (hz₂ : woD.lt z u₂.1),
        N₁.hist_idx ⟨z, hz₁⟩ = N₂.hist_idx ⟨z, hz₂⟩ := by
    intro z hAcc
    induction hAcc with
    | intro z₀ _ ih =>
      intro hz₁ hz₂
      let zSeg : Seg woD.lt η := ⟨z₀, woD.isTrans hz₁ u₁.2⟩
      have hHistEq : ∀ w : Seg woD.lt z₀,
          restrictSegLt woD hz₁ (fun q => enumX (N₁.hist_idx q)) w =
          restrictSegLt woD hz₂ (fun q => enumX (N₂.hist_idx q)) w := by
        intro w
        dsimp [restrictSegLt]
        rw [ih w.1 w.2 (woD.isTrans w.2 hz₁) (woD.isTrans w.2 hz₂)]
      cases woIdx.trichotomous (N₁.hist_idx ⟨z₀, hz₁⟩) (N₂.hist_idx ⟨z₀, hz₂⟩) with
      | inl hlt =>
        have hS₁ : ruleL.step zSeg
            (restrictSegLt woD hz₂ (fun q => enumX (N₂.hist_idx q)))
            (enumX (N₁.hist_idx ⟨z₀, hz₁⟩)) :=
          ruleL.ext zSeg _ _ _ hHistEq (N₁.hist_step ⟨z₀, hz₁⟩)
        exact False.elim (N₂.hist_least ⟨z₀, hz₂⟩ (N₁.hist_idx ⟨z₀, hz₁⟩) hlt hS₁)
      | inr hrest =>
        cases hrest with
        | inl heq => exact heq
        | inr hgt =>
          have hS₂ : ruleL.step zSeg
              (restrictSegLt woD hz₁ (fun q => enumX (N₁.hist_idx q)))
              (enumX (N₂.hist_idx ⟨z₀, hz₂⟩)) :=
            ruleL.ext zSeg _ _ _ (fun w => (hHistEq w).symm) (N₂.hist_step ⟨z₀, hz₂⟩)
          exact False.elim (N₁.hist_least ⟨z₀, hz₁⟩ (N₂.hist_idx ⟨z₀, hz₂⟩) hgt hS₂)
  have hPart1 : ∀ (z : D) (hz₁ : woD.lt z u₁.1) (hz₂ : woD.lt z u₂.1),
      N₁.hist_idx ⟨z, hz₁⟩ = N₂.hist_idx ⟨z, hz₂⟩ :=
    fun z hz₁ hz₂ => hCommon z (woD.wf.apply z) hz₁ hz₂
  refine ⟨hPart1, ?_⟩
  intro hz
  have hHistTop : ∀ w : Seg woD.lt u₁.1,
      (fun q => enumX (N₁.hist_idx q)) w =
      restrictSegLt woD hz (fun q => enumX (N₂.hist_idx q)) w := by
    intro w
    cases w with
    | mk wVal hw =>
      exact congrArg enumX (hPart1 wVal hw (woD.isTrans hw hz))
  cases woIdx.trichotomous N₁.idx (N₂.hist_idx ⟨u₁.1, hz⟩) with
  | inl hlt =>
    have hS₁ : ruleL.step u₁
        (restrictSegLt woD hz (fun q => enumX (N₂.hist_idx q)))
        (enumX N₁.idx) :=
      ruleL.ext u₁ _ _ _ hHistTop N₁.idx_step
    exact False.elim (N₂.hist_least ⟨u₁.1, hz⟩ N₁.idx hlt hS₁)
  | inr hrest =>
    cases hrest with
    | inl heq => exact heq
    | inr hgt =>
      have hS₂ : ruleL.step u₁
          (fun q => enumX (N₁.hist_idx q))
          (enumX (N₂.hist_idx ⟨u₁.1, hz⟩)) :=
        ruleL.ext u₁ _ _ _ (fun w => (hHistTop w).symm) (N₂.hist_step ⟨u₁.1, hz⟩)
      exact False.elim (N₁.idx_least (N₂.hist_idx ⟨u₁.1, hz⟩) hgt hS₂)

/-- Constructive transfinite builder of `EarliestNode` at every `u < η` via `Acc.rec`
    (`[]` zero axioms — zero `Classical.choice`, zero `propext`, zero `Quot.sound`). -/
def buildEarliestNode {D : Type u} {Idx : Type u₁} {X : Type v}
    (woD : StrictWellOrder D) (woIdx : StrictWellOrder Idx)
    (leastIdx : ∀ (P : Idx → Prop), (∃ i : Idx, P i) →
      { i : Idx // P i ∧ ∀ j : Idx, woIdx.lt j i → ¬ P j })
    (enumX : Idx → X) (surjX : ∀ y : X, ∃ i : Idx, enumX i = y)
    {η : D} (ruleL : HistoryRule woD.lt η X)
    (hTotL : RuleTotalOnLegal woD ruleL) :
    (u : Seg woD.lt η) → EarliestNode woD woIdx enumX ruleL u := by
  have hByAcc : ∀ (u₀ : D), Acc woD.lt u₀ →
      ∀ (hu₀ : woD.lt u₀ η), EarliestNode woD woIdx enumX ruleL ⟨u₀, hu₀⟩ := by
    intro u₀ hAcc
    induction hAcc with
    | intro u₁ _ ih =>
      intro hu₁
      let prevNode : (z : Seg woD.lt u₁) → EarliestNode woD woIdx enumX ruleL ⟨z.1, woD.isTrans z.2 hu₁⟩ :=
        fun z => ih z.1 z.2 (woD.isTrans z.2 hu₁)
      let hIdx : Seg woD.lt u₁ → Idx := fun z => (prevNode z).idx
      let hist : Seg woD.lt u₁ → X := fun z => enumX (hIdx z)
      have hAgree : ∀ (z : Seg woD.lt u₁) (w : Seg woD.lt z.1),
          (prevNode z).hist_idx w = hIdx ⟨w.1, woD.isTrans w.2 z.2⟩ := by
        intro z w
        let wSeg : Seg woD.lt u₁ := ⟨w.1, woD.isTrans w.2 z.2⟩
        exact ((EarliestNode.coherent_hist (prevNode wSeg) (prevNode z)).2 w.2).symm
      have hHistStep : ∀ z : Seg woD.lt u₁,
          ruleL.step ⟨z.1, woD.isTrans z.2 hu₁⟩ (restrictSegLt woD z.2 hist) (hist z) := by
        intro z
        apply ruleL.ext ⟨z.1, woD.isTrans z.2 hu₁⟩
          (fun w => enumX ((prevNode z).hist_idx w))
          (restrictSegLt woD z.2 hist)
          (hist z)
        · intro w
          dsimp [restrictSegLt, hist]
          rw [hAgree z w]
        · exact (prevNode z).idx_step
      have hHistLeast : ∀ (z : Seg woD.lt u₁) (j : Idx),
          woIdx.lt j (hIdx z) →
          ¬ ruleL.step ⟨z.1, woD.isTrans z.2 hu₁⟩ (restrictSegLt woD z.2 hist) (enumX j) := by
        intro z j hj hBad
        have hBad' : ruleL.step ⟨z.1, woD.isTrans z.2 hu₁⟩
            (fun w => enumX ((prevNode z).hist_idx w)) (enumX j) := by
          apply ruleL.ext ⟨z.1, woD.isTrans z.2 hu₁⟩
            (restrictSegLt woD z.2 hist)
            (fun w => enumX ((prevNode z).hist_idx w))
            (enumX j)
          · intro w
            dsimp [restrictSegLt, hist]
            rw [hAgree z w]
          · exact hBad
        exact (prevNode z).idx_least j hj hBad'
      have hAllowed : ∃ i : Idx, ruleL.step ⟨u₁, hu₁⟩ hist (enumX i) := by
        refine Exists.elim (hTotL ⟨u₁, hu₁⟩ hist hHistStep) ?_
        intro y hy
        refine Exists.elim (surjX y) ?_
        intro i hi
        refine ⟨i, ?_⟩
        rw [hi]
        exact hy
      let lw := leastIdx (fun i => ruleL.step ⟨u₁, hu₁⟩ hist (enumX i)) hAllowed
      exact
        { hist_idx := hIdx
          idx := lw.1
          hist_step := hHistStep
          hist_least := hHistLeast
          idx_step := lw.2.1
          idx_least := lw.2.2 }
  intro u
  exact hByAcc u.1 (woD.wf.apply u.1) u.2

/-- **`Lemma 15.1` Self-Jump `d`-Step Dependent Choice Transfer**
    (`lt-n-huge-en.tex`, lines 3121–3148):
    Suppose on the right (`C[H][g × k]`) `X` is well-ordered by an ordinal enumeration
    `enumX : Idx → X` (`surjX`) over `(Idx, woIdx)` with `leastIdx`, every proper `< d`-prefix on
    `X` belongs to the left structure (`B[H][g]`) so the original left rule `ruleL` is total on
    legal prefixes, `hX : X → XR` (`h^*|_X`) carries `ruleL` steps to the image rule `ruleR`
    (fixing all ordinal indices `< d < δ = crit(h^*)`), and reverse elementarity of
    `h^* : B[H][g] → C[H][g × k]` reflects existence of a `d`-step `ruleR`-legal sequence to `ruleL`.
    Then `ruleL` admits a legal sequence of length `d` (`η`) on the left!
    Proved strictly constructively (`[]` zero axioms). -/
theorem lemma15_1_self_jump_transfer {D : Type u} {Idx : Type u₁} {X : Type v} {XR : Type w}
    (woD : StrictWellOrder D) (woIdx : StrictWellOrder Idx)
    (leastIdx : ∀ (P : Idx → Prop), (∃ i : Idx, P i) →
      { i : Idx // P i ∧ ∀ j : Idx, woIdx.lt j i → ¬ P j })
    (enumX : Idx → X) (surjX : ∀ y : X, ∃ i : Idx, enumX i = y)
    (hX : X → XR)
    {η : D}
    (ruleL : HistoryRule woD.lt η X)
    (ruleR : HistoryRule woD.lt η XR)
    (hTotL : RuleTotalOnLegal woD ruleL)
    (hPushStep : ∀ (u : Seg woD.lt η) (hist : Seg woD.lt u.1 → X) (y : X),
      ruleL.step u hist y → ruleR.step u (fun z => hX (hist z)) (hX y))
    (hReflectElem :
      (∃ sR : Seg woD.lt η → XR, SeqLegal woD ruleR sR) →
      (∃ sL : Seg woD.lt η → X, SeqLegal woD ruleL sL)) :
    ∃ sL : Seg woD.lt η → X, SeqLegal woD ruleL sL := by
  let nodes := buildEarliestNode woD woIdx leastIdx enumX surjX ruleL hTotL
  let sRight : Seg woD.lt η → X := fun u => enumX (nodes u).idx
  have hsRightLegal : SeqLegal woD ruleL sRight := by
    intro u
    apply ruleL.ext u
      (fun z => enumX ((nodes u).hist_idx z))
      (restrictSegLt woD u.2 sRight)
      (sRight u)
    · intro z
      let zSeg : Seg woD.lt η := ⟨z.1, woD.isTrans z.2 u.2⟩
      have hIdxEq : (nodes zSeg).idx = (nodes u).hist_idx z :=
        (EarliestNode.coherent_hist (nodes zSeg) (nodes u)).2 z.2
      dsimp [restrictSegLt, sRight]
      rw [hIdxEq]
    · exact (nodes u).idx_step
  -- Apply `hX = h^*|_X` term-by-term; since `d < δ = crit(h^*)`, proper prefixes match termwise!
  let sImage : Seg woD.lt η → XR := fun u => hX (sRight u)
  have hsImageLegal : SeqLegal woD ruleR sImage := by
    intro u
    exact hPushStep u (restrictSegLt woD u.2 sRight) (sRight u) (hsRightLegal u)
  exact hReflectElem ⟨sImage, hsImageLegal⟩

end LaverChoicelessForcing
