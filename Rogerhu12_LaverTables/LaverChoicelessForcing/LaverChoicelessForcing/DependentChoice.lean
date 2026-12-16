/-
  LaverChoicelessForcing/DependentChoice.lean
  Section 15.1 (lines 3024–3051) & Section 16.2 (lines 3294–3309) of `lt-n-huge-en.tex`:
  Pure-ZF Dependent Choice (`DC_at` / `DC_lt`), First-Failure Regularity,
  Cofinal Interval Splitting, Lévy's Singular-Limit Upgrade (`DC_{<γ} -> DC_{<γ^+}`
  and regularity of `γ^+`), and `<d`-Closed Forcing Preservation of Short Sequences,
  Dependent Choice, and Regularity — proved strictly constructively (`[]` zero axioms,
  with zero hidden `Classical.choice`, `propext`, or `Quot.sound`).
-/

namespace LaverChoicelessForcing

universe u v w

/-! ## 1. Strict Well-Ordered Index Domains and Initial Segments -/

/-- The initial segment `{x : Ord // lt x a}` below `a` under a strict relation `lt`. -/
def Seg {Ord : Type u} (lt : Ord → Ord → Prop) (a : Ord) : Type u :=
  { x : Ord // lt x a }

/-- Reflexive closure `x < y ∨ x = y` of a strict order `lt`. -/
def leOfLt {Ord : Type u} (lt : Ord → Ord → Prop) (x y : Ord) : Prop :=
  lt x y ∨ x = y

/-- A strict well-order structure on `Ord` (pure-ZF ordinal skeleton). -/
structure StrictWellOrder (Ord : Type u) where
  lt : Ord → Ord → Prop
  isIrrefl : ∀ x : Ord, ¬ lt x x
  isTrans : ∀ {x y z : Ord}, lt x y → lt y z → lt x z
  trichotomous : ∀ x y : Ord, lt x y ∨ x = y ∨ lt y x
  wf : WellFounded lt

theorem StrictWellOrder.asymm {Ord : Type u} (wo : StrictWellOrder Ord)
    {x y : Ord} (hxy : wo.lt x y) (hyx : wo.lt y x) : False :=
  wo.isIrrefl x (wo.isTrans hxy hyx)

theorem StrictWellOrder.ne_of_lt {Ord : Type u} (wo : StrictWellOrder Ord)
    {x y : Ord} (hxy : wo.lt x y) : x ≠ y := by
  intro hEq
  subst hEq
  exact wo.isIrrefl x hxy

theorem StrictWellOrder.lt_of_le_of_lt {Ord : Type u} (wo : StrictWellOrder Ord)
    {x y z : Ord} (hxy : leOfLt wo.lt x y) (hyz : wo.lt y z) : wo.lt x z := by
  cases hxy with
  | inl hlt => exact wo.isTrans hlt hyz
  | inr heq => subst heq; exact hyz

theorem StrictWellOrder.lt_of_lt_of_le {Ord : Type u} (wo : StrictWellOrder Ord)
    {x y z : Ord} (hxy : wo.lt x y) (hyz : leOfLt wo.lt y z) : wo.lt x z := by
  cases hyz with
  | inl hlt => exact wo.isTrans hxy hlt
  | inr heq => subst heq; exact hxy

theorem StrictWellOrder.le_trans {Ord : Type u} (wo : StrictWellOrder Ord)
    {x y z : Ord} (hxy : leOfLt wo.lt x y) (hyz : leOfLt wo.lt y z) : leOfLt wo.lt x z := by
  cases hxy with
  | inl hlt => exact Or.inl (wo.lt_of_lt_of_le hlt hyz)
  | inr heq => subst heq; exact hyz

theorem StrictWellOrder.le_antisymm {Ord : Type u} (wo : StrictWellOrder Ord)
    {x y : Ord} (hxy : leOfLt wo.lt x y) (hyx : leOfLt wo.lt y x) : x = y := by
  cases hxy with
  | inr heq => exact heq
  | inl hlt1 =>
    cases hyx with
    | inr heq2 => exact heq2.symm
    | inl hlt2 => exact False.elim (wo.asymm hlt1 hlt2)

/-- Restrict a history `f : Seg lt b → α` to `Seg lt a` when `a ≤ b`. -/
def restrictSeg {Ord : Type u} {α : Type v} (wo : StrictWellOrder Ord)
    {a b : Ord} (hab : leOfLt wo.lt a b) (f : Seg wo.lt b → α) : Seg wo.lt a → α :=
  fun x => f ⟨x.1, wo.lt_of_lt_of_le x.2 hab⟩

/-- Strictly restrict a history `f : Seg lt b → α` to `Seg lt a` when `a < b`. -/
def restrictSegLt {Ord : Type u} {α : Type v} (wo : StrictWellOrder Ord)
    {a b : Ord} (hab : wo.lt a b) (f : Seg wo.lt b → α) : Seg wo.lt a → α :=
  fun x => f ⟨x.1, wo.isTrans x.2 hab⟩

/-! ## 2. Pure-ZF Dependent Choice (`DC_at` and `DC_lt`) -/

/-- Extensional set-theoretic transition rule of length `η` on carrier `α`:
    given stage `x < η` and a history `Seg lt x.1 → α`, specifies legal next values `y : α`,
    depending on the history only through its pointwise values. -/
structure HistoryRule {Ord : Type u} (lt : Ord → Ord → Prop) (η : Ord) (α : Type v) where
  step : (x : Seg lt η) → (Seg lt x.1 → α) → α → Prop
  ext : ∀ (x : Seg lt η) (h₁ h₂ : Seg lt x.1 → α) (y : α),
    (∀ z : Seg lt x.1, h₁ z = h₂ z) → step x h₁ y → step x h₂ y

theorem HistoryRule.transport_stage {Ord : Type u} {α : Type v}
    {lt : Ord → Ord → Prop} {η : Ord}
    (R : HistoryRule lt η α) {x₁ x₂ : Seg lt η} (hx : x₁.1 = x₂.1)
    (h₁ : Seg lt x₁.1 → α) (h₂ : Seg lt x₂.1 → α) (y : α)
    (hEq : ∀ z : Seg lt x₂.1, h₁ ⟨z.1, hx.symm ▸ z.2⟩ = h₂ z)
    (hStep : R.step x₁ h₁ y) : R.step x₂ h₂ y := by
  cases x₁ with
  | mk v₁ p₁ =>
    cases x₂ with
    | mk v₂ p₂ =>
      dsimp at hx
      subst hx
      exact R.ext ⟨v₁, p₂⟩ h₁ h₂ y hEq hStep

/-- A sequence `f : Seg lt β → α` (for `β ≤ η`) is `R`-legal up to `β` if every entry `f x`
    obeys `R.step` given its proper prefix `restrictSegLt wo x.2 f`. -/
def PrefixLegal {Ord : Type u} {α : Type v} (wo : StrictWellOrder Ord)
    {η : Ord} (R : HistoryRule wo.lt η α) (β : Ord) (hβ : leOfLt wo.lt β η)
    (f : Seg wo.lt β → α) : Prop :=
  ∀ x : Seg wo.lt β,
    R.step ⟨x.1, wo.lt_of_lt_of_le x.2 hβ⟩ (restrictSegLt wo x.2 f) (f x)

/-- Full legality of a sequence `f : Seg lt η → α` of length `η`. -/
def SeqLegal {Ord : Type u} {α : Type v} (wo : StrictWellOrder Ord)
    {η : Ord} (R : HistoryRule wo.lt η α) (f : Seg wo.lt η → α) : Prop :=
  ∀ x : Seg wo.lt η, R.step x (restrictSegLt wo x.2 f) (f x)

theorem prefixLegal_of_seqLegal {Ord : Type u} {α : Type v} (wo : StrictWellOrder Ord)
    {η : Ord} (R : HistoryRule wo.lt η α) {f : Seg wo.lt η → α} (hf : SeqLegal wo R f)
    (β : Ord) (hβ : leOfLt wo.lt β η) :
    PrefixLegal wo R β hβ (restrictSeg wo hβ f) := by
  intro x
  exact hf ⟨x.1, wo.lt_of_lt_of_le x.2 hβ⟩

/-- Totality of a rule `R` on all legal proper prefixes of length `< η`
    (lines 3024–3026 & 3138–3139 of `lt-n-huge-en.tex`). -/
def RuleTotalOnLegal {Ord : Type u} {α : Type v} (wo : StrictWellOrder Ord)
    {η : Ord} (R : HistoryRule wo.lt η α) : Prop :=
  ∀ (x : Seg wo.lt η) (hist : Seg wo.lt x.1 → α),
    PrefixLegal wo R x.1 (Or.inl x.2) hist → ∃ y : α, R.step x hist y

/-- Stronger totality on all histories (legal or illegal); implies `RuleTotalOnLegal`. -/
def RuleTotalAll {Ord : Type u} {α : Type v} (wo : StrictWellOrder Ord)
    {η : Ord} (R : HistoryRule wo.lt η α) : Prop :=
  ∀ (x : Seg wo.lt η) (hist : Seg wo.lt x.1 → α), ∃ y : α, R.step x hist y

theorem ruleTotalOnLegal_of_all {Ord : Type u} {α : Type v} (wo : StrictWellOrder Ord)
    {η : Ord} {R : HistoryRule wo.lt η α} (hAll : RuleTotalAll wo R) :
    RuleTotalOnLegal wo R :=
  fun x hist _ => hAll x hist

/-- `DC_at wo η` (at carrier universe `v'`): every extensional rule on a nonempty set `α : Type v'`
    giving a nonempty set of successors to every legal history of length `< η` admits a legal
    sequence of length `η`. -/
def DC_at.{u', v'} {Ord : Type u'} (wo : StrictWellOrder Ord) (η : Ord) : Prop :=
  ∀ (α : Type v') (_ : Nonempty α) (R : HistoryRule wo.lt η α),
    RuleTotalOnLegal wo R → ∃ f : Seg wo.lt η → α, SeqLegal wo R f

/-- `DC_lt wo δ`: `DC_at wo η` holds for every length `η < δ`. -/
def DC_lt.{u', v'} {Ord : Type u'} (wo : StrictWellOrder Ord) (δ : Ord) : Prop :=
  ∀ η : Ord, wo.lt η δ → DC_at.{u', v'} wo η

/-- Zero-length dependent choice (`∀ x, ¬ lt x zero`) holds unconditionally (`[]` zero axioms). -/
theorem dc_zero {Ord : Type u} (wo : StrictWellOrder Ord) (zero : Ord)
    (hZero : ∀ x : Ord, ¬ wo.lt x zero) : DC_at.{u, v} wo zero := by
  intro α _ R _
  refine ⟨fun x => False.elim (hZero x.1 x.2), ?_⟩
  intro x
  exact False.elim (hZero x.1 x.2)

/-- Dependent choice `DC_at wo μ` implies indexed choice `AC_μ` over `Seg wo.lt μ` (`[]` zero axioms). -/
theorem ac_of_dc {Ord : Type u} {α : Type v} (wo : StrictWellOrder Ord) {μ : Ord}
    (hDC : DC_at.{u, v} wo μ) (hne : Nonempty α)
    (P : Seg wo.lt μ → α → Prop) (hNonempty : ∀ i : Seg wo.lt μ, ∃ y : α, P i y) :
    ∃ f : Seg wo.lt μ → α, ∀ i : Seg wo.lt μ, P i (f i) := by
  let R : HistoryRule wo.lt μ α :=
    { step := fun i _ y => P i y
      ext := fun _ _ _ _ _ h => h }
  have hTot : RuleTotalOnLegal wo R := fun i _ _ => hNonempty i
  exact Exists.elim (hDC α hne R hTot) (fun f hf => ⟨f, fun i => hf i⟩)

/-! ## 3. No Successor First Failure (`dc_succ_of_dc`, lines 3027–3028) -/

/-- Constructive successor witness for `ηSucc = η + 1`: `η < ηSucc` and every `x < ηSucc`
    splits into `(x < η) ⊕ (x = η)`. -/
structure SuccSplit {Ord : Type u} (wo : StrictWellOrder Ord) (η ηSucc : Ord) where
  lt_succ : wo.lt η ηSucc
  classify : (x : Seg wo.lt ηSucc) → PLift (wo.lt x.1 η) ⊕ PLift (x.1 = η)

/-- Canonical `StrictWellOrder` on `Nat`. -/
def natStrictWellOrder : StrictWellOrder Nat where
  lt := (· < ·)
  isIrrefl := Nat.lt_irrefl
  isTrans := fun h1 h2 => Nat.lt_trans h1 h2
  trichotomous := fun x y =>
    if hxy : x < y then Or.inl hxy
    else if heq : x = y then Or.inr (Or.inl heq)
    else Or.inr (Or.inr (Nat.lt_of_le_of_ne (Nat.not_lt.mp hxy) (Ne.symm heq)))
  wf := Nat.lt_wfRel.wf

/-- Canonical `SuccSplit` on `Nat` (`n` to `n + 1`). -/
def natSuccSplit (n : Nat) : SuccSplit natStrictWellOrder n (n + 1) where
  lt_succ := Nat.lt_succ_self n
  classify := fun x =>
    if hlt : x.1 < n then Sum.inl ⟨hlt⟩
    else Sum.inr ⟨Nat.le_antisymm (Nat.le_of_lt_succ x.2) (Nat.not_lt.mp hlt)⟩

/-- Extend a sequence `f : Seg lt η → α` by one final value `lastVal : α` along `SuccSplit`. -/
def extendByOne {Ord : Type u} {α : Type v} {wo : StrictWellOrder Ord} {η ηSucc : Ord}
    (sp : SuccSplit wo η ηSucc) (f : Seg wo.lt η → α) (lastVal : α) :
    Seg wo.lt ηSucc → α :=
  fun x =>
    match sp.classify x with
    | Sum.inl hlt => f ⟨x.1, hlt.down⟩
    | Sum.inr _ => lastVal

theorem extendByOne_lt {Ord : Type u} {α : Type v} {wo : StrictWellOrder Ord} {η ηSucc : Ord}
    (sp : SuccSplit wo η ηSucc) (f : Seg wo.lt η → α) (lastVal : α)
    (x : Seg wo.lt ηSucc) (hx : wo.lt x.1 η) :
    extendByOne sp f lastVal x = f ⟨x.1, hx⟩ := by
  unfold extendByOne
  cases sp.classify x with
  | inl _ => rfl
  | inr heq => exact False.elim (wo.ne_of_lt hx heq.down)

theorem extendByOne_top {Ord : Type u} {α : Type v} {wo : StrictWellOrder Ord} {η ηSucc : Ord}
    (sp : SuccSplit wo η ηSucc) (f : Seg wo.lt η → α) (lastVal : α)
    (x : Seg wo.lt ηSucc) (hx : x.1 = η) :
    extendByOne sp f lastVal x = lastVal := by
  unfold extendByOne
  cases sp.classify x with
  | inl hlt =>
    have hBad : wo.lt η η := hx ▸ hlt.down
    exact False.elim (wo.isIrrefl η hBad)
  | inr _ => rfl

/-- **No successor first failure** (`lt-n-huge-en.tex`, lines 3027–3028):
    If `DC_at wo η` holds and `ηSucc` is the ordinal successor of `η`, then `DC_at wo ηSucc` holds.
    Proved purely constructively (`[]` zero axioms). -/
theorem dc_succ_of_dc {Ord : Type u} (wo : StrictWellOrder Ord) {η ηSucc : Ord}
    (sp : SuccSplit wo η ηSucc) (hDC : DC_at.{u, v} wo η) :
    DC_at.{u, v} wo ηSucc := by
  intro α hne R hTot
  let R₀ : HistoryRule wo.lt η α :=
    { step := fun x hist y => R.step ⟨x.1, wo.isTrans x.2 sp.lt_succ⟩ hist y
      ext := fun x h₁ h₂ y hEq hStep =>
        R.ext ⟨x.1, wo.isTrans x.2 sp.lt_succ⟩ h₁ h₂ y hEq hStep }
  have hTot₀ : RuleTotalOnLegal wo R₀ := by
    intro x hist hLeg
    exact hTot ⟨x.1, wo.isTrans x.2 sp.lt_succ⟩ hist (fun z => hLeg z)
  refine Exists.elim (hDC α hne R₀ hTot₀) ?_
  intro f hf
  have hPrefF : PrefixLegal wo R η (Or.inl sp.lt_succ) f := fun x => hf x
  refine Exists.elim (hTot ⟨η, sp.lt_succ⟩ f hPrefF) ?_
  intro lastVal hLast
  let f' : Seg wo.lt ηSucc → α := extendByOne sp f lastVal
  refine ⟨f', ?_⟩
  intro x
  cases sp.classify x with
  | inl hlt =>
    have hVal : f' x = f ⟨x.1, hlt.down⟩ := extendByOne_lt sp f lastVal x hlt.down
    rw [hVal]
    apply R.ext x (restrictSegLt wo hlt.down f) (restrictSegLt wo x.2 f') (f ⟨x.1, hlt.down⟩)
    · intro z
      exact (extendByOne_lt sp f lastVal ⟨z.1, wo.isTrans z.2 x.2⟩ (wo.isTrans z.2 hlt.down)).symm
    · exact hf ⟨x.1, hlt.down⟩
  | inr heq =>
    have hxEq : x = ⟨η, sp.lt_succ⟩ := Subtype.ext heq.down
    subst hxEq
    have hVal : f' ⟨η, sp.lt_succ⟩ = lastVal :=
      extendByOne_top sp f lastVal ⟨η, sp.lt_succ⟩ rfl
    rw [hVal]
    apply R.ext ⟨η, sp.lt_succ⟩ f (restrictSegLt wo sp.lt_succ f') lastVal
    · intro z
      exact (extendByOne_lt sp f lastVal ⟨z.1, wo.isTrans z.2 sp.lt_succ⟩ z.2).symm
    · exact hLast

/-- Finite-length Dependent Choice `DC_n` holds in pure ZF (`[]` zero axioms) for all `n : Nat`. -/
theorem dc_nat_all (n : Nat) : DC_at.{0, v} natStrictWellOrder n := by
  induction n with
  | zero =>
    exact dc_zero natStrictWellOrder 0 (fun _ h => Nat.not_lt_zero _ h)
  | succ k ih =>
    exact dc_succ_of_dc natStrictWellOrder (natSuccSplit k) ih

/-! ## 4. Cofinal Interval Splitting (`dc_of_singular_cofinality`, lines 3028–3035) -/

/-- Three-way interval position of `w < η` relative to `[lo i, hi i)`. -/
inductive IntervalPos {Ord : Type u} (wo : StrictWellOrder Ord) (lo_i hi_i w : Ord) : Type u where
  | below (h : wo.lt w lo_i)
  | inside (hLo : leOfLt wo.lt lo_i w) (hHi : wo.lt w hi_i)
  | above (h : leOfLt wo.lt hi_i w)

/-- Pure-ZF cofinal interval decomposition of a limit ordinal `η` along a shorter cofinal
    index length `κ < η`: `[0, η)` is partitioned into pairwise-disjoint half-open intervals
    `[lo i, hi i)` (`i < κ`), each order-isomorphic via `toLocal`/`fromLocal` to an initial
    segment `Seg wo.lt (len i)` of length `len i < η`. -/
structure CofinalIntervalSplit {Ord : Type u} (wo : StrictWellOrder Ord) (η : Ord) where
  κ : Ord
  κ_lt : wo.lt κ η
  lo : Seg wo.lt κ → Ord
  hi : Seg wo.lt κ → Ord
  len : Seg wo.lt κ → Ord
  len_lt : ∀ i : Seg wo.lt κ, wo.lt (len i) η
  lo_lt_hi : ∀ i : Seg wo.lt κ, wo.lt (lo i) (hi i)
  hi_le_η : ∀ i : Seg wo.lt κ, leOfLt wo.lt (hi i) η
  hi_le_lo_of_lt : ∀ i j : Seg wo.lt κ, wo.lt i.1 j.1 → leOfLt wo.lt (hi i) (lo j)
  idxOf : Seg wo.lt η → Seg wo.lt κ
  idx_lo : ∀ x : Seg wo.lt η, leOfLt wo.lt (lo (idxOf x)) x.1
  idx_hi : ∀ x : Seg wo.lt η, wo.lt x.1 (hi (idxOf x))
  idx_lt_iff : ∀ (x : Seg wo.lt η) (i : Seg wo.lt κ),
    wo.lt x.1 (lo i) ↔ wo.lt (idxOf x).1 i.1
  locate : (i : Seg wo.lt κ) → (w : Seg wo.lt η) → IntervalPos wo (lo i) (hi i) w.1
  toLocal : (i : Seg wo.lt κ) →
    { x : Ord // leOfLt wo.lt (lo i) x ∧ wo.lt x (hi i) } → Seg wo.lt (len i)
  fromLocal : (i : Seg wo.lt κ) →
    Seg wo.lt (len i) → { x : Ord // leOfLt wo.lt (lo i) x ∧ wo.lt x (hi i) }
  local_left_inv : ∀ i p, fromLocal i (toLocal i p) = p
  local_right_inv : ∀ i q, toLocal i (fromLocal i q) = q
  local_lt_iff : ∀ i q₁ q₂,
    wo.lt (fromLocal i q₁).1 (fromLocal i q₂).1 ↔ wo.lt q₁.1 q₂.1

theorem CofinalIntervalSplit.lt_η_of_lt_lo {Ord : Type u} {wo : StrictWellOrder Ord} {η : Ord}
    (sp : CofinalIntervalSplit wo η) (i : Seg wo.lt sp.κ) {x : Ord}
    (hx : wo.lt x (sp.lo i)) : wo.lt x η :=
  wo.lt_of_lt_of_le (wo.isTrans hx (sp.lo_lt_hi i)) (sp.hi_le_η i)

theorem CofinalIntervalSplit.lt_η_of_lt_hi {Ord : Type u} {wo : StrictWellOrder Ord} {η : Ord}
    (sp : CofinalIntervalSplit wo η) (i : Seg wo.lt sp.κ) {x : Ord}
    (hx : wo.lt x (sp.hi i)) : wo.lt x η :=
  wo.lt_of_lt_of_le hx (sp.hi_le_η i)

/-- Every `x < η` satisfying `lo i ≤ x < hi i` has unique interval index `idxOf x = i`. -/
theorem CofinalIntervalSplit.idxOf_eq {Ord : Type u} {wo : StrictWellOrder Ord} {η : Ord}
    (sp : CofinalIntervalSplit wo η) (x : Seg wo.lt η) (i : Seg wo.lt sp.κ)
    (hLo : leOfLt wo.lt (sp.lo i) x.1) (hHi : wo.lt x.1 (sp.hi i)) :
    sp.idxOf x = i := by
  apply Subtype.ext
  cases wo.trichotomous (sp.idxOf x).1 i.1 with
  | inl hlt =>
    have hxLtLo : wo.lt x.1 (sp.lo i) := (sp.idx_lt_iff x i).mpr hlt
    exact False.elim (wo.isIrrefl x.1 (wo.lt_of_lt_of_le hxLtLo hLo))
  | inr hrest =>
    cases hrest with
    | inl heq => exact heq
    | inr hgt =>
      have hHiLeLo : leOfLt wo.lt (sp.hi i) (sp.lo (sp.idxOf x)) :=
        sp.hi_le_lo_of_lt i (sp.idxOf x) hgt
      have hxLtLoIdx : wo.lt x.1 (sp.lo (sp.idxOf x)) :=
        wo.lt_of_lt_of_le hHi hHiLeLo
      exact False.elim (wo.isIrrefl x.1 (wo.lt_of_lt_of_le hxLtLoIdx (sp.idx_lo x)))

/-- Glued prefix on `[0, lo i)` assembled from a macro-history of padded trajectories
    `Seg wo.lt η → α`. -/
def glueTrajectoryPrefix {Ord : Type u} {α : Type v} {wo : StrictWellOrder Ord} {η : Ord}
    (sp : CofinalIntervalSplit wo η)
    (i : Seg wo.lt sp.κ)
    (mhist : Seg wo.lt i.1 → (Seg wo.lt η → α)) :
    Seg wo.lt (sp.lo i) → α :=
  fun z =>
    let zη : Seg wo.lt η := ⟨z.1, sp.lt_η_of_lt_lo i z.2⟩
    let hj : wo.lt (sp.idxOf zη).1 i.1 := (sp.idx_lt_iff zη i).mp z.2
    mhist ⟨(sp.idxOf zη).1, hj⟩ zη

/-- Embed a local block `blk : Seg wo.lt (sp.len i) → α` into a total function `Seg wo.lt η → α`
    using default value `a₀` outside `[lo i, hi i)`. -/
def embedLocalBlock {Ord : Type u} {α : Type v} {wo : StrictWellOrder Ord} {η : Ord}
    (sp : CofinalIntervalSplit wo η) (i : Seg wo.lt sp.κ) (a₀ : α)
    (blk : Seg wo.lt (sp.len i) → α) : Seg wo.lt η → α :=
  fun w =>
    match sp.locate i w with
    | IntervalPos.below _ => a₀
    | IntervalPos.inside hLo hHi => blk (sp.toLocal i ⟨w.1, hLo, hHi⟩)
    | IntervalPos.above _ => a₀

theorem embedLocalBlock_inside {Ord : Type u} {α : Type v} {wo : StrictWellOrder Ord} {η : Ord}
    (sp : CofinalIntervalSplit wo η) (i : Seg wo.lt sp.κ) (a₀ : α)
    (blk : Seg wo.lt (sp.len i) → α) (w : Seg wo.lt η)
    (hLo : leOfLt wo.lt (sp.lo i) w.1) (hHi : wo.lt w.1 (sp.hi i)) :
    embedLocalBlock sp i a₀ blk w = blk (sp.toLocal i ⟨w.1, hLo, hHi⟩) := by
  unfold embedLocalBlock
  cases sp.locate i w with
  | below hlt => exact False.elim (wo.isIrrefl w.1 (wo.lt_of_lt_of_le hlt hLo))
  | inside _ _ => rfl
  | above hge => exact False.elim (wo.isIrrefl w.1 (wo.lt_of_lt_of_le hHi hge))

/-- **Cofinal interval splitting for Dependent Choice** (`lt-n-huge-en.tex`, lines 3028–3035):
    If `η` has a cofinal interval split of length `κ < η` into intervals of lengths `len i < η`,
    `DC_at` holds at `κ` and at each `len i` (`i < κ`), then `DC_at wo η` holds.
    Proved strictly constructively (`[]` zero axioms). -/
theorem dc_of_singular_cofinality {Ord : Type u} (wo : StrictWellOrder Ord) {η : Ord}
    (sp : CofinalIntervalSplit wo η)
    (hDC_κ : DC_at.{u, max u v} wo sp.κ)
    (hDC_intervals : ∀ i : Seg wo.lt sp.κ, DC_at.{u, v} wo (sp.len i)) :
    DC_at.{u, v} wo η := by
  intro α hne R hTot
  let Carrier : Type (max u v) := Seg wo.lt η → α
  have hCarrierNe : Nonempty Carrier :=
    Nonempty.elim hne (fun a₀ => ⟨fun _ => a₀⟩)
  let spliceHist : (i : Seg wo.lt sp.κ) → (Seg wo.lt (sp.lo i) → α) → Carrier →
      (xSub : { x : Ord // wo.lt x (sp.hi i) }) → (Seg wo.lt xSub.1 → α) :=
    fun i pref cand xSub w =>
      let wη : Seg wo.lt η := ⟨w.1, sp.lt_η_of_lt_hi i (wo.isTrans w.2 xSub.2)⟩
      match sp.locate i wη with
      | IntervalPos.below hlt => pref ⟨w.1, hlt⟩
      | IntervalPos.inside _ _ => cand wη
      | IntervalPos.above hge =>
        False.elim (wo.isIrrefl w.1 (wo.lt_of_lt_of_le (wo.isTrans w.2 xSub.2) hge))
  let macroRule : HistoryRule wo.lt sp.κ Carrier :=
    { step := fun i mhist cand =>
        ∀ (x : Seg wo.lt η), leOfLt wo.lt (sp.lo i) x.1 → (hHi : wo.lt x.1 (sp.hi i)) →
          R.step x (spliceHist i (glueTrajectoryPrefix sp i mhist) cand ⟨x.1, hHi⟩) (cand x)
      ext := fun i m₁ m₂ cand hEq hStep x hLo hHi => by
        apply R.ext x _ _ (cand x) _ (hStep x hLo hHi)
        intro w
        let wη : Seg wo.lt η := ⟨w.1, sp.lt_η_of_lt_hi i (wo.isTrans w.2 hHi)⟩
        dsimp [spliceHist]
        cases sp.locate i wη with
        | below _ =>
          exact congrFun (hEq _) wη
        | inside _ _ => rfl
        | above hge =>
          exact False.elim (wo.isIrrefl w.1 (wo.lt_of_lt_of_le (wo.isTrans w.2 hHi) hge)) }
  have hGlueLegal : ∀ (i : Seg wo.lt sp.κ) (mhist : Seg wo.lt i.1 → Carrier),
      PrefixLegal wo macroRule i.1 (Or.inl i.2) mhist →
      PrefixLegal wo R (sp.lo i)
        (wo.le_trans (Or.inl (sp.lo_lt_hi i)) (sp.hi_le_η i))
        (glueTrajectoryPrefix sp i mhist) := by
    intro i mhist hMLeg z
    let zη : Seg wo.lt η := ⟨z.1, sp.lt_η_of_lt_lo i z.2⟩
    let j : Seg wo.lt sp.κ := sp.idxOf zη
    have hj : wo.lt j.1 i.1 := (sp.idx_lt_iff zη i).mp z.2
    let j' : Seg wo.lt sp.κ := ⟨j.1, wo.lt_of_lt_of_le hj (Or.inl i.2)⟩
    have hjEq : j' = j := Subtype.ext rfl
    have hLoJ' : leOfLt wo.lt (sp.lo j') zη.1 := hjEq.symm ▸ sp.idx_lo zη
    have hHiJ' : wo.lt zη.1 (sp.hi j') := hjEq.symm ▸ sp.idx_hi zη
    have hStepJ := hMLeg ⟨j.1, hj⟩ zη hLoJ' hHiJ'
    apply R.ext zη _ (restrictSegLt wo z.2 (glueTrajectoryPrefix sp i mhist))
      (glueTrajectoryPrefix sp i mhist z) _ hStepJ
    intro w
    let wη : Seg wo.lt η := ⟨w.1, sp.lt_η_of_lt_hi j' (wo.isTrans w.2 hHiJ')⟩
    dsimp [spliceHist]
    cases sp.locate j' wη with
    | below _ => rfl
    | inside hLoW hHiW =>
      have hLoWJ : leOfLt wo.lt (sp.lo j) wη.1 := hjEq ▸ hLoW
      have hHiWJ : wo.lt wη.1 (sp.hi j) := hjEq ▸ hHiW
      have hIdxW : sp.idxOf wη = j := sp.idxOf_eq wη j hLoWJ hHiWJ
      have hSub : (⟨j.1, hj⟩ : Seg wo.lt i.1) =
          ⟨(sp.idxOf wη).1, (sp.idx_lt_iff wη i).mp (wo.isTrans w.2 z.2)⟩ :=
        Subtype.ext (congrArg Subtype.val hIdxW).symm
      exact congrFun (congrArg mhist hSub) wη
    | above hgeW =>
      exact False.elim (wo.isIrrefl w.1
        (wo.lt_of_lt_of_le (wo.isTrans w.2 hHiJ') hgeW))
  have hMacroTot : RuleTotalOnLegal wo macroRule := by
    intro i mhist hMLeg
    have hPrefLo := hGlueLegal i mhist hMLeg
    let pref := glueTrajectoryPrefix sp i mhist
    let localHistToFull : (q : Seg wo.lt (sp.len i)) → (Seg wo.lt q.1 → α) →
        Seg wo.lt (sp.fromLocal i q).1 → α :=
      fun q lhist w =>
        let xSub := sp.fromLocal i q
        let wη : Seg wo.lt η := ⟨w.1, sp.lt_η_of_lt_hi i (wo.isTrans w.2 xSub.2.2)⟩
        match sp.locate i wη with
        | IntervalPos.below hlt => pref ⟨w.1, hlt⟩
        | IntervalPos.inside hLoW hHiW =>
          let qW := sp.toLocal i ⟨w.1, hLoW, hHiW⟩
          have hqW_lt : wo.lt qW.1 q.1 := by
            have hMap := (sp.local_lt_iff i qW q).mp
            have hFromW : (sp.fromLocal i qW).1 = w.1 :=
              congrArg Subtype.val (sp.local_left_inv i ⟨w.1, hLoW, hHiW⟩)
            rw [hFromW] at hMap
            exact hMap w.2
          lhist ⟨qW.1, hqW_lt⟩
        | IntervalPos.above hge =>
          False.elim (wo.isIrrefl w.1 (wo.lt_of_lt_of_le (wo.isTrans w.2 xSub.2.2) hge))
    let sRule : HistoryRule wo.lt (sp.len i) α :=
      { step := fun q lhist y =>
          let xSub := sp.fromLocal i q
          R.step ⟨xSub.1, sp.lt_η_of_lt_hi i xSub.2.2⟩ (localHistToFull q lhist) y
        ext := fun q h₁ h₂ y hEq hStep => by
          apply R.ext _ _ _ y _ hStep
          intro w
          let xSub := sp.fromLocal i q
          let wη : Seg wo.lt η := ⟨w.1, sp.lt_η_of_lt_hi i (wo.isTrans w.2 xSub.2.2)⟩
          dsimp [localHistToFull]
          cases sp.locate i wη with
          | below _ => rfl
          | inside _ _ => exact hEq _
          | above hge =>
            exact False.elim (wo.isIrrefl w.1
              (wo.lt_of_lt_of_le (wo.isTrans w.2 xSub.2.2) hge)) }
    have hLocalTot : RuleTotalOnLegal wo sRule := by
      intro q lhist hLLeg
      let xSub := sp.fromLocal i q
      let xη : Seg wo.lt η := ⟨xSub.1, sp.lt_η_of_lt_hi i xSub.2.2⟩
      apply hTot xη (localHistToFull q lhist)
      intro w
      let wη : Seg wo.lt η := ⟨w.1, sp.lt_η_of_lt_hi i (wo.isTrans w.2 xSub.2.2)⟩
      cases hLocW : sp.locate i wη with
      | below hltW =>
        have hValW : localHistToFull q lhist w = pref ⟨w.1, hltW⟩ := by
          dsimp [localHistToFull]
          rw [hLocW]
        rw [hValW]
        apply R.ext wη
          (restrictSegLt wo hltW pref)
          (restrictSegLt wo w.2 (localHistToFull q lhist))
          (pref ⟨w.1, hltW⟩)
        · intro u
          let uη : Seg wo.lt η :=
            ⟨u.1, sp.lt_η_of_lt_hi i (wo.isTrans (wo.isTrans u.2 w.2) xSub.2.2)⟩
          have huLtLo : wo.lt u.1 (sp.lo i) := wo.isTrans u.2 hltW
          show pref ⟨u.1, huLtLo⟩ = localHistToFull q lhist ⟨u.1, wo.isTrans u.2 w.2⟩
          dsimp [localHistToFull]
          cases sp.locate i uη with
          | below _ => rfl
          | inside hLoU _ =>
            exact False.elim (wo.isIrrefl u.1 (wo.lt_of_lt_of_le huLtLo hLoU))
          | above hgeU =>
            exact False.elim (wo.isIrrefl u.1
              (wo.lt_of_lt_of_le (wo.isTrans huLtLo (sp.lo_lt_hi i)) hgeU))
        · exact hPrefLo ⟨w.1, hltW⟩
      | inside hLoW hHiW =>
        let pW : { x : Ord // leOfLt wo.lt (sp.lo i) x ∧ wo.lt x (sp.hi i) } :=
          ⟨w.1, hLoW, hHiW⟩
        let qW : Seg wo.lt (sp.len i) := sp.toLocal i pW
        have hFromQW : sp.fromLocal i qW = pW := sp.local_left_inv i pW
        have hqW_lt : wo.lt qW.1 q.1 := by
          have hMap := (sp.local_lt_iff i qW q).mp
          have hFromVal : (sp.fromLocal i qW).1 = w.1 := congrArg Subtype.val hFromQW
          rw [hFromVal] at hMap
          exact hMap w.2
        have hValW : localHistToFull q lhist w = lhist ⟨qW.1, hqW_lt⟩ := by
          dsimp [localHistToFull]
          rw [hLocW]
        rw [hValW]
        let qW' : Seg wo.lt (sp.len i) := ⟨qW.1, wo.lt_of_lt_of_le hqW_lt (Or.inl q.2)⟩
        have hQWEq : qW' = qW := Subtype.ext rfl
        have hFromQW' : (sp.fromLocal i qW').1 = w.1 := by
          rw [hQWEq]
          exact congrArg Subtype.val hFromQW
        have hStepQW := hLLeg ⟨qW.1, hqW_lt⟩
        apply R.transport_stage
          (x₁ := ⟨(sp.fromLocal i qW').1, sp.lt_η_of_lt_hi i (sp.fromLocal i qW').2.2⟩)
          (x₂ := wη) hFromQW'
          (localHistToFull qW' (restrictSegLt wo hqW_lt lhist))
          (restrictSegLt wo w.2 (localHistToFull q lhist))
          (lhist ⟨qW.1, hqW_lt⟩)
        · intro u
          let uη : Seg wo.lt η := ⟨u.1, sp.lt_η_of_lt_hi i (wo.isTrans u.2 hHiW)⟩
          cases sp.locate i uη with
          | below _ => rfl
          | inside _ _ => rfl
          | above hgeU =>
            exact False.elim (wo.isIrrefl u.1
              (wo.lt_of_lt_of_le (wo.isTrans u.2 hHiW) hgeU))
        · exact hStepQW
      | above hgeW =>
        exact False.elim (wo.isIrrefl w.1
          (wo.lt_of_lt_of_le (wo.isTrans w.2 xSub.2.2) hgeW))
    refine Exists.elim (hDC_intervals i α hne sRule hLocalTot) ?_
    intro blk hBlk
    refine Nonempty.elim hne ?_
    intro a₀
    let cand : Carrier := embedLocalBlock sp i a₀ blk
    refine ⟨cand, ?_⟩
    intro x hLoX hHiX
    let pX : { y : Ord // leOfLt wo.lt (sp.lo i) y ∧ wo.lt y (sp.hi i) } := ⟨x.1, hLoX, hHiX⟩
    let qX : Seg wo.lt (sp.len i) := sp.toLocal i pX
    have hFromQX : (sp.fromLocal i qX).1 = x.1 :=
      congrArg Subtype.val (sp.local_left_inv i pX)
    have hCandX : cand x = blk qX := embedLocalBlock_inside sp i a₀ blk x hLoX hHiX
    rw [hCandX]
    have hStepQX := hBlk qX
    apply R.transport_stage
      (x₁ := ⟨(sp.fromLocal i qX).1, sp.lt_η_of_lt_hi i (sp.fromLocal i qX).2.2⟩)
      (x₂ := x) hFromQX
      (localHistToFull qX (restrictSegLt wo qX.2 blk))
      (spliceHist i pref cand ⟨x.1, hHiX⟩)
      (blk qX)
    · intro w
      let wη : Seg wo.lt η := ⟨w.1, sp.lt_η_of_lt_hi i (wo.isTrans w.2 hHiX)⟩
      dsimp [localHistToFull, spliceHist]
      cases sp.locate i wη with
      | below _ => rfl
      | inside hLoW hHiW =>
        exact (embedLocalBlock_inside sp i a₀ blk wη hLoW hHiW).symm
      | above hgeW =>
        exact False.elim (wo.isIrrefl w.1
          (wo.lt_of_lt_of_le (wo.isTrans w.2 hHiX) hgeW))
    · exact hStepQX
  refine Exists.elim (hDC_κ Carrier hCarrierNe macroRule hMacroTot) ?_
  intro M hM
  let F : Seg wo.lt η → α := fun x => M (sp.idxOf x) x
  refine ⟨F, ?_⟩
  intro x
  let i := sp.idxOf x
  have hStepI := hM i x (sp.idx_lo x) (sp.idx_hi x)
  apply R.ext x _ (restrictSegLt wo x.2 F) (F x) _ hStepI
  intro w
  let wη : Seg wo.lt η := ⟨w.1, sp.lt_η_of_lt_hi i (wo.isTrans w.2 (sp.idx_hi x))⟩
  dsimp [spliceHist]
  cases sp.locate i wη with
  | below _ => rfl
  | inside hLoW hHiW =>
    have hIdxW : sp.idxOf wη = i := sp.idxOf_eq wη i hLoW hHiW
    show M i wη = M (sp.idxOf wη) wη
    rw [hIdxW]
  | above hgeW =>
    exact False.elim (wo.isIrrefl w.1
      (wo.lt_of_lt_of_le (wo.isTrans w.2 (sp.idx_hi x)) hgeW))

/-- **First-failure regularity** (`lt-n-huge-en.tex`, lines 3026–3035):
    If `DC_lt` holds below `η` (at both carrier universe `v` and block universe `max u v`),
    and `DC_at.{u, v} wo η` fails, then:
    (1) `η` is non-empty (`¬ ∀ x, ¬ lt x η`),
    (2) `η` is not a successor ordinal (`∀ β < η, ¬ Nonempty (SuccSplit wo β η)`), and
    (3) `η` admits no shorter cofinal interval split (`¬ Nonempty (CofinalIntervalSplit wo η)`). -/
theorem dc_first_failure_regular {Ord : Type u} (wo : StrictWellOrder Ord) {η : Ord}
    (hDC_lt_v : DC_lt.{u, v} wo η)
    (hDC_lt_blk : DC_lt.{u, max u v} wo η)
    (hFail : ¬ DC_at.{u, v} wo η) :
    (¬ ∀ x : Ord, ¬ wo.lt x η) ∧
    (∀ β : Ord, wo.lt β η → ¬ Nonempty (SuccSplit wo β η)) ∧
    (¬ Nonempty (CofinalIntervalSplit wo η)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hZero
    exact hFail (dc_zero wo η hZero)
  · intro β hβ hSp
    exact Nonempty.elim hSp (fun sp => hFail (dc_succ_of_dc wo sp (hDC_lt_v β hβ)))
  · intro hCof
    exact Nonempty.elim hCof (fun sp =>
      hFail (dc_of_singular_cofinality wo sp
        (hDC_lt_blk sp.κ sp.κ_lt)
        (fun i => hDC_lt_v (sp.len i) (sp.len_lt i))))

/-! ## 5. Lévy Singular-Limit Upgrade & Hartogs Successor Regularity (`lines 3294–3309`) -/

/-- Classification of every ordinal `θ < γ⁺` relative to the singular limit `γ`:
    either `θ < γ`, `θ = γ`, `θ` is a successor ordinal `β + 1` (`β < θ`), or
    `θ ∈ (γ, γ⁺)` is a non-initial limit ordinal (which therefore injects into `γ`
    and carries a cofinal interval split of length `≤ γ < θ`). -/
inductive BelowHartogsClass {Ord : Type u} (wo : StrictWellOrder Ord) (γ θ : Ord) : Type u where
  | belowGamma (h : wo.lt θ γ)
  | eqGamma (h : θ = γ)
  | succOrd (β : Ord) (sp : SuccSplit wo β θ)
  | nonInitialLimit (sp : CofinalIntervalSplit wo θ)

/-- Pure-ZF Hartogs successor frame over a singular limit cardinal `γ`
    (`lt-n-huge-en.tex`, lines 3294–3309). -/
structure SingularHartogsFrame {Ord : Type u} (wo : StrictWellOrder Ord) where
  γ : Ord
  γPlus : Ord
  γ_lt_γPlus : wo.lt γ γPlus
  gammaNonempty : Nonempty (Seg wo.lt γ)
  gammaSplit : CofinalIntervalSplit wo γ
  classifyBelow : (θ : Seg wo.lt γPlus) → BelowHartogsClass wo γ θ.1
  coverBelow : ∀ α : Seg wo.lt γPlus,
    ∃ g : Seg wo.lt γ → Seg wo.lt γPlus,
      ∀ ξ : Seg wo.lt γPlus, leOfLt wo.lt ξ.1 α.1 → ∃ u : Seg wo.lt γ, g u = ξ
  squareSurj : Seg wo.lt γ → Seg wo.lt γ × Seg wo.lt γ
  squareSurj_onto : ∀ p : Seg wo.lt γ × Seg wo.lt γ, ∃ u : Seg wo.lt γ, squareSurj u = p
  surjFromGammaOfLe : ∀ {μ : Ord}, leOfLt wo.lt μ γ → Nonempty (Seg wo.lt μ) →
    { π : Seg wo.lt γ → Seg wo.lt μ // ∀ i : Seg wo.lt μ, ∃ u : Seg wo.lt γ, π u = i }
  leastPreimage : ∀ {β : Type u} (f : Seg wo.lt γ → β) (y : β),
    (∃ u : Seg wo.lt γ, f u = y) → { u : Seg wo.lt γ // f u = y }
  hartogs_no_inj : ∀ inj : Seg wo.lt γPlus → Seg wo.lt γ,
    (∀ x₁ x₂, inj x₁ = inj x₂ → x₁ = x₂) → False

/-- **Lévy's singular-limit Dependent Choice upgrade** (`lt-n-huge-en.tex`, lines 3294–3303):
    If `γ` is singular (`gammaSplit : CofinalIntervalSplit wo γ` of length `κ < γ`) and
    `DC_{<γ}` holds, then `DC_{<γ⁺}` holds (`∀ θ < γ⁺, DC_at wo θ`), proved by positive
    transfinite induction `Acc.rec` with strictly `[]` zero axioms. -/
theorem levy_singular_dc_upgrade {Ord : Type u} (wo : StrictWellOrder Ord)
    (F : SingularHartogsFrame wo)
    (hDC_lt_γ : DC_lt.{u, u} wo F.γ) :
    DC_lt.{u, u} wo F.γPlus := by
  have hInd : ∀ θ : Ord, Acc wo.lt θ → wo.lt θ F.γPlus → DC_at.{u, u} wo θ := by
    intro θ hAcc
    induction hAcc with
    | intro x _ ih =>
      intro hxLt
      cases F.classifyBelow ⟨x, hxLt⟩ with
      | belowGamma hLtG =>
        exact hDC_lt_γ x hLtG
      | eqGamma hEqG =>
        subst hEqG
        exact dc_of_singular_cofinality.{u, u} wo F.gammaSplit
          (hDC_lt_γ F.gammaSplit.κ F.gammaSplit.κ_lt)
          (fun i => hDC_lt_γ (F.gammaSplit.len i) (F.gammaSplit.len_lt i))
      | succOrd β sp =>
        have hβLt : wo.lt β F.γPlus := wo.isTrans sp.lt_succ hxLt
        exact dc_succ_of_dc.{u, u} wo sp (ih β sp.lt_succ hβLt)
      | nonInitialLimit sp =>
        exact dc_of_singular_cofinality.{u, u} wo sp
          (ih sp.κ sp.κ_lt (wo.isTrans sp.κ_lt hxLt))
          (fun i => ih (sp.len i) (sp.len_lt i) (wo.isTrans (sp.len_lt i) hxLt))
  intro θ hθ
  exact hInd θ (wo.wf.apply θ) hθ

/-- A map `c : Seg wo.lt μ → Seg wo.lt δ` is cofinal in `δ` if every `ξ < δ` lies `≤ c i`
    for some `i < μ`. -/
def IsCofinalMap {Ord : Type u} (wo : StrictWellOrder Ord) {μ δ : Ord}
    (c : Seg wo.lt μ → Seg wo.lt δ) : Prop :=
  ∀ ξ : Seg wo.lt δ, ∃ i : Seg wo.lt μ, leOfLt wo.lt ξ.1 (c i).1

/-- **Regularity of the Hartogs successor `γ⁺` at a singular inverse limit**
    (`lt-n-huge-en.tex`, lines 3303–3309):
    Under `DC_{<γ}` with `γ` singular, `DC_{<γ⁺}` holds (`levy_singular_dc_upgrade`), and no
    ordinal `μ ≤ γ` admits a cofinal map into `γ⁺`. Proved strictly constructively (`[]` zero axioms). -/
theorem hartogs_succ_regular_of_dc {Ord : Type u} (wo : StrictWellOrder Ord)
    (F : SingularHartogsFrame wo)
    (hDC_lt_γ : DC_lt.{u, u} wo F.γ) :
    ∀ (μ : Ord), leOfLt wo.lt μ F.γ →
      ∀ (c : Seg wo.lt μ → Seg wo.lt F.γPlus), ¬ IsCofinalMap wo c := by
  have hDC_plus : DC_lt.{u, u} wo F.γPlus := levy_singular_dc_upgrade wo F hDC_lt_γ
  intro μ hμLe c hCof
  have hμLtPlus : wo.lt μ F.γPlus := wo.lt_of_le_of_lt hμLe F.γ_lt_γPlus
  have hDC_μ : DC_at.{u, u} wo μ := hDC_plus μ hμLtPlus
  let pt0 : Seg wo.lt F.γPlus := ⟨F.γ, F.γ_lt_γPlus⟩
  have hCoverTypeNe : Nonempty (Seg wo.lt F.γ → Seg wo.lt F.γPlus) := ⟨fun _ => pt0⟩
  refine Exists.elim (hCof pt0) ?_
  intro i₀ _
  have hμNe : Nonempty (Seg wo.lt μ) := ⟨i₀⟩
  let P : Seg wo.lt μ → (Seg wo.lt F.γ → Seg wo.lt F.γPlus) → Prop :=
    fun i g => ∀ ξ : Seg wo.lt F.γPlus, leOfLt wo.lt ξ.1 (c i).1 → ∃ u : Seg wo.lt F.γ, g u = ξ
  have hP_nonempty : ∀ i : Seg wo.lt μ, ∃ g, P i g := fun i => F.coverBelow (c i)
  refine Exists.elim (ac_of_dc wo hDC_μ hCoverTypeNe P hP_nonempty) ?_
  intro fam hFam
  let πμ := F.surjFromGammaOfLe hμLe hμNe
  let combined : Seg wo.lt F.γ → Seg wo.lt F.γPlus :=
    fun w =>
      let pq := F.squareSurj w
      fam (πμ.1 pq.1) pq.2
  have hCombOnto : ∀ ξ : Seg wo.lt F.γPlus, ∃ w : Seg wo.lt F.γ, combined w = ξ := by
    intro ξ
    refine Exists.elim (hCof ξ) ?_
    intro i hi
    refine Exists.elim (hFam i ξ hi) ?_
    intro v hv
    refine Exists.elim (πμ.2 i) ?_
    intro u hu
    refine Exists.elim (F.squareSurj_onto (u, v)) ?_
    intro w hw
    refine ⟨w, ?_⟩
    dsimp [combined]
    rw [hw, hu, hv]
  let inj : Seg wo.lt F.γPlus → Seg wo.lt F.γ :=
    fun ξ => (F.leastPreimage combined ξ (hCombOnto ξ)).1
  have hInj : ∀ x₁ x₂ : Seg wo.lt F.γPlus, inj x₁ = inj x₂ → x₁ = x₂ := by
    intro x₁ x₂ hEq
    have hx₁ : combined (inj x₁) = x₁ := (F.leastPreimage combined x₁ (hCombOnto x₁)).2
    have hx₂ : combined (inj x₂) = x₂ := (F.leastPreimage combined x₂ (hCombOnto x₂)).2
    rw [← hx₁, ← hx₂, hEq]
  exact F.hartogs_no_inj inj hInj

/-! ## 6. `<d`-Closed Forcing Posets: Short Sequences, `DC_{<d}`, and Regularity (`lines 3037–3050`) -/

/-- Set forcing preorder `(P, le)` with stronger conditions smaller (`q ≤ p` strengthens `p`). -/
structure ForcingPreorder (P : Type v) where
  le : P → P → Prop
  le_refl : ∀ p : P, le p p
  le_trans : ∀ {p q r : P}, le p q → le q r → le p r

/-- A sequence `s : Seg wo.lt μ → P` is descending in `fp` if `i ≤ j → s j ≤ s i`. -/
def IsDescendingSeq {Ord : Type u} {P : Type v} (wo : StrictWellOrder Ord)
    (fp : ForcingPreorder P) {μ : Ord} (s : Seg wo.lt μ → P) : Prop :=
  ∀ i j : Seg wo.lt μ, leOfLt wo.lt i.1 j.1 → fp.le (s j) (s i)

/-- A forcing preorder `fp` is `<d`-closed relative to base conditions: for every `μ < d`,
    every base condition `p₀`, and every descending sequence `s : Seg μ → P` below `p₀`,
    there exists `q ≤ p₀` below every `s i`. -/
def IsLtClosed {Ord : Type u} {P : Type v} (wo : StrictWellOrder Ord)
    (fp : ForcingPreorder P) (d : Ord) : Prop :=
  ∀ (μ : Ord), wo.lt μ d → ∀ (p₀ : P) (s : Seg wo.lt μ → P),
    (∀ i : Seg wo.lt μ, fp.le (s i) p₀) →
    IsDescendingSeq wo fp s →
    ∃ q : P, fp.le q p₀ ∧ ∀ i : Seg wo.lt μ, fp.le q (s i)

/-- Abstract forcing relation for a name `dotF` representing a sequence `Seg wo.lt μ → A`
    of elements of a ground set `A`: `forcesEntry p i a` stands for `p Vdash dotF(ǐ) = ǎ`. -/
structure ForcedGroundSeq {Ord : Type u} {P : Type v} (A : Type w)
    (wo : StrictWellOrder Ord) (fp : ForcingPreorder P) (μ : Ord) where
  forcesEntry : P → Seg wo.lt μ → A → Prop
  mono : ∀ {p q : P} {i : Seg wo.lt μ} {a : A},
    fp.le q p → forcesEntry p i a → forcesEntry q i a
  dense_decide : ∀ (p : P) (i : Seg wo.lt μ),
    ∃ q : P, ∃ a : A, fp.le q p ∧ forcesEntry q i a

/-- **`<d`-closed forcing adds no new short ground sequences** (`lt-n-huge-en.tex`, lines 3037–3041):
    Under `DC_{<d}`, if `fp` is `<d`-closed, then below any `p₀ : P`, every forced sequence of
    length `μ < d` of elements of a nonempty ground set `A` is decided simultaneously by a single
    strengthening `q ≤ p₀` to equal a ground sequence `g : Seg wo.lt μ → A` (`[]` zero axioms). -/
theorem closed_poset_decides_short_seq {Ord : Type u} {P : Type v} {A : Type w}
    (wo : StrictWellOrder Ord) (fp : ForcingPreorder P) {d μ : Ord}
    (hClosed : IsLtClosed wo fp d) (hμ : wo.lt μ d)
    (hDC_μ : DC_at.{u, max v w} wo μ)
    (hneA : Nonempty A) (p₀ : P) (dotF : ForcedGroundSeq A wo fp μ) :
    ∃ q : P, ∃ g : Seg wo.lt μ → A,
      fp.le q p₀ ∧ ∀ i : Seg wo.lt μ, dotF.forcesEntry q i (g i) := by
  let Pair : Type (max v w) := { p : P // fp.le p p₀ } × A
  have hPairNe : Nonempty Pair :=
    Nonempty.elim hneA (fun a₀ => ⟨(⟨p₀, fp.le_refl p₀⟩, a₀)⟩)
  let decideRule : HistoryRule wo.lt μ Pair :=
    { step := fun i hist cand =>
        (∀ j : Seg wo.lt i.1, fp.le cand.1.1 (hist j).1.1) ∧
        dotF.forcesEntry cand.1.1 i cand.2
      ext := fun _ h₁ h₂ cand hEq hStep =>
        ⟨fun j => by rw [← hEq j]; exact hStep.1 j, hStep.2⟩ }
  have hTot : RuleTotalOnLegal wo decideRule := by
    intro i hist hLeg
    let seqCond : Seg wo.lt i.1 → P := fun j => (hist j).1.1
    have hBelowP0 : ∀ j : Seg wo.lt i.1, fp.le (seqCond j) p₀ := fun j => (hist j).1.2
    have hDesc : IsDescendingSeq wo fp seqCond := by
      intro j₁ j₂ hle
      cases hle with
      | inl hlt =>
        exact (hLeg j₂).1 ⟨j₁.1, hlt⟩
      | inr heq =>
        have hSubEq : j₁ = j₂ := Subtype.ext heq
        subst hSubEq
        exact fp.le_refl (seqCond j₁)
    refine Exists.elim (hClosed i.1 (wo.isTrans i.2 hμ) p₀ seqCond hBelowP0 hDesc) ?_
    intro pLb hpLb
    refine Exists.elim (dotF.dense_decide pLb i) ?_
    intro q hexA
    refine Exists.elim hexA ?_
    intro a hqa
    have hqP0 : fp.le q p₀ := fp.le_trans hqa.1 hpLb.1
    refine ⟨(⟨q, hqP0⟩, a), ?_, hqa.2⟩
    intro j
    exact fp.le_trans hqa.1 (hpLb.2 j)
  refine Exists.elim (hDC_μ Pair hPairNe decideRule hTot) ?_
  intro seq hSeq
  let finalConds : Seg wo.lt μ → P := fun i => (seq i).1.1
  have hBelowP0 : ∀ i : Seg wo.lt μ, fp.le (finalConds i) p₀ := fun i => (seq i).1.2
  have hDesc : IsDescendingSeq wo fp finalConds := by
    intro i₁ i₂ hle
    cases hle with
    | inl hlt => exact (hSeq i₂).1 ⟨i₁.1, hlt⟩
    | inr heq =>
      have hSubEq : i₁ = i₂ := Subtype.ext heq
      subst hSubEq
      exact fp.le_refl (finalConds i₁)
  refine Exists.elim (hClosed μ hμ p₀ finalConds hBelowP0 hDesc) ?_
  intro qFinal hqFinal
  refine ⟨qFinal, fun i => (seq i).2, hqFinal.1, ?_⟩
  intro i
  exact dotF.mono (hqFinal.2 i) (hSeq i).2

/-- Specification of a forced `μ`-step transition rule on a name domain `NameDom`
    (`lt-n-huge-en.tex`, lines 3042–3049). -/
structure ForcedDCRule {Ord : Type u} {P : Type v} (NameDom : Type w)
    (wo : StrictWellOrder Ord) (fp : ForcingPreorder P) (μ : Ord) where
  forcesStep : P → (i : Seg wo.lt μ) → (Seg wo.lt i.1 → NameDom) → NameDom → Prop
  step_ext : ∀ (p : P) (i : Seg wo.lt μ) (h₁ h₂ : Seg wo.lt i.1 → NameDom) (σ : NameDom),
    (∀ j : Seg wo.lt i.1, h₁ j = h₂ j) → forcesStep p i h₁ σ → forcesStep p i h₂ σ
  step_mono : ∀ {p q : P} {i : Seg wo.lt μ} {h : Seg wo.lt i.1 → NameDom} {σ : NameDom},
    fp.le q p → forcesStep p i h σ → forcesStep q i h σ
  dense_succ : ∀ (p : P) (i : Seg wo.lt μ) (h : Seg wo.lt i.1 → NameDom),
    (∀ j : Seg wo.lt i.1,
      forcesStep p ⟨j.1, wo.isTrans j.2 i.2⟩ (restrictSegLt wo j.2 h) (h j)) →
    ∃ q : P, ∃ σ : NameDom, fp.le q p ∧ forcesStep q i h σ

/-- **`<d`-closed forcing preserves `DC_{<d}`** (`lt-n-huge-en.tex`, lines 3042–3049):
    For any `μ < d`, ground `DC_μ` and `<d`-closure of `fp` produce below any `p₀` a strengthening
    `q ≤ p₀` and a ground sequence of names `τ : Seg wo.lt μ → NameDom` forced by `q` to be legal
    at every step (`[]` zero axioms). -/
theorem closed_poset_preserves_dc {Ord : Type u} {P : Type v} {NameDom : Type w}
    (wo : StrictWellOrder Ord) (fp : ForcingPreorder P) {d μ : Ord}
    (hClosed : IsLtClosed wo fp d) (hμ : wo.lt μ d)
    (hDC_μ : DC_at.{u, max v w} wo μ)
    (hneDom : Nonempty NameDom) (p₀ : P) (dotR : ForcedDCRule NameDom wo fp μ) :
    ∃ q : P, ∃ τ : Seg wo.lt μ → NameDom,
      fp.le q p₀ ∧
      ∀ i : Seg wo.lt μ, dotR.forcesStep q i (restrictSegLt wo i.2 τ) (τ i) := by
  let Pair : Type (max v w) := { p : P // fp.le p p₀ } × NameDom
  have hPairNe : Nonempty Pair :=
    Nonempty.elim hneDom (fun σ₀ => ⟨(⟨p₀, fp.le_refl p₀⟩, σ₀)⟩)
  let groundRule : HistoryRule wo.lt μ Pair :=
    { step := fun i hist cand =>
        (∀ j : Seg wo.lt i.1, fp.le cand.1.1 (hist j).1.1) ∧
        dotR.forcesStep cand.1.1 i (fun j => (hist j).2) cand.2
      ext := fun i h₁ h₂ cand hEq hStep =>
        ⟨fun j => by rw [← hEq j]; exact hStep.1 j,
         dotR.step_ext cand.1.1 i (fun j => (h₁ j).2) (fun j => (h₂ j).2) cand.2
           (fun j => congrArg Prod.snd (hEq j)) hStep.2⟩ }
  have hTot : RuleTotalOnLegal wo groundRule := by
    intro i hist hLeg
    let seqCond : Seg wo.lt i.1 → P := fun j => (hist j).1.1
    have hBelowP0 : ∀ j : Seg wo.lt i.1, fp.le (seqCond j) p₀ := fun j => (hist j).1.2
    have hDesc : IsDescendingSeq wo fp seqCond := by
      intro j₁ j₂ hle
      cases hle with
      | inl hlt => exact (hLeg j₂).1 ⟨j₁.1, hlt⟩
      | inr heq =>
        have hSubEq : j₁ = j₂ := Subtype.ext heq
        subst hSubEq
        exact fp.le_refl (seqCond j₁)
    refine Exists.elim (hClosed i.1 (wo.isTrans i.2 hμ) p₀ seqCond hBelowP0 hDesc) ?_
    intro pLb hpLb
    let nameHist : Seg wo.lt i.1 → NameDom := fun j => (hist j).2
    have hHistForced : ∀ j : Seg wo.lt i.1,
        dotR.forcesStep pLb ⟨j.1, wo.isTrans j.2 i.2⟩
          (restrictSegLt wo j.2 nameHist) (nameHist j) := by
      intro j
      exact dotR.step_mono (hpLb.2 j) (hLeg j).2
    refine Exists.elim (dotR.dense_succ pLb i nameHist hHistForced) ?_
    intro q hexS
    refine Exists.elim hexS ?_
    intro σ hqσ
    have hqP0 : fp.le q p₀ := fp.le_trans hqσ.1 hpLb.1
    refine ⟨(⟨q, hqP0⟩, σ), ?_, hqσ.2⟩
    intro j
    exact fp.le_trans hqσ.1 (hpLb.2 j)
  refine Exists.elim (hDC_μ Pair hPairNe groundRule hTot) ?_
  intro seq hSeq
  let finalConds : Seg wo.lt μ → P := fun i => (seq i).1.1
  have hBelowP0 : ∀ i : Seg wo.lt μ, fp.le (finalConds i) p₀ := fun i => (seq i).1.2
  have hDesc : IsDescendingSeq wo fp finalConds := by
    intro i₁ i₂ hle
    cases hle with
    | inl hlt => exact (hSeq i₂).1 ⟨i₁.1, hlt⟩
    | inr heq =>
      have hSubEq : i₁ = i₂ := Subtype.ext heq
      subst hSubEq
      exact fp.le_refl (finalConds i₁)
  refine Exists.elim (hClosed μ hμ p₀ finalConds hBelowP0 hDesc) ?_
  intro qFinal hqFinal
  let τ : Seg wo.lt μ → NameDom := fun i => (seq i).2
  refine ⟨qFinal, τ, hqFinal.1, ?_⟩
  intro i
  exact dotR.step_mono (hqFinal.2 i) (hSeq i).2

/-- Ground regularity of `d`: every map `Seg wo.lt μ → Seg wo.lt d` with `μ < d` is bounded
    strictly below `d`. -/
def IsRegularOrd {Ord : Type u} (wo : StrictWellOrder Ord) (d : Ord) : Prop :=
  ∀ (μ : Ord), wo.lt μ d → ∀ (g : Seg wo.lt μ → Seg wo.lt d),
    ∃ β : Seg wo.lt d, ∀ i : Seg wo.lt μ, leOfLt wo.lt (g i).1 β.1

/-- **`<d`-closed forcing preserves regularity of `d`** (`lt-n-huge-en.tex`, line 3050):
    If `d` is ground-regular (`IsRegularOrd wo d`), `fp` is `<d`-closed, and `DC_{<d}` holds,
    then no condition `p₀` can force a sequence name `dotF : Seg μ → Seg d` (`μ < d`) to be
    cofinal in `d` (`[]` zero axioms). -/
theorem closed_poset_preserves_regular {Ord : Type u} {P : Type v}
    (wo : StrictWellOrder Ord) (fp : ForcingPreorder P) {d μ : Ord}
    (hReg : IsRegularOrd wo d)
    (hClosed : IsLtClosed wo fp d) (hμ : wo.lt μ d)
    (hDC_μ : DC_at.{u, max v u} wo μ)
    (hneD : Nonempty (Seg wo.lt d)) (p₀ : P)
    (dotF : ForcedGroundSeq (Seg wo.lt d) wo fp μ)
    (hForcedCofinal : ∀ (q : P), fp.le q p₀ → ∀ β : Seg wo.lt d,
      ∃ r : P, ∃ i : Seg wo.lt μ, ∃ α : Seg wo.lt d,
        fp.le r q ∧ wo.lt β.1 α.1 ∧ dotF.forcesEntry r i α)
    (hUniqueVal : ∀ (r : P) (i : Seg wo.lt μ) (a₁ a₂ : Seg wo.lt d),
      dotF.forcesEntry r i a₁ → dotF.forcesEntry r i a₂ → a₁ = a₂) :
    False := by
  refine Exists.elim
    (closed_poset_decides_short_seq wo fp hClosed hμ hDC_μ hneD p₀ dotF) ?_
  intro q hexG
  refine Exists.elim hexG ?_
  intro g hqg
  refine Exists.elim (hReg μ hμ g) ?_
  intro β hβ
  refine Exists.elim (hForcedCofinal q hqg.1 β) ?_
  intro r hexI
  refine Exists.elim hexI ?_
  intro i hexA
  refine Exists.elim hexA ?_
  intro α hrα
  have hForcesG : dotF.forcesEntry r i (g i) := dotF.mono hrα.1 (hqg.2 i)
  have hEq : α = g i := hUniqueVal r i α (g i) hrα.2.2 hForcesG
  have hLt : wo.lt β.1 (g i).1 := hEq ▸ hrα.2.1
  exact wo.isIrrefl β.1 (wo.lt_of_lt_of_le hLt (hβ i))

end LaverChoicelessForcing
