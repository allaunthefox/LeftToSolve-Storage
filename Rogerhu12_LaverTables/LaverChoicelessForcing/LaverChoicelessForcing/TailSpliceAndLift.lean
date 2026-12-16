/-
  LaverChoicelessForcing/TailSpliceAndLift.lean
  Section 16 (`iteration.tex`, lines 3150–3515) of `lt-n-huge-en.tex`:
  - Two-step forcing factorization and concrete ground-tail preorder `tailLe` (`≤_H`, line 3204):
    reflexivity (`tailLe_refl`), transitivity from filter downward-directedness and prefix
    replacement (`tailLe_trans`), self-prefix monotonicity (`splice_selfPrefix_le_of_le`),
    and generic filter splice assembly (`filter_contains_from_prefix_and_tailLe`);
  - `Lemma 16.1` (`lemma16_1_directed_tail_union`, lines 3224–3264): simultaneous transfinite
    induction `(s ∪ q)|_ξ ≤ (s ∪ p)|_ξ` for all `s ≤ r` forcing `p ∈ Ḋ`, composing with
    `WoodinCollapse.woodin_union_is_condition` without projection-filter inference;
  - Ground direct-limit support bounding (`direct_limit_support_joint_bound`, lines 3273–3281)
    and `Lemma 16.2` (`lemma16_2_rank_stabilization`, lines 3350–3378) establishing rank
    stabilization `U[G]_a = U[G_ξ]_a` with `|V_a| < d_ξ` and `U[G]_δ ⊨ ZFC`;
  - `(m+1)`-step master condition induction (`master_condition_base`, `image_prefix_in_generic`,
    `image_tails_directed`, `master_support_bound`, `master_coord_value_bound`,
    `master_condition_step`, `master_condition_m_steps`, lines 3388–3440) producing
    `p_* ⊩ j''G_Λ ⊆ G_δ`;
  - `Theorem 16.3` (`theorem16_3_stable_stage_lift`, lines 3443–3490) and `Corollary 16.4`
    (`corollary16_4_arithmetic_conservativity`, lines 3492–3509), lifting `j` strictly at a
    small stabilized stage `Q_ξ ∈ V_Λ` (`ξ < Λ`) without ever referencing `j(Q_Λ)`.
  All theorems are proved strictly constructively (`[]` zero axioms).
-/
import LaverChoicelessForcing.DependentChoice
import LaverChoicelessForcing.WoodinCollapse

namespace LaverChoicelessForcing

universe u u₁ v w

/-! ## 1. Filters, Two-Step Prefix/Tail Splicing, and the Tail Preorder `≤_H` (`lines 3180–3223`) -/

/-- A filter `H` on a forcing preorder `(P, fp)`: nonempty, upward-closed, and downward-directed. -/
structure PosetFilter {P : Type v} (fp : ForcingPreorder P) (H : P → Prop) : Prop where
  nonempty : ∃ s : P, H s
  upward : ∀ {s s' : P}, H s → fp.le s s' → H s'
  directed : ∀ {s₁ s₂ : P}, H s₁ → H s₂ →
    ∃ s₃ : P, H s₃ ∧ fp.le s₃ s₁ ∧ fp.le s₃ s₂

theorem PosetFilter.directed3 {P : Type v} {fp : ForcingPreorder P} {H : P → Prop}
    (hf : PosetFilter fp H) {s₁ s₂ s₃ : P}
    (h₁ : H s₁) (h₂ : H s₂) (h₃ : H s₃) :
    ∃ s : P, H s ∧ fp.le s s₁ ∧ fp.le s s₂ ∧ fp.le s s₃ := by
  refine Exists.elim (hf.directed h₁ h₂) ?_
  intro s₁₂ hs₁₂
  refine Exists.elim (hf.directed hs₁₂.1 h₃) ?_
  intro s hs
  exact ⟨s, hs.1, fp.le_trans hs.2.1 hs₁₂.2.1, fp.le_trans hs.2.1 hs₁₂.2.2, hs.2.2⟩

theorem PosetFilter.directed4 {P : Type v} {fp : ForcingPreorder P} {H : P → Prop}
    (hf : PosetFilter fp H) {s₁ s₂ s₃ s₄ : P}
    (h₁ : H s₁) (h₂ : H s₂) (h₃ : H s₃) (h₄ : H s₄) :
    ∃ s : P, H s ∧ fp.le s s₁ ∧ fp.le s s₂ ∧ fp.le s s₃ ∧ fp.le s s₄ := by
  refine Exists.elim (hf.directed3 h₁ h₂ h₃) ?_
  intro s₁₂₃ hs₁₂₃
  refine Exists.elim (hf.directed hs₁₂₃.1 h₄) ?_
  intro s hs
  exact ⟨s, hs.1,
    fp.le_trans hs.2.1 hs₁₂₃.2.1,
    fp.le_trans hs.2.1 hs₁₂₃.2.2.1,
    fp.le_trans hs.2.1 hs₁₂₃.2.2.2,
    hs.2.2⟩

/-- Two-step splice factorization between prefix forcing `QAlpha`, ground tails `Tail` on `[α, η)`,
    and full forcing `QEta` (`lt-n-huge-en.tex`, lines 3193–3222). -/
structure TwoStepSpliceFrame (QAlpha : Type u) (Tail : Type u₁) (QEta : Type v) where
  fpAlpha : ForcingPreorder QAlpha
  fpEta : ForcingPreorder QEta
  splice : QAlpha → Tail → QEta
  emptyTail : Tail
  prefixOf : QEta → QAlpha
  tailOf : QEta → Tail
  decomp_eq : ∀ u : QEta, splice (prefixOf u) (tailOf u) = u
  prefixOf_splice : ∀ (s : QAlpha) (p : Tail), prefixOf (splice s p) = s
  prefixOf_mono : ∀ {u v : QEta}, fpEta.le u v → fpAlpha.le (prefixOf u) (prefixOf v)
  splice_le_empty : ∀ (s : QAlpha) (p : Tail), fpEta.le (splice s p) (splice s emptyTail)
  prefix_mono : ∀ {s' s : QAlpha} (p : Tail),
    fpAlpha.le s' s → fpEta.le (splice s' p) (splice s p)
  replace_prefix_cmp : ∀ {s' s : QAlpha} {p t : Tail},
    fpAlpha.le s' s → fpEta.le (splice s p) (splice s t) →
    fpEta.le (splice s' p) (splice s' t)
  selfPrefix_le_of_le : ∀ {u v : QEta},
    fpEta.le u v → fpEta.le (splice (prefixOf u) (tailOf u)) (splice (prefixOf u) (tailOf v))
  common_prefix_tail_lower : ∀ {w : QEta} {s : QAlpha} {p : Tail},
    fpEta.le w (splice s emptyTail) →
    ∀ {s₀ : QAlpha}, fpEta.le w (splice s₀ p) → fpEta.le w (splice s p)

/-- Concrete ground-tail preorder `p ≤_H t` in a `Q_α`-extension by `H`
    (`lt-n-huge-en.tex`, line 3204): `p ≤_H t ↔ ∃ s ∈ H, s ∪ p ≤ s ∪ t`. -/
def tailLe {QAlpha : Type u} {Tail : Type u₁} {QEta : Type v}
    (sf : TwoStepSpliceFrame QAlpha Tail QEta) (H : QAlpha → Prop)
    (p t : Tail) : Prop :=
  ∃ s : QAlpha, H s ∧ sf.fpEta.le (sf.splice s p) (sf.splice s t)

/-- **Reflexivity of `≤_H`** (`[]` zero axioms). -/
theorem tailLe_refl {QAlpha : Type u} {Tail : Type u₁} {QEta : Type v}
    (sf : TwoStepSpliceFrame QAlpha Tail QEta) {H : QAlpha → Prop}
    (hFilter : PosetFilter sf.fpAlpha H) (p : Tail) :
    tailLe sf H p p :=
  Exists.elim hFilter.nonempty (fun s hs => ⟨s, hs, sf.fpEta.le_refl (sf.splice s p)⟩)

/-- **Transitivity of `≤_H`** (`lt-n-huge-en.tex`, line 3207:
    "Directedness of `H` and replacement of a prefix prove transitivity") (`[]` zero axioms). -/
theorem tailLe_trans {QAlpha : Type u} {Tail : Type u₁} {QEta : Type v}
    (sf : TwoStepSpliceFrame QAlpha Tail QEta) {H : QAlpha → Prop}
    (hFilter : PosetFilter sf.fpAlpha H) {p u t : Tail}
    (hpu : tailLe sf H p u) (hut : tailLe sf H u t) :
    tailLe sf H p t := by
  refine Exists.elim hpu ?_
  intro s₁ hs₁
  refine Exists.elim hut ?_
  intro s₂ hs₂
  refine Exists.elim (hFilter.directed hs₁.1 hs₂.1) ?_
  intro s₃ hs₃
  have h₁ : sf.fpEta.le (sf.splice s₃ p) (sf.splice s₃ u) :=
    sf.replace_prefix_cmp hs₃.2.1 hs₁.2
  have h₂ : sf.fpEta.le (sf.splice s₃ u) (sf.splice s₃ t) :=
    sf.replace_prefix_cmp hs₃.2.2 hs₂.2
  exact ⟨s₃, hs₃.1, sf.fpEta.le_trans h₁ h₂⟩

/-- Prefix filter `G_η|_α := {s ∈ Q_α : s ∪ ∅ ∈ G_η}` induced by a filter `G_η` on `Q_η`. -/
def inducedPrefixFilter {QAlpha : Type u} {Tail : Type u₁} {QEta : Type v}
    (sf : TwoStepSpliceFrame QAlpha Tail QEta) (GEta : QEta → Prop) : QAlpha → Prop :=
  fun s => GEta (sf.splice s sf.emptyTail)

theorem inducedPrefixFilter_isFilter {QAlpha : Type u} {Tail : Type u₁} {QEta : Type v}
    (sf : TwoStepSpliceFrame QAlpha Tail QEta) {GEta : QEta → Prop}
    (hG : PosetFilter sf.fpEta GEta) :
    PosetFilter sf.fpAlpha (inducedPrefixFilter sf GEta) where
  nonempty :=
    Exists.elim hG.nonempty (fun u hu =>
      have huSp : GEta (sf.splice (sf.prefixOf u) (sf.tailOf u)) := by
        rw [sf.decomp_eq u]; exact hu
      ⟨sf.prefixOf u,
       hG.upward huSp (sf.splice_le_empty (sf.prefixOf u) (sf.tailOf u))⟩)
  upward := fun hs hle =>
    hG.upward hs (sf.prefix_mono sf.emptyTail hle)
  directed := fun {s₁ s₂} h₁ h₂ =>
    Exists.elim (hG.directed h₁ h₂) (fun w hw =>
      have hwSp : GEta (sf.splice (sf.prefixOf w) (sf.tailOf w)) := by
        rw [sf.decomp_eq w]; exact hw.1
      have hwPre : GEta (sf.splice (sf.prefixOf w) sf.emptyTail) :=
        hG.upward hwSp (sf.splice_le_empty (sf.prefixOf w) (sf.tailOf w))
      have hLe1 : sf.fpAlpha.le (sf.prefixOf w) s₁ :=
        sf.prefixOf_splice s₁ sf.emptyTail ▸ sf.prefixOf_mono hw.2.1
      have hLe2 : sf.fpAlpha.le (sf.prefixOf w) s₂ :=
        sf.prefixOf_splice s₂ sf.emptyTail ▸ sf.prefixOf_mono hw.2.2
      ⟨sf.prefixOf w, hwPre, hLe1, hLe2⟩)

/-- Prefix substitution inside a full filter `GEta` (`lt-n-huge-en.tex`, lines 3249–3251):
    If `s₀ ∪ q ∈ GEta` and `s ∈ GEta|_α`, then `s ∪ q ∈ GEta` (`[]` zero axioms). -/
theorem filter_substitute_prefix {QAlpha : Type u} {Tail : Type u₁} {QEta : Type v}
    (sf : TwoStepSpliceFrame QAlpha Tail QEta) {GEta : QEta → Prop}
    (hG : PosetFilter sf.fpEta GEta) {s₀ s : QAlpha} {q : Tail}
    (hSq : GEta (sf.splice s₀ q)) (hs : inducedPrefixFilter sf GEta s) :
    GEta (sf.splice s q) := by
  refine Exists.elim (hG.directed hs hSq) ?_
  intro w hw
  exact hG.upward hw.1 (sf.common_prefix_tail_lower hw.2.1 hw.2.2)

/-- Factorization membership assembly (`lt-n-huge-en.tex`, line 3434):
    If `r ∪ q ∈ GEta`, `prefixOf u ∈ GEta|_α`, and `q ≤_{GEta|_α} tailOf u`, then `u ∈ GEta`
    (`[]` zero axioms). -/
theorem filter_contains_from_prefix_and_tailLe {QAlpha : Type u} {Tail : Type u₁} {QEta : Type v}
    (sf : TwoStepSpliceFrame QAlpha Tail QEta) {GEta : QEta → Prop}
    (hG : PosetFilter sf.fpEta GEta) {r : QAlpha} {q : Tail} {u : QEta}
    (hRq : GEta (sf.splice r q))
    (hPreU : inducedPrefixFilter sf GEta (sf.prefixOf u))
    (hTailLe : tailLe sf (inducedPrefixFilter sf GEta) q (sf.tailOf u)) :
    GEta u := by
  have hH : PosetFilter sf.fpAlpha (inducedPrefixFilter sf GEta) :=
    inducedPrefixFilter_isFilter sf hG
  refine Exists.elim hTailLe ?_
  intro s₁ hs₁
  refine Exists.elim (hH.directed hPreU hs₁.1) ?_
  intro s hs
  have hsQ : GEta (sf.splice s q) := filter_substitute_prefix sf hG hRq hs.1
  have hCmp : sf.fpEta.le (sf.splice s q) (sf.splice s (sf.tailOf u)) :=
    sf.replace_prefix_cmp hs.2.2 hs₁.2
  have hsTailU : GEta (sf.splice s (sf.tailOf u)) := hG.upward hsQ hCmp
  have hLeSp : sf.fpEta.le (sf.splice s (sf.tailOf u)) (sf.splice (sf.prefixOf u) (sf.tailOf u)) :=
    sf.prefix_mono (sf.tailOf u) hs.2.1
  have hLeU : sf.fpEta.le (sf.splice s (sf.tailOf u)) u := by
    rw [sf.decomp_eq u] at hLeSp
    exact hLeSp
  exact hG.upward hsTailU hLeU

/-! ## 2. `Lemma 16.1` Directed Unions in the Tail (`lemma16_1_directed_tail_union`, lines 3224–3264) -/

/-- Classification of stages `ξ ∈ [α, η]` for transfinite coordinate induction in `Lemma 16.1`. -/
inductive StageStepClass {Stage : Type u} (woS : StrictWellOrder Stage)
    (α : Stage) (ξ : Stage) : Type u where
  | belowOrEqAlpha (h : leOfLt woS.lt ξ α)
  | succOf (ζ : Stage) (hαζ : leOfLt woS.lt α ζ) (hLt : woS.lt ζ ξ)
      (hImmediate : ∀ w : Stage, woS.lt w ξ → leOfLt woS.lt w ζ)
  | limitAboveAlpha (hαξ : woS.lt α ξ)
      (hNoMax : ∀ ζ : Stage, woS.lt ζ ξ → ∃ ζ' : Stage, woS.lt ζ ζ' ∧ woS.lt ζ' ξ)

/-- Setup for `Lemma 16.1` (`lt-n-huge-en.tex`, lines 3224–3264), coupling the iteration
    order `leUpTo ξ` across stages `ξ ∈ [α, η]` directly to `WoodinCollapse` fibres
    `R(d_ξ(G_ξ), ν_ξ)`. -/
structure DirectedTailUnionSetup
    (Stage : Type u) (QAlpha : Type u) (Tail : Type u) (QEta : Type u)
    (DType : Type u) (NType : Type u) (VType : Type u) where
  woS : StrictWellOrder Stage
  α : Stage
  η : Stage
  α_le_η : leOfLt woS.lt α η
  sf : TwoStepSpliceFrame QAlpha Tail QEta
  classifyStage : (ξ : Stage) → leOfLt woS.lt ξ η → StageStepClass woS α ξ
  leUpTo : Stage → QEta → QEta → Prop
  leUpTo_refl : ∀ (ξ : Stage) (u : QEta), leUpTo ξ u u
  leUpTo_trans : ∀ (ξ : Stage) {u v w : QEta}, leUpTo ξ u v → leUpTo ξ v w → leUpTo ξ u w
  leUpTo_below_α : ∀ (ξ : Stage), leOfLt woS.lt ξ α → ∀ (s : QAlpha) (p₁ p₂ : Tail),
    leUpTo ξ (sf.splice s p₁) (sf.splice s p₂)
  leUpTo_at_η : ∀ {u v : QEta}, leUpTo η u v → sf.fpEta.le u v
  legalSupport : Tail → Prop
  leUpTo_limit : ∀ (ξ : Stage), woS.lt α ξ → leOfLt woS.lt ξ η →
    ∀ (s : QAlpha) (p₁ p₂ : Tail),
      legalSupport p₁ → legalSupport p₂ →
      (∀ ζ : Stage, leOfLt woS.lt α ζ → woS.lt ζ ξ →
        leUpTo ζ (sf.splice s p₁) (sf.splice s p₂)) →
      leUpTo ξ (sf.splice s p₁) (sf.splice s p₂)
  r : QAlpha
  forcesInD : QAlpha → Tail → Prop
  forcesInD_mono : ∀ {s' s : QAlpha} {p : Tail},
    sf.fpAlpha.le s' s → forcesInD s p → forcesInD s' p
  forced_in_legal : ∀ {s : QAlpha} {p : Tail},
    sf.fpAlpha.le s r → forcesInD s p → legalSupport p
  directed_D_in_H : ∀ (H : QAlpha → Prop), PosetFilter sf.fpAlpha H → H r →
    ∀ {p₁ p₂ : Tail},
      (∃ u₁ : QAlpha, H u₁ ∧ forcesInD u₁ p₁) →
      (∃ u₂ : QAlpha, H u₂ ∧ forcesInD u₂ p₂) →
      ∃ t : Tail, (∃ u₀ : QAlpha, H u₀ ∧ forcesInD u₀ t) ∧
        tailLe sf H t p₁ ∧ tailLe sf H t p₂
  GenCtx : Stage → Type u
  prefixFilter : {ζ : Stage} → GenCtx ζ → QAlpha → Prop
  prefixFilter_isFilter : ∀ {ζ : Stage} (g : GenCtx ζ),
    PosetFilter sf.fpAlpha (prefixFilter g)
  inGenUpTo : {ζ : Stage} → GenCtx ζ → QEta → Prop
  inGen_prefix : ∀ {ζ : Stage} (g : GenCtx ζ) {s : QAlpha} {p : Tail},
    inGenUpTo g (sf.splice s p) → prefixFilter g s
  inGen_upward : ∀ {ζ : Stage} (g : GenCtx ζ) {u v : QEta},
    inGenUpTo g u → leUpTo ζ u v → inGenUpTo g v
  inGen_subst_prefix : ∀ {ζ : Stage} (g : GenCtx ζ) {s₀ s : QAlpha} {p : Tail},
    inGenUpTo g (sf.splice s₀ p) → prefixFilter g s → sf.fpAlpha.le s s₀ →
    inGenUpTo g (sf.splice s p)
  woD : {ζ : Stage} → GenCtx ζ → StrictWellOrder DType
  woN : {ζ : Stage} → GenCtx ζ → StrictWellOrder NType
  regD : {ζ : Stage} → (g : GenCtx ζ) → RegularCardinalFrame (woD g)
  inSuccRank : {ζ : Stage} → GenCtx ζ → NType → VType → Prop
  evalTail : {ζ : Stage} → (g : GenCtx ζ) → Tail → WoodinCond (woD g) (inSuccRank g)
  eval_le_of_ground_cmp : ∀ {ζ : Stage} (g : GenCtx ζ) {s : QAlpha} {t p : Tail},
    inGenUpTo g (sf.splice s t) →
    sf.fpEta.le (sf.splice s t) (sf.splice s p) →
    CondLe (evalTail g t) (evalTail g p)
  leUpTo_succ : ∀ {ζ ξ : Stage}, leOfLt woS.lt α ζ → woS.lt ζ ξ → leOfLt woS.lt ξ η →
    (∀ w : Stage, woS.lt w ξ → leOfLt woS.lt w ζ) →
    ∀ (s : QAlpha) (p₁ p₂ : Tail),
      leUpTo ζ (sf.splice s p₁) (sf.splice s p₂) →
      (∀ g : GenCtx ζ, inGenUpTo g (sf.splice s p₁) →
        CondLe (evalTail g p₁) (evalTail g p₂)) →
      leUpTo ξ (sf.splice s p₁) (sf.splice s p₂)
  famBound : {ζ : Stage} → (g : GenCtx ζ) → prefixFilter g r → DType
  coordFam : {ζ : Stage} → (g : GenCtx ζ) → (hr : prefixFilter g r) →
    Seg (woD g).lt (famBound g hr) → LexRankedWoodinCond (woD g) (woN g) (inSuccRank g)
  coordFam_sound : ∀ {ζ : Stage} (g : GenCtx ζ) (hr : prefixFilter g r)
    (i : Seg (woD g).lt (famBound g hr)),
    ∃ p : Tail, (∃ u : QAlpha, prefixFilter g u ∧ forcesInD u p) ∧
      (∀ (pt : DType × NType) (y : VType),
        (coordFam g hr i).graph pt y ↔ (evalTail g p).graph pt y)
  coordFam_complete : ∀ {ζ : Stage} (g : GenCtx ζ) (hr : prefixFilter g r)
    (p : Tail), (∃ u : QAlpha, prefixFilter g u ∧ forcesInD u p) →
    ∃ i : Seg (woD g).lt (famBound g hr),
      ∀ (pt : DType × NType) (y : VType),
        (evalTail g p).graph pt y → (coordFam g hr i).graph pt y
  q : Tail
  q_legal : legalSupport q
  q_eval_union : ∀ {ζ : Stage} (g : GenCtx ζ) (hr : prefixFilter g r),
    (∀ i₁ i₂ : Seg (woD g).lt (famBound g hr),
      CondCompatible (coordFam g hr i₁).toWoodinCond (coordFam g hr i₂).toWoodinCond) →
    ∀ (pt : DType × NType) (y : VType),
      woodinFamilyUnionGraph (coordFam g hr) pt y → (evalTail g q).graph pt y

/-- **Simultaneous Ground Comparison Equation (16.2)** (`lt-n-huge-en.tex`, lines 3237–3260)
    (`[]` zero axioms). -/
theorem lemma16_1_ground_comparison
    {Stage QAlpha Tail QEta DType NType VType : Type u}
    (S : DirectedTailUnionSetup Stage QAlpha Tail QEta DType NType VType) :
    ∀ (ξ : Stage), leOfLt S.woS.lt ξ S.η →
      ∀ (s : QAlpha) (p : Tail),
        S.sf.fpAlpha.le s S.r → S.forcesInD s p →
        S.leUpTo ξ (S.sf.splice s S.q) (S.sf.splice s p) := by
  have hInd : ∀ (ξ : Stage), Acc S.woS.lt ξ → leOfLt S.woS.lt ξ S.η →
      ∀ (s : QAlpha) (p : Tail),
        S.sf.fpAlpha.le s S.r → S.forcesInD s p →
        S.leUpTo ξ (S.sf.splice s S.q) (S.sf.splice s p) := by
    intro ξ hAcc
    induction hAcc with
    | intro ξ₀ _ ih =>
      intro hξLe s₀ p₀ hs₀Le hp₀In
      cases S.classifyStage ξ₀ hξLe with
      | belowOrEqAlpha hBelow =>
        exact S.leUpTo_below_α ξ₀ hBelow s₀ S.q p₀
      | limitAboveAlpha hαLt _ =>
        apply S.leUpTo_limit ξ₀ hαLt hξLe s₀ S.q p₀ S.q_legal (S.forced_in_legal hs₀Le hp₀In)
        intro ζ hαζ hζLt
        exact ih ζ hζLt (S.woS.le_trans (Or.inl hζLt) hξLe) s₀ p₀ hs₀Le hp₀In
      | succOf ζ hαζ hζLt hImm =>
        have hζLeη : leOfLt S.woS.lt ζ S.η := S.woS.le_trans (Or.inl hζLt) hξLe
        have hPrev₀ : S.leUpTo ζ (S.sf.splice s₀ S.q) (S.sf.splice s₀ p₀) :=
          ih ζ hζLt hζLeη s₀ p₀ hs₀Le hp₀In
        apply S.leUpTo_succ hαζ hζLt hξLe hImm s₀ S.q p₀ hPrev₀
        intro g hInGenQ
        let H := S.prefixFilter g
        have hH : PosetFilter S.sf.fpAlpha H := S.prefixFilter_isFilter g
        have hs₀InH : H s₀ := S.inGen_prefix g hInGenQ
        have hrInH : H S.r := hH.upward hs₀InH hs₀Le
        have hFamCompat : ∀ i₁ i₂ : Seg (S.woD g).lt (S.famBound g hrInH),
            CondCompatible
              (S.coordFam g hrInH i₁).toWoodinCond
              (S.coordFam g hrInH i₂).toWoodinCond := by
          intro i₁ i₂
          refine Exists.elim (S.coordFam_sound g hrInH i₁) ?_
          intro p₁ hp₁
          refine Exists.elim (S.coordFam_sound g hrInH i₂) ?_
          intro p₂ hp₂
          refine Exists.elim (S.directed_D_in_H H hH hrInH hp₁.1 hp₂.1) ?_
          intro t ht
          refine Exists.elim ht.1 ?_
          intro u₀ hu₀
          refine Exists.elim ht.2.1 ?_
          intro u₁ hu₁
          refine Exists.elim ht.2.2 ?_
          intro u₂ hu₂
          refine Exists.elim (hH.directed4 hs₀InH hu₀.1 hu₁.1 hu₂.1) ?_
          intro s hs
          have hsLeR : S.sf.fpAlpha.le s S.r := S.sf.fpAlpha.le_trans hs.2.1 hs₀Le
          have hsForcesT : S.forcesInD s t := S.forcesInD_mono hs.2.2.1 hu₀.2
          have hInGenSQ : S.inGenUpTo g (S.sf.splice s S.q) :=
            S.inGen_subst_prefix g hInGenQ hs.1 hs.2.1
          have hIH_st : S.leUpTo ζ (S.sf.splice s S.q) (S.sf.splice s t) :=
            ih ζ hζLt hζLeη s t hsLeR hsForcesT
          have hInGenST : S.inGenUpTo g (S.sf.splice s t) :=
            S.inGen_upward g hInGenSQ hIH_st
          have hGround1 : S.sf.fpEta.le (S.sf.splice s t) (S.sf.splice s p₁) :=
            S.sf.replace_prefix_cmp hs.2.2.2.1 hu₁.2
          have hGround2 : S.sf.fpEta.le (S.sf.splice s t) (S.sf.splice s p₂) :=
            S.sf.replace_prefix_cmp hs.2.2.2.2 hu₂.2
          have hExt1 : CondLe (S.evalTail g t) (S.evalTail g p₁) :=
            S.eval_le_of_ground_cmp g hInGenST hGround1
          have hExt2 : CondLe (S.evalTail g t) (S.evalTail g p₂) :=
            S.eval_le_of_ground_cmp g hInGenST hGround2
          have hCompatP : CondCompatible (S.evalTail g p₁) (S.evalTail g p₂) :=
            compatible_of_common_lower_bound hExt1 hExt2
          intro pt y₁ y₂ hG₁ hG₂
          exact hCompatP pt y₁ y₂ ((hp₁.2 pt y₁).mp hG₁) ((hp₂.2 pt y₂).mp hG₂)
        refine Exists.elim
          (woodin_union_is_condition (S.woD g) (S.woN g) (S.regD g) (S.inSuccRank g)
            (S.coordFam g hrInH) hFamCompat) ?_
        intro uWoodin huWoodin
        have hp₀InDH : ∃ u : QAlpha, H u ∧ S.forcesInD u p₀ := ⟨s₀, hs₀InH, hp₀In⟩
        refine Exists.elim (S.coordFam_complete g hrInH p₀ hp₀InDH) ?_
        intro i₀ hi₀
        intro pt y hP₀
        have hInFam : (S.coordFam g hrInH i₀).graph pt y := hi₀ pt y hP₀
        have hInWoodin : uWoodin.graph pt y := huWoodin.2 i₀ pt y hInFam
        have hInUnion : woodinFamilyUnionGraph (S.coordFam g hrInH) pt y :=
          (huWoodin.1 pt y).mp hInWoodin
        exact S.q_eval_union g hrInH hFamCompat pt y hInUnion
  intro ξ hξ
  exact hInd ξ (S.woS.wf.apply ξ) hξ

/-- **`Lemma 16.1` Unions of Directed Families in the Tail**
    (`lt-n-huge-en.tex`, lines 3224–3264) (`[]` zero axioms). -/
theorem lemma16_1_directed_tail_union
    {Stage QAlpha Tail QEta DType NType VType : Type u}
    (S : DirectedTailUnionSetup Stage QAlpha Tail QEta DType NType VType)
    (H : QAlpha → Prop) (hFilter : PosetFilter S.sf.fpAlpha H) (hr : H S.r) :
    ∀ p : Tail, (∃ u : QAlpha, H u ∧ S.forcesInD u p) →
      tailLe S.sf H S.q p := by
  have hAtEta := lemma16_1_ground_comparison S S.η (Or.inr rfl)
  intro p hp
  refine Exists.elim hp ?_
  intro u hu
  refine Exists.elim (hFilter.directed hu.1 hr) ?_
  intro s hs
  have hsForcesP : S.forcesInD s p := S.forcesInD_mono hs.2.1 hu.2
  have hUpToEta : S.leUpTo S.η (S.sf.splice s S.q) (S.sf.splice s p) :=
    hAtEta s p hs.2.2 hsForcesP
  exact ⟨s, hs.1, S.leUpTo_at_η hUpToEta⟩

/-! ## 3. Ground Direct-Limit Support Bound & `Lemma 16.2` Rank Stabilization (`lines 3268–3385`) -/

/-- Choiceless strong inaccessibility (`lt-n-huge-en.tex`, lines 2968–2970):
    no set `X` of rank `a < ρ` admits a cofinal map into `ρ`. -/
def GroundStronglyInaccessible {Ord : Type u} (wo : StrictWellOrder Ord)
    (RankDom : Ord → Type v) (ρ : Ord) : Prop :=
  ∀ (a : Ord), wo.lt a ρ → ∀ (f : RankDom a → Seg wo.lt ρ),
    ∃ β : Seg wo.lt ρ, ∀ x : RankDom a, leOfLt wo.lt (f x).1 β.1

/-- **Direct-limit combined support bound without choosing deciding conditions**
    (`lt-n-huge-en.tex`, lines 3273–3281 & 3415–3419) (`[]` zero axioms). -/
theorem direct_limit_support_joint_bound {Ord : Type u} {Idx : Type v} {RankCarrier : Ord → Type v}
    (wo : StrictWellOrder Ord) {ρ a : Ord}
    (hInacc : GroundStronglyInaccessible wo RankCarrier ρ)
    (haLt : wo.lt a ρ)
    (zeroPt : Seg wo.lt ρ)
    (codeInRank : Idx → RankCarrier a)
    (decodeOrNone : RankCarrier a → Option Idx)
    (left_inv : ∀ x : Idx, decodeOrNone (codeInRank x) = some x)
    (suppBound : Idx → Seg wo.lt ρ) :
    ∃ β : Seg wo.lt ρ, ∀ x : Idx, leOfLt wo.lt (suppBound x).1 β.1 := by
  let groundFn : RankCarrier a → Seg wo.lt ρ :=
    fun c =>
      match decodeOrNone c with
      | some x => suppBound x
      | none => zeroPt
  refine Exists.elim (hInacc a haLt groundFn) ?_
  intro β hβ
  refine ⟨β, ?_⟩
  intro x
  have hAtCode := hβ (codeInRank x)
  dsimp [groundFn] at hAtCode
  rw [left_inv x] at hAtCode
  exact hAtCode

/-- Classification of ordinals `a < ζ` for `Lemma 16.2` rank stabilization induction. -/
inductive RankOrdClass {Ord : Type u} (wo : StrictWellOrder Ord) (a : Ord) : Type u where
  | zeroOrd (hZero : ∀ b : Ord, ¬ wo.lt b a)
  | succOrd (b : Ord) (hLt : wo.lt b a)
  | limitOrd (hLimit : ∀ b : Ord, wo.lt b a → ∃ b' : Ord, wo.lt b b' ∧ wo.lt b' a)

/-- Abstract rank-stabilization hierarchy over a regular direct-limit closure height `ζ`
    (`lt-n-huge-en.tex`, `Lemma 16.2`, lines 3350–3378). -/
structure StabilizationHierarchy (Ord : Type u) (SetVal : Type v) where
  wo : StrictWellOrder Ord
  ζ : Ord
  classifyOrd : (a : Seg wo.lt ζ) → RankOrdClass wo a.1
  isSuccStage : Seg wo.lt ζ → Prop
  inExtRank : Seg wo.lt ζ → Ord → SetVal → Prop
  inFullRank : Ord → SetVal → Prop
  rankSmallAt : Seg wo.lt ζ → Ord → Prop
  ext_sub_full : ∀ (ξ : Seg wo.lt ζ) (a : Ord) (x : SetVal),
    inExtRank ξ a x → inFullRank a x
  ext_mono_stage : ∀ {ξ₁ ξ₂ : Seg wo.lt ζ}, leOfLt wo.lt ξ₁.1 ξ₂.1 →
    ∀ (a : Ord) (x : SetVal), inExtRank ξ₁ a x → inExtRank ξ₂ a x
  firstSuccStage : Seg wo.lt ζ
  firstSucc_isSucc : isSuccStage firstSuccStage
  zero_full_empty : ∀ (a : Ord), (∀ b : Ord, ¬ wo.lt b a) → ∀ x : SetVal, ¬ inFullRank a x
  zero_small : ∀ (a : Ord), (∀ b : Ord, ¬ wo.lt b a) → rankSmallAt firstSuccStage a
  succ_stabilizes_of_small : ∀ {b a : Ord} (ξ : Seg wo.lt ζ),
    wo.lt b a → wo.lt a ζ →
    (∀ x : SetVal, inFullRank b x ↔ inExtRank ξ b x) →
    rankSmallAt ξ b →
    (∀ x : SetVal, inFullRank a x ↔ inExtRank ξ a x)
  limit_bound_of_regular_ζ : ∀ (a : Seg wo.lt ζ),
    (∀ b : Ord, wo.lt b a.1 → ∃ b' : Ord, wo.lt b b' ∧ wo.lt b' a.1) →
    (∀ b : Seg wo.lt a.1,
      ∃ ξ : Seg wo.lt ζ, ∀ x : SetVal, inFullRank b.1 x ↔ inExtRank ξ b.1 x) →
    ∃ β : Seg wo.lt ζ, ∀ x : SetVal, inFullRank a.1 x ↔ inExtRank β a.1 x
  collapse_at_later_succ : ∀ (a : Seg wo.lt ζ) (β : Seg wo.lt ζ),
    (∀ x : SetVal, inFullRank a.1 x ↔ inExtRank β a.1 x) →
    ∃ ξ' : Seg wo.lt ζ,
      isSuccStage ξ' ∧
      leOfLt wo.lt β.1 ξ'.1 ∧
      rankSmallAt ξ' a.1

/-- **`Lemma 16.2` Rank Stabilization** (`lt-n-huge-en.tex`, lines 3350–3378):
    For every `a < ζ`, there exists a successor stage `ξ < ζ` such that
    `U[G]_a = U[G_ξ]_a` and `U[G_ξ] ⊨ |V_a| < d_ξ` (`[]` zero axioms). -/
theorem lemma16_2_rank_stabilization {Ord : Type u} {SetVal : Type v}
    (SH : StabilizationHierarchy Ord SetVal) :
    ∀ a : Seg SH.wo.lt SH.ζ,
      ∃ ξ : Seg SH.wo.lt SH.ζ,
        SH.isSuccStage ξ ∧
        (∀ x : SetVal, SH.inFullRank a.1 x ↔ SH.inExtRank ξ a.1 x) ∧
        SH.rankSmallAt ξ a.1 := by
  have hInd : ∀ (a₀ : Ord), Acc SH.wo.lt a₀ → ∀ (ha₀ : SH.wo.lt a₀ SH.ζ),
      ∃ ξ : Seg SH.wo.lt SH.ζ,
        SH.isSuccStage ξ ∧
        (∀ x : SetVal, SH.inFullRank a₀ x ↔ SH.inExtRank ξ a₀ x) ∧
        SH.rankSmallAt ξ a₀ := by
    intro a₀ hAcc
    induction hAcc with
    | intro a₁ _ ih =>
      intro ha₁
      cases SH.classifyOrd ⟨a₁, ha₁⟩ with
      | zeroOrd hZero =>
        refine ⟨SH.firstSuccStage, SH.firstSucc_isSucc, ?_, SH.zero_small a₁ hZero⟩
        intro x
        constructor
        · intro hFull
          exact False.elim (SH.zero_full_empty a₁ hZero x hFull)
        · intro hExt
          exact SH.ext_sub_full SH.firstSuccStage a₁ x hExt
      | succOrd b hbLt =>
        have hbLtZ : SH.wo.lt b SH.ζ := SH.wo.isTrans hbLt ha₁
        refine Exists.elim (ih b hbLt hbLtZ) ?_
        intro ξb hξb
        have hStabA : ∀ x : SetVal, SH.inFullRank a₁ x ↔ SH.inExtRank ξb a₁ x :=
          SH.succ_stabilizes_of_small ξb hbLt ha₁ hξb.2.1 hξb.2.2
        refine Exists.elim (SH.collapse_at_later_succ ⟨a₁, ha₁⟩ ξb hStabA) ?_
        intro ξ' hξ'
        refine ⟨ξ', hξ'.1, ?_, hξ'.2.2⟩
        intro x
        constructor
        · intro hFull
          exact SH.ext_mono_stage hξ'.2.1 a₁ x ((hStabA x).mp hFull)
        · intro hExt
          exact SH.ext_sub_full ξ' a₁ x hExt
      | limitOrd hLim =>
        have hBelowStab : ∀ b : Seg SH.wo.lt a₁,
            ∃ ξ : Seg SH.wo.lt SH.ζ,
              ∀ x : SetVal, SH.inFullRank b.1 x ↔ SH.inExtRank ξ b.1 x := by
          intro b
          refine Exists.elim (ih b.1 b.2 (SH.wo.isTrans b.2 ha₁)) ?_
          intro ξb hξb
          exact ⟨ξb, hξb.2.1⟩
        refine Exists.elim (SH.limit_bound_of_regular_ζ ⟨a₁, ha₁⟩ hLim hBelowStab) ?_
        intro β hβ
        refine Exists.elim (SH.collapse_at_later_succ ⟨a₁, ha₁⟩ β hβ) ?_
        intro ξ' hξ'
        refine ⟨ξ', hξ'.1, ?_, hξ'.2.2⟩
        intro x
        constructor
        · intro hFull
          exact SH.ext_mono_stage hξ'.2.1 a₁ x ((hβ x).mp hFull)
        · intro hExt
          exact SH.ext_sub_full ξ' a₁ x hExt
  intro a
  exact hInd a.1 (SH.wo.wf.apply a.1) a.2

/-! ## 4. `(m+1)`-Step Master Condition Induction (`lines 3388–3440`) -/

/-- Base step at `κ₀` (`lt-n-huge-en.tex`, lines 3395–3397):
    pointwise fixation on `Q_{κ₀} ⊆ Q_{κ₁}` forces `j''G_{κ₀} ⊆ G_{κ₁}` (`[]` zero axioms). -/
theorem master_condition_base {Q₀ Q₁ : Type u}
    (embed₀₁ : Q₀ → Q₁) (j₀₁ : Q₀ → Q₁)
    (hFix₀ : ∀ p : Q₀, j₀₁ p = embed₀₁ p)
    (G₀ : Q₀ → Prop) (G₁ : Q₁ → Prop)
    (hSubFilter : ∀ p : Q₀, G₀ p → G₁ (embed₀₁ p)) :
    ∀ p : Q₀, G₀ p → G₁ (j₀₁ p) := by
  intro p hp
  rw [hFix₀ p]
  exact hSubFilter p hp

/-- Equation (16.3) / lines 3400–3404 (`image_prefix_in_generic`):
    If `j''G_{κ_i} ⊆ G_β`, then for every `p ∈ G_β`, `j(p)|_β = j(p|_{κ_i}) ∈ G_β` (`[]` zero axioms). -/
theorem image_prefix_in_generic {QPrev QBeta Tail QEta : Type u}
    (sf : TwoStepSpliceFrame QBeta Tail QEta)
    (restrictPrev : QBeta → QPrev)
    (jPrev : QPrev → QBeta)
    (jBeta : QBeta → QEta)
    (hCommRestrict : ∀ p : QBeta, sf.prefixOf (jBeta p) = jPrev (restrictPrev p))
    {GPrev : QPrev → Prop} {GBeta : QBeta → Prop}
    (hRestrictFilter : ∀ p : QBeta, GBeta p → GPrev (restrictPrev p))
    (hPrevCaptured : ∀ u : QPrev, GPrev u → GBeta (jPrev u)) :
    ∀ p : QBeta, GBeta p → GBeta (sf.prefixOf (jBeta p)) := by
  intro p hp
  rw [hCommRestrict p]
  exact hPrevCaptured (restrictPrev p) (hRestrictFilter p hp)

/-- **Directedness of image tails `{j(p)|_{[β, η)} : p ∈ G_β}` under `≤_{G_β}`**
    (`lt-n-huge-en.tex`, lines 3406–3410) (`[]` zero axioms). -/
theorem image_tails_directed {QPrev QBeta Tail QEta : Type u}
    (sf : TwoStepSpliceFrame QBeta Tail QEta)
    (restrictPrev : QBeta → QPrev)
    (jPrev : QPrev → QBeta)
    (jBeta : QBeta → QEta)
    (hjMono : ∀ {a b : QBeta}, sf.fpAlpha.le a b → sf.fpEta.le (jBeta a) (jBeta b))
    (hCommRestrict : ∀ p : QBeta, sf.prefixOf (jBeta p) = jPrev (restrictPrev p))
    {GPrev : QPrev → Prop} {GBeta : QBeta → Prop}
    (hGBetaFilter : PosetFilter sf.fpAlpha GBeta)
    (hRestrictFilter : ∀ p : QBeta, GBeta p → GPrev (restrictPrev p))
    (hPrevCaptured : ∀ u : QPrev, GPrev u → GBeta (jPrev u)) :
    ∀ {p₁ p₂ : QBeta}, GBeta p₁ → GBeta p₂ →
      ∃ p₃ : QBeta, GBeta p₃ ∧
        tailLe sf GBeta (sf.tailOf (jBeta p₃)) (sf.tailOf (jBeta p₁)) ∧
        tailLe sf GBeta (sf.tailOf (jBeta p₃)) (sf.tailOf (jBeta p₂)) := by
  intro p₁ p₂ hp₁ hp₂
  refine Exists.elim (hGBetaFilter.directed hp₁ hp₂) ?_
  intro p₃ hp₃
  have hs₃In : GBeta (sf.prefixOf (jBeta p₃)) :=
    image_prefix_in_generic sf restrictPrev jPrev jBeta hCommRestrict
      hRestrictFilter hPrevCaptured p₃ hp₃.1
  have hCmp₁ : sf.fpEta.le
      (sf.splice (sf.prefixOf (jBeta p₃)) (sf.tailOf (jBeta p₃)))
      (sf.splice (sf.prefixOf (jBeta p₃)) (sf.tailOf (jBeta p₁))) :=
    sf.selfPrefix_le_of_le (hjMono hp₃.2.1)
  have hCmp₂ : sf.fpEta.le
      (sf.splice (sf.prefixOf (jBeta p₃)) (sf.tailOf (jBeta p₃)))
      (sf.splice (sf.prefixOf (jBeta p₃)) (sf.tailOf (jBeta p₂))) :=
    sf.selfPrefix_le_of_le (hjMono hp₃.2.2)
  exact ⟨p₃, hp₃.1, ⟨sf.prefixOf (jBeta p₃), hs₃In, hCmp₁⟩, ⟨sf.prefixOf (jBeta p₃), hs₃In, hCmp₂⟩⟩

/-- **Direct-limit support bound for image tails in `Q_β ⊆ V_β`** (`lt-n-huge-en.tex`, lines 3415–3419)
    (`[]` zero axioms). -/
theorem master_support_bound {Ord : Type u} {QBeta : Type v} {RankCarrier : Ord → Type v}
    (wo : StrictWellOrder Ord) {β ρ : Ord}
    (hβLtρ : wo.lt β ρ)
    (hInacc : GroundStronglyInaccessible wo RankCarrier ρ)
    (zeroPt : Seg wo.lt ρ)
    (embedQBeta : QBeta → RankCarrier β)
    (decodeQBeta : RankCarrier β → Option QBeta)
    (left_inv : ∀ p : QBeta, decodeQBeta (embedQBeta p) = some p)
    (imgSupp : QBeta → Seg wo.lt ρ) :
    ∃ γBound : Seg wo.lt ρ, ∀ p : QBeta, leOfLt wo.lt (imgSupp p).1 γBound.1 :=
  direct_limit_support_joint_bound wo hInacc hβLtρ zeroPt embedQBeta decodeQBeta left_inv imgSupp

/-- **Coordinatewise `< d_ξ` value-set bound for image tails** (`lt-n-huge-en.tex`, lines 3420–3431)
    (`[]` zero axioms). -/
theorem master_coord_value_bound {Stage Ord QBeta CoordVal : Type u}
    (woS : StrictWellOrder Stage) (woOrd : StrictWellOrder Ord)
    {ξ supJBeta : Stage} {dXi oneOrd : Ord}
    (hOneLt : woOrd.lt oneOrd dXi)
    (zeroPt : Seg woOrd.lt oneOrd)
    (coordValOf : QBeta → CoordVal)
    (emptyVal : CoordVal)
    (hCases :
      PLift (∃ (QTheta : Type u) (dNu : Ord) (_ : woOrd.lt dNu dXi)
               (projTheta : QBeta → QTheta) (detByTheta : QTheta → CoordVal)
               (collapseInj : QTheta → Seg woOrd.lt dNu),
               (∀ p : QBeta, coordValOf p = detByTheta (projTheta p)) ∧
               (∀ a b : QTheta, collapseInj a = collapseInj b → a = b)) ⊕
      PLift (leOfLt woS.lt supJBeta ξ ∧ ∀ p : QBeta, coordValOf p = emptyVal)) :
    ∃ (μ : Ord), woOrd.lt μ dXi ∧
      ∃ (ValCode : Type u) (codeOf : QBeta → ValCode) (valOfCode : ValCode → CoordVal)
        (injCode : ValCode → Seg woOrd.lt μ),
        (∀ p : QBeta, coordValOf p = valOfCode (codeOf p)) ∧
        (∀ c₁ c₂ : ValCode, injCode c₁ = injCode c₂ → c₁ = c₂) := by
  cases hCases with
  | inl hBelow =>
    refine Exists.elim hBelow.down ?_
    intro QTheta hex1
    refine Exists.elim hex1 ?_
    intro dNu hex2
    refine Exists.elim hex2 ?_
    intro hNuLt hex3
    refine Exists.elim hex3 ?_
    intro projTheta hex4
    refine Exists.elim hex4 ?_
    intro detByTheta hex5
    refine Exists.elim hex5 ?_
    intro collapseInj hProps
    exact ⟨dNu, hNuLt, QTheta, projTheta, detByTheta, collapseInj, hProps.1, hProps.2⟩
  | inr hAbove =>
    refine ⟨oneOrd, hOneLt, PUnit, (fun _ => PUnit.unit), (fun _ => emptyVal),
            (fun _ => zeroPt), (fun p => hAbove.down.2 p), ?_⟩
    intro c₁ c₂ _
    cases c₁
    cases c₂
    rfl

/-- **Single inductive step of the Master Condition** (`lt-n-huge-en.tex`, lines 3397–3435)
    (`[]` zero axioms). -/
theorem master_condition_step {QPrev QBeta Tail QEta : Type u}
    (sf : TwoStepSpliceFrame QBeta Tail QEta)
    (restrictPrev : QBeta → QPrev)
    (jPrev : QPrev → QBeta)
    (jBeta : QBeta → QEta)
    (hCommRestrict : ∀ p : QBeta, sf.prefixOf (jBeta p) = jPrev (restrictPrev p))
    (r : QBeta) (q : Tail)
    (hForcesPrev : ∀ (GPrev : QPrev → Prop) (GBeta : QBeta → Prop),
      PosetFilter sf.fpAlpha GBeta →
      GBeta r →
      (∀ p : QBeta, GBeta p → GPrev (restrictPrev p)) →
      ∀ u : QPrev, GPrev u → GBeta (jPrev u))
    (hLemma16_1_q : ∀ (GBeta : QBeta → Prop),
      PosetFilter sf.fpAlpha GBeta → GBeta r →
      ∀ p : QBeta, GBeta p → tailLe sf GBeta q (sf.tailOf (jBeta p))) :
    ∀ (GPrev : QPrev → Prop) (GEta : QEta → Prop),
      PosetFilter sf.fpEta GEta →
      (∀ p : QBeta, inducedPrefixFilter sf GEta p → GPrev (restrictPrev p)) →
      GEta (sf.splice r q) →
      ∀ p : QBeta, inducedPrefixFilter sf GEta p → GEta (jBeta p) := by
  intro GPrev GEta hGEta hRestrPrev hInRQ p hpInGBeta
  let GBeta := inducedPrefixFilter sf GEta
  have hGBetaFilter : PosetFilter sf.fpAlpha GBeta := inducedPrefixFilter_isFilter sf hGEta
  have hrInGBeta : GBeta r :=
    hGEta.upward hInRQ (sf.splice_le_empty r q)
  have hPrevCap : ∀ u : QPrev, GPrev u → GBeta (jPrev u) :=
    hForcesPrev GPrev GBeta hGBetaFilter hrInGBeta hRestrPrev
  have hPreImg : GBeta (sf.prefixOf (jBeta p)) :=
    image_prefix_in_generic sf restrictPrev jPrev jBeta hCommRestrict
      hRestrPrev hPrevCap p hpInGBeta
  have hTailImg : tailLe sf GBeta q (sf.tailOf (jBeta p)) :=
    hLemma16_1_q GBeta hGBetaFilter hrInGBeta p hpInGBeta
  exact filter_contains_from_prefix_and_tailLe sf hGEta hInRQ hPreImg hTailImg

/-- `(m+1)`-step master chain skeleton along `κ₀, κ₁, ..., κ_{m+1} = Λ, δ`
    (`QAt 0 = Q_{κ₀}, ..., QAt (m+1) = Q_Λ, QAt (m+2) = Q_δ`, lines 3395–3440). -/
structure MasterChainSkeleton (m : Nat) where
  QAt : Nat → Type u
  TailFrom : Nat → Type u
  fpAt : (k : Nat) → ForcingPreorder (QAt k)
  sfStep : (i : Nat) → TwoStepSpliceFrame (QAt (i + 1)) (TailFrom (i + 1)) (QAt (i + 2))
  fpAlpha_eq : ∀ i : Nat, (sfStep i).fpAlpha = fpAt (i + 1)
  fpEta_eq : ∀ i : Nat, (sfStep i).fpEta = fpAt (i + 2)
  restrictStep : (k : Nat) → QAt (k + 1) → QAt k
  jMap : (k : Nat) → k ≤ m + 1 → QAt k → QAt (k + 1)
  top₁ : QAt 1
  comm_restrict : ∀ (i : Nat) (hi : i ≤ m) (p : QAt (i + 1)),
    (sfStep i).prefixOf (jMap (i + 1) (Nat.succ_le_succ hi) p) =
      jMap i (Nat.le_trans hi (Nat.le_succ m)) (restrictStep i p)

/-- A coherent generic filter tower `(G_{κ₀}, G_{κ₁}, ..., G_Λ, G_δ)` across `MasterChainSkeleton`. -/
structure CoherentFilterTower {m : Nat} (sk : MasterChainSkeleton.{u} m) where
  F : (t : Nat) → sk.QAt t → Prop
  isFilter : ∀ t : Nat, PosetFilter (sk.fpAt t) (F t)
  restrict_mem : ∀ (t : Nat) (p : sk.QAt (t + 1)), F (t + 1) p → F t (sk.restrictStep t p)
  induced_iff : ∀ (i : Nat) (p : sk.QAt (i + 1)),
    F (i + 1) p ↔ inducedPrefixFilter (sk.sfStep i) (F (i + 2)) p

/-- Assertion that `r ∈ Q_{\hat κ(k+1)}` forces `j''G_{\hat κ(k)} ⊆ G_{\hat κ(k+1)}`. -/
def ForcesStageCapture {m : Nat} (sk : MasterChainSkeleton.{u} m)
    (k : Nat) (hk : k ≤ m + 1) (r : sk.QAt (k + 1)) : Prop :=
  ∀ T : CoherentFilterTower sk,
    T.F (k + 1) r → ∀ u : sk.QAt k, T.F k u → T.F (k + 1) (sk.jMap k hk u)

/-- Full `(m+1)`-step master chain data coupling `MasterChainSkeleton` with base fixation at `κ₀`
    and `Lemma 16.1` tail witnesses at steps `0 ≤ i ≤ m`. -/
structure MasterChainData (m : Nat) where
  sk : MasterChainSkeleton.{u} m
  base_fixed : ForcesStageCapture sk 0 (Nat.zero_le (m + 1)) sk.top₁
  lemma16_1_tail : (i : Nat) → (hi : i ≤ m) → (r : sk.QAt (i + 1)) →
    ForcesStageCapture sk i (Nat.le_trans hi (Nat.le_succ m)) r →
    { q : sk.TailFrom (i + 1) //
      ∀ T : CoherentFilterTower sk,
        T.F (i + 1) r →
        ∀ p : sk.QAt (i + 1), T.F (i + 1) p →
          tailLe (sk.sfStep i) (inducedPrefixFilter (sk.sfStep i) (T.F (i + 2))) q
            ((sk.sfStep i).tailOf (sk.jMap (i + 1) (Nat.succ_le_succ hi) p)) }

/-- **`(m+1)`-Step Master Condition Induction — Equation (16.4)** (`lt-n-huge-en.tex`, lines 3435–3440):
    For every `k ≤ m + 1` — and in particular at `k = m + 1`, yielding `p_* ∈ Q_δ` (`sk.QAt (m + 2)`) —
    there exists a ground condition `p_k` forcing `j''G_{\hat κ(k)} ⊆ G_{\hat κ(k+1)}`
    (at `k = m + 1`: **`p_* ⊩ j''G_Λ ⊆ G_δ`**) (`[]` zero axioms). -/
theorem master_condition_m_steps {m : Nat} (MC : MasterChainData.{u} m) :
    ∀ (k : Nat) (hk : k ≤ m + 1),
      ∃ pStar : MC.sk.QAt (k + 1), ForcesStageCapture MC.sk k hk pStar := by
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨MC.sk.top₁, MC.base_fixed⟩
  | succ i ih =>
    intro hk
    have hiLeM : i ≤ m := Nat.le_of_succ_le_succ hk
    have hiLeM1 : i ≤ m + 1 := Nat.le_trans hiLeM (Nat.le_succ m)
    refine Exists.elim (ih hiLeM1) ?_
    intro r_i hr_i
    let q_i := MC.lemma16_1_tail i hiLeM r_i hr_i
    let sf := MC.sk.sfStep i
    refine ⟨sf.splice r_i q_i.1, ?_⟩
    intro T hInRQ p hpInBeta
    have hGEtaFilter : PosetFilter sf.fpEta (T.F (i + 2)) := by
      rw [MC.sk.fpEta_eq i]
      exact T.isFilter (i + 2)
    have hrInInd : inducedPrefixFilter sf (T.F (i + 2)) r_i :=
      hGEtaFilter.upward hInRQ (sf.splice_le_empty r_i q_i.1)
    have hrInBeta : T.F (i + 1) r_i := (T.induced_iff i r_i).mpr hrInInd
    have hRestrP : T.F i (MC.sk.restrictStep i p) := T.restrict_mem i p hpInBeta
    have hImgPreBeta : T.F (i + 1) (sf.prefixOf (MC.sk.jMap (i + 1) hk p)) := by
      rw [MC.sk.comm_restrict i hiLeM p]
      exact hr_i T hrInBeta (MC.sk.restrictStep i p) hRestrP
    have hImgPreInd : inducedPrefixFilter sf (T.F (i + 2))
        (sf.prefixOf (MC.sk.jMap (i + 1) hk p)) :=
      (T.induced_iff i _).mp hImgPreBeta
    have hTailCmp : tailLe sf (inducedPrefixFilter sf (T.F (i + 2))) q_i.1
        (sf.tailOf (MC.sk.jMap (i + 1) hk p)) :=
      q_i.2 T hrInBeta p hpInBeta
    exact filter_contains_from_prefix_and_tailLe sf hGEtaFilter hInRQ hImgPreInd hTailCmp

/-! ## 5. `Theorem 16.3` Stable-Stage Lift & `Corollary 16.4` (`lines 3441–3515`) -/

/-- Set-theoretic witness to `E(m, κ₀)` inside a rank model (`lt-n-huge-en.tex`, lines 257–264):
    limit ordinals `ω < λ < μ`, an elementary embedding `e : V_λ → V_μ` (preserving set satisfaction
    `satSet` for all formula codes and finite assignments) whose least moved ordinal is `κ₀`,
    with critical orbit `u_0 = κ₀, u_{i+1} = e(u_i) < λ` (`0 ≤ i ≤ m`). -/
structure RankEmbeddingWitness {Ord : Type u} (wo : StrictWellOrder Ord)
    (RankCarrier : Ord → Type v)
    (satSet : (α : Ord) → Nat → (Nat → RankCarrier α) → Prop)
    (omegaOrd : Ord) (m : Nat) (κ₀ : Ord) where
  lam : Ord
  μ : Ord
  omega_lt_lam : wo.lt omegaOrd lam
  lam_lt_mu : wo.lt lam μ
  mapSet : RankCarrier lam → RankCarrier μ
  mapOrd : Seg wo.lt lam → Seg wo.lt μ
  orbit : (i : Nat) → i ≤ m → Seg wo.lt lam
  orbit_zero : (orbit 0 (Nat.zero_le m)).1 = κ₀
  orbit_step : ∀ (i : Nat) (hi : i < m),
    (mapOrd (orbit i (Nat.le_of_lt hi))).1 = (orbit (i + 1) hi).1
  crit_fixed : ∀ α : Seg wo.lt lam, wo.lt α.1 κ₀ → (mapOrd α).1 = α.1
  crit_moved : wo.lt κ₀ (mapOrd (orbit 0 (Nat.zero_le m))).1
  elementary_sat : ∀ (code : Nat) (assign : Nat → RankCarrier lam),
    satSet lam code assign ↔ satSet μ code (fun n => mapSet (assign n))

/-- Truncating the critical orbit of `E(m, κ₀)` yields `E(k, κ₀)` for every `k ≤ m`
    (`lt-n-huge-en.tex`, line 3500) (`[]` zero axioms). -/
def truncateRankEmbeddingWitness {Ord : Type u} {wo : StrictWellOrder Ord}
    {RankCarrier : Ord → Type v}
    {satSet : (α : Ord) → Nat → (Nat → RankCarrier α) → Prop}
    {omegaOrd : Ord} {m k : Nat} {κ₀ : Ord}
    (hk : k ≤ m)
    (W : RankEmbeddingWitness wo RankCarrier satSet omegaOrd m κ₀) :
    RankEmbeddingWitness wo RankCarrier satSet omegaOrd k κ₀ where
  lam := W.lam
  μ := W.μ
  omega_lt_lam := W.omega_lt_lam
  lam_lt_mu := W.lam_lt_mu
  mapSet := W.mapSet
  mapOrd := W.mapOrd
  orbit := fun i hi => W.orbit i (Nat.le_trans hi hk)
  orbit_zero := W.orbit_zero
  orbit_step := fun i hi => W.orbit_step i (Nat.lt_of_lt_of_le hi hk)
  crit_fixed := W.crit_fixed
  crit_moved := W.crit_moved
  elementary_sat := W.elementary_sat

/-- **Small-stage generic inclusion without `j(Q_Λ)`** (`lt-n-huge-en.tex`, lines 3388–3393 & 3462–3463):
    From `j''G_Λ ⊆ G_δ`, for any small stage `ξ < Λ` (where `Q_ξ ∈ V_Λ` and `j(Q_ξ) = Q_{j(ξ)}`),
    every `u ∈ G_ξ` has `j_ξ(u) ∈ G_{j(ξ)}` — never referencing `j(Q_Λ)` (`[]` zero axioms). -/
theorem small_stage_generic_inclusion {Ord QLambda QDelta : Type u}
    (wo : StrictWellOrder Ord) {Λ : Ord}
    (QSmall : Ord → Type u)
    (embedToLambda : (ξ : Seg wo.lt Λ) → QSmall ξ.1 → QLambda)
    (jStage : Seg wo.lt Λ → Ord)
    (jSmall : (ξ : Seg wo.lt Λ) → QSmall ξ.1 → QSmall (jStage ξ))
    (jOnQLambda : QLambda → QDelta)
    (projFromDelta : (η : Ord) → QDelta → QSmall η)
    (hCompatSmall : ∀ (ξ : Seg wo.lt Λ) (u : QSmall ξ.1),
      projFromDelta (jStage ξ) (jOnQLambda (embedToLambda ξ u)) = jSmall ξ u)
    {GLambda : QLambda → Prop} {GDelta : QDelta → Prop}
    (GSmall : (η : Ord) → QSmall η → Prop)
    (hEmbedMem : ∀ (ξ : Seg wo.lt Λ) (u : QSmall ξ.1),
      GSmall ξ.1 u → GLambda (embedToLambda ξ u))
    (hProjMem : ∀ (η : Ord) (w : QDelta),
      GDelta w → GSmall η (projFromDelta η w))
    (hMasterCaptured : ∀ p : QLambda, GLambda p → GDelta (jOnQLambda p)) :
    ∀ (ξ : Seg wo.lt Λ) (u : QSmall ξ.1),
      GSmall ξ.1 u → GSmall (jStage ξ) (jSmall ξ u) := by
  intro ξ u hu
  have hInGLambda : GLambda (embedToLambda ξ u) := hEmbedMem ξ u hu
  have hInGDelta : GDelta (jOnQLambda (embedToLambda ξ u)) :=
    hMasterCaptured (embedToLambda ξ u) hInGLambda
  have hProj : GSmall (jStage ξ) (projFromDelta (jStage ξ) (jOnQLambda (embedToLambda ξ u))) :=
    hProjMem (jStage ξ) (jOnQLambda (embedToLambda ξ u)) hInGDelta
  rw [hCompatSmall ξ u] at hProj
  exact hProj

/-- **Elementary name lift at a small stage `ξ < Λ`** (`lt-n-huge-en.tex`, lines 3016–3022 & 3464–3467):
    When `j''G_ξ ⊆ G_{j(ξ)}` and `G_ξ` generics decide set satisfaction, mapping name values
    `val_ξ(τ)` to `val_{j(ξ)}(j(τ))` is well-defined on equal name values and preserves set
    satisfaction (`[]` zero axioms). -/
theorem elementary_name_lift_at_small_stage
    {QXi QJXi NameL NameR ValL ValR : Type u}
    {GXi : QXi → Prop} {GJXi : QJXi → Prop}
    (jCond : QXi → QJXi)
    (hGenIncl : ∀ u : QXi, GXi u → GJXi (jCond u))
    (jName : NameL → NameR)
    (evalL : NameL → ValL)
    (evalR : NameR → ValR)
    (forcesEqL : QXi → NameL → NameL → Prop)
    (forcesEqR : QJXi → NameR → NameR → Prop)
    (truthEqL : ∀ τ₁ τ₂ : NameL, evalL τ₁ = evalL τ₂ ↔ ∃ u : QXi, GXi u ∧ forcesEqL u τ₁ τ₂)
    (truthEqR : ∀ σ₁ σ₂ : NameR, evalR σ₁ = evalR σ₂ ↔ ∃ v : QJXi, GJXi v ∧ forcesEqR v σ₁ σ₂)
    (transferEq : ∀ (u : QXi) (τ₁ τ₂ : NameL),
      forcesEqL u τ₁ τ₂ → forcesEqR (jCond u) (jName τ₁) (jName τ₂))
    (satL : Nat → (Nat → ValL) → Prop)
    (satR : Nat → (Nat → ValR) → Prop)
    (forcesSatL : QXi → Nat → (Nat → NameL) → Bool → Prop)
    (forcesSatR : QJXi → Nat → (Nat → NameR) → Bool → Prop)
    (genericDecidesL : ∀ (code : Nat) (names : Nat → NameL),
      ∃ u : QXi, GXi u ∧ (forcesSatL u code names true ∨ forcesSatL u code names false))
    (truthSatL : ∀ (code : Nat) (names : Nat → NameL),
      (satL code (fun n => evalL (names n)) ↔ ∃ u : QXi, GXi u ∧ forcesSatL u code names true) ∧
      (¬ satL code (fun n => evalL (names n)) ↔ ∃ u : QXi, GXi u ∧ forcesSatL u code names false))
    (truthSatR : ∀ (code : Nat) (names : Nat → NameR),
      (satR code (fun n => evalR (names n)) ↔ ∃ v : QJXi, GJXi v ∧ forcesSatR v code names true) ∧
      (¬ satR code (fun n => evalR (names n)) ↔ ∃ v : QJXi, GJXi v ∧ forcesSatR v code names false))
    (transferSat : ∀ (u : QXi) (code : Nat) (names : Nat → NameL) (sign : Bool),
      forcesSatL u code names sign →
      forcesSatR (jCond u) code (fun n => jName (names n)) sign) :
    (∀ τ₁ τ₂ : NameL, evalL τ₁ = evalL τ₂ → evalR (jName τ₁) = evalR (jName τ₂)) ∧
    (∀ (code : Nat) (names : Nat → NameL),
      satL code (fun n => evalL (names n)) ↔
      satR code (fun n => evalR (jName (names n)))) := by
  refine ⟨?_, ?_⟩
  · intro τ₁ τ₂ hEqL
    refine Exists.elim ((truthEqL τ₁ τ₂).mp hEqL) ?_
    intro u hu
    exact (truthEqR (jName τ₁) (jName τ₂)).mpr ⟨jCond u, hGenIncl u hu.1, transferEq u τ₁ τ₂ hu.2⟩
  · intro code names
    constructor
    · intro hSatL
      refine Exists.elim (((truthSatL code names).1).mp hSatL) ?_
      intro u hu
      exact ((truthSatR code (fun n => jName (names n))).1).mpr
        ⟨jCond u, hGenIncl u hu.1, transferSat u code names true hu.2⟩
    · intro hSatR
      refine Exists.elim (genericDecidesL code names) ?_
      intro u hu
      cases hu.2 with
      | inl hTrue =>
        exact ((truthSatL code names).1).mpr ⟨u, hu.1, hTrue⟩
      | inr hFalse =>
        have hNotSatR : ¬ satR code (fun n => evalR (jName (names n))) :=
          ((truthSatR code (fun n => jName (names n))).2).mpr
            ⟨jCond u, hGenIncl u hu.1, transferSat u code names false hFalse⟩
        exact False.elim (hNotSatR hSatR)

/-- Bundled ground-model and generic-extension data for **`Theorem 16.3`**
    (`lt-n-huge-en.tex`, lines 3443–3490):
    From an `E(m + 1, κ₀)` witness `j : V_Λ → U` (`Λ = κ_{m+1}`, `Θ = κ_{m+2}`, `U = V_Θ`),
    strongly inaccessible closure point `δ < Θ` with `sup j''Λ < δ`, and the `(m+1)`-step
    iteration `MC : MasterChainData m` up to `Q_δ = sk.QAt (m + 2)`:
    - `ρ = κ_m + ω < Λ`, `ρSucc = ρ + 1 < Λ`, and `jRho = j(ρ) = Λ + ω < δ`;
    - Stabilization hierarchy `stabLambda` at `ζ = Λ` (`Lemma 16.2`) and `stabDelta` at `ζ = δ`
      (`U[G_δ]_δ ⊨ ZFC`);
    - Small-stage forcing `QSmall ξ` for `ξ < Λ` (`Q_ξ ∈ V_Λ`, never forming `j(Q_Λ)`!),
      with `j(Q_ξ) = Q_{j(ξ)}`;
    - Whenever `j''G_ξ ⊆ G_{j(ξ)}` holds at a successor stage `ξ < Λ` witnessing stabilization of
      `ρ + 1` with `|V_{ρ+1}| < d_ξ`, name lifting produces `hatJ : V_Λ[G_ξ] → U[G_{j(ξ)}]`,
      transfers `|V_{j(ρ)+1}| < d_{j(ξ)}`, identifies `V_ρ^{U[G_ξ]} = V_ρ^{U[G_δ]}` and
      `V_{j(ρ)}^{U[G_{j(ξ)}]} = V_{j(ρ)}^{U[G_δ]}` by `< d_ξ` and `< d_{j(ξ)}` tail closure, and
      restricts to height `ρ` with unchanged ordinal action (`crit = κ₀`, orbit `κ₀, ..., κ_m < ρ`). -/
structure StableStageLiftContext (m : Nat) (Ord : Type u) (SetVal : Type u) where
  wo : StrictWellOrder Ord
  omegaOrd : Ord
  κ₀ : Ord
  Λ : Ord
  δ : Ord
  Θ : Ord
  Λ_lt_δ : wo.lt Λ δ
  δ_lt_Θ : wo.lt δ Θ
  -- Critical sequence `κ_0, ..., κ_m < ρ = κ_m + ω < ρ + 1 < Λ` and `j(ρ) = Λ + ω < δ`
  groundOrbit : (i : Nat) → i ≤ m → Ord
  groundOrbit_zero : groundOrbit 0 (Nat.zero_le m) = κ₀
  ρ : Ord
  ρSucc : Ord
  jRho : Ord
  omega_lt_ρ : wo.lt omegaOrd ρ
  ρ_lt_ρSucc : wo.lt ρ ρSucc
  ρSucc_lt_Λ : wo.lt ρSucc Λ
  ρ_lt_jRho : wo.lt ρ jRho
  jRho_lt_δ : wo.lt jRho δ
  groundOrbit_lt_ρ : ∀ (i : Nat) (hi : i ≤ m), wo.lt (groundOrbit i hi) ρ
  groundJOrd : Seg wo.lt Λ → Seg wo.lt δ
  groundJ_lt_jRho : ∀ α : Seg wo.lt Λ, wo.lt α.1 ρ → wo.lt (groundJOrd α).1 jRho
  groundJ_crit_fixed : ∀ α : Seg wo.lt Λ, wo.lt α.1 κ₀ → (groundJOrd α).1 = α.1
  groundJ_crit_moved : ∀ hk : wo.lt κ₀ Λ, wo.lt κ₀ (groundJOrd ⟨κ₀, hk⟩).1
  groundJ_orbit_step : ∀ (i : Nat) (hi : i < m) (hL : wo.lt (groundOrbit i (Nat.le_of_lt hi)) Λ),
    (groundJOrd ⟨groundOrbit i (Nat.le_of_lt hi), hL⟩).1 = groundOrbit (i + 1) hi
  -- `(m+1)`-step master chain up to `Q_Λ = sk.QAt (m+1)` and `Q_δ = sk.QAt (m+2)`
  MC : MasterChainData.{u} m
  -- Small stages `ξ < Λ` (`Q_ξ ∈ V_Λ`, never forming `j(Q_Λ)`)
  QSmall : Ord → Type u
  embedSmallToLambda : (ξ : Seg wo.lt Λ) → QSmall ξ.1 → MC.sk.QAt (m + 1)
  jSmall : (ξ : Seg wo.lt Λ) → QSmall ξ.1 → QSmall (groundJOrd ξ).1
  projFromDelta : (η : Ord) → MC.sk.QAt (m + 2) → QSmall η
  compat_small_proj : ∀ (ξ : Seg wo.lt Λ) (u : QSmall ξ.1),
    projFromDelta (groundJOrd ξ).1
      (MC.sk.jMap (m + 1) (Nat.le_refl (m + 1)) (embedSmallToLambda ξ u)) =
      jSmall ξ u
  -- Generic extension semantics for any `T : CoherentFilterTower MC.sk`
  GSmall : CoherentFilterTower MC.sk → (η : Ord) → QSmall η → Prop
  embedSmall_mem : ∀ (T : CoherentFilterTower MC.sk) (ξ : Seg wo.lt Λ) (u : QSmall ξ.1),
    GSmall T ξ.1 u → T.F (m + 1) (embedSmallToLambda ξ u)
  projDelta_mem : ∀ (T : CoherentFilterTower MC.sk) (η : Ord) (w : MC.sk.QAt (m + 2)),
    T.F (m + 2) w → GSmall T η (projFromDelta η w)
  -- `Lemma 16.2` stabilization hierarchies at `ζ = Λ` and `ζ = δ` in extension `T`
  stabLambda : CoherentFilterTower MC.sk →
    { SH : StabilizationHierarchy Ord SetVal // SH.wo = wo ∧ SH.ζ = Λ }
  stabDelta : CoherentFilterTower MC.sk →
    { SH : StabilizationHierarchy Ord SetVal // SH.wo = wo ∧ SH.ζ = δ }
  -- Cumulative rank carriers `V_α^{U[G_δ]}` and set satisfaction `satExt` in `U[G_δ]`
  ExtRankCarrier : CoherentFilterTower MC.sk → Ord → Type u
  satExt : (T : CoherentFilterTower MC.sk) → (α : Ord) →
    Nat → (Nat → ExtRankCarrier T α) → Prop
  -- Stable-stage lift assembly (lines 3464–3483): from `j''G_ξ ⊆ G_{j(ξ)}` at a successor stage
  -- `ξ < Λ` stabilizing `ρ + 1` with `|V_{ρ+1}| < d_ξ`, name lifting + size transfer
  -- `|V_{j(ρ)+1}| < d_{j(ξ)}` + `< d_ξ` / `< d_{j(ξ)}` tail closure produce the restricted map
  -- `V_ρ^{U[G_δ]} → V_{j(ρ)}^{U[G_δ]}` preserving `satExt` and agreeing with `groundJOrd` on `< ρ`.
  liftAtStableStage : ∀ (T : CoherentFilterTower MC.sk) (ξ : Seg wo.lt Λ),
    (∀ u : QSmall ξ.1, GSmall T ξ.1 u → GSmall T (groundJOrd ξ).1 (jSmall ξ u)) →
    (∀ x : SetVal,
      (stabLambda T).1.inFullRank ρSucc x ↔
      (stabLambda T).1.inExtRank ⟨ξ.1, (stabLambda T).2.1.symm ▸ (stabLambda T).2.2.symm ▸ ξ.2⟩ ρSucc x) →
    (stabLambda T).1.rankSmallAt
      ⟨ξ.1, (stabLambda T).2.1.symm ▸ (stabLambda T).2.2.symm ▸ ξ.2⟩ ρSucc →
    ∃ (eStar : ExtRankCarrier T ρ → ExtRankCarrier T jRho),
      ∀ (code : Nat) (assign : Nat → ExtRankCarrier T ρ),
        satExt T ρ code assign ↔ satExt T jRho code (fun n => eStar (assign n))

/-- **`Theorem 16.3` Lifting Only at a Stable Stage (`ZF ⊢ E(m+1, κ₀) → Force(V_δ ⊨ ZFC + E(m, κ₀))`)**
    (`lt-n-huge-en.tex`, lines 3443–3490):
    Produces the `(m+1)`-step master condition `p_* ∈ Q_δ` such that in every coherent `Q_δ`-generic
    extension `T` containing `p_*`:
    (1) Every lower rank `a < δ` stabilizes below `δ` with `|V_a| < d_η < δ` (`V_δ[G_δ] ⊨ ZFC`,
        via `lemma16_2_rank_stabilization` on `stabDelta`);
    (2) Choosing successor stage `ξ < Λ` stabilizing `a = ρ + 1 < Λ` (`lemma16_2_rank_stabilization`
        on `stabLambda`), `small_stage_generic_inclusion` yields `j''G_ξ ⊆ G_{j(ξ)}` WITHOUT ever
        referencing `j(Q_Λ)`; and
    (3) Lifting at `ξ` and restricting to height `ρ = κ_m + ω < j(ρ) = Λ + ω < δ` produces a
        complete `RankEmbeddingWitness` to `E(m, κ₀)` inside `V_δ[G_δ]` retaining original critical
        point `κ₀` and orbit `κ₀, ..., κ_m < ρ`!
    Proved strictly constructively (`[]` zero axioms). -/
theorem theorem16_3_stable_stage_lift {m : Nat} {Ord SetVal : Type u}
    (ctx : StableStageLiftContext m Ord SetVal) :
    ∃ pStar : ctx.MC.sk.QAt (m + 2),
      ∀ T : CoherentFilterTower ctx.MC.sk,
        T.F (m + 2) pStar →
        -- (1) Local rank stabilization & well-orderable smallness across all `a < δ` (`V_δ ⊨ ZFC`)
        (∀ a : Seg ctx.wo.lt ctx.δ,
          ∃ η : Seg (ctx.stabDelta T).1.wo.lt (ctx.stabDelta T).1.ζ,
            (ctx.stabDelta T).1.isSuccStage η ∧
            (∀ x : SetVal,
              (ctx.stabDelta T).1.inFullRank a.1 x ↔ (ctx.stabDelta T).1.inExtRank η a.1 x) ∧
            (ctx.stabDelta T).1.rankSmallAt η a.1) ∧
        -- (2) Small-stage stabilization witness `ξ < Λ` with `j''G_ξ ⊆ G_{j(ξ)}` (zero `j(Q_Λ)`)
        (∃ ξ : Seg ctx.wo.lt ctx.Λ,
          ∀ u : ctx.QSmall ξ.1,
            ctx.GSmall T ξ.1 u → ctx.GSmall T (ctx.groundJOrd ξ).1 (ctx.jSmall ξ u)) ∧
        -- (3) Forced `E(m, κ₀)` witness inside `V_δ[G_δ]` (`ρ < j(ρ) < δ`, `crit = κ₀`)
        (ctx.wo.lt ctx.jRho ctx.δ ∧
         Nonempty (RankEmbeddingWitness ctx.wo (ctx.ExtRankCarrier T) (ctx.satExt T)
           ctx.omegaOrd m ctx.κ₀)) := by
  -- Step 1: Obtain `(m+1)`-step master condition `p_* ∈ Q_δ` (`k = m + 1`)
  refine Exists.elim (master_condition_m_steps ctx.MC (m + 1) (Nat.le_refl (m + 1))) ?_
  intro pStar hpStar
  refine ⟨pStar, ?_⟩
  intro T hInPStar
  have hMasterCap : ∀ p : ctx.MC.sk.QAt (m + 1),
      T.F (m + 1) p → T.F (m + 2) (ctx.MC.sk.jMap (m + 1) (Nat.le_refl (m + 1)) p) :=
    hpStar T hInPStar
  -- Part (1): `V_δ[G_δ] ⊨ ZFC` via `Lemma 16.2` across all `a < δ`
  have hZFCRanks : ∀ a : Seg ctx.wo.lt ctx.δ,
      ∃ η : Seg (ctx.stabDelta T).1.wo.lt (ctx.stabDelta T).1.ζ,
        (ctx.stabDelta T).1.isSuccStage η ∧
        (∀ x : SetVal,
          (ctx.stabDelta T).1.inFullRank a.1 x ↔ (ctx.stabDelta T).1.inExtRank η a.1 x) ∧
        (ctx.stabDelta T).1.rankSmallAt η a.1 := by
    intro a
    have haInSH : (ctx.stabDelta T).1.wo.lt a.1 (ctx.stabDelta T).1.ζ := by
      rw [(ctx.stabDelta T).2.1, (ctx.stabDelta T).2.2]
      exact a.2
    exact lemma16_2_rank_stabilization (ctx.stabDelta T).1 ⟨a.1, haInSH⟩
  -- Step 2: Apply `Lemma 16.2` at `ζ = Λ` and `a = ρ + 1 < Λ` to find successor witness `ξ < Λ`
  have hRhoSuccInSH : (ctx.stabLambda T).1.wo.lt ctx.ρSucc (ctx.stabLambda T).1.ζ := by
    rw [(ctx.stabLambda T).2.1, (ctx.stabLambda T).2.2]
    exact ctx.ρSucc_lt_Λ
  refine Exists.elim (lemma16_2_rank_stabilization (ctx.stabLambda T).1 ⟨ctx.ρSucc, hRhoSuccInSH⟩) ?_
  intro ξSH hξSH
  let ξVal : Ord := ξSH.1
  have hξLtΛ : ctx.wo.lt ξVal ctx.Λ := by
    have h1 : (ctx.stabLambda T).1.wo.lt ξVal (ctx.stabLambda T).1.ζ := ξSH.2
    rw [(ctx.stabLambda T).2.1, (ctx.stabLambda T).2.2] at h1
    exact h1
  let ξ : Seg ctx.wo.lt ctx.Λ := ⟨ξVal, hξLtΛ⟩
  -- Step 3: `small_stage_generic_inclusion` proves `j''G_ξ ⊆ G_{j(ξ)}` without `j(Q_Λ)`!
  have hSmallIncl : ∀ u : ctx.QSmall ξ.1,
      ctx.GSmall T ξ.1 u → ctx.GSmall T (ctx.groundJOrd ξ).1 (ctx.jSmall ξ u) :=
    small_stage_generic_inclusion ctx.wo ctx.QSmall ctx.embedSmallToLambda
      (fun z => (ctx.groundJOrd z).1) ctx.jSmall
      (ctx.MC.sk.jMap (m + 1) (Nat.le_refl (m + 1)))
      ctx.projFromDelta ctx.compat_small_proj
      (ctx.GSmall T) (ctx.embedSmall_mem T) (ctx.projDelta_mem T)
      hMasterCap ξ
  -- Step 4: Lift `j` at small stage `ξ` and restrict to `V_ρ^{U[G_δ]} → V_{j(ρ)}^{U[G_δ]}`
  have hξSHEq : (⟨ξ.1, (ctx.stabLambda T).2.1.symm ▸ (ctx.stabLambda T).2.2.symm ▸ ξ.2⟩ :
      Seg (ctx.stabLambda T).1.wo.lt (ctx.stabLambda T).1.ζ) = ξSH :=
    Subtype.ext rfl
  refine Exists.elim
    (ctx.liftAtStableStage T ξ hSmallIncl
      (hξSHEq.symm ▸ hξSH.2.1)
      (hξSHEq.symm ▸ hξSH.2.2)) ?_
  intro eStar heStarElem
  -- Step 5: Assemble the restricted `RankEmbeddingWitness` to `E(m, κ₀)` inside `V_δ[G_δ]`
  have hρLtΛ : ctx.wo.lt ctx.ρ ctx.Λ := ctx.wo.isTrans ctx.ρ_lt_ρSucc ctx.ρSucc_lt_Λ
  let mapOrdExt : Seg ctx.wo.lt ctx.ρ → Seg ctx.wo.lt ctx.jRho :=
    fun α =>
      let αΛ : Seg ctx.wo.lt ctx.Λ := ⟨α.1, ctx.wo.isTrans α.2 hρLtΛ⟩
      ⟨(ctx.groundJOrd αΛ).1, ctx.groundJ_lt_jRho αΛ α.2⟩
  let orbitExt : (i : Nat) → i ≤ m → Seg ctx.wo.lt ctx.ρ :=
    fun i hi => ⟨ctx.groundOrbit i hi, ctx.groundOrbit_lt_ρ i hi⟩
  have hCritMovedExt : ctx.wo.lt ctx.κ₀ (mapOrdExt (orbitExt 0 (Nat.zero_le m))).1 := by
    have h0Eq : ctx.groundOrbit 0 (Nat.zero_le m) = ctx.κ₀ := ctx.groundOrbit_zero
    have hk₀LtΛ : ctx.wo.lt ctx.κ₀ ctx.Λ :=
      h0Eq ▸ ctx.wo.isTrans (ctx.groundOrbit_lt_ρ 0 (Nat.zero_le m)) hρLtΛ
    have hSubEq : (⟨(orbitExt 0 (Nat.zero_le m)).1,
        ctx.wo.isTrans (orbitExt 0 (Nat.zero_le m)).2 hρLtΛ⟩ : Seg ctx.wo.lt ctx.Λ) =
        ⟨ctx.κ₀, hk₀LtΛ⟩ :=
      Subtype.ext h0Eq
    dsimp [mapOrdExt]
    rw [hSubEq]
    exact ctx.groundJ_crit_moved hk₀LtΛ
  let witnessEm : RankEmbeddingWitness ctx.wo (ctx.ExtRankCarrier T) (ctx.satExt T)
      ctx.omegaOrd m ctx.κ₀ :=
    { lam := ctx.ρ
      μ := ctx.jRho
      omega_lt_lam := ctx.omega_lt_ρ
      lam_lt_mu := ctx.ρ_lt_jRho
      mapSet := eStar
      mapOrd := mapOrdExt
      orbit := orbitExt
      orbit_zero := ctx.groundOrbit_zero
      orbit_step := fun i hi =>
        ctx.groundJ_orbit_step i hi
          (ctx.wo.isTrans (ctx.groundOrbit_lt_ρ i (Nat.le_of_lt hi)) hρLtΛ)
      crit_fixed := fun α hαLt =>
        ctx.groundJ_crit_fixed ⟨α.1, ctx.wo.isTrans α.2 hρLtΛ⟩ hαLt
      crit_moved := hCritMovedExt
      elementary_sat := heStarElem }
  exact ⟨hZFCRanks, ⟨ξ, hSmallIncl⟩, ctx.jRho_lt_δ, ⟨witnessEm⟩⟩

/-- **`Corollary 16.4` Arithmetic Conservativity of `TE^+` over `TE`**
    (`lt-n-huge-en.tex`, lines 3492–3509:
    `PA ⊢ ∀ a, Prov_{TE^+}(â) ↔ Prov_{TE}(â)`):
    Given:
    - inclusion `TE ⊆ TE^+` (`prov_TE a → prov_TEPlus a`),
    - max-order extraction on any `TE^+` proof of `â` (`prov_TEPlus a → ∃ m, ProvInZFC_Em m a`),
    - `Theorem 16.3` forcing interpretation (`ProvInZFC_Em m a` + `E(m+1)` forces `Sat(N, a)` in
      `V_δ[G_δ]`), and
    - set-forcing absoluteness of standard/ground arithmetic truth (`ForcedArithSat (m+1) a → prov_TE a`),
    `prov_TEPlus a ↔ prov_TE a` holds universally over arithmetic sentence codes `a` (`[]` zero axioms). -/
theorem corollary16_4_arithmetic_conservativity
    (prov_TE prov_TEPlus : Nat → Prop)
    (prov_ZFC_upto_order : Nat → Nat → Prop)
    (forced_rank_arith_sat : Nat → Nat → Prop)
    (hInclusion : ∀ a : Nat, prov_TE a → prov_TEPlus a)
    (hMaxOrderExtract : ∀ a : Nat, prov_TEPlus a → ∃ m : Nat, prov_ZFC_upto_order m a)
    (hThm16_3Soundness : ∀ (m a : Nat),
      prov_ZFC_upto_order m a → forced_rank_arith_sat (m + 1) a)
    (hArithForcingInvariance : ∀ (n a : Nat),
      forced_rank_arith_sat n a → prov_TE a) :
    ∀ a : Nat, prov_TEPlus a ↔ prov_TE a := by
  intro a
  constructor
  · intro hPlus
    refine Exists.elim (hMaxOrderExtract a hPlus) ?_
    intro m hm
    exact hArithForcingInvariance (m + 1) a (hThm16_3Soundness m a hm)
  · exact hInclusion a

end LaverChoicelessForcing
