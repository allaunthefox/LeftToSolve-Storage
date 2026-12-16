/-
  LaverChoicelessForcing/WitnessesAndControls.lean
  Concrete `rfl`/decidable finite witnesses and 7 formal negative-control theorems (`neg_ctrl_*`)
  stress-testing every sharp hypothesis of Sections 15 and 16 of `lt-n-huge-en.tex`.
  All theorems and witnesses are proved strictly constructively (`[]` zero axioms).
-/
import LaverChoicelessForcing.DependentChoice
import LaverChoicelessForcing.WoodinCollapse
import LaverChoicelessForcing.TailSpliceAndLift

namespace LaverChoicelessForcing

/-! ## 1. Concrete Finite `rfl` / Constructive Witnesses -/

/-- Decidable Boolean check for canonical lex order on `Nat × Nat`. -/
def lexLtNatBool (p q : Nat × Nat) : Bool :=
  (p.1 < q.1) || ((p.1 == q.1) && (p.2 < q.2))

/-- Witness 1: concrete `rfl` witness for `lexLt` ordering on `3 × 4` grid coordinates. -/
theorem witness_lexLt_3x4_chain :
    lexLtNatBool (0, 0) (0, 3) = true ∧
    lexLtNatBool (0, 3) (1, 0) = true ∧
    lexLtNatBool (1, 0) (1, 2) = true ∧
    lexLtNatBool (1, 2) (2, 1) = true ∧
    lexLtNatBool (2, 1) (1, 3) = false :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Computable least free row finder in column `a` of a finite partial function on `d × ν`. -/
def findLeastFreeRowAux (d cur a : Nat) (dom : List (Nat × Nat)) : Option Nat :=
  match d with
  | 0 => none
  | rem + 1 =>
    if dom.elem (cur, a) then findLeastFreeRowAux rem (cur + 1) a dom
    else some cur

def findLeastFreeRow (d a : Nat) (dom : List (Nat × Nat)) : Option Nat :=
  findLeastFreeRowAux d 0 a dom

/-- Witness 2: concrete `rfl` witness for `woodin_column_dense_extend`:
    on `d = 4, ν = 3` with occupied domain `[(0, 2), (2, 2), (1, 0)]` (size `3 < 4`),
    column `a = 2` has least free row `u₀ = 1`. -/
theorem witness_woodin_column_dense_concrete :
    findLeastFreeRow 4 2 [(0, 2), (2, 2), (1, 0)] = some 1 ∧
    findLeastFreeRow 4 0 [(0, 2), (2, 2), (1, 0)] = some 0 :=
  ⟨rfl, rfl⟩

/-- Computable union check of two finite partial-function graphs `List ((Nat × Nat) × Nat)`. -/
def checkFiniteWoodinUnion (d : Nat)
    (g₁ g₂ : List ((Nat × Nat) × Nat)) : Bool :=
  let u := (g₁ ++ g₂).eraseDups
  let compat := u.all (fun e₁ => u.all (fun e₂ => !(e₁.1 == e₂.1) || (e₁.2 == e₂.2)))
  let fibreOk := u.all (fun e => e.2 ≤ e.1.2 + 1)
  let domSize := (u.map Prod.fst).eraseDups.length
  compat && fibreOk && (domSize < d)

/-- Witness 3: concrete `rfl` witness for `woodin_union_is_condition`:
    two compatible conditions on `d = 4, ν = 3` sharing `((0, 1), 2)` with `|dom(t₁ ∪ t₂)| = 3 < 4`. -/
theorem witness_woodin_union_concrete :
    checkFiniteWoodinUnion 4
      [((0, 1), 2), ((1, 0), 1)]
      [((0, 1), 2), ((2, 2), 3)] = true :=
  rfl

/-- Computable column split at `δ` and recombination on finite graphs (`Lemma 15.1` Equation 15.1). -/
def splitFiniteWoodin (δ : Nat) (g : List ((Nat × Nat) × Nat)) :
    List ((Nat × Nat) × Nat) × List ((Nat × Nat) × Nat) :=
  (g.filter (fun e => e.1.2 < δ), g.filter (fun e => δ ≤ e.1.2))

/-- Witness 4: concrete `rfl` witness for `woodin_split_iso` (`R(4, 4) ≅ R(4, 2) × T_{[2, 4)}`). -/
theorem witness_woodin_split_iso_concrete :
    let g := [((0, 0), 1), ((1, 1), 2), ((0, 2), 3), ((2, 3), 4)]
    let sp := splitFiniteWoodin 2 g
    sp.1 = [((0, 0), 1), ((1, 1), 2)] ∧
    sp.2 = [((0, 2), 3), ((2, 3), 4)] ∧
    sp.1 ++ sp.2 = g :=
  ⟨rfl, rfl, rfl⟩

/-- Concrete `CofinalIntervalSplit` of length `η = 6` along `κ = 2 < 6` into `[0, 3)` and `[3, 6)`
    (each of length `3 < 6`) on `natStrictWellOrder`. -/
def idx6Val : Nat → Nat
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | _ + 3 => 1

theorem idx6Val_lt2 (n : Nat) : idx6Val n < 2 := by
  cases n with
  | zero => decide
  | succ a =>
    cases a with
    | zero => decide
    | succ b =>
      cases b with
      | zero => show 0 < 2; decide
      | succ _ => show 1 < 2; decide

theorem idx6Val_eq_zero {n : Nat} (h : n < 3) : idx6Val n = 0 := by
  cases n with
  | zero => rfl
  | succ a =>
    cases a with
    | zero => rfl
    | succ b =>
      cases b with
      | zero => rfl
      | succ c =>
        exact False.elim (Nat.not_lt_zero c (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ h))))

theorem idx6Val_eq_one {n : Nat} (h : ¬ n < 3) : idx6Val n = 1 := by
  cases n with
  | zero => exact False.elim (h (by decide))
  | succ a =>
    cases a with
    | zero => exact False.elim (h (by decide))
    | succ b =>
      cases b with
      | zero => exact False.elim (h (by decide))
      | succ _ => rfl

def natSplit6By2 : CofinalIntervalSplit natStrictWellOrder 6 where
  κ := 2
  κ_lt := by show 2 < 6; decide
  lo := fun i => 3 * i.1
  hi := fun i => 3 * (i.1 + 1)
  len := fun _ => 3
  len_lt := fun _ => by show 3 < 6; decide
  lo_lt_hi := fun i => by
    show 3 * i.1 < 3 * i.1 + 3
    exact Nat.lt_add_of_pos_right (by decide : 0 < 3)
  hi_le_η := fun i => by
    have hi2 : i.1 < 2 := i.2
    cases hiEq : i.1 with
    | zero => exact Or.inl (by show 3 < 6; decide)
    | succ k =>
      cases k with
      | zero => exact Or.inr rfl
      | succ _ =>
        rw [hiEq] at hi2
        exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hi2)))
  hi_le_lo_of_lt := fun i j hij => by
    have hi1 : i.1 + 1 ≤ j.1 := hij
    have hMul : 3 * (i.1 + 1) ≤ 3 * j.1 := Nat.mul_le_mul_left 3 hi1
    if hEq : 3 * (i.1 + 1) = 3 * j.1 then
      exact Or.inr hEq
    else
      exact Or.inl (Nat.lt_of_le_of_ne hMul hEq)
  idxOf := fun x => ⟨idx6Val x.1, idx6Val_lt2 x.1⟩
  idx_lo := fun x => by
    show leOfLt natStrictWellOrder.lt (3 * idx6Val x.1) x.1
    if hx3 : x.1 < 3 then
      rw [idx6Val_eq_zero hx3]
      if h0 : 0 = x.1 then exact Or.inr h0 else exact Or.inl (Nat.pos_of_ne_zero (Ne.symm h0))
    else
      rw [idx6Val_eq_one hx3]
      have hGe : 3 ≤ x.1 := Nat.not_lt.mp hx3
      if hEq : 3 = x.1 then exact Or.inr hEq else exact Or.inl (Nat.lt_of_le_of_ne hGe hEq)
  idx_hi := fun x => by
    show natStrictWellOrder.lt x.1 (3 * (idx6Val x.1 + 1))
    if hx3 : x.1 < 3 then
      rw [idx6Val_eq_zero hx3]
      exact hx3
    else
      rw [idx6Val_eq_one hx3]
      exact x.2
  idx_lt_iff := fun x i => by
    have hi2 : i.1 < 2 := i.2
    show natStrictWellOrder.lt x.1 (3 * i.1) ↔
      natStrictWellOrder.lt (idx6Val x.1) i.1
    if hx3 : x.1 < 3 then
      rw [idx6Val_eq_zero hx3]
      cases hiEq : i.1 with
      | zero =>
        exact ⟨fun hBad => False.elim (Nat.not_lt_zero _ hBad),
               fun hBad => False.elim (Nat.not_lt_zero _ hBad)⟩
      | succ k =>
        cases k with
        | zero => exact ⟨fun _ => by show 0 < 1; decide, fun _ => hx3⟩
        | succ _ =>
          rw [hiEq] at hi2
          exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hi2)))
    else
      rw [idx6Val_eq_one hx3]
      have hxGe3 : 3 ≤ x.1 := Nat.not_lt.mp hx3
      cases hiEq : i.1 with
      | zero =>
        exact ⟨fun hBad => False.elim (Nat.not_lt_zero _ hBad),
               fun hBad => False.elim (Nat.not_lt_zero _ hBad)⟩
      | succ k =>
        cases k with
        | zero =>
          exact ⟨fun hBad => False.elim (Nat.not_lt.mpr hxGe3 hBad),
                 fun hBad => False.elim (Nat.lt_irrefl 1 hBad)⟩
        | succ _ =>
          rw [hiEq] at hi2
          exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hi2)))
  locate := fun i w =>
    if h1 : w.1 < 3 * i.1 then IntervalPos.below h1
    else if h2 : w.1 < 3 * (i.1 + 1) then
      IntervalPos.inside
        (if hEq : 3 * i.1 = w.1 then Or.inr hEq
         else Or.inl (Nat.lt_of_le_of_ne (Nat.not_lt.mp h1) hEq))
        h2
    else
      IntervalPos.above
        (if hEq2 : 3 * (i.1 + 1) = w.1 then Or.inr hEq2
         else Or.inl (Nat.lt_of_le_of_ne (Nat.not_lt.mp h2) hEq2))
  toLocal := fun i p =>
    ⟨p.1 - 3 * i.1, by
      have hHi : p.1 < 3 * i.1 + 3 := p.2.2
      have hLo : 3 * i.1 ≤ p.1 :=
        match p.2.1 with
        | Or.inl h => Nat.le_of_lt h
        | Or.inr h => Nat.le_of_eq h
      exact Nat.sub_lt_left_of_lt_add hLo (Nat.add_comm 3 (3 * i.1) ▸ hHi)⟩
  fromLocal := fun i q =>
    ⟨3 * i.1 + q.1,
     if h0 : q.1 = 0 then Or.inr (by rw [h0, Nat.add_zero])
     else Or.inl (Nat.lt_add_of_pos_right (Nat.pos_of_ne_zero h0)),
     Nat.add_lt_add_left q.2 (3 * i.1)⟩
  local_left_inv := fun i p => by
    apply Subtype.ext
    dsimp
    have hLo : 3 * i.1 ≤ p.1 :=
      match p.2.1 with
      | Or.inl h => Nat.le_of_lt h
      | Or.inr h => Nat.le_of_eq h
    exact Nat.add_sub_of_le hLo
  local_right_inv := fun i q => by
    apply Subtype.ext
    dsimp
    exact Nat.add_sub_cancel_left (3 * i.1) q.1
  local_lt_iff := fun _ _ _ => by
    dsimp
    exact ⟨fun h => Nat.lt_of_add_lt_add_left h, fun h => Nat.add_lt_add_left h _⟩

/-- Witness 5: concrete witness exercising `dc_of_singular_cofinality` on `natSplit6By2` (`[]` zero axioms). -/
theorem witness_dc_cofinal_split_concrete :
    DC_at.{0, 0} natStrictWellOrder 6 :=
  dc_of_singular_cofinality.{0, 0} natStrictWellOrder natSplit6By2
    (dc_nat_all 2) (fun _ => dc_nat_all 3)

/-- Concrete reverse-implication preorder on `Bool` (`true ≤ false`, `b ≤ b`: `true` is stronger). -/
abbrev boolCondPreorder : ForcingPreorder Bool where
  le := fun a b => b = true → a = true
  le_refl := fun _ h => h
  le_trans := fun h₁ h₂ h => h₁ (h₂ h)

/-- Concrete product forcing preorder on `Bool × Bool`. -/
abbrev boolPairPreorder : ForcingPreorder (Bool × Bool) where
  le := fun a b => (b.1 = true → a.1 = true) ∧ (b.2 = true → a.2 = true)
  le_refl := fun _ => ⟨fun h => h, fun h => h⟩
  le_trans := fun h₁ h₂ => ⟨fun h => h₁.1 (h₂.1 h), fun h => h₁.2 (h₂.2 h)⟩

/-- Concrete `TwoStepSpliceFrame` on `Bool × Bool` (zero `funext`!). -/
def concreteBoolSpliceFrame : TwoStepSpliceFrame Bool Bool (Bool × Bool) where
  fpAlpha := boolCondPreorder
  fpEta := boolPairPreorder
  splice := fun s p => (s, p)
  emptyTail := false
  prefixOf := Prod.fst
  tailOf := Prod.snd
  decomp_eq := fun u => by cases u; rfl
  prefixOf_splice := fun _ _ => rfl
  prefixOf_mono := fun h => h.1
  splice_le_empty := fun _ _ => ⟨fun h => h, fun h => False.elim (Bool.noConfusion h)⟩
  prefix_mono := fun _ hs => ⟨hs, fun h => h⟩
  replace_prefix_cmp := fun _ hCmp => ⟨fun h => h, hCmp.2⟩
  selfPrefix_le_of_le := fun h => ⟨fun h1 => h1, h.2⟩
  common_prefix_tail_lower := fun {_ _ _} hPre {_} hTail => ⟨hPre.1, hTail.2⟩

/-- Witness 6: concrete `tailLe_refl` and `tailLe_trans` witness on `concreteBoolSpliceFrame`. -/
theorem witness_two_step_tailLe_concrete :
    let H : Bool → Prop := fun s => s = true ∨ s = false
    PosetFilter concreteBoolSpliceFrame.fpAlpha H ∧
    tailLe concreteBoolSpliceFrame H true false ∧
    tailLe concreteBoolSpliceFrame H true true := by
  let H : Bool → Prop := fun s => s = true ∨ s = false
  have hF : PosetFilter concreteBoolSpliceFrame.fpAlpha H :=
    { nonempty := ⟨true, Or.inl rfl⟩
      upward := fun {_ s'} _ _ => by
        cases s' with
        | false => exact Or.inr rfl
        | true => exact Or.inl rfl
      directed := fun _ _ => ⟨true, Or.inl rfl, (fun _ => rfl), (fun _ => rfl)⟩ }
  have hTF : tailLe concreteBoolSpliceFrame H true false :=
    ⟨true, Or.inl rfl, ⟨fun h => h, fun h => False.elim (Bool.noConfusion h)⟩⟩
  have hFF : tailLe concreteBoolSpliceFrame H false false :=
    tailLe_refl concreteBoolSpliceFrame hF false
  have hTF2 : tailLe concreteBoolSpliceFrame H true false :=
    tailLe_trans concreteBoolSpliceFrame hF hTF hFF
  exact ⟨hF, hTF2, tailLe_refl concreteBoolSpliceFrame hF true⟩

/-- Concrete 3-coordinate bit tuple for an explicit `m = 1` (`2 = m + 1` steps) master chain. -/
abbrev boolTriplePreorder : ForcingPreorder ((Bool × Bool) × Bool) where
  le := fun a b =>
    ((b.1.1 = true → a.1.1 = true) ∧ (b.1.2 = true → a.1.2 = true)) ∧
    (b.2 = true → a.2 = true)
  le_refl := fun _ => ⟨⟨fun h => h, fun h => h⟩, fun h => h⟩
  le_trans := fun h₁ h₂ =>
    ⟨⟨fun h => h₁.1.1 (h₂.1.1 h), fun h => h₁.1.2 (h₂.1.2 h)⟩,
     fun h => h₁.2 (h₂.2 h)⟩

def concreteTripleSpliceFrame :
    TwoStepSpliceFrame (Bool × Bool) Bool ((Bool × Bool) × Bool) where
  fpAlpha := boolPairPreorder
  fpEta := boolTriplePreorder
  splice := fun s p => (s, p)
  emptyTail := false
  prefixOf := Prod.fst
  tailOf := Prod.snd
  decomp_eq := fun u => by cases u; rfl
  prefixOf_splice := fun _ _ => rfl
  prefixOf_mono := fun h => h.1
  splice_le_empty := fun _ _ =>
    ⟨⟨fun h => h, fun h => h⟩, fun h => False.elim (Bool.noConfusion h)⟩
  prefix_mono := fun _ hs => ⟨hs, fun h => h⟩
  replace_prefix_cmp := fun _ hCmp => ⟨⟨fun h => h, fun h => h⟩, hCmp.2⟩
  selfPrefix_le_of_le := fun h => ⟨⟨fun h1 => h1, fun h2 => h2⟩, h.2⟩
  common_prefix_tail_lower := fun {_ _ _} hPre {_} hTail => ⟨hPre.1, hTail.2⟩

/-- Concrete `m = 1` (`2 = m + 1` steps: `0 → 1 → 2 → 3`) `MasterChainData 1`. -/
def concreteMasterChainM1 : MasterChainData 1 :=
  let QAt : Nat → Type := fun k =>
    match k with
    | 0 => Bool
    | 1 => Bool
    | 2 => Bool × Bool
    | _ => (Bool × Bool) × Bool
  let TailFrom : Nat → Type := fun _ => Bool
  let fpAt : (k : Nat) → ForcingPreorder (QAt k) := fun k =>
    match k with
    | 0 => boolCondPreorder
    | 1 => boolCondPreorder
    | 2 => boolPairPreorder
    | _ + 3 => boolTriplePreorder
  let sfStep : (i : Nat) → TwoStepSpliceFrame (QAt (i + 1)) (TailFrom (i + 1)) (QAt (i + 2)) :=
    fun i =>
      match i with
      | 0 => concreteBoolSpliceFrame
      | 1 => concreteTripleSpliceFrame
      | _ + 2 =>
        { fpAlpha := boolTriplePreorder
          fpEta := boolTriplePreorder
          splice := fun s _ => s
          emptyTail := false
          prefixOf := fun u => u
          tailOf := fun _ => false
          decomp_eq := fun _ => rfl
          prefixOf_splice := fun _ _ => rfl
          prefixOf_mono := fun h => h
          splice_le_empty := fun _ _ => ⟨⟨fun h => h, fun h => h⟩, fun h => h⟩
          prefix_mono := fun _ hs => hs
          replace_prefix_cmp := fun _ _ => ⟨⟨fun h => h, fun h => h⟩, fun h => h⟩
          selfPrefix_le_of_le := fun _ => ⟨⟨fun h => h, fun h => h⟩, fun h => h⟩
          common_prefix_tail_lower := fun {_ _ _} hPre {_} _ => hPre }
  let sk : MasterChainSkeleton 1 :=
    { QAt := QAt
      TailFrom := TailFrom
      fpAt := fpAt
      sfStep := sfStep
      fpAlpha_eq := fun i => by cases i with | zero => rfl | succ j => cases j <;> rfl
      fpEta_eq := fun i => by cases i with | zero => rfl | succ j => cases j <;> rfl
      restrictStep := fun k =>
        match k with
        | 0 => fun b => b
        | 1 => Prod.fst
        | 2 => Prod.fst
        | _ + 3 => fun u => u
      jMap := fun k _ =>
        match k with
        | 0 => fun b => b
        | 1 => fun b => (b, b)
        | 2 => fun pr => ((pr.1, pr.1), pr.2)
        | _ + 3 => fun u => u
      top₁ := true
      comm_restrict := fun i hi _ => by
        cases i with
        | zero => rfl
        | succ j =>
          cases j with
          | zero => rfl
          | succ _ =>
            exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_le hi))) }
  { sk := sk
    base_fixed := fun T hTop _ _ =>
      (T.isFilter 1).upward hTop (fun _ => rfl)
    lemma16_1_tail := fun i hi _ _ =>
      ⟨true, fun T _ _ _ => by
        cases i with
        | zero =>
          have hIndF : PosetFilter concreteBoolSpliceFrame.fpAlpha
              (inducedPrefixFilter concreteBoolSpliceFrame (T.F 2)) :=
            inducedPrefixFilter_isFilter concreteBoolSpliceFrame (T.isFilter 2)
          exact Exists.elim hIndF.nonempty (fun s hs => ⟨s, hs, ⟨fun h => h, fun _ => rfl⟩⟩)
        | succ j =>
          cases j with
          | zero =>
            have hIndF : PosetFilter concreteTripleSpliceFrame.fpAlpha
                (inducedPrefixFilter concreteTripleSpliceFrame (T.F 3)) :=
              inducedPrefixFilter_isFilter concreteTripleSpliceFrame (T.isFilter 3)
            exact Exists.elim hIndF.nonempty
              (fun s hs => ⟨s, hs, ⟨⟨fun h => h, fun h => h⟩, fun _ => rfl⟩⟩)
          | succ _ =>
            exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_le hi)))⟩ }

/-- Witness 7: concrete 2-step (`m = 1`, `k = m + 1 = 2`) execution of `master_condition_m_steps`
    yielding a master condition in `Q_3` (`[]` zero axioms). -/
theorem witness_master_m1_final_delta_concrete :
    ∃ pStar : concreteMasterChainM1.sk.QAt 3,
      ForcesStageCapture concreteMasterChainM1.sk 2 (by decide) pStar :=
  master_condition_m_steps concreteMasterChainM1 2 (by decide)

/-! ## 2. Seven Formal Negative-Control Theorems (`neg_ctrl_*`) -/

/-- **Negative Control 1 (`neg_ctrl_incompatible_woodin_union`)**:
    Two valid conditions `t₀, t₁ ∈ R(d, ν)` assigning conflicting values `0 ≠ 1` at cell `(0, 0)`
    violate `CondCompatible` AND their union fails single-valuedness (`[]` zero axioms). -/
theorem neg_ctrl_incompatible_woodin_union :
    ∃ (t₀ t₁ : LexRankedWoodinCond natStrictWellOrder natStrictWellOrder (fun v y => y ≤ v + 1)),
      (¬ CondCompatible t₀.toWoodinCond t₁.toWoodinCond) ∧
      (∃ (p : Nat × Nat) (y₁ y₂ : Nat),
        y₁ ≠ y₂ ∧
        (t₀.graph p y₁ ∨ t₁.graph p y₁) ∧
        (t₀.graph p y₂ ∨ t₁.graph p y₂)) := by
  let mkSingleton : (val : Nat) → (hVal : val ≤ 1) →
      LexRankedWoodinCond natStrictWellOrder natStrictWellOrder (fun v y => y ≤ v + 1) :=
    fun val hVal =>
      { graph := fun p y => p = (0, 0) ∧ y = val
        singleValued := fun _ _ _ h₁ h₂ => h₁.2.trans h₂.2.symm
        fibreBound := fun _ v _ h => by
          have hv0 : v = 0 := congrArg Prod.snd h.1
          rw [hv0, h.2]
          exact hVal
        otp := 1
        lexRank := fun _ _ => ⟨0, by show 0 < 1; decide⟩
        lexRank_strictMono := fun p₁ p₂ h₁ h₂ hLex => by
          have hp₁ : p₁ = (0, 0) := Exists.elim h₁ (fun _ h => h.1)
          have hp₂ : p₂ = (0, 0) := Exists.elim h₂ (fun _ h => h.1)
          rw [hp₁, hp₂] at hLex
          exact False.elim (lexLt_irrefl Nat.lt_irrefl Nat.lt_irrefl (0, 0) hLex) }
  let t₀ := mkSingleton 0 (by decide)
  let t₁ := mkSingleton 1 (by decide)
  refine ⟨t₀, t₁, ?_, ?_⟩
  · intro hCompat
    have h01 : (0 : Nat) = 1 := hCompat (0, 0) 0 1 ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
    cases h01
  · exact ⟨(0, 0), 0, 1, (fun h => by cases h),
           Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩⟩

/-- Strict well-order on `Fin 3` (`d = 3`) for Negative Control 2. -/
def fin3StrictWellOrder : StrictWellOrder (Fin 3) where
  lt := fun a b => a.1 < b.1
  isIrrefl := fun a => Nat.lt_irrefl a.1
  isTrans := fun h₁ h₂ => Nat.lt_trans h₁ h₂
  trichotomous := fun a b =>
    if hlt : a.1 < b.1 then Or.inl hlt
    else if heq : a.1 = b.1 then Or.inr (Or.inl (Fin.ext heq))
    else Or.inr (Or.inr (Nat.lt_of_le_of_ne (Nat.not_lt.mp hlt) (Ne.symm heq)))
  wf := InvImage.wf Fin.val Nat.lt_wfRel.wf

/-- **Negative Control 2 (`neg_ctrl_domain_overflow_at_size_d`)**:
    A pairwise-compatible family of **size `= d`** (`d = 3` on `Fin 3`, 3 singleton conditions)
    has a single-valued union satisfying the fibre bound, YET its union **violates `DomSmall`**
    (`|dom| = d ≮ d`), proving the `< d` family-size bound in `woodin_union_is_condition` is sharp
    (`[]` zero axioms). -/
theorem neg_ctrl_domain_overflow_at_size_d :
    let inSucc : Unit → Nat → Prop := fun _ y => y ≤ 1
    ∃ fam : Fin 3 → WoodinCond fin3StrictWellOrder inSucc,
      (∀ i₁ i₂ : Fin 3, CondCompatible (fam i₁) (fam i₂)) ∧
      (∀ (p : Fin 3 × Unit) (y₁ y₂ : Nat),
        (∃ i : Fin 3, (fam i).graph p y₁) →
        (∃ i : Fin 3, (fam i).graph p y₂) → y₁ = y₂) ∧
      (¬ DomSmall fin3StrictWellOrder (fun p => ∃ y : Nat, ∃ i : Fin 3, (fam i).graph p y)) := by
  let inSucc : Unit → Nat → Prop := fun _ y => y ≤ 1
  let fam : Fin 3 → WoodinCond fin3StrictWellOrder inSucc := fun i =>
    { graph := fun p y => p.1 = i ∧ y = 0
      singleValued := fun _ _ _ h₁ h₂ => h₁.2.trans h₂.2.symm
      fibreBound := fun _ _ _ h => by rw [h.2]; decide
      domSmall :=
        ⟨⟨1, by decide⟩,
         (fun _ _ => ⟨⟨0, by decide⟩, by show (0 : Nat) < 1; decide⟩),
         (fun p₁ p₂ h₁ h₂ _ => by
           cases p₁ with | mk u₁ v₁ =>
           cases p₂ with | mk u₂ v₂ =>
           cases v₁
           cases v₂
           have hu₁ : u₁ = i := Exists.elim h₁ (fun _ h => h.1)
           have hu₂ : u₂ = i := Exists.elim h₂ (fun _ h => h.1)
           rw [hu₁, hu₂])⟩ }
  refine ⟨fam, ?_, ?_, ?_⟩
  · intro _ _ _ _ _ h₁ h₂
    exact h₁.2.trans h₂.2.symm
  · intro _ _ _ h₁ h₂
    refine Exists.elim h₁ ?_
    intro _ hi₁
    refine Exists.elim h₂ ?_
    intro _ hi₂
    exact hi₁.2.trans hi₂.2.symm
  · intro hSmall
    refine Exists.elim hSmall ?_
    intro μ hexRk
    refine Exists.elim hexRk ?_
    intro rk hInj
    let p₀ : Fin 3 × Unit := (⟨0, by decide⟩, ())
    let p₁ : Fin 3 × Unit := (⟨1, by decide⟩, ())
    let p₂ : Fin 3 × Unit := (⟨2, by decide⟩, ())
    have h₀ : ∃ y : Nat, ∃ i : Fin 3, (fam i).graph p₀ y := ⟨0, ⟨0, by decide⟩, rfl, rfl⟩
    have h₁ : ∃ y : Nat, ∃ i : Fin 3, (fam i).graph p₁ y := ⟨0, ⟨1, by decide⟩, rfl, rfl⟩
    have h₂ : ∃ y : Nat, ∃ i : Fin 3, (fam i).graph p₂ y := ⟨0, ⟨2, by decide⟩, rfl, rfl⟩
    let r₀ := rk p₀ h₀
    let r₁ := rk p₁ h₁
    let r₂ := rk p₂ h₂
    have hr₀Lt2 : r₀.1.1 < 2 := Nat.lt_of_lt_of_le r₀.2 (Nat.le_of_lt_succ μ.2)
    have hr₁Lt2 : r₁.1.1 < 2 := Nat.lt_of_lt_of_le r₁.2 (Nat.le_of_lt_succ μ.2)
    have hr₂Lt2 : r₂.1.1 < 2 := Nat.lt_of_lt_of_le r₂.2 (Nat.le_of_lt_succ μ.2)
    have hTwoVal : ∀ n : Nat, n < 2 → n = 0 ∨ n = 1 := by
      intro n hn
      cases n with
      | zero => exact Or.inl rfl
      | succ k =>
        cases k with
        | zero => exact Or.inr rfl
        | succ _ =>
          exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hn)))
    have hNe01 : p₀ ≠ p₁ := fun h => by
      have hv : (0 : Nat) = 1 := congrArg (fun pr : Fin 3 × Unit => pr.1.1) h
      cases hv
    have hNe02 : p₀ ≠ p₂ := fun h => by
      have hv : (0 : Nat) = 2 := congrArg (fun pr : Fin 3 × Unit => pr.1.1) h
      cases hv
    have hNe12 : p₁ ≠ p₂ := fun h => by
      have hv : (1 : Nat) = 2 := congrArg (fun pr : Fin 3 × Unit => pr.1.1) h
      cases hv
    cases hTwoVal r₀.1.1 hr₀Lt2 with
    | inl h0_eq0 =>
      cases hTwoVal r₁.1.1 hr₁Lt2 with
      | inl h1_eq0 =>
        have hrEq : r₀ = r₁ := Subtype.ext (Fin.ext (h0_eq0.trans h1_eq0.symm))
        exact hNe01 (hInj p₀ p₁ h₀ h₁ hrEq)
      | inr h1_eq1 =>
        cases hTwoVal r₂.1.1 hr₂Lt2 with
        | inl h2_eq0 =>
          have hrEq : r₀ = r₂ := Subtype.ext (Fin.ext (h0_eq0.trans h2_eq0.symm))
          exact hNe02 (hInj p₀ p₂ h₀ h₂ hrEq)
        | inr h2_eq1 =>
          have hrEq : r₁ = r₂ := Subtype.ext (Fin.ext (h1_eq1.trans h2_eq1.symm))
          exact hNe12 (hInj p₁ p₂ h₁ h₂ hrEq)
    | inr h0_eq1 =>
      cases hTwoVal r₁.1.1 hr₁Lt2 with
      | inr h1_eq1 =>
        have hrEq : r₀ = r₁ := Subtype.ext (Fin.ext (h0_eq1.trans h1_eq1.symm))
        exact hNe01 (hInj p₀ p₁ h₀ h₁ hrEq)
      | inl h1_eq0 =>
        cases hTwoVal r₂.1.1 hr₂Lt2 with
        | inl h2_eq0 =>
          have hrEq : r₁ = r₂ := Subtype.ext (Fin.ext (h1_eq0.trans h2_eq0.symm))
          exact hNe12 (hInj p₁ p₂ h₁ h₂ hrEq)
        | inr h2_eq1 =>
          have hrEq : r₀ = r₂ := Subtype.ext (Fin.ext (h0_eq1.trans h2_eq1.symm))
          exact hNe02 (hInj p₀ p₂ h₀ h₂ hrEq)

/-- Ordinal domain `ω + 1` (`some n` is `n < ω`, `none` is `ω`) for Negative Control 3. -/
def omegaPlusOneLt (a b : Option Nat) : Prop :=
  match a, b with
  | some m, some n => m < n
  | some _, none => True
  | none, _ => False

def omegaPlusOneWO : StrictWellOrder (Option Nat) where
  lt := omegaPlusOneLt
  isIrrefl := fun x => by
    cases x with
    | some n => exact Nat.lt_irrefl n
    | none => exact fun h => h
  isTrans := fun {x y z} hxy hyz => by
    cases x with
    | none => exact False.elim hxy
    | some _ =>
      cases y with
      | none =>
        cases z <;> exact False.elim hyz
      | some _ =>
        cases z with
        | none => exact True.intro
        | some _ => exact Nat.lt_trans hxy hyz
  trichotomous := fun x y => by
    cases x with
    | none =>
      cases y with
      | none => exact Or.inr (Or.inl rfl)
      | some _ => exact Or.inr (Or.inr True.intro)
    | some a =>
      cases y with
      | none => exact Or.inl True.intro
      | some b =>
        if hlt : a < b then exact Or.inl hlt
        else if heq : a = b then exact Or.inr (Or.inl (congrArg some heq))
        else exact Or.inr (Or.inr (Nat.lt_of_le_of_ne (Nat.not_lt.mp hlt) (Ne.symm heq)))
  wf := by
    have hSomeAcc : ∀ n : Nat, Acc omegaPlusOneLt (some n) := by
      intro n
      refine (Nat.lt_wfRel.wf.apply n).rec ?_
      intro k _ ih
      apply Acc.intro (some k)
      intro y hy
      cases y with
      | none => exact False.elim hy
      | some m => exact ih m hy
    apply WellFounded.intro
    intro x
    cases x with
    | some n => exact hSomeAcc n
    | none =>
      apply Acc.intro none
      intro y hy
      cases y with
      | none => exact False.elim hy
      | some n => exact hSomeAcc n

/-- Helper computing a strict finite upper bound over `j < k ≤ n` of a finite prefix `Fin n → Nat`. -/
def finPrefixUpperBound {n : Nat} (f : Fin n → Nat) : Nat → Nat
  | 0 => 0
  | j + 1 =>
    if hjn : j < n then Nat.max (finPrefixUpperBound f j) (f ⟨j, hjn⟩ + 1)
    else finPrefixUpperBound f j

theorem finPrefixUpperBound_gt {n : Nat} (f : Fin n → Nat) :
    ∀ (k : Nat) (hkn : k ≤ n) (m : Nat) (hm : m < k),
      f ⟨m, Nat.lt_of_lt_of_le hm hkn⟩ < finPrefixUpperBound f k := by
  intro k
  induction k with
  | zero =>
    intro _ m hm
    exact False.elim (Nat.not_lt_zero m hm)
  | succ j ih =>
    intro hjn1 m hm
    have hjn : j < n := hjn1
    unfold finPrefixUpperBound
    split
    · if hEq : m = j then
        subst hEq
        exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right _ _)
      else
        have hmj : m < j := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hm) hEq
        exact Nat.lt_of_lt_of_le (ih (Nat.le_of_lt hjn) m hmj) (Nat.le_max_left _ _)
    · rename_i hNot
      exact False.elim (hNot hjn)

/-- Helper extracting `Nat` from `Seg omegaPlusOneWO.lt (some B)`. -/
def extractBelowSomeB {lenVal : Option Nat} {B : Nat} (hEq : lenVal = some B)
    (q : Seg omegaPlusOneWO.lt lenVal) : { r : Nat // r < B } :=
  match q with
  | ⟨some r, hr⟩ => ⟨r, by rw [hEq] at hr; exact hr⟩
  | ⟨none, hr⟩ => False.elim (by rw [hEq] at hr; exact hr)

/-- **Negative Control 3 (`neg_ctrl_dc_omega_not_from_dc_lt_omega`)**:
    On `ω + 1` (`omegaPlusOneWO`), `DC_lt ω` holds unconditionally, YET `ω` (`none`) is a regular
    initial ordinal admitting NO `CofinalIntervalSplit`, and a total strictly-increasing rule on `Nat`
    has no eventually-constant (finite-support) `ω`-sequence (`[]` zero axioms). -/
theorem neg_ctrl_dc_omega_not_from_dc_lt_omega :
    DC_lt.{0, 0} omegaPlusOneWO none ∧
    (¬ Nonempty (CofinalIntervalSplit omegaPlusOneWO none)) ∧
    (let stepOmega : HistoryRule omegaPlusOneWO.lt none Nat :=
       { step := fun x hist y => ∀ z : Seg omegaPlusOneWO.lt x.1, hist z < y
         ext := fun _ h₁ h₂ y hEq hStep z => by rw [← hEq z]; exact hStep z }
     RuleTotalOnLegal omegaPlusOneWO stepOmega ∧
     ¬ ∃ f : Seg omegaPlusOneWO.lt none → Nat,
         (∃ N : Nat, ∀ k : Nat, N ≤ k → f ⟨some k, True.intro⟩ = f ⟨some N, True.intro⟩) ∧
         SeqLegal omegaPlusOneWO stepOmega f) := by
  have hDCLtOmega : DC_lt.{0, 0} omegaPlusOneWO none := by
    intro α hα
    cases α with
    | none => exact False.elim hα
    | some n =>
      intro X hne R hTot
      let Rnat : HistoryRule natStrictWellOrder.lt n X :=
        { step := fun i hist y =>
            R.step ⟨some i.1, i.2⟩
              (fun z =>
                match z with
                | ⟨some m, hm⟩ => hist ⟨m, hm⟩
                | ⟨none, hm⟩ => False.elim hm)
              y
          ext := fun i h₁ h₂ y hEq hStep => by
            apply R.ext ⟨some i.1, i.2⟩ _ _ y _ hStep
            intro z
            cases z with
            | mk zv hz =>
              cases zv with
              | none => exact False.elim hz
              | some m => exact hEq ⟨m, hz⟩ }
      have hTotNat : RuleTotalOnLegal natStrictWellOrder Rnat := by
        intro i hist hLegNat
        apply hTot ⟨some i.1, i.2⟩
          (fun z =>
            match z with
            | ⟨some m, hm⟩ => hist ⟨m, hm⟩
            | ⟨none, hm⟩ => False.elim hm)
        intro z
        cases z with
        | mk zv hz =>
          cases zv with
          | none => exact False.elim hz
          | some m =>
            have hStepM := hLegNat ⟨m, hz⟩
            apply R.ext ⟨some m, Nat.lt_trans hz i.2⟩ _ _ (hist ⟨m, hz⟩) _ hStepM
            intro w
            cases w with
            | mk wv hw =>
              cases wv with
              | none => exact False.elim hw
              | some _ => rfl
      refine Exists.elim (dc_nat_all n X hne Rnat hTotNat) ?_
      intro fn hfn
      let fOpt : Seg omegaPlusOneWO.lt (some n) → X := fun z =>
        match z with
        | ⟨some m, hm⟩ => fn ⟨m, hm⟩
        | ⟨none, hm⟩ => False.elim hm
      refine ⟨fOpt, ?_⟩
      intro z
      cases z with
      | mk zv hz =>
        cases zv with
        | none => exact False.elim hz
        | some m =>
          have hStepM := hfn ⟨m, hz⟩
          apply R.ext ⟨some m, hz⟩ _ _ (fn ⟨m, hz⟩) _ hStepM
          intro w
          cases w with
          | mk wv hw =>
            cases wv with
            | none => exact False.elim hw
            | some _ => rfl
  have hNoSplit : ¬ Nonempty (CofinalIntervalSplit omegaPlusOneWO none) := by
    intro hNe
    refine Nonempty.elim hNe ?_
    intro sp
    have hκLt := sp.κ_lt
    revert hκLt
    cases hκEq : sp.κ with
    | none =>
      intro hBad
      exact hBad
    | some k =>
      intro _
      cases k with
      | zero =>
        let idx0 := sp.idxOf ⟨some 0, True.intro⟩
        have hBad : omegaPlusOneWO.lt idx0.1 (some 0) := hκEq ▸ idx0.2
        cases hIdxVal : idx0.1 with
        | none =>
          rw [hIdxVal] at hBad
          exact hBad
        | some m =>
          rw [hIdxVal] at hBad
          exact Nat.not_lt_zero m hBad
      | succ m =>
        let iTop : Seg omegaPlusOneWO.lt sp.κ :=
          ⟨some m, by rw [hκEq]; exact Nat.lt_succ_self m⟩
        cases hHiTop : sp.hi iTop with
        | some H =>
          let xH : Seg omegaPlusOneWO.lt none := ⟨some H, True.intro⟩
          let j := sp.idxOf xH
          have hjLt : omegaPlusOneWO.lt j.1 (some (m + 1)) := hκEq ▸ j.2
          cases hjVal : j.1 with
          | none =>
            rw [hjVal] at hjLt
            exact hjLt
          | some jn =>
            rw [hjVal] at hjLt
            have hjnLeM : jn ≤ m := Nat.le_of_lt_succ hjLt
            have hxLtHiJ : omegaPlusOneWO.lt (some H) (sp.hi j) := sp.idx_hi xH
            have hHiJLeTop : leOfLt omegaPlusOneWO.lt (sp.hi j) (sp.hi iTop) := by
              if hEqJM : jn = m then
                have hjEqTop : j = iTop := Subtype.ext (hjVal.trans (congrArg some hEqJM))
                rw [hjEqTop]
                exact Or.inr rfl
              else
                have hjnLtM : omegaPlusOneWO.lt j.1 iTop.1 := by
                  rw [hjVal]
                  exact Nat.lt_of_le_of_ne hjnLeM hEqJM
                exact omegaPlusOneWO.le_trans
                  (sp.hi_le_lo_of_lt j iTop hjnLtM)
                  (Or.inl (sp.lo_lt_hi iTop))
            have hHLtH : omegaPlusOneWO.lt (some H) (some H) := by
              have h1 := omegaPlusOneWO.lt_of_lt_of_le hxLtHiJ hHiJLeTop
              rw [hHiTop] at h1
              exact h1
            exact Nat.lt_irrefl H hHLtH
        | none =>
          have hLoLtHi : omegaPlusOneWO.lt (sp.lo iTop) (sp.hi iTop) := sp.lo_lt_hi iTop
          have hLenLt : omegaPlusOneWO.lt (sp.len iTop) none := sp.len_lt iTop
          cases hLoVal : sp.lo iTop with
          | none =>
            rw [hLoVal, hHiTop] at hLoLtHi
            exact hLoLtHi
          | some L =>
            cases hLenVal : sp.len iTop with
            | none =>
              rw [hLenVal] at hLenLt
              exact hLenLt
            | some B =>
              let mkPt : (t : Nat) →
                  { x : Option Nat //
                    leOfLt omegaPlusOneWO.lt (sp.lo iTop) x ∧
                    omegaPlusOneWO.lt x (sp.hi iTop) } :=
                fun t =>
                  ⟨some (L + t),
                   by
                     rw [hLoVal]
                     if ht0 : t = 0 then
                       rw [ht0, Nat.add_zero]
                       exact Or.inr rfl
                     else
                       exact Or.inl (Nat.lt_add_of_pos_right (Nat.pos_of_ne_zero ht0)),
                   by rw [hHiTop]; exact True.intro⟩
              let rkNat : Nat → Nat := fun t =>
                (extractBelowSomeB hLenVal (sp.toLocal iTop (mkPt t))).1
              have hrkLtB : ∀ t : Nat, rkNat t < B := fun t =>
                (extractBelowSomeB hLenVal (sp.toLocal iTop (mkPt t))).2
              have hrkStrict : ∀ t : Nat, rkNat t < rkNat (t + 1) := by
                intro t
                let q₁ := sp.toLocal iTop (mkPt t)
                let q₂ := sp.toLocal iTop (mkPt (t + 1))
                have hLtPts : omegaPlusOneWO.lt (sp.fromLocal iTop q₁).1 (sp.fromLocal iTop q₂).1 := by
                  rw [sp.local_left_inv iTop (mkPt t), sp.local_left_inv iTop (mkPt (t + 1))]
                  exact Nat.lt_succ_self (L + t)
                have hQlt : omegaPlusOneWO.lt q₁.1 q₂.1 := (sp.local_lt_iff iTop q₁ q₂).mp hLtPts
                show (extractBelowSomeB hLenVal q₁).1 < (extractBelowSomeB hLenVal q₂).1
                revert hQlt
                cases q₁ with
                | mk r₁ hr₁ =>
                  cases r₁ with
                  | none =>
                    rw [hLenVal] at hr₁
                    exact False.elim hr₁
                  | some _ =>
                    cases q₂ with
                    | mk r₂ hr₂ =>
                      cases r₂ with
                      | none =>
                        rw [hLenVal] at hr₂
                        exact False.elim hr₂
                      | some _ =>
                        intro hQ
                        exact hQ
              have hrkGeId : ∀ t : Nat, t ≤ rkNat t := by
                intro t
                induction t with
                | zero => exact Nat.zero_le _
                | succ s ih => exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt ih (hrkStrict s))
              exact Nat.lt_irrefl B (Nat.lt_of_le_of_lt (hrkGeId B) (hrkLtB B))
  let stepOmega : HistoryRule omegaPlusOneWO.lt none Nat :=
    { step := fun x hist y => ∀ z : Seg omegaPlusOneWO.lt x.1, hist z < y
      ext := fun _ h₁ h₂ y hEq hStep z => by rw [← hEq z]; exact hStep z }
  have hStepTot : RuleTotalOnLegal omegaPlusOneWO stepOmega := by
    intro x hist _
    cases hx : x.1 with
    | none =>
      have hBad := x.2
      rw [hx] at hBad
      exact False.elim hBad
    | some n =>
      let fFin : Fin n → Nat := fun j => hist ⟨some j.1, by rw [hx]; exact j.2⟩
      refine ⟨finPrefixUpperBound fFin n + 1, ?_⟩
      intro z
      have hz : omegaPlusOneWO.lt z.1 (some n) := hx ▸ z.2
      cases hzv : z.1 with
      | none =>
        rw [hzv] at hz
        exact False.elim hz
      | some m =>
        rw [hzv] at hz
        have hSub : z = ⟨some m, by rw [hx]; exact hz⟩ := Subtype.ext hzv
        rw [hSub]
        exact Nat.lt_trans (finPrefixUpperBound_gt fFin n (Nat.le_refl n) m hz) (Nat.lt_succ_self _)
  have hNoFinSupp : ¬ ∃ f : Seg omegaPlusOneWO.lt none → Nat,
      (∃ N : Nat, ∀ k : Nat, N ≤ k → f ⟨some k, True.intro⟩ = f ⟨some N, True.intro⟩) ∧
      SeqLegal omegaPlusOneWO stepOmega f := by
    intro hEx
    refine Exists.elim hEx ?_
    intro f hf
    refine Exists.elim hf.1 ?_
    intro N hConst
    have hLegAtN1 := hf.2 ⟨some (N + 1), True.intro⟩ ⟨some N, Nat.lt_succ_self N⟩
    dsimp [restrictSegLt] at hLegAtN1
    rw [hConst (N + 1) (Nat.le_succ N)] at hLegAtN1
    exact Nat.lt_irrefl _ hLegAtN1
  exact ⟨hDCLtOmega, hNoSplit, hStepTot, hNoFinSupp⟩

/-- 4-element prefix poset `Pref4` and 4-element tail type `Tail4` for Negative Control 4. -/
inductive Pref4 where
  | top | s1 | s2 | bot
  deriving DecidableEq

inductive Tail4 where
  | pT | uT | tT | empT
  deriving DecidableEq

def pref4LeBool (a b : Pref4) : Bool :=
  (a == b) || (b == Pref4.top) || (a == Pref4.bot)

def tail4AllowedBool (s : Pref4) (a b : Tail4) : Bool :=
  (a == b) ||
  (b == Tail4.empT) ||
  ((a == Tail4.pT) && (b == Tail4.uT) && ((s == Pref4.s1) || (s == Pref4.bot))) ||
  ((a == Tail4.uT) && (b == Tail4.tT) && ((s == Pref4.s2) || (s == Pref4.bot))) ||
  ((a == Tail4.pT) && (b == Tail4.tT) && (s == Pref4.bot))

abbrev pref4Preorder : ForcingPreorder Pref4 where
  le := fun a b => pref4LeBool a b = true
  le_refl := fun a => by cases a <;> rfl
  le_trans := fun {a b c} hab hbc => by
    cases a <;> cases b <;> cases c <;> (revert hab hbc; decide)

abbrev eta4Preorder : ForcingPreorder (Pref4 × Tail4) where
  le := fun x y => pref4LeBool x.1 y.1 = true ∧ tail4AllowedBool x.1 x.2 y.2 = true
  le_refl := fun x => by cases x with | mk s t => cases s <;> cases t <;> decide
  le_trans := fun {x y z} hxy hyz => by
    cases x with | mk sx tx =>
    cases y with | mk sy ty =>
    cases z with | mk sz tz =>
    cases sx <;> cases sy <;> cases sz <;>
    cases tx <;> cases ty <;> cases tz <;>
    (revert hxy hyz; decide)

abbrev nc4SpliceFrame : TwoStepSpliceFrame Pref4 Tail4 (Pref4 × Tail4) where
  fpAlpha := pref4Preorder
  fpEta := eta4Preorder
  splice := fun s p => (s, p)
  emptyTail := Tail4.empT
  prefixOf := Prod.fst
  tailOf := Prod.snd
  decomp_eq := fun u => by cases u; rfl
  prefixOf_splice := fun _ _ => rfl
  prefixOf_mono := fun h => h.1
  splice_le_empty := fun s p => by cases s <;> cases p <;> decide
  prefix_mono := fun {s' s} p hs => by
    cases s' <;> cases s <;> cases p <;> (revert hs; decide)
  replace_prefix_cmp := fun {s' s p t} hs hCmp => by
    cases s' <;> cases s <;> cases p <;> cases t <;> (revert hs hCmp; decide)
  selfPrefix_le_of_le := fun {u v} huv => by
    cases u with | mk su tu =>
    cases v with | mk sv tv =>
    cases su <;> cases sv <;> cases tu <;> cases tv <;> (revert huv; decide)
  common_prefix_tail_lower := fun {w s p} hPre {s₀} hTail => by
    cases w with | mk sw tw =>
    cases s <;> cases s₀ <;> cases sw <;> cases p <;> cases tw <;> (revert hPre hTail; decide)

/-- **Negative Control 4 (`neg_ctrl_tailLe_not_trans_without_directedness`)**:
    In a valid `TwoStepSpliceFrame`, if `H = {top, s1, s2}` is nonempty and upward-closed but
    NOT downward-directed (`bot ∉ H`), then `pT ≤_H uT` (via `s1`) and `uT ≤_H tT` (via `s2`),
    YET `¬ (pT ≤_H tT)` (`[]` zero axioms). -/
theorem neg_ctrl_tailLe_not_trans_without_directedness :
    let H : Pref4 → Prop := fun s => s = Pref4.top ∨ s = Pref4.s1 ∨ s = Pref4.s2
    (∃ s : Pref4, H s) ∧
    (∀ {s s' : Pref4}, H s → nc4SpliceFrame.fpAlpha.le s s' → H s') ∧
    tailLe nc4SpliceFrame H Tail4.pT Tail4.uT ∧
    tailLe nc4SpliceFrame H Tail4.uT Tail4.tT ∧
    (¬ tailLe nc4SpliceFrame H Tail4.pT Tail4.tT) := by
  let H : Pref4 → Prop := fun s => s = Pref4.top ∨ s = Pref4.s1 ∨ s = Pref4.s2
  refine ⟨⟨Pref4.top, Or.inl rfl⟩, ?_, ?_, ?_, ?_⟩
  · intro s s' hs hle
    cases s <;> cases s' <;> (revert hs hle; decide)
  · exact ⟨Pref4.s1, Or.inr (Or.inl rfl), by decide⟩
  · exact ⟨Pref4.s2, Or.inr (Or.inr rfl), by decide⟩
  · intro hBad
    refine Exists.elim hBad ?_
    intro s hs
    cases s <;> (revert hs; decide)

/-- 3-valued coordinate poset `{emp, v0, v1}` (`v0, v1 ≤ emp` incompatible) for Negative Control 5. -/
inductive ThreeVal where
  | emp | v0 | v1
  deriving DecidableEq

def threeValLeBool (a b : ThreeVal) : Bool :=
  (a == b) || (b == ThreeVal.emp)

abbrev threeValPairPreorder : ForcingPreorder (ThreeVal × ThreeVal) where
  le := fun x y => threeValLeBool x.1 y.1 = true ∧ threeValLeBool x.2 y.2 = true
  le_refl := fun x => by cases x with | mk a b => cases a <;> cases b <;> decide
  le_trans := fun {x y z} hxy hyz => by
    cases x with | mk ax bx =>
    cases y with | mk ay by_ =>
    cases z with | mk az bz =>
    cases ax <;> cases ay <;> cases az <;>
    cases bx <;> cases by_ <;> cases bz <;>
    (revert hxy hyz; decide)

abbrev threeValSinglePreorder : ForcingPreorder ThreeVal where
  le := fun a b => threeValLeBool a b = true
  le_refl := fun a => by cases a <;> decide
  le_trans := fun {a b c} hab hbc => by
    cases a <;> cases b <;> cases c <;> (revert hab hbc; decide)

/-- **Negative Control 5 (`neg_ctrl_projection_filter_fallacy`)**:
    Formal counterexample to naive projection-to-filter inference (`lt-n-huge-en.tex`, lines 3262–3263):
    On `Q₂ = ThreeVal × ThreeVal` with `PosetFilter` `G₂ = {(emp, emp), (v0, emp), (emp, v0), (v0, v0)}`
    and its exact stage-0 / stage-1 projection filters `G₀` and `G₁ = {emp, v0}`, the condition
    `qBad = (v0, v1) ∈ Q₂` has every proper prefix projection in the corresponding filter
    (`qBad|_0 ∈ G₀` and `qBad|_1 = v0 ∈ G₁`), YET `qBad ∉ G₂` (`[]` zero axioms)! -/
theorem neg_ctrl_projection_filter_fallacy :
    let G₂ : ThreeVal × ThreeVal → Prop :=
      fun p => (p.1 = ThreeVal.emp ∨ p.1 = ThreeVal.v0) ∧
               (p.2 = ThreeVal.emp ∨ p.2 = ThreeVal.v0)
    let G₁ : ThreeVal → Prop := fun a => ∃ p : ThreeVal × ThreeVal, G₂ p ∧ p.1 = a
    let G₀ : Unit → Prop := fun _ => ∃ p : ThreeVal × ThreeVal, G₂ p
    let qBad : ThreeVal × ThreeVal := (ThreeVal.v0, ThreeVal.v1)
    PosetFilter threeValPairPreorder G₂ ∧
    PosetFilter threeValSinglePreorder G₁ ∧
    G₀ () ∧
    G₁ qBad.1 ∧
    (¬ G₂ qBad) := by
  let G₂ : ThreeVal × ThreeVal → Prop :=
    fun p => (p.1 = ThreeVal.emp ∨ p.1 = ThreeVal.v0) ∧
             (p.2 = ThreeVal.emp ∨ p.2 = ThreeVal.v0)
  let G₁ : ThreeVal → Prop := fun a => ∃ p : ThreeVal × ThreeVal, G₂ p ∧ p.1 = a
  let G₀ : Unit → Prop := fun _ => ∃ p : ThreeVal × ThreeVal, G₂ p
  let qBad : ThreeVal × ThreeVal := (ThreeVal.v0, ThreeVal.v1)
  have hG₂Filter : PosetFilter threeValPairPreorder G₂ :=
    { nonempty := ⟨(ThreeVal.v0, ThreeVal.v0), Or.inr rfl, Or.inr rfl⟩
      upward := fun {s s'} hs hle => by
        cases s with | mk s₁ s₂ =>
        cases s' with | mk t₁ t₂ =>
        cases s₁ <;> cases s₂ <;> cases t₁ <;> cases t₂ <;> (revert hs hle; decide)
      directed := fun {p₁ p₂} h₁ h₂ =>
        ⟨(ThreeVal.v0, ThreeVal.v0), ⟨Or.inr rfl, Or.inr rfl⟩,
         by
           cases p₁ with | mk a₁ b₁ =>
           cases a₁ <;> cases b₁ <;> (revert h₁; decide),
         by
           cases p₂ with | mk a₂ b₂ =>
           cases a₂ <;> cases b₂ <;> (revert h₂; decide)⟩ }
  have hG₁Filter : PosetFilter threeValSinglePreorder G₁ :=
    { nonempty := ⟨ThreeVal.v0, (ThreeVal.v0, ThreeVal.v0), ⟨Or.inr rfl, Or.inr rfl⟩, rfl⟩
      upward := fun {a b} ha hle => by
        refine Exists.elim ha ?_
        intro p hp
        have hp1 : a = ThreeVal.emp ∨ a = ThreeVal.v0 := hp.2 ▸ hp.1.1
        have hbOk : b = ThreeVal.emp ∨ b = ThreeVal.v0 := by
          cases a <;> cases b <;> (revert hp1 hle; decide)
        exact ⟨(b, ThreeVal.v0), ⟨hbOk, Or.inr rfl⟩, rfl⟩
      directed := fun {a₁ a₂} h₁ h₂ => by
        refine Exists.elim h₁ ?_
        intro p₁ hp₁
        refine Exists.elim h₂ ?_
        intro p₂ hp₂
        have ha₁ : a₁ = ThreeVal.emp ∨ a₁ = ThreeVal.v0 := hp₁.2 ▸ hp₁.1.1
        have ha₂ : a₂ = ThreeVal.emp ∨ a₂ = ThreeVal.v0 := hp₂.2 ▸ hp₂.1.1
        refine ⟨ThreeVal.v0, ⟨(ThreeVal.v0, ThreeVal.v0), ⟨Or.inr rfl, Or.inr rfl⟩, rfl⟩, ?_, ?_⟩
        · cases a₁ <;> (revert ha₁; decide)
        · cases a₂ <;> (revert ha₂; decide) }
  have hInG₀ : G₀ () := ⟨(ThreeVal.v0, ThreeVal.v0), Or.inr rfl, Or.inr rfl⟩
  have hInG₁ : G₁ qBad.1 := ⟨(ThreeVal.v0, ThreeVal.v0), ⟨Or.inr rfl, Or.inr rfl⟩, rfl⟩
  have hNotInG₂ : ¬ G₂ qBad := by
    intro hBad
    cases hBad.2 with
    | inl h => cases h
    | inr h => cases h
  exact ⟨hG₂Filter, hG₁Filter, hInG₀, hInG₁, hNotInG₂⟩

/-- **Negative Control 6 (`neg_ctrl_order_drop_necessary_incompleteness`)**:
    Formal metatheoretic impossibility of eliminating the `+1` order drop
    `E(m+1, κ) → Force(V_δ ⊨ ZFC + E(m, κ))` in `Theorem 16.3` (`lt-n-huge-en.tex`, lines 3511–3515)
    via Gödel's Second Incompleteness Theorem (`[]` zero axioms). -/
theorem neg_ctrl_order_drop_necessary_incompleteness {Theory Stmt : Type}
    (Con : Theory → Prop)
    (Prov : Theory → Stmt → Prop)
    (ConStmt : Theory → Stmt)
    (SameOrderForcedRankModel : Theory → Stmt)
    (hGodelSecond : ∀ T : Theory, Con T → ¬ Prov T (ConStmt T))
    (hRankModelYieldsCon : ∀ T : Theory,
      Prov T (SameOrderForcedRankModel T) → Prov T (ConStmt T)) :
    ∀ T : Theory, Con T → ¬ Prov T (SameOrderForcedRankModel T) := by
  intro T hCon hProvSame
  exact hGodelSecond T hCon (hRankModelYieldsCon T hProvSame)

/-- **Negative Control 7 (`neg_ctrl_cannot_apply_j_to_Q_Lambda`)**:
    Formal rank-domain obstruction (`lt-n-huge-en.tex`, lines 3392–3393:
    "We do not use `j(Q_Λ)`, since the entire forcing need not belong to the domain rank"):
    when `dom(j) = V_Λ` requires `rank < Λ` and `rank(Q_Λ)` strictly exceeds every stage `ξ < Λ`,
    `Q_Λ ∉ dom(j)` (`[]` zero axioms). -/
theorem neg_ctrl_cannot_apply_j_to_Q_Lambda {Ord SetObj : Type}
    (wo : StrictWellOrder Ord) (Λ : Ord)
    (rankOf : SetObj → Ord)
    (inDomJ : SetObj → Prop)
    (hDomJ : ∀ x : SetObj, inDomJ x ↔ wo.lt (rankOf x) Λ)
    (QLambda : SetObj) :
    (∀ ξ : Ord, wo.lt ξ Λ → wo.lt ξ (rankOf QLambda)) → ¬ inDomJ QLambda := by
  intro hAboveAll hInDom
  have hRkLt : wo.lt (rankOf QLambda) Λ := (hDomJ QLambda).mp hInDom
  exact wo.isIrrefl (rankOf QLambda) (hAboveAll (rankOf QLambda) hRkLt)

end LaverChoicelessForcing
