/-
  LaverScalingEngine/Section5Trials.lean
  Zero-Mathlib (`Init`-only) formalization of Sections 5.1 and 5.2
  of `lt-n-huge-en.tex` (`source-en/trials.tex` lines 29–131):
  - `Column s H`, action `Column.act`, truncation `T^-` (`Column.trunc`), `IsBaseColumn`
  - `EdgeWitnessAt`, `IsEdge` (`S → T`), `edge_transport`, `edge_trans`, `edge_trunc`
  - Available columns (`IsAvailable`), active row set `ℳ` (`InActSet`), closure under `⊳` and
    composition, pointwise fixation of `B`, automatic membership of edge witnesses between
    available columns
  - Positive cells (`PosCell`), full cell order with bottom (`Cell`, `CellLt`, `CellLe`),
    eligibility `E_c(T)` (`CellEligible`), transport by `J`, propagation along an edge
    (`cellEligible_of_edge`), and two-edge common eligible strict upper cell (`two_edge_upper_cell`)
  - Constructive zero-`Classical.choice` short-chain threshold `e(n)` (`eVal`) via Horner base-`s`
    enumeration, initial-segment & `n ≤ e(n)` properties, `Lemma 5.2` (`lemma_5_2_short_edge`),
    and `Definition 5.3` (`Trial` & `Trial.Admits`).
-/

import LaverScalingEngine.Section3Tables

namespace LaverScalingEngine

/-! ### 1. Columns and Base Columns (§5.1) -/

/-- A column of height `H` in `A_s` is a strictly increasing `(H + 1)`-tuple `(S_0, ..., S_H)`
    from `[0, s)`, padded with `0` for indices `> H` for canonical extensionality. -/
structure Column (s H : Nat) where
  coord : Nat → Nat
  strictMono : ∀ i j, i < j → j ≤ H → coord i < coord j
  lt_s : ∀ i, i ≤ H → coord i < s
  pad : ∀ i, H < i → coord i = 0

theorem Column.ext {s H : Nat} {S T : Column s H}
    (h : ∀ i, i ≤ H → S.coord i = T.coord i) : S = T := by
  cases S with
  | mk sc sm sl sp =>
    cases T with
    | mk tc tm tl tp =>
      have hfn : sc = tc := by
        funext i
        rcases Nat.lt_or_ge H i with hgt | hle
        · rw [sp i hgt, tp i hgt]
        · exact h i hle
      subst hfn
      rfl

/-- Smart constructor building a `Column s H` from any function defined on `0 .. H`. -/
def Column.ofFn (s H : Nat) (f : Nat → Nat)
    (hmono : ∀ i j, i < j → j ≤ H → f i < f j)
    (hlt : ∀ i, i ≤ H → f i < s) : Column s H where
  coord := fun i => if i ≤ H then f i else 0
  strictMono := fun i j hij hj => by
    have hi : i ≤ H := by omega
    simp only [hi, hj, ↓reduceIte]
    exact hmono i j hij hj
  lt_s := fun i hi => by
    simp only [hi, ↓reduceIte]
    exact hlt i hi
  pad := fun i hi => by
    have hnot : ¬ (i ≤ H) := by omega
    simp only [hnot, ↓reduceIte]

theorem Column.ofFn_coord {s H : Nat} (f : Nat → Nat)
    (hmono : ∀ i j, i < j → j ≤ H → f i < f j)
    (hlt : ∀ i, i ≤ H → f i < s) {i : Nat} (hi : i ≤ H) :
    (Column.ofFn s H f hmono hlt).coord i = f i := by
  simp only [Column.ofFn, hi, ↓reduceIte]

theorem Column.pos_s {s H : Nat} (S : Column s H) : 1 ≤ s := by
  have := S.lt_s 0 (Nat.zero_le H)
  omega

theorem Column.mono {s H : Nat} (S : Column s H) {i j : Nat}
    (hij : i ≤ j) (hj : j ≤ H) : S.coord i ≤ S.coord j := by
  rcases Nat.eq_or_lt_of_le hij with rfl | hlt
  · exact Nat.le_refl _
  · exact Nat.le_of_lt (S.strictMono i j hlt hj)

theorem Column.le_coord_self {s H : Nat} (S : Column s H) {i : Nat} (hi : i ≤ H) :
    i ≤ S.coord i := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    have h1 := ih (by omega)
    have h2 := S.strictMono i (i + 1) (Nat.lt_succ_self i) hi
    omega

/-- Action `J_a S` of row `a` on a column `S` when `J_a(S_H) < s` (`trials.tex` lines 44, 64–65). -/
def Column.act {s H : Nat} (S : Column s H) (a : Nat)
    (hunsat : J s a (S.coord H) < s) : Column s H :=
  Column.ofFn s H (fun i => J s a (S.coord i))
    (fun i j hij hj => by
      have hlt : S.coord i < S.coord j := S.strictMono i j hij hj
      have hle_H : S.coord i ≤ S.coord H := S.mono (Nat.le_of_lt (Nat.lt_of_lt_of_le hij hj)) (Nat.le_refl H)
      have hi_unsat : J s a (S.coord i) < s :=
        Nat.lt_of_le_of_lt (J_mono s a hle_H) hunsat
      exact J_strictMono hlt hi_unsat)
    (fun i hi => by
      have hle_H : S.coord i ≤ S.coord H := S.mono hi (Nat.le_refl H)
      exact Nat.lt_of_le_of_lt (J_mono s a hle_H) hunsat)

theorem Column.act_coord {s H : Nat} (S : Column s H) (a : Nat)
    (hunsat : J s a (S.coord H) < s) {i : Nat} (hi : i ≤ H) :
    (S.act a hunsat).coord i = J s a (S.coord i) :=
  Column.ofFn_coord _ _ _ hi

/-- Truncated column `T^-` obtained by deleting the last entry `T_H` (`trials.tex` line 94). -/
def Column.trunc {s H : Nat} (_hH : 1 ≤ H) (T : Column s H) : Column s (H - 1) :=
  Column.ofFn s (H - 1) T.coord
    (fun i j hij hj => T.strictMono i j hij (by omega))
    (fun i hi => T.lt_s i (by omega))

theorem Column.trunc_coord {s H : Nat} (hH : 1 ≤ H) (T : Column s H)
    {i : Nat} (hi : i ≤ H - 1) :
    (T.trunc hH).coord i = T.coord i :=
  Column.ofFn_coord _ _ _ hi

/-- Base column specification (`trials.tex` lines 32–34): `H ≥ 6`, `B_H < s` (encoded in `Column s H`),
    and `B = (B_0, ..., B_H)` is the first `H + 1` points of the orbit of the critical point
    of a nonidentity row `a₀` (`crit s a₀ < s`). -/
def IsBaseColumn {s H : Nat} (B : Column s H) : Prop :=
  6 ≤ H ∧
  ∃ a₀ : Nat, a₀ < 2 ^ s ∧ crit s a₀ < s ∧
    B.coord 0 = crit s a₀ ∧
    ∀ i, i < H → B.coord (i + 1) = J s a₀ (B.coord i)

/-! ### 2. Edges `S → T`, Transport, Composition, and Truncation (§5.1) -/

/-- Position-`r` edge witness predicate (3.1 / 5.1) (`trials.tex` eq. (5.1)):
    `Q < 2^s`, `Fix(Q, S_0)`, `Q S_i = T_i` for `0 ≤ i < r`, and `Q T_{r-1} ≤ T_r`. -/
def EdgeWitnessAt {s H : Nat} (S T : Column s H) (r Q : Nat) : Prop :=
  Q < 2 ^ s ∧
  Fix s Q (S.coord 0) ∧
  (∀ i, i < r → J s Q (S.coord i) = T.coord i) ∧
  J s Q (T.coord (r - 1)) ≤ T.coord r

/-- Edge relation `S → T` between height-`H` columns in `A_s` (`trials.tex` lines 34–38). -/
def IsEdge {s H : Nat} (S T : Column s H) : Prop :=
  S.coord H < T.coord 0 ∧
  ∀ r, 1 ≤ r → r ≤ H → ∃ Q, EdgeWitnessAt S T r Q

theorem edgeWitnessAt_mod {s H : Nat} {S T : Column s H} {r Q : Nat}
    (hFix : Fix s Q (S.coord 0))
    (hMap : ∀ i, i < r → J s Q (S.coord i) = T.coord i)
    (hStep : J s Q (T.coord (r - 1)) ≤ T.coord r) :
    EdgeWitnessAt S T r (Q % 2 ^ s) := by
  refine ⟨Nat.mod_lt Q (pow2_pos s), ?_, ?_, ?_⟩
  · intro t ht
    rw [J_mod_left]
    exact hFix t ht
  · intro i hir
    rw [J_mod_left]
    exact hMap i hir
  · rw [J_mod_left]
    exact hStep

/-- Transporting an edge `S → T` by `J_a` when `J_a(T_H) < s` gives `J_a S → J_a T`
    with witnesses `J_a ⊳ Q` (`trials.tex` lines 44–46). -/
theorem edge_transport {s H : Nat} {S T : Column s H} (a : Nat)
    (hST : IsEdge S T)
    (hT_unsat : J s a (T.coord H) < s) :
    have hS_unsat : J s a (S.coord H) < s := by
      have hle : S.coord H ≤ T.coord H :=
        Nat.le_trans (Nat.le_of_lt hST.1) (T.mono (Nat.zero_le H) (Nat.le_refl H))
      exact Nat.lt_of_le_of_lt (J_mono s a hle) hT_unsat
    IsEdge (S.act a hS_unsat) (T.act a hT_unsat) := by
  intro hS_unsat
  refine ⟨?_, ?_⟩
  · rw [S.act_coord a hS_unsat (Nat.le_refl H), T.act_coord a hT_unsat (Nat.zero_le H)]
    exact J_strictMono hST.1 hS_unsat
  · intro r hr1 hrH
    rcases hST.2 r hr1 hrH with ⟨Q, _, hFix, hMap, hStep⟩
    refine ⟨rowApp s a Q, rowApp_lt s a Q, ?_, ?_, ?_⟩
    · rw [S.act_coord a hS_unsat (Nat.zero_le H)]
      exact fix_rowApp hFix
    · intro i hir
      have hiH : i ≤ H := by omega
      rw [S.act_coord a hS_unsat hiH, T.act_coord a hT_unsat hiH,
        J_rowApp_apply, hMap i hir]
    · have hr1H : r - 1 ≤ H := by omega
      rw [T.act_coord a hT_unsat hr1H, T.act_coord a hT_unsat hrH, J_rowApp_apply]
      exact J_mono s a hStep

/-- Transitivity / composition of edges: `S → T` and `T → V` imply `S → V`
    (`trials.tex` lines 46–54). -/
theorem edge_trans {s H : Nat} {S T V : Column s H}
    (hST : IsEdge S T) (hTV : IsEdge T V) : IsEdge S V := by
  refine ⟨?_, ?_⟩
  · have h1 : S.coord H < T.coord 0 := hST.1
    have h2 : T.coord 0 ≤ T.coord H := T.mono (Nat.zero_le H) (Nat.le_refl H)
    have h3 : T.coord H < V.coord 0 := hTV.1
    omega
  · intro r hr1 hrH
    rcases hST.2 r hr1 hrH with ⟨Q, _, hFixQ, hMapQ, hStepQ⟩
    rcases hTV.2 r hr1 hrH with ⟨D, _, hFixD, hMapD, hStepD⟩
    -- `D` fixes `S` pointwise since `S_i ≤ S_H < T_0`
    have hD_fixS : ∀ i, i ≤ H → J s D (S.coord i) = S.coord i := by
      intro i hiH
      have hlt : S.coord i < T.coord 0 :=
        Nat.lt_of_le_of_lt (S.mono hiH (Nat.le_refl H)) hST.1
      exact hFixD (S.coord i) hlt
    refine ⟨rowApp s D Q, rowApp_lt s D Q, ?_, ?_, ?_⟩
    · have h0 := hD_fixS 0 (Nat.zero_le H)
      have hfix' := fix_rowApp (a := D) hFixQ
      rw [h0] at hfix'
      exact hfix'
    · intro i hir
      have hiH : i ≤ H := by omega
      rw [← hD_fixS i hiH, J_rowApp_apply, hMapQ i hir, hMapD i hir]
    · -- `(D ⊳ Q) V_{r-1} = D Q T_{r-1} ≤ D T_r < D V_{r-1} ≤ V_r`
      have hVr1 : V.coord (r - 1) = J s D (T.coord (r - 1)) :=
        (hMapD (r - 1) (by omega)).symm
      rw [hVr1, J_rowApp_apply]
      have hle1 : J s D (J s Q (T.coord (r - 1))) ≤ J s D (T.coord r) :=
        J_mono s D hStepQ
      have hTr_lt_Vr1 : T.coord r < V.coord (r - 1) := by
        have h1 : T.coord r ≤ T.coord H := T.mono hrH (Nat.le_refl H)
        have h2 : T.coord H < V.coord 0 := hTV.1
        have h3 : V.coord 0 ≤ V.coord (r - 1) := V.mono (Nat.zero_le _) (by omega)
        omega
      have hDVr1_lt_s : J s D (V.coord (r - 1)) < s :=
        Nat.lt_of_le_of_lt hStepD (V.lt_s r hrH)
      have hDTr_lt_s : J s D (T.coord r) < s :=
        Nat.lt_of_le_of_lt (J_mono s D (Nat.le_of_lt hTr_lt_Vr1)) hDVr1_lt_s
      have hlt2 : J s D (T.coord r) < J s D (V.coord (r - 1)) :=
        J_strictMono hTr_lt_Vr1 hDTr_lt_s
      omega

/-- Deleting the top coordinate preserves edges: `S → T` implies `S^- → T^-` (`trials.tex` line 116). -/
theorem edge_trunc {s H : Nat} (hH : 1 ≤ H) {S T : Column s H}
    (hST : IsEdge S T) : IsEdge (S.trunc hH) (T.trunc hH) := by
  refine ⟨?_, ?_⟩
  · rw [S.trunc_coord hH (Nat.le_refl (H - 1)), T.trunc_coord hH (Nat.zero_le (H - 1))]
    exact Nat.lt_trans (S.strictMono (H - 1) H (by omega) (Nat.le_refl H)) hST.1
  · intro r hr1 hrH1
    rcases hST.2 r hr1 (by omega) with ⟨Q, hQ_lt, hFixQ, hMapQ, hStepQ⟩
    refine ⟨Q, hQ_lt, ?_, ?_, ?_⟩
    · rw [S.trunc_coord hH (Nat.zero_le (H - 1))]
      exact hFixQ
    · intro i hir
      rw [S.trunc_coord hH (by omega), T.trunc_coord hH (by omega)]
      exact hMapQ i hir
    · rw [T.trunc_coord hH (by omega), T.trunc_coord hH hrH1]
      exact hStepQ

/-! ### 3. Available Columns and the Active Set `ℳ` (`trials.tex` lines 56–65) -/

/-- A column `T` is available over base `B` if `B → T`. -/
def IsAvailable {s H : Nat} (B T : Column s H) : Prop :=
  IsEdge B T

/-- Active row set `ℳ = {J_a : a < 2^s ∧ Fix(J_a, B_H + 1)}` (`trials.tex` eq. (5.2)). -/
def InActSet {s H : Nat} (B : Column s H) (a : Nat) : Prop :=
  a < 2 ^ s ∧ Fix s a (B.coord H + 1)

theorem inActSet_zero {s H : Nat} (B : Column s H) : InActSet B 0 := by
  refine ⟨pow2_pos s, ?_⟩
  intro t ht
  have hBH_lt : B.coord H < s := B.lt_s H (Nat.le_refl H)
  exact J_zero_row_of_le (by omega)

theorem inActSet_rowApp {s H : Nat} {B : Column s H} {a b : Nat}
    (_ha : InActSet B a) (hb : InActSet B b) :
    InActSet B (rowApp s a b) := by
  refine ⟨rowApp_lt s a b, ?_⟩
  have hfix := fix_rowApp (a := a) hb.2
  have hBH1_le : B.coord H + 1 ≤ s := B.lt_s H (Nat.le_refl H)
  have hle : B.coord H + 1 ≤ J s a (B.coord H + 1) := le_J a hBH1_le
  intro t ht
  exact hfix t (Nat.lt_of_lt_of_le ht hle)

theorem inActSet_rowComp {s H : Nat} {B : Column s H} {a b : Nat}
    (ha : InActSet B a) (hb : InActSet B b) :
    InActSet B (rowComp s a b) := by
  refine ⟨rowComp_lt s a b, ?_⟩
  intro t ht
  rw [J_rowComp, hb.2 t ht, ha.2 t ht]

theorem inActSet_fixes_base {s H : Nat} {B : Column s H} {a : Nat}
    (ha : InActSet B a) : ∀ i, i ≤ H → J s a (B.coord i) = B.coord i := by
  intro i hi
  have hle : B.coord i < B.coord H + 1 := by
    have := B.mono hi (Nat.le_refl H)
    omega
  exact ha.2 (B.coord i) hle

theorem available_edge_witness_inActSet {s H : Nat} {B S T : Column s H}
    (hS : IsAvailable B S) {r Q : Nat} (hW : EdgeWitnessAt S T r Q) :
    InActSet B Q := by
  refine ⟨hW.1, ?_⟩
  intro t ht
  have hlt : t < S.coord 0 := by
    have := hS.1
    omega
  exact hW.2.1 t hlt

/-! ### 4. Cells, Order, Row Action, and Eligibility `E_c(T)` (§5.2) -/

/-- A positive cell over base `B` (`trials.tex` line 72): `c = (p_c, A^c)` where `A^c` has
    6 strictly increasing coordinates `(A^c_0, ..., A^c_5)` in `[0, s)` and `B_H < p_c < A^c_0`. -/
structure PosCell {s H : Nat} (B : Column s H) where
  p : Nat
  A : Column s 5
  above_base : B.coord H < p
  p_lt_a : p < A.coord 0

/-- A positive cell `c` is present at time `t` if `A^c_5 < t` (`trials.tex` line 72). -/
def PosCell.PresentAt {s H : Nat} {B : Column s H} (c : PosCell B) (t : Nat) : Prop :=
  c.A.coord 5 < t

/-- Strict order on positive cells (`trials.tex` line 75): `b < c ↔ A^b_5 < p_c`. -/
def PosCellLt {s H : Nat} {B : Column s H} (b c : PosCell B) : Prop :=
  b.A.coord 5 < c.p

theorem PosCell.ext {s H : Nat} {B : Column s H} {b c : PosCell B}
    (hp : b.p = c.p) (hA : b.A = c.A) : b = c := by
  cases b
  cases c
  simp only at hp hA
  subst hp; subst hA
  rfl

/-- Action of a row `J_a ∈ ℳ` (or any row with `B_H < J_a(p_c)` and `J_a(A^c_5) < s`) on a positive cell. -/
def PosCell.act {s H : Nat} {B : Column s H} (c : PosCell B) (a : Nat)
    (hunsat : J s a (c.A.coord 5) < s) : PosCell B where
  p := J s a c.p
  A := c.A.act a hunsat
  above_base := by
    have hp_lt_s : c.p < s :=
      Nat.lt_trans c.p_lt_a (c.A.lt_s 0 (by decide))
    have h1 : B.coord H < c.p := c.above_base
    have h2 : c.p ≤ J s a c.p := le_J a (Nat.le_of_lt hp_lt_s)
    omega
  p_lt_a := by
    rw [c.A.act_coord a hunsat (by decide)]
    have hp_le_A5 : c.p ≤ c.A.coord 5 :=
      Nat.le_trans (Nat.le_of_lt c.p_lt_a) (c.A.mono (by decide) (Nat.le_refl 5))
    have hp_unsat : J s a c.p < s :=
      Nat.lt_of_le_of_lt (J_mono s a hp_le_A5) hunsat
    exact J_strictMono c.p_lt_a hp_unsat

/-- Full cell type including bottom cell `⊥` (`trials.tex` lines 69–75). -/
inductive Cell {s H : Nat} (B : Column s H) where
  | bot : Cell B
  | pos : PosCell B → Cell B

def CellLt {s H : Nat} {B : Column s H} : Cell B → Cell B → Prop
  | .bot, .bot => False
  | .bot, .pos _ => True
  | .pos _, .bot => False
  | .pos b, .pos c => PosCellLt b c

def CellLe {s H : Nat} {B : Column s H} (b c : Cell B) : Prop :=
  b = c ∨ CellLt b c

theorem cellLt_trans {s H : Nat} {B : Column s H} {x y z : Cell B}
    (hxy : CellLt x y) (hyz : CellLt y z) : CellLt x z := by
  cases x with
  | bot =>
    cases z with
    | bot => cases y <;> simp [CellLt] at hyz
    | pos _ => trivial
  | pos bx =>
    cases y with
    | bot => simp [CellLt] at hxy
    | pos by_ =>
      cases z with
      | bot => simp [CellLt] at hyz
      | pos bz =>
        change bx.A.coord 5 < bz.p
        have h1 : bx.A.coord 5 < by_.p := hxy
        have h2 : by_.p < by_.A.coord 0 := by_.p_lt_a
        have h3 : by_.A.coord 0 ≤ by_.A.coord 5 := by_.A.mono (by decide) (Nat.le_refl 5)
        have h4 : by_.A.coord 5 < bz.p := hyz
        omega

/-- Positive cell eligibility `E_c(T)` at a height-`H` column `T` (`H ≥ 6`, `trials.tex` eq. (5.3)). -/
def CellEligible {s H : Nat} (_hH6 : 6 ≤ H) (B : Column s H)
    (c : PosCell B) (T : Column s H) : Prop :=
  c.PresentAt (T.coord 0) ∧
  ∃ Q, InActSet B Q ∧
    Fix s Q (c.A.coord 0) ∧
    (∀ i, i ≤ 5 → J s Q (c.A.coord i) = T.coord i) ∧
    J s Q (T.coord 5) ≤ T.coord 6

/-- Eligibility extended to `Cell B` (bottom cell `⊥` is always eligible, `trials.tex` lines 77–78). -/
def FullCellEligible {s H : Nat} (hH6 : 6 ≤ H) (B : Column s H)
    (x : Cell B) (T : Column s H) : Prop :=
  match x with
  | .bot => True
  | .pos c => CellEligible hH6 B c T

/-- Acting by `J_a ∈ ℳ` transports `E_c(T)` to `E_{J_a c}(J_a T)` with witness `J_a ⊳ Q`
    (`trials.tex` lines 84–85). -/
theorem cellEligible_transport {s H : Nat} (hH6 : 6 ≤ H) {B T : Column s H}
    {c : PosCell B} {a : Nat}
    (ha : InActSet B a)
    (hElig : CellEligible hH6 B c T)
    (hT_unsat : J s a (T.coord H) < s) :
    have hc_unsat : J s a (c.A.coord 5) < s := by
      have hlt : c.A.coord 5 < T.coord H :=
        Nat.lt_of_lt_of_le hElig.1 (T.mono (Nat.zero_le H) (Nat.le_refl H))
      exact Nat.lt_of_le_of_lt (J_mono s a (Nat.le_of_lt hlt)) hT_unsat
    CellEligible hH6 B (c.act a hc_unsat) (T.act a hT_unsat) := by
  intro hc_unsat
  rcases hElig with ⟨hPres, Q, hQ_act, hFixQ, hMapQ, hStepQ⟩
  refine ⟨?_, rowApp s a Q, inActSet_rowApp ha hQ_act, ?_, ?_, ?_⟩
  · change (c.A.act a hc_unsat).coord 5 < (T.act a hT_unsat).coord 0
    rw [c.A.act_coord a hc_unsat (Nat.le_refl 5), T.act_coord a hT_unsat (Nat.zero_le H)]
    exact J_strictMono hPres hc_unsat
  · change Fix s (rowApp s a Q) ((c.A.act a hc_unsat).coord 0)
    rw [c.A.act_coord a hc_unsat (Nat.zero_le 5)]
    exact fix_rowApp hFixQ
  · intro i hi5
    change J s (rowApp s a Q) ((c.A.act a hc_unsat).coord i) = (T.act a hT_unsat).coord i
    rw [c.A.act_coord a hc_unsat hi5, T.act_coord a hT_unsat (by omega),
      J_rowApp_apply, hMapQ i hi5]
  · rw [T.act_coord a hT_unsat (by omega), T.act_coord a hT_unsat hH6, J_rowApp_apply]
    exact J_mono s a hStepQ

/-- Propagation of eligibility along an edge `U → T` (`growth.tex` lines 156–157):
    if `c` is eligible at `U` and `U → T`, then `c` is eligible at `T`. -/
theorem cellEligible_of_edge {s H : Nat} (hH6 : 6 ≤ H) {B U T : Column s H}
    {c : PosCell B}
    (hElig : CellEligible hH6 B c U)
    (hUT : IsEdge U T) :
    CellEligible hH6 B c T := by
  rcases hElig with ⟨hPres, Q, hQ_act, hFixQ, hMapQ, hStepQ⟩
  rcases hUT.2 6 (by decide) hH6 with ⟨W, hW_lt, hFixW, hMapW, hStepW⟩
  -- Since `B_H < p_c < A^c_0 ≤ A^c_5 < U_0` and `Fix(W, U_0)`, `W ∈ ℳ` and fixes `A^c` pointwise
  have hBH_lt_U0 : B.coord H < U.coord 0 := by
    have h1 := c.above_base
    have h2 := c.p_lt_a
    have h3 : c.A.coord 0 ≤ c.A.coord 5 := c.A.mono (Nat.zero_le 5) (Nat.le_refl 5)
    have h4 : c.A.coord 5 < U.coord 0 := hPres
    omega
  have hW_act : InActSet B W := by
    refine ⟨hW_lt, ?_⟩
    intro t ht
    exact hFixW t (by omega)
  have hW_fixA : ∀ i, i ≤ 5 → J s W (c.A.coord i) = c.A.coord i := by
    intro i hi5
    have hle : c.A.coord i ≤ c.A.coord 5 := c.A.mono hi5 (Nat.le_refl 5)
    exact hFixW (c.A.coord i) (Nat.lt_of_le_of_lt hle hPres)
  refine ⟨?_, rowApp s W Q, inActSet_rowApp hW_act hQ_act, ?_, ?_, ?_⟩
  · change c.A.coord 5 < T.coord 0
    have h1 : c.A.coord 5 < U.coord 0 := hPres
    have h2 : U.coord 0 ≤ U.coord H := U.mono (Nat.zero_le H) (Nat.le_refl H)
    have h3 : U.coord H < T.coord 0 := hUT.1
    omega
  · have h0 := hW_fixA 0 (Nat.zero_le 5)
    have hfix' := fix_rowApp (a := W) hFixQ
    rw [h0] at hfix'
    exact hfix'
  · intro i hi5
    rw [← hW_fixA i hi5, J_rowApp_apply, hMapQ i hi5, hMapW i (by omega)]
  · have hT5 : T.coord 5 = J s W (U.coord 5) := (hMapW 5 (by decide)).symm
    rw [hT5, J_rowApp_apply]
    have hle1 : J s W (J s Q (U.coord 5)) ≤ J s W (U.coord 6) := J_mono s W hStepQ
    have hU6_lt_T5 : U.coord 6 < T.coord 5 := by
      have h1 : U.coord 6 ≤ U.coord H := U.mono hH6 (Nat.le_refl H)
      have h2 : U.coord H < T.coord 0 := hUT.1
      have h3 : T.coord 0 ≤ T.coord 5 := T.mono (Nat.zero_le 5) (by omega)
      omega
    change J s W (T.coord 5) ≤ T.coord 6 at hStepW
    have hWT5_lt_s : J s W (T.coord 5) < s :=
      Nat.lt_of_le_of_lt hStepW (T.lt_s 6 hH6)
    have hWU6_lt_s : J s W (U.coord 6) < s :=
      Nat.lt_of_le_of_lt (J_mono s W (Nat.le_of_lt hU6_lt_T5)) hWT5_lt_s
    have hlt2 : J s W (U.coord 6) < J s W (T.coord 5) :=
      J_strictMono hU6_lt_T5 hWU6_lt_s
    omega

/-- Two-edge common eligible strict upper cell (`trials.tex` lines 89–92):
    if `O` is available (`B_H < O_0`) and `O → U → T` (`H ≥ 6`), then `c = (O_0, U_{≤5})`
    is eligible at `T` and strictly above every cell present at time `O_0`. -/
theorem two_edge_upper_cell {s H : Nat} (hH6 : 6 ≤ H) {B O U T : Column s H}
    (hO_avail : IsAvailable B O)
    (hOU : IsEdge O U) (hUT : IsEdge U T) :
    ∃ c : PosCell B,
      CellEligible hH6 B c T ∧
      ∀ b : PosCell B, b.PresentAt (O.coord 0) → PosCellLt b c := by
  let A_U : Column s 5 :=
    Column.ofFn s 5 U.coord
      (fun i j hij hj => U.strictMono i j hij (by omega))
      (fun i hi => U.lt_s i (by omega))
  have hO0_lt_U0 : O.coord 0 < A_U.coord 0 := by
    rw [Column.ofFn_coord _ _ _ (Nat.zero_le 5)]
    exact Nat.lt_of_le_of_lt (O.mono (Nat.zero_le H) (Nat.le_refl H)) hOU.1
  let c : PosCell B := {
    p := O.coord 0
    A := A_U
    above_base := hO_avail.1
    p_lt_a := hO0_lt_U0
  }
  refine ⟨c, ?_, ?_⟩
  · rcases hUT.2 6 (by decide) hH6 with ⟨Q, hQ_lt, hFixQ, hMapQ, hStepQ⟩
    have hU_avail : IsAvailable B U := edge_trans hO_avail hOU
    have hQ_act : InActSet B Q :=
      available_edge_witness_inActSet hU_avail ⟨hQ_lt, hFixQ, hMapQ, hStepQ⟩
    refine ⟨?_, Q, hQ_act, ?_, ?_, hStepQ⟩
    · change A_U.coord 5 < T.coord 0
      rw [Column.ofFn_coord _ _ _ (Nat.le_refl 5)]
      exact Nat.lt_of_le_of_lt (U.mono (by omega) (Nat.le_refl H)) hUT.1
    · change Fix s Q (A_U.coord 0)
      rw [Column.ofFn_coord _ _ _ (Nat.zero_le 5)]
      exact hFixQ
    · intro i hi5
      change J s Q (A_U.coord i) = T.coord i
      rw [Column.ofFn_coord _ _ _ hi5]
      exact hMapQ i (by omega)
  · intro b hbPres
    exact hbPres

/-! ### 5. Constructive Short-Chain Threshold `e(n)`, `Lemma 5.2`, and `Definition 5.3` (§5.2) -/

/-- Chain of `n` edges of height `M` starting at `start` (`trials.tex` lines 94–97). -/
def EdgeChain {s M : Nat} (start : Column s M) : Nat → Column s M → Prop
  | 0, Z => Z = start
  | n + 1, Z => ∃ U : Column s M, EdgeChain start n U ∧ IsEdge U Z

/-! Horner base-`s` bijection for constructive `Decidable` quantification over `Column s M`
    (zero `Classical.choice`). -/

private def decodeHorner (s : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | _ + 1, code, 0 => code % s
  | k + 1, code, j + 1 => decodeHorner s k (code / s) j

private def encodeHorner (s : Nat) : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | k + 1, f => f 0 + s * encodeHorner s k (fun j => f (j + 1))

private theorem add_mul_mod_div {s a b : Nat} (ha : a < s) :
    (a + s * b) % s = a ∧ (a + s * b) / s = b := by
  have hs_pos : 0 < s := by omega
  let q := (a + s * b) / s
  let r := (a + s * b) % s
  have hdiv : s * q + r = a + s * b := Nat.div_add_mod (a + s * b) s
  have hr : r < s := Nat.mod_lt (a + s * b) hs_pos
  have hqb : q = b := by
    rcases Nat.lt_trichotomy q b with hlt | heq | hgt
    · exfalso
      have hle : s * (q + 1) ≤ s * b := Nat.mul_le_mul_left s hlt
      rw [Nat.mul_add, Nat.mul_one] at hle
      omega
    · exact heq
    · exfalso
      have hle : s * (b + 1) ≤ s * q := Nat.mul_le_mul_left s hgt
      rw [Nat.mul_add, Nat.mul_one] at hle
      omega
  rw [hqb] at hdiv
  exact ⟨by omega, hqb⟩

private theorem encodeHorner_lt {s : Nat} (hs : 1 ≤ s) :
    ∀ (k : Nat) (f : Nat → Nat), (∀ j, j < k → f j < s) → encodeHorner s k f < s ^ k
  | 0, _, _ => by simp [encodeHorner]
  | k + 1, f, hf => by
    simp only [encodeHorner]
    have hf0 : f 0 < s := hf 0 (Nat.zero_lt_succ k)
    have hrec : encodeHorner s k (fun j => f (j + 1)) < s ^ k :=
      encodeHorner_lt hs k (fun j => f (j + 1)) (fun j hj => hf (j + 1) (Nat.succ_lt_succ hj))
    have hle : encodeHorner s k (fun j => f (j + 1)) + 1 ≤ s ^ k := hrec
    have hmul : s * (encodeHorner s k (fun j => f (j + 1)) + 1) ≤ s * s ^ k :=
      Nat.mul_le_mul_left s hle
    rw [Nat.mul_add, Nat.mul_one] at hmul
    have hpow : s ^ (k + 1) = s * s ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    omega

private theorem decodeHorner_encodeHorner {s : Nat} :
    ∀ (k : Nat) (f : Nat → Nat), (∀ j, j < k → f j < s) →
      ∀ j, j < k → decodeHorner s k (encodeHorner s k f) j = f j
  | 0, _, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | k + 1, f, hf, 0, _ => by
    simp only [decodeHorner, encodeHorner]
    exact (add_mul_mod_div (hf 0 (Nat.zero_lt_succ k))).1
  | k + 1, f, hf, j + 1, hj => by
    simp only [decodeHorner, encodeHorner]
    rw [(add_mul_mod_div (hf 0 (Nat.zero_lt_succ k))).2]
    exact decodeHorner_encodeHorner k (fun i => f (i + 1))
      (fun i hi => hf (i + 1) (Nat.succ_lt_succ hi)) j (Nat.lt_of_succ_lt_succ hj)

private def IsValidColumnFn (s M : Nat) (f : Nat → Nat) : Prop :=
  (∀ i j, i < j → j ≤ M → f i < f j) ∧
  (∀ i, i ≤ M → f i < s)

private def decidableIsValidColumnFn (s M : Nat) (f : Nat → Nat) :
    Decidable (IsValidColumnFn s M f) := by
  haveI d1 : Decidable (∀ j, j < M + 1 → ∀ i, i < j → f i < f j) :=
    @decidableForallLt (M + 1) (fun j => ∀ i, i < j → f i < f j)
      (fun j => decidableForallLt j (fun i => f i < f j))
  haveI d2 : Decidable (∀ i, i < M + 1 → f i < s) :=
    decidableForallLt (M + 1) (fun i => f i < s)
  if h : (∀ j, j < M + 1 → ∀ i, i < j → f i < f j) ∧ (∀ i, i < M + 1 → f i < s) then
    exact isTrue ⟨fun i j hij hj => h.1 j (Nat.lt_succ_of_le hj) i hij,
      fun i hi => h.2 i (Nat.lt_succ_of_le hi)⟩
  else
    exact isFalse (fun hv => h ⟨fun j hj i hij => hv.1 i j hij (Nat.le_of_lt_succ hj),
      fun i hi => hv.2 i (Nat.le_of_lt_succ hi)⟩)

/-- Constructive decidability of `∃ Z : Column s M, P Z` for any decidable predicate `P`. -/
def decidableExistsColumn : ∀ (s M : Nat) (P : Column s M → Prop),
    (∀ Z, Decidable (P Z)) → Decidable (∃ Z : Column s M, P Z)
  | 0, M, _, _ => isFalse (fun ⟨Z, _⟩ => Nat.not_lt_zero _ (Z.lt_s 0 (Nat.zero_le M)))
  | s' + 1, M, P, hP => by
    let s := s' + 1
    have hs_pos : 1 ≤ s := Nat.succ_pos s'
    let Q : Nat → Prop := fun code =>
      ∃ hval : IsValidColumnFn s M (decodeHorner s (M + 1) code),
        P (Column.ofFn s M (decodeHorner s (M + 1) code) hval.1 hval.2)
    haveI dQ : DecidablePred Q := fun code => by
      match decidableIsValidColumnFn s M (decodeHorner s (M + 1) code) with
      | isFalse hnv => exact isFalse (fun ⟨hv, _⟩ => hnv hv)
      | isTrue hv =>
        match hP (Column.ofFn s M (decodeHorner s (M + 1) code) hv.1 hv.2) with
        | isTrue hp => exact isTrue ⟨hv, hp⟩
        | isFalse hnp => exact isFalse (fun ⟨_, hp'⟩ => hnp hp')
    match @decidableExistsLt (s ^ (M + 1)) Q dQ with
    | isTrue hex =>
      exact isTrue (by
        rcases hex with ⟨code, _, hv, hp⟩
        exact ⟨Column.ofFn s M (decodeHorner s (M + 1) code) hv.1 hv.2, hp⟩)
    | isFalse hnone =>
      exact isFalse (fun ⟨Z, hpZ⟩ => by
        let code := encodeHorner s (M + 1) Z.coord
        have hcode_lt : code < s ^ (M + 1) :=
          encodeHorner_lt hs_pos (M + 1) Z.coord (fun j hj => Z.lt_s j (Nat.le_of_lt_succ hj))
        have hdec : ∀ j, j ≤ M → decodeHorner s (M + 1) code j = Z.coord j :=
          fun j hj => decodeHorner_encodeHorner (M + 1) Z.coord
            (fun i hi => Z.lt_s i (Nat.le_of_lt_succ hi)) j (Nat.lt_succ_of_le hj)
        have hv : IsValidColumnFn s M (decodeHorner s (M + 1) code) := by
          refine ⟨?_, ?_⟩
          · intro i j hij hj
            rw [hdec i (by omega), hdec j hj]
            exact Z.strictMono i j hij hj
          · intro i hi
            rw [hdec i hi]
            exact Z.lt_s i hi
        have hcol_eq : Column.ofFn s M (decodeHorner s (M + 1) code) hv.1 hv.2 = Z := by
          apply Column.ext
          intro i hi
          rw [Column.ofFn_coord _ _ _ hi]
          exact hdec i hi
        apply hnone
        refine ⟨code, hcode_lt, hv, ?_⟩
        rw [hcol_eq]
        exact hpZ)

def decidableColumnEq {s M : Nat} (S T : Column s M) : Decidable (S = T) := by
  match decidableForallLt (M + 1) (fun i => S.coord i = T.coord i) with
  | isTrue hall =>
    exact isTrue (Column.ext (fun i hi => hall i (Nat.lt_succ_of_le hi)))
  | isFalse hnot =>
    exact isFalse (fun heq => hnot (fun i _ => by rw [heq]))

def decidableFix (s Q u : Nat) : Decidable (Fix s Q u) :=
  decidableForallLt u (fun t => J s Q t = t)

def decidableEdgeWitnessAt {s M : Nat} (S T : Column s M) (r Q : Nat) :
    Decidable (EdgeWitnessAt S T r Q) := by
  haveI : Decidable (Fix s Q (S.coord 0)) := decidableFix s Q (S.coord 0)
  haveI : Decidable (∀ i, i < r → J s Q (S.coord i) = T.coord i) :=
    decidableForallLt r (fun i => J s Q (S.coord i) = T.coord i)
  exact inferInstanceAs
    (Decidable (Q < 2 ^ s ∧ Fix s Q (S.coord 0) ∧
      (∀ i, i < r → J s Q (S.coord i) = T.coord i) ∧
      J s Q (T.coord (r - 1)) ≤ T.coord r))

def decidableIsEdge {s M : Nat} (S T : Column s M) : Decidable (IsEdge S T) := by
  haveI dAll : Decidable (∀ r, r < M + 1 → (1 ≤ r → ∃ Q, Q < 2 ^ s ∧ EdgeWitnessAt S T r Q)) :=
    @decidableForallLt (M + 1) (fun r => 1 ≤ r → ∃ Q, Q < 2 ^ s ∧ EdgeWitnessAt S T r Q)
      (fun r =>
        haveI : Decidable (∃ Q, Q < 2 ^ s ∧ EdgeWitnessAt S T r Q) :=
          @decidableExistsLt (2 ^ s) (fun Q => EdgeWitnessAt S T r Q)
            (fun Q => decidableEdgeWitnessAt S T r Q)
        inferInstance)
  if h : S.coord M < T.coord 0 ∧
      (∀ r, r < M + 1 → (1 ≤ r → ∃ Q, Q < 2 ^ s ∧ EdgeWitnessAt S T r Q)) then
    exact isTrue ⟨h.1, fun r hr1 hrM =>
      let ⟨Q, _, hW⟩ := h.2 r (Nat.lt_succ_of_le hrM) hr1
      ⟨Q, hW⟩⟩
  else
    exact isFalse (fun hedge => h ⟨hedge.1, fun r hrM hr1 =>
      let ⟨Q, hW⟩ := hedge.2 r hr1 (Nat.le_of_lt_succ hrM)
      ⟨Q, hW.1, hW⟩⟩)

def decidableEdgeChain {s M : Nat} (start : Column s M) :
    ∀ (n : Nat) (Z : Column s M), Decidable (EdgeChain start n Z)
  | 0, Z => decidableColumnEq Z start
  | n + 1, Z =>
    decidableExistsColumn s M (fun U => EdgeChain start n U ∧ IsEdge U Z)
      (fun U =>
        haveI : Decidable (EdgeChain start n U) := decidableEdgeChain start n U
        haveI : Decidable (IsEdge U Z) := decidableIsEdge U Z
        inferInstance)

/-- Least possible last coordinate `e(n)` of the endpoint of a chain of `n` edges of height `H - 1`
    starting at `B^-`, or `s` when no such chain exists (`trials.tex` lines 94–97). -/
def eValPred {s H : Nat} (hH : 1 ≤ H) (B : Column s H) (n v : Nat) : Prop :=
  ∃ Z : Column s (H - 1), EdgeChain (B.trunc hH) n Z ∧ Z.coord (H - 1) = v

instance instDecidableEValPred {s H : Nat} (hH : 1 ≤ H) (B : Column s H) (n : Nat) :
    DecidablePred (eValPred hH B n) :=
  fun v => decidableExistsColumn s (H - 1)
    (fun Z => EdgeChain (B.trunc hH) n Z ∧ Z.coord (H - 1) = v)
    (fun Z =>
      haveI : Decidable (EdgeChain (B.trunc hH) n Z) := decidableEdgeChain (B.trunc hH) n Z
      inferInstance)

def eVal {s H : Nat} (hH : 1 ≤ H) (B : Column s H) (n : Nat) : Nat :=
  findBelow s (eValPred hH B n)

theorem eVal_le_s {s H : Nat} (hH : 1 ≤ H) (B : Column s H) (n : Nat) :
    eVal hH B n ≤ s :=
  findBelow_le s (eValPred hH B n)

theorem eVal_spec {s H : Nat} (hH : 1 ≤ H) (B : Column s H) {n : Nat}
    (hlt : eVal hH B n < s) :
    ∃ Z : Column s (H - 1), EdgeChain (B.trunc hH) n Z ∧ Z.coord (H - 1) = eVal hH B n :=
  findBelow_spec hlt

theorem eVal_le_of_chain {s H : Nat} (hH : 1 ≤ H) (B : Column s H) {n : Nat}
    {Z : Column s (H - 1)} (hChain : EdgeChain (B.trunc hH) n Z) :
    eVal hH B n ≤ Z.coord (H - 1) :=
  findBelow_lt_of_exists (Z.lt_s (H - 1) (Nat.le_refl _)) ⟨Z, hChain, rfl⟩

/-- `e(0) = B_{H-1} < B_H`, so zero is present at every available column (`trials.tex` line 101). -/
theorem eVal_zero {s H : Nat} (hH : 1 ≤ H) (B : Column s H) :
    eVal hH B 0 = B.coord (H - 1) := by
  have hle : eVal hH B 0 ≤ (B.trunc hH).coord (H - 1) :=
    eVal_le_of_chain hH B (Z := B.trunc hH) rfl
  rw [B.trunc_coord hH (Nat.le_refl _)] at hle
  have hlt_s : eVal hH B 0 < s :=
    Nat.lt_of_le_of_lt hle (B.lt_s (H - 1) (by omega))
  rcases eVal_spec hH B hlt_s with ⟨Z, hZ0, hZcoord⟩
  have hZeq : Z = B.trunc hH := hZ0
  rw [← hZcoord, hZeq, B.trunc_coord hH (Nat.le_refl _)]

theorem zero_present_of_available {s H : Nat} (hH : 1 ≤ H) {B T : Column s H}
    (hAvail : IsAvailable B T) : eVal hH B 0 < T.coord 0 := by
  rw [eVal_zero hH B]
  exact Nat.lt_trans (B.strictMono (H - 1) H (by omega) (Nat.le_refl H)) hAvail.1

/-- Cutting off the last edge shows `e(n) < e(n + 1)` whenever `e(n + 1) < s`
    (`trials.tex` lines 98–100). -/
theorem eVal_strictMono_of_lt_s {s H : Nat} (hH : 1 ≤ H) (B : Column s H) {n : Nat}
    (hlt : eVal hH B (n + 1) < s) :
    eVal hH B n < eVal hH B (n + 1) := by
  rcases eVal_spec hH B hlt with ⟨Z, ⟨U, hChainU, hUZ⟩, hZcoord⟩
  have h1 : eVal hH B n ≤ U.coord (H - 1) := eVal_le_of_chain hH B hChainU
  have h2 : U.coord (H - 1) < Z.coord 0 := hUZ.1
  have h3 : Z.coord 0 ≤ Z.coord (H - 1) := Z.mono (Nat.zero_le _) (Nat.le_refl _)
  omega

/-- Present numbers at time `t ≤ s` form an initial segment (`trials.tex` line 99). -/
theorem eVal_initial_segment {s H : Nat} (hH : 1 ≤ H) (B : Column s H)
    {m n t : Nat} (hmn : m ≤ n) (ht : t ≤ s) (hpres : eVal hH B n < t) :
    eVal hH B m < t := by
  induction n with
  | zero =>
    have hm0 : m = 0 := by omega
    subst hm0
    exact hpres
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hmn with rfl | hlt
    · exact hpres
    · have hlt_s : eVal hH B (n + 1) < s := Nat.lt_of_lt_of_le hpres ht
      have hprev : eVal hH B n < eVal hH B (n + 1) := eVal_strictMono_of_lt_s hH B hlt_s
      exact ih (by omega) (Nat.lt_trans hprev hpres)

/-- `n ≤ e(n)` whenever `e(n) < s` (`trials.tex` lines 99–100). -/
theorem le_eVal_of_lt_s {s H : Nat} (hH : 1 ≤ H) (B : Column s H) :
    ∀ n : Nat, eVal hH B n < s → n ≤ eVal hH B n
  | 0, _ => Nat.zero_le _
  | n + 1, hlt => by
    have hstep : eVal hH B n < eVal hH B (n + 1) := eVal_strictMono_of_lt_s hH B hlt
    have ih := le_eVal_of_lt_s hH B n (Nat.lt_trans hstep hlt)
    omega

/-- Edge relation `S → T` of height `M` whose witnesses all belong to `ℳ = InActSet B`. -/
def IsEdgeWithAct {s H M : Nat} (B : Column s H) (S T : Column s M) : Prop :=
  S.coord M < T.coord 0 ∧
  ∀ r, 1 ≤ r → r ≤ M → ∃ Q, InActSet B Q ∧ EdgeWitnessAt S T r Q

theorem isEdge_of_isEdgeWithAct {s H M : Nat} {B : Column s H} {S T : Column s M}
    (h : IsEdgeWithAct B S T) : IsEdge S T :=
  ⟨h.1, fun r hr1 hrM => let ⟨Q, _, hW⟩ := h.2 r hr1 hrM; ⟨Q, hW⟩⟩

/-- Convert an `EdgeChain start n Z` into an explicit indexed path `W : Nat → Column s M`
    with `W 0 = start`, `W n = Z`, and `∀ k < n, IsEdge (W k) (W (k + 1))`. -/
private theorem edgeChain_to_fn {s M : Nat} (start : Column s M) :
    ∀ (n : Nat) (Z : Column s M), EdgeChain start n Z →
      ∃ W : Nat → Column s M,
        W 0 = start ∧ W n = Z ∧ (∀ k, k < n → IsEdge (W k) (W (k + 1)))
  | 0, Z, h0 => ⟨fun _ => start, rfl, h0.symm, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
  | n + 1, Z, ⟨U, hChainU, hUZ⟩ => by
    rcases edgeChain_to_fn start n U hChainU with ⟨W₀, hW0, hWn, hEdges⟩
    let W : Nat → Column s M := fun k => if k ≤ n then W₀ k else Z
    refine ⟨W, ?_, ?_, ?_⟩
    · simp only [W, Nat.zero_le n, ↓reduceIte, hW0]
    · have hnot : ¬ (n + 1 ≤ n) := by omega
      simp only [W, hnot, ↓reduceIte]
    · intro k hk
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with hkn | hlt
      · rw [hkn]
        have h1 : (n ≤ n) = True := eq_true (Nat.le_refl n)
        have h2 : (n + 1 ≤ n) = False := eq_false (by omega)
        simp only [W, h1, h2, ↓reduceIte, hWn]
        exact hUZ
      · have h1 : k ≤ n := by omega
        have h2 : k + 1 ≤ n := hlt
        simp only [W, h1, h2, ↓reduceIte]
        exact hEdges k hlt

private theorem fn_to_edgeChain {s M : Nat} (start : Column s M)
    (W : Nat → Column s M) (h0 : W 0 = start) :
    ∀ n : Nat, (∀ k, k < n → IsEdge (W k) (W (k + 1))) → EdgeChain start n (W n)
  | 0, _ => h0
  | n + 1, hEdges =>
    ⟨W n, fn_to_edgeChain start W h0 n (fun k hk => hEdges k (Nat.lt_succ_of_lt hk)),
      hEdges n (Nat.lt_succ_self n)⟩

/-- `Lemma 5.2` (`lemma_5_2_short_edge`, `trials.tex` lines 104–117):
    If `T` is available (`B → T`) and `e(n) < T_0`, there is a height-`(H - 1)` chain
    `T^- = Z^0 → ⋯ → Z^n` with `Z^n_{H-1} < T_H` whose witnesses all belong to `ℳ`,
    and `e(n + 1) < T_H`. -/
theorem lemma_5_2_short_edge {s H : Nat} (hH : 1 ≤ H) {B T : Column s H}
    (hAvail : IsAvailable B T)
    {n : Nat} (hen : eVal hH B n < T.coord 0) :
    (∃ Z : Nat → Column s (H - 1),
      Z 0 = T.trunc hH ∧
      (Z n).coord (H - 1) < T.coord H ∧
      (∀ k, k < n → IsEdgeWithAct B (Z k) (Z (k + 1)))) ∧
    eVal hH B (n + 1) < T.coord H := by
  have hT0_lt_s : T.coord 0 < s := T.lt_s 0 (Nat.zero_le H)
  have hen_lt_s : eVal hH B n < s := Nat.lt_trans hen hT0_lt_s
  rcases eVal_spec hH B hen_lt_s with ⟨Wend, hChainEnd, hWend_coord⟩
  rcases edgeChain_to_fn (B.trunc hH) n Wend hChainEnd with ⟨W, hW0, hWn, hWedges⟩
  -- Along `W`, coordinates increase monotonically with step index `k`
  have hW_top_mono : ∀ k, k ≤ n → (W k).coord (H - 1) ≤ (W n).coord (H - 1) := by
    intro k hkn
    induction n with
    | zero =>
      have hk0 : k = 0 := by omega
      subst hk0
      exact Nat.le_refl _
    | succ m _ =>
      -- Prove directly by ascending induction on `d = n - k`
      have hstep_all : ∀ a b, a ≤ b → b ≤ m + 1 → (W a).coord (H - 1) ≤ (W b).coord (H - 1) := by
        intro a b hab hbm
        induction b with
        | zero =>
          have ha0 : a = 0 := by omega
          subst ha0
          exact Nat.le_refl _
        | succ b ihb =>
          rcases Nat.eq_or_lt_of_le hab with rfl | hlt
          · exact Nat.le_refl _
          · have h1 := ihb (by omega) (by omega)
            have hed := hWedges b (by omega)
            have h2 : (W b).coord (H - 1) < (W (b + 1)).coord 0 := hed.1
            have h3 : (W (b + 1)).coord 0 ≤ (W (b + 1)).coord (H - 1) :=
              (W (b + 1)).mono (Nat.zero_le _) (Nat.le_refl _)
            omega
      exact hstep_all k (m + 1) hkn (Nat.le_refl _)
  have hW_zero_ge_B0 : ∀ k, k ≤ n → B.coord 0 ≤ (W k).coord 0 := by
    intro k hkn
    induction k with
    | zero =>
      rw [hW0, B.trunc_coord hH (Nat.zero_le _)]
      exact Nat.le_refl _
    | succ k ihk =>
      have h1 := ihk (by omega)
      have h2 : (W k).coord 0 ≤ (W k).coord (H - 1) :=
        (W k).mono (Nat.zero_le _) (Nat.le_refl _)
      have h3 : (W k).coord (H - 1) < (W (k + 1)).coord 0 := (hWedges k (by omega)).1
      omega
  -- Position `H` witness `Q` of `B → T`
  rcases hAvail.2 H hH (Nat.le_refl H) with ⟨Q, _, hFixQ, hMapQ, hStepQ⟩
  have hQTH1_lt_s : J s Q (T.coord (H - 1)) < s :=
    Nat.lt_of_le_of_lt hStepQ (T.lt_s H (Nat.le_refl H))
  have hWk_unsat : ∀ k, k ≤ n → J s Q ((W k).coord (H - 1)) < s := by
    intro k hkn
    have h1 : (W k).coord (H - 1) ≤ (W n).coord (H - 1) := hW_top_mono k hkn
    rw [hWn, hWend_coord] at h1
    have h2 : T.coord 0 ≤ T.coord (H - 1) := T.mono (Nat.zero_le _) (by omega)
    have hle : (W k).coord (H - 1) ≤ T.coord (H - 1) := by omega
    exact Nat.lt_of_le_of_lt (J_mono s Q hle) hQTH1_lt_s
  let Z : Nat → Column s (H - 1) := fun k =>
    if hkn : k ≤ n then (W k).act Q (hWk_unsat k hkn) else T.trunc hH
  have hZ_eq : ∀ k (hkn : k ≤ n), Z k = (W k).act Q (hWk_unsat k hkn) := by
    intro k hkn
    simp only [Z, hkn, ↓reduceDIte]
  have hZ0 : Z 0 = T.trunc hH := by
    rw [hZ_eq 0 (Nat.zero_le n)]
    apply Column.ext
    intro i hi
    rw [(W 0).act_coord Q _ hi, T.trunc_coord hH hi, hW0, B.trunc_coord hH hi]
    exact hMapQ i (by omega)
  have hZn_lt_TH : (Z n).coord (H - 1) < T.coord H := by
    rw [hZ_eq n (Nat.le_refl n), (W n).act_coord Q _ (Nat.le_refl _), hWn, hWend_coord]
    have hQT0_le : J s Q (T.coord 0) ≤ J s Q (T.coord (H - 1)) :=
      J_mono s Q (T.mono (Nat.zero_le _) (by omega))
    have hQe_unsat : J s Q (eVal hH B n) < s :=
      Nat.lt_of_le_of_lt (J_mono s Q (Nat.le_of_lt hen)) (Nat.lt_of_le_of_lt hQT0_le hQTH1_lt_s)
    have hlt1 : J s Q (eVal hH B n) < J s Q (T.coord 0) := J_strictMono hen hQe_unsat
    omega
  have hZ_edges_act : ∀ k, k < n → IsEdgeWithAct B (Z k) (Z (k + 1)) := by
    intro k hkn
    have hk_le : k ≤ n := Nat.le_of_lt hkn
    have hk1_le : k + 1 ≤ n := hkn
    rw [hZ_eq k hk_le, hZ_eq (k + 1) hk1_le]
    have hed := hWedges k hkn
    refine ⟨?_, ?_⟩
    · rw [(W k).act_coord Q _ (Nat.le_refl _), (W (k + 1)).act_coord Q _ (Nat.zero_le _)]
      exact J_strictMono hed.1 (hWk_unsat k hk_le)
    · intro r hr1 hrH1
      rcases hed.2 r hr1 hrH1 with ⟨R, _, hFixR, hMapR, hStepR⟩
      let R' := rowApp s Q R
      have hFixR'_Wk0 : Fix s R' (J s Q ((W k).coord 0)) := fix_rowApp hFixR
      have hT0_le_QWk0 : T.coord 0 ≤ J s Q ((W k).coord 0) := by
        have hQB0 : J s Q (B.coord 0) = T.coord 0 := hMapQ 0 hH
        rw [← hQB0]
        exact J_mono s Q (hW_zero_ge_B0 k hk_le)
      have hR'_act : InActSet B R' := by
        refine ⟨rowApp_lt s Q R, ?_⟩
        intro t ht
        have hlt_T0 : t < T.coord 0 := by have := hAvail.1; omega
        exact hFixR'_Wk0 t (Nat.lt_of_lt_of_le hlt_T0 hT0_le_QWk0)
      refine ⟨R', hR'_act, rowApp_lt s Q R, ?_, ?_, ?_⟩
      · rw [(W k).act_coord Q _ (Nat.zero_le _)]
        exact hFixR'_Wk0
      · intro i hir
        rw [(W k).act_coord Q _ (by omega), (W (k + 1)).act_coord Q _ (by omega),
          J_rowApp_apply, hMapR i hir]
      · rw [(W (k + 1)).act_coord Q _ (by omega), (W (k + 1)).act_coord Q _ hrH1,
          J_rowApp_apply]
        exact J_mono s Q hStepR
  refine ⟨⟨Z, hZ0, hZn_lt_TH, hZ_edges_act⟩, ?_⟩
  -- Prepend `B^- → T^- = Z 0` to `Z 0 → ... → Z n`
  let Zfull : Nat → Column s (H - 1) := fun j =>
    match j with
    | 0 => B.trunc hH
    | j' + 1 => Z j'
  have hZfull_edges : ∀ j, j < n + 1 → IsEdge (Zfull j) (Zfull (j + 1)) := by
    intro j hj
    cases j with
    | zero =>
      change IsEdge (B.trunc hH) (Z 0)
      rw [hZ0]
      exact edge_trunc hH hAvail
    | succ j' =>
      change IsEdge (Z j') (Z (j' + 1))
      exact isEdge_of_isEdgeWithAct (hZ_edges_act j' (Nat.lt_of_succ_lt_succ hj))
  have hChainFull : EdgeChain (B.trunc hH) (n + 1) (Z n) :=
    fn_to_edgeChain (B.trunc hH) Zfull rfl (n + 1) hZfull_edges
  have hle_eval : eVal hH B (n + 1) ≤ (Z n).coord (H - 1) :=
    eVal_le_of_chain hH B hChainFull
  omega

/-- `Definition 5.3` (`Trial s ell H`, `trials.tex` lines 119–130):
    A trial of length `ell ≥ 1` and height `H` (`6 ≤ H`, `ell ≤ H`) at level `s`. -/
structure Trial (s ell H : Nat) where
  hell_pos : 1 ≤ ell
  hH6 : 6 ≤ H
  hell_le_H : ell ≤ H
  B : Column s H
  hBase : IsBaseColumn B
  T : Nat → Column s H
  hAvail : ∀ i, i ≤ ell → IsAvailable B (T i)
  hChain : ∀ i, i < ell → IsEdge (T i) (T (i + 1))
  P : Nat
  hP_act : InActSet B P
  c : PosCell B
  d : PosCell B
  hc_elig : CellEligible hH6 B c (T 0)
  hd_elig : CellEligible hH6 B d (T 0)
  hSync_unsat : ∀ i, i < ell → J s P ((T i).coord H) < s
  hSync : ∀ i (hi : i < ell), (T i).act P (hSync_unsat i hi) = T (i + 1)
  hFixP : Fix s P c.p
  hc_unsat : J s P (c.A.coord 5) < s
  hPc_eq_d : c.act P hc_unsat = d
  hc_lt_d : PosCellLt c d

/-- A trial admits `x` if `e(x) < T^0_0` (`trials.tex` line 128). -/
def Trial.Admits {s ell H : Nat} (tr : Trial s ell H) (x : Nat) : Prop :=
  eVal (by have := tr.hH6; omega) tr.B x < (tr.T 0).coord 0

/-- Cutting a trial back to any smaller positive length `1 ≤ ell' ≤ ell` preserves its admitted inputs
    (`growth.tex` lines 195–196). -/
def Trial.truncateLength {s ell H : Nat} (tr : Trial s ell H)
    {ell' : Nat} (hpos : 1 ≤ ell') (hle : ell' ≤ ell) : Trial s ell' H where
  hell_pos := hpos
  hH6 := tr.hH6
  hell_le_H := Nat.le_trans hle tr.hell_le_H
  B := tr.B
  hBase := tr.hBase
  T := tr.T
  hAvail := fun i hi => tr.hAvail i (Nat.le_trans hi hle)
  hChain := fun i hi => tr.hChain i (Nat.lt_of_lt_of_le hi hle)
  P := tr.P
  hP_act := tr.hP_act
  c := tr.c
  d := tr.d
  hc_elig := tr.hc_elig
  hd_elig := tr.hd_elig
  hSync_unsat := fun i hi => tr.hSync_unsat i (Nat.lt_of_lt_of_le hi hle)
  hSync := fun i hi => tr.hSync i (Nat.lt_of_lt_of_le hi hle)
  hFixP := tr.hFixP
  hc_unsat := tr.hc_unsat
  hPc_eq_d := tr.hPc_eq_d
  hc_lt_d := tr.hc_lt_d

theorem Trial.admits_truncateLength {s ell H : Nat} (tr : Trial s ell H)
    {ell' : Nat} (hpos : 1 ≤ ell') (hle : ell' ≤ ell) (x : Nat) :
    (tr.truncateLength hpos hle).Admits x ↔ tr.Admits x :=
  Iff.rfl

end LaverScalingEngine
