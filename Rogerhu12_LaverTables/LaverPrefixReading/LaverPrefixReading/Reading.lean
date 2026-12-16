/-
  LaverPrefixReading/Reading.lean

  Zero-Mathlib (`Init`-only) formalization of Section 7 (`reading.tex` §§7.1–7.3,
  `lt-n-huge-en.tex` lines 1123–1503):
    - §7.1 Prefix length `b = 1 + max{6, rk KB^+, rk KB^-}`, 2-prefix source records
      `λ = (O_{≤b}, (PO)_{≤b}, P, vec p, d, c)`, `Lλ`, `(KL)λ = K(Lλ)`,
      `J(Lλ) = (J ⊳ L)(Jλ)`, reading command `(7.1)` (`\eqref{read}`) with common
      enlarged terminal coordinate `t_2`, and `Lemma 7.1` (`read:test`, including
      saturation invariance when `W v = s` or `J v = s`)
    - §7.2 Clash commands `L_0, D_1 = KL_0, D_2` (rank 4), stored bits `S_1, S_2` `(7.2)`,
      `Lemma 7.2` (`extract`), descending record construction `Z(λ, v)` inside the §6.1
      canonical label pool, and `Proposition 7.3` (`record:legal`)
    - §7.3 Synchronized chain closures `(7.4)`, the 7-column 2-row zigzag `(7.5)` (`\eqref{six}`),
      and `Proposition 7.4` (`qualification` in `N + g + 8` edges from `O`, plus reading
      clash in `g + 1` further synchronized edges after `PU`)
-/

import LaverPrefixReading.Labels

namespace LaverPrefixReading

attribute [local instance] Classical.propDecidable

/-! ### §7.1 Prefix Length `b`, 2-Prefix Source Records `λ`, and Action Identities -/

/-- Prefix length `b = 1 + max{6, rk KB^+, rk KB^-}` (`reading.tex` line 15). -/
def readPrefixLen {s : Nat} {R : RowSystem s} {bd : BaseData R}
    {P : PreorderedParams bd} (φ : Formula (P.prod (LabelPairParams bd))) : Nat :=
  1 + Nat.max 6 (Nat.max (1 + (guardedPos φ).rk) (1 + (guardedNeg φ).rk))

theorem readPrefixLen_bounds {s : Nat} {R : RowSystem s} {bd : BaseData R}
    {P : PreorderedParams bd} (φ : Formula (P.prod (LabelPairParams bd))) :
    7 ≤ readPrefixLen φ ∧
    2 + (guardedPos φ).rk ≤ readPrefixLen φ ∧
    2 + (guardedNeg φ).rk ≤ readPrefixLen φ := by
  dsimp [readPrefixLen]
  have h1 : 6 ≤ Nat.max 6 (Nat.max (1 + (guardedPos φ).rk) (1 + (guardedNeg φ).rk)) :=
    Nat.le_max_left 6 _
  have h2 : Nat.max (1 + (guardedPos φ).rk) (1 + (guardedNeg φ).rk) ≤
      Nat.max 6 (Nat.max (1 + (guardedPos φ).rk) (1 + (guardedNeg φ).rk)) :=
    Nat.le_max_right 6 _
  have h3 : 1 + (guardedPos φ).rk ≤ Nat.max (1 + (guardedPos φ).rk) (1 + (guardedNeg φ).rk) :=
    Nat.le_max_left (1 + (guardedPos φ).rk) (1 + (guardedNeg φ).rk)
  have h4 : 1 + (guardedNeg φ).rk ≤ Nat.max (1 + (guardedPos φ).rk) (1 + (guardedNeg φ).rk) :=
    Nat.le_max_right (1 + (guardedPos φ).rk) (1 + (guardedNeg φ).rk)
  omega

/-- Clamp coordinates `> b` of a sequence to `s` so only `0 .. b` are retained
    (`reading.tex` lines 20–29) and `R.act J s = s` makes composition literal `=`. -/
def clampPrefix (s b : Nat) (T : Nat → Nat) : Nat → Nat :=
  fun i => if i ≤ b then T i else s

/-- Source record `λ = (O_{≤b}, (PO)_{≤b}, P_row, p_param, d, c)` (`reading.tex` line 21). -/
structure RecordSource {s : Nat} {R : RowSystem s} {bd : BaseData R}
    (P : PreorderedParams bd) where
  O : Nat → Nat
  PO : Nat → Nat
  P_row : R.M
  p_param : P.sys.Carrier
  d : RawCell
  c : RawCell

/-- Threshold coordinate `r(λ) = (PO)_b` (`reading.tex` line 21). -/
abbrev RecordSource.r {s : Nat} {R : RowSystem s} {bd : BaseData R}
    {P : PreorderedParams bd} (lam : RecordSource P) (b : Nat) : Nat :=
  lam.PO b

/-- Prefix-only validity of `λ` (`reading.tex` lines 18–29):
    Requires only prefixes of length `b` (`Edge R b lam.O lam.PO`), allowing coordinates `> b`
    of an image column to have saturated at `s`! -/
structure SourceValid {s : Nat} {R : RowSystem s} (bd : BaseData R)
    (P : PreorderedParams bd) (b : Nat) (lam : RecordSource P) : Prop where
  above_base : bd.B bd.H < lam.O 0
  edge_b : Edge R b lam.O lam.PO
  clamp_O : ∀ i, b < i → lam.O i = s
  clamp_PO : ∀ i, b < i → lam.PO i = s
  inAct_P : InAct bd lam.P_row
  po_eq : ∀ i, i ≤ b → lam.PO i = R.act lam.P_row (lam.O i)
  param_valid : P.sys.ValidAt (lam.O 0) lam.p_param
  d_valid : CellValid bd (lam.O 0) lam.d
  c_pos : ∃ pc Ac, lam.c = .pos pc Ac ∧ CellValid bd (lam.O 0) (.pos pc Ac)
  d_lt_c : CellLt lam.d lam.c
  Pd_lt_c : CellLt (actCell R lam.P_row lam.d) lam.c

/-- Build a `RecordSource` from an available edge `O → PO` with `PO = P_row O` (`b ≤ bd.H`). -/
def mkSource {s : Nat} {R : RowSystem s} {bd : BaseData R}
    (P : PreorderedParams bd) (b : Nat)
    (O : Nat → Nat) (P_row : R.M) (p_param : P.sys.Carrier) (d c : RawCell) :
    RecordSource P where
  O := clampPrefix s b O
  PO := clampPrefix s b (actSeq R P_row O)
  P_row := P_row
  p_param := p_param
  d := d
  c := c

theorem mkSource_valid {s : Nat} {R : RowSystem s} {bd : BaseData R}
    (P : PreorderedParams bd) (b : Nat) (hbH : b ≤ bd.H)
    {O : Nat → Nat} (hO : Avail bd O)
    {P_row : R.M} (hP : InAct bd P_row)
    (hEdge : Edge R bd.H O (actSeq R P_row O))
    {p_param : P.sys.Carrier} (hp : P.sys.ValidAt (O 0) p_param)
    {d c : RawCell} (hd : CellValid bd (O 0) d) (hc : CellValid bd (O 0) c)
    (hdc : CellLt d c) (hPdc : CellLt (actCell R P_row d) c) :
    SourceValid bd P b (mkSource P b O P_row p_param d c) := by
  have hc_pos : ∃ pc Ac, c = .pos pc Ac ∧ CellValid bd (O 0) (.pos pc Ac) := by
    cases c with
    | bot => exact False.elim hdc
    | pos pc Ac => exact ⟨pc, Ac, rfl, hc⟩
  have hO0_eq : clampPrefix s b O 0 = O 0 := by simp [clampPrefix]
  have htr : Edge R b O (actSeq R P_row O) := hEdge.truncate hbH
  have hEdge_clamped : Edge R b (clampPrefix s b O) (clampPrefix s b (actSeq R P_row O)) := by
    rcases htr with ⟨hcolO, hcolPO, hgap, hwit⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine ⟨fun i hi => ?_, by simp [clampPrefix, hcolO.2]⟩
      have hi1 : i ≤ b := by omega
      have hi2 : i + 1 ≤ b := by omega
      simp [clampPrefix, hi1, hi2, hcolO.1 i hi]
    · refine ⟨fun i hi => ?_, by simp [clampPrefix, hcolPO.2]⟩
      have hi1 : i ≤ b := by omega
      have hi2 : i + 1 ≤ b := by omega
      simp [clampPrefix, hi1, hi2, hcolPO.1 i hi]
    · simp [clampPrefix, hgap]
    · intro r hr1 hr2
      obtain ⟨D, hfixD, hmatchD, hcapD⟩ := hwit r hr1 hr2
      refine ⟨D, by simpa [clampPrefix] using hfixD, ?_, ?_⟩
      · intro i hi
        have hib : i ≤ b := by omega
        simp [clampPrefix, hib, hmatchD i hi]
      · have hr1b : r - 1 ≤ b := by omega
        simp [clampPrefix, hr1b, hr2, hcapD]
  refine {
    above_base := by dsimp [mkSource]; rw [hO0_eq]; exact hO.above_base
    edge_b := hEdge_clamped
    clamp_O := fun i hi => by
      have hnot : ¬ (i ≤ b) := by omega
      dsimp [mkSource]; simp [clampPrefix, hnot]
    clamp_PO := fun i hi => by
      have hnot : ¬ (i ≤ b) := by omega
      dsimp [mkSource]; simp [clampPrefix, hnot]
    inAct_P := hP
    po_eq := fun i hi => by dsimp [mkSource]; simp [clampPrefix, hi, actSeq]
    param_valid := by dsimp [mkSource]; rwa [hO0_eq]
    d_valid := by dsimp [mkSource]; rwa [hO0_eq]
    c_pos := by dsimp [mkSource]; rwa [hO0_eq]
    d_lt_c := hdc
    Pd_lt_c := hPdc
  }

/-- Row action `Lλ` on a source record `λ` (`reading.tex` lines 24–26). -/
def actSource {s : Nat} {R : RowSystem s} {bd : BaseData R}
    {P : PreorderedParams bd} (L : R.M) (lam : RecordSource P) : RecordSource P where
  O := actSeq R L lam.O
  PO := actSeq R L lam.PO
  P_row := R.bat L lam.P_row
  p_param := P.sys.actParam (lam.O 0) lam.p_param L
  d := actCell R L lam.d
  c := actCell R L lam.c

theorem SourceValid.O_lt_PO {s : Nat} {R : RowSystem s} {bd : BaseData R}
    {P : PreorderedParams bd} {b : Nat} {lam : RecordSource P}
    (h : SourceValid bd P b lam) {i j : Nat} (hi : i ≤ b) (hj : j ≤ b) :
    lam.O i < lam.PO j := by
  have h1 := h.edge_b.1.entry_le_entry hi (Nat.le_refl b)
  have h2 := h.edge_b.2.2.1
  have h3 := h.edge_b.2.1.entry_le_entry (Nat.zero_le j) hj
  omega

theorem SourceValid.r_lt_sat {s : Nat} {R : RowSystem s} {bd : BaseData R}
    {P : PreorderedParams bd} {b : Nat} {lam : RecordSource P}
    (h : SourceValid bd P b lam) : lam.PO b < s :=
  h.edge_b.2.1.2

theorem SourceValid.O0_lt_r {s : Nat} {R : RowSystem s} {bd : BaseData R}
    {P : PreorderedParams bd} {b : Nat} {lam : RecordSource P}
    (h : SourceValid bd P b lam) : lam.O 0 < lam.PO b :=
  h.O_lt_PO (Nat.zero_le b) (Nat.le_refl b)

theorem SourceValid.act {s : Nat} {R : RowSystem s} {bd : BaseData R}
    {P : PreorderedParams bd} {b : Nat} {lam : RecordSource P}
    (h : SourceValid bd P b lam) {L : R.M} (hL : InAct bd L)
    (hnsat : R.act L (lam.r b) < s) :
    SourceValid bd P b (actSource L lam) := by
  have hO0_lt_r : lam.O 0 < lam.PO b := h.O0_lt_r
  have hLO0_s : R.act L (lam.O 0) < s := by
    have hm := R.act_mono L (Nat.le_of_lt hO0_lt_r) (by have := h.r_lt_sat; omega)
    exact Nat.lt_of_le_of_lt hm hnsat
  obtain ⟨pc, Ac, hc_eq, hc_val⟩ := h.c_pos
  have hPd_val : CellValid bd (lam.PO 0) (actCell R lam.P_row lam.d) := by
    have hPO0 : R.act lam.P_row (lam.O 0) = lam.PO 0 := (h.po_eq 0 (Nat.zero_le b)).symm
    exact h.d_valid.act h.inAct_P (by rw [hPO0]; exact Nat.le_refl _)
      (h.edge_b.2.1.entry_lt_sat (Nat.zero_le b))
  have hPO0_le_r : lam.PO 0 ≤ lam.PO b := h.edge_b.2.1.entry_le_entry (Nat.zero_le b) (Nat.le_refl b)
  have hLPO0_s : R.act L (lam.PO 0) < s := by
    have hm := R.act_mono L hPO0_le_r (by have := h.r_lt_sat; omega)
    exact Nat.lt_of_le_of_lt hm hnsat
  refine {
    above_base := by
      dsimp [actSource, actSeq]
      have hO0_s : lam.O 0 < s := h.edge_b.1.entry_lt_sat (Nat.zero_le b)
      have hinfl := R.act_infl L (lam.O 0) (by omega)
      have := h.above_base; omega
    edge_b := Edge.act L h.edge_b hnsat
    clamp_O := by
      intro i hi; dsimp [actSource, actSeq]; rw [h.clamp_O i hi, R.act_sat]
    clamp_PO := by
      intro i hi; dsimp [actSource, actSeq]; rw [h.clamp_PO i hi, R.act_sat]
    inAct_P := hL.bat h.inAct_P
    po_eq := by
      intro i hi
      dsimp [actSource, actSeq]
      have hOi_s : lam.O i ≤ s := by have := h.edge_b.1.entry_lt_sat hi; omega
      rw [h.po_eq i hi, R.act_bat_act L lam.P_row hOi_s]
    param_valid := P.sys.actParam_valid h.param_valid hL hLO0_s
    d_valid := h.d_valid.act hL (Nat.le_refl _) hLO0_s
    c_pos := by
      refine ⟨R.act L pc, Ac.act R L, ?_, ?_⟩
      · dsimp [actSource]; rw [hc_eq]; rfl
      · exact hc_val.act hL (Nat.le_refl _) hLO0_s
    d_lt_c := by
      have hdc := h.d_lt_c; rw [hc_eq] at hdc
      dsimp [actSource]; rw [hc_eq]
      exact (cellLt_act_iff h.d_valid hc_val hLO0_s).mpr hdc
    Pd_lt_c := by
      have hPdc := h.Pd_lt_c
      have hc_PO0 : CellValid bd (lam.PO 0) lam.c := by
        rw [hc_eq]
        exact hc_val.mono_time (Nat.le_of_lt (h.O_lt_PO (Nat.zero_le b) (Nat.zero_le b)))
          (h.edge_b.2.1.entry_lt_sat (Nat.zero_le b))
      have hbat_cell : actCell R (R.bat L lam.P_row) (actCell R L lam.d) =
          actCell R L (actCell R lam.P_row lam.d) := by
        rw [← actCell_comp h.d_valid (R.bat L lam.P_row) L,
          R.bat_comp_self L lam.P_row, actCell_comp h.d_valid L lam.P_row]
      dsimp [actSource]
      rw [hbat_cell]
      exact (cellLt_act_iff hPd_val hc_PO0 hLPO0_s).mpr hPdc
  }

/-- `id λ = λ`. -/
theorem actSource_id {s : Nat} {R : RowSystem s} {bd : BaseData R}
    {P : PreorderedParams bd} {b : Nat} {lam : RecordSource P}
    (h : SourceValid bd P b lam) : actSource R.id lam = lam := by
  rcases lam with ⟨O, PO, P_row, p_param, d, c⟩
  have hO : actSeq R R.id O = O := by
    funext i
    by_cases hib : i ≤ b
    · have hlt : O i < s := h.edge_b.1.entry_lt_sat hib
      exact R.act_id (O i) (by omega)
    · have hcl : O i = s := h.clamp_O i (by omega)
      dsimp [actSeq]; rw [hcl, R.act_sat]
  have hPO : actSeq R R.id PO = PO := by
    funext i
    by_cases hib : i ≤ b
    · have hlt : PO i < s := h.edge_b.2.1.entry_lt_sat hib
      exact R.act_id (PO i) (by omega)
    · have hcl : PO i = s := h.clamp_PO i (by omega)
      dsimp [actSeq]; rw [hcl, R.act_sat]
  have hbat : R.bat R.id P_row = P_row := by
    have h1 := R.bat_comp_self R.id P_row
    rw [R.comp_id, R.id_comp] at h1
    exact h1
  have hp : P.sys.actParam (O 0) p_param R.id = p_param := P.sys.actParam_id h.param_valid
  have hd : actCell R R.id d = d := actCell_id h.d_valid
  obtain ⟨pc, Ac, hc_eq, hc_val⟩ := h.c_pos
  have hc : actCell R R.id c = c := by dsimp at hc_eq; rw [hc_eq]; exact actCell_id hc_val
  dsimp [actSource]
  rw [hO, hPO, hbat, hp, hd, hc]

/-- `(K · L)λ = K(Lλ)` (`reading.tex` lines 25–26). -/
theorem actSource_comp {s : Nat} {R : RowSystem s} {bd : BaseData R}
    {P : PreorderedParams bd} {b : Nat} {lam : RecordSource P}
    (h : SourceValid bd P b lam) {L K : R.M} (hL : InAct bd L) (hK : InAct bd K)
    (hKL_O0 : R.act (R.comp K L) (lam.O 0) < s) :
    actSource (R.comp K L) lam = actSource K (actSource L lam) := by
  have hO_le : ∀ i, lam.O i ≤ s := by
    intro i
    by_cases hib : i ≤ b
    · exact Nat.le_of_lt (h.edge_b.1.entry_lt_sat hib)
    · rw [h.clamp_O i (by omega)]; exact Nat.le_refl s
  have hPO_le : ∀ i, lam.PO i ≤ s := by
    intro i
    by_cases hib : i ≤ b
    · exact Nat.le_of_lt (h.edge_b.2.1.entry_lt_sat hib)
    · rw [h.clamp_PO i (by omega)]; exact Nat.le_refl s
  have hO : actSeq R (R.comp K L) lam.O = actSeq R K (actSeq R L lam.O) := by
    funext i; exact R.act_comp K L (lam.O i) (hO_le i)
  have hPO : actSeq R (R.comp K L) lam.PO = actSeq R K (actSeq R L lam.PO) := by
    funext i; exact R.act_comp K L (lam.PO i) (hPO_le i)
  have hbat : R.bat (R.comp K L) lam.P_row = R.bat K (R.bat L lam.P_row) :=
    R.comp_bat K L lam.P_row
  have hp : P.sys.actParam (lam.O 0) lam.p_param (R.comp K L) =
      P.sys.actParam (R.act L (lam.O 0)) (P.sys.actParam (lam.O 0) lam.p_param L) K :=
    (P.sys.actParam_comp h.param_valid hL hK hKL_O0).symm
  have hd : actCell R (R.comp K L) lam.d = actCell R K (actCell R L lam.d) :=
    actCell_comp h.d_valid K L
  obtain ⟨pc, Ac, hc_eq, hc_val⟩ := h.c_pos
  have hc : actCell R (R.comp K L) lam.c = actCell R K (actCell R L lam.c) := by
    rw [hc_eq]; exact actCell_comp hc_val K L
  have hp' : P.sys.actParam (lam.O 0) lam.p_param (R.comp K L) =
      P.sys.actParam (actSeq R L lam.O 0) (P.sys.actParam (lam.O 0) lam.p_param L) K := hp
  unfold actSource
  rw [hO, hPO, hbat, hp', hd, hc]

/-- `J(Lλ) = (J ⊳ L)(Jλ)` (`reading.tex` line 100). -/
theorem actSource_conj {s : Nat} {R : RowSystem s} {bd : BaseData R}
    {P : PreorderedParams bd} {b : Nat} {lam : RecordSource P}
    (h : SourceValid bd P b lam) {L J : R.M} (hL : InAct bd L) (hJ : InAct bd J)
    (hJL_O0 : R.act (R.comp J L) (lam.O 0) < s) :
    actSource J (actSource L lam) = actSource (R.bat J L) (actSource J lam) := by
  have hJLO0' : R.act (R.comp (R.bat J L) J) (lam.O 0) < s := by
    rwa [R.bat_comp_self J L]
  rw [← actSource_comp h hL hJ hJL_O0, ← R.bat_comp_self J L,
    actSource_comp h hJ (hJ.bat hL) hJLO0']

/-- When `Fix(L, u)` holds for `r(λ) < u ≤ s`, `Lλ` agrees with `λ` on ALL fields except
    `P_row`, which becomes `L ⊳ P_row` (`reading.tex` lines 83–84). -/
theorem actSource_fix_fields {s : Nat} {R : RowSystem s} {bd : BaseData R}
    {P : PreorderedParams bd} {b : Nat} {lam : RecordSource P}
    (h : SourceValid bd P b lam) {L : R.M} {u : Nat}
    (hL : InAct bd L) (hru : lam.r b < u) (hus : u ≤ s) (hfix : R.Fix L u) :
    actSource L lam = { lam with P_row := R.bat L lam.P_row } := by
  rcases lam with ⟨O, PO, P_row, p_param, d, c⟩
  have hO : actSeq R L O = O := by
    funext i
    by_cases hib : i ≤ b
    · have hlt : O i < u := Nat.lt_trans (h.O_lt_PO hib (Nat.le_refl b)) hru
      exact hfix (O i) hlt
    · have hcl : O i = s := h.clamp_O i (by omega)
      dsimp [actSeq]; rw [hcl, R.act_sat]
  have hPO : actSeq R L PO = PO := by
    funext i
    by_cases hib : i ≤ b
    · have hle : PO i ≤ PO b := h.edge_b.2.1.entry_le_entry hib (Nat.le_refl b)
      have hru' : PO b < u := hru
      exact hfix (PO i) (by omega)
    · have hcl : PO i = s := h.clamp_PO i (by omega)
      dsimp [actSeq]; rw [hcl, R.act_sat]
  have hO0_lt : O 0 < u := Nat.lt_trans h.O0_lt_r hru
  have hLO0 : R.act L (O 0) = O 0 := hfix (O 0) hO0_lt
  have hp : P.sys.actParam (O 0) p_param L = p_param := by
    rw [P.sys.actParam_fix_eq_ext h.param_valid hL (R.fix_mono (Nat.le_of_lt hO0_lt) hfix)
      (by rw [hLO0]; omega)]
    rw [hLO0]
    exact P.sys.extParam_self h.param_valid
  have hd : actCell R L d = d :=
    actCell_fix h.d_valid (R.fix_mono (Nat.le_of_lt hO0_lt) hfix)
  obtain ⟨pc, Ac, hc_eq, hc_val⟩ := h.c_pos
  have hc : actCell R L c = c := by
    dsimp at hc_eq; rw [hc_eq]
    exact actCell_fix hc_val (R.fix_mono (Nat.le_of_lt hO0_lt) hfix)
  dsimp [actSource]
  rw [hO, hPO, hp, hd, hc]

/-! ### §7.1 The 2-Prefix Reading Command `(7.1)` (`\eqref{read}`) and `Lemma 7.1` (`read:test`) -/

/-- Target range `Cell(x) ≤ d ∧ y < c` of `(6.1)` and `(7.1)` (`reading.tex` lines 33–34). -/
def InReadRange {s : Nat} {R : RowSystem s} {bd : BaseData R}
    {P : PreorderedParams bd} (lam : RecordSource P) (x y : Label s R) : Prop :=
  CellLe (poolCell x) lam.d ∧ CellLt (poolCell y) lam.c

theorem InReadRange.both_lt_c {s : Nat} {R : RowSystem s} {bd : BaseData R}
    {P : PreorderedParams bd} {b : Nat} {lam : RecordSource P}
    (hlam : SourceValid bd P b lam) {v : Nat} (hrv : lam.r b < v) (hvs : v < s)
    {x y : Label s R} (hx : IsLegalLabel bd v x)
    (hr : InReadRange lam x y) :
    CellLt (poolCell x) lam.c ∧ CellLt (poolCell y) lam.c := by
  have hO0_v : lam.O 0 ≤ v := Nat.le_of_lt (Nat.lt_trans hlam.O0_lt_r hrv)
  obtain ⟨pc, Ac, hc_eq, hc_val⟩ := hlam.c_pos
  have hd_v : CellValid bd v lam.d := hlam.d_valid.mono_time hO0_v hvs
  have hc_v : CellValid bd v lam.c := by rw [hc_eq]; exact hc_val.mono_time hO0_v hvs
  exact ⟨CellValid.le_lt_trans hx.cell_valid hd_v hc_v hr.1 hlam.d_lt_c, hr.2⟩

/-- Core 2-prefix command witness `(7.1)` (`\eqref{read}`, `reading.tex` lines 36–53)
    parameterized by the guarded sign test `B_sign` (`B^+` or `B^-`). -/
def readCommandWitness {s : Nat} {R : RowSystem s} {bd : BaseData R}
    {P : PreorderedParams bd} (b : Nat)
    (B_sign : PrefixTest (P.sys.prod (LabelPairSys bd)))
    (lam : RecordSource P) (v : Nat) (x y : Label s R) (T : Nat → Nat) (W : R.M) : Prop :=
  InAct bd W ∧
  (match lam.c with | .bot => False | .pos _ Ac => R.Fix W Ac.a0) ∧
  R.act W (lam.O 0) = v ∧
  R.act W (lam.O 1) = T 1 ∧
  R.act W (lam.PO b) < T 2 ∧
  ∀ J : R.M, InAct bd J → R.act J (T 2) < s →
    ¬ ∃ u1 u2 u3 u4 u5 u6 : Label s R × Label s R,
      (LabelPairSys bd).ValidAt (R.act J (actSeq R W lam.PO 0)) u1 ∧
      (LabelPairSys bd).ValidAt (R.act J (actSeq R W lam.PO 0)) u2 ∧
      (LabelPairSys bd).ValidAt (R.act J (actSeq R W lam.PO 0)) u3 ∧
      (LabelPairSys bd).ValidAt (R.act J (actSeq R W lam.PO 0)) u4 ∧
      (LabelPairSys bd).ValidAt (R.act J (actSeq R W lam.PO 0)) u5 ∧
      (LabelPairSys bd).ValidAt (R.act J (actSeq R W lam.PO 0)) u6 ∧
      CostChain6 bd (R.act J (actSeq R W lam.PO 0))
        ((LabelPairSys bd).actParam (actSeq R W lam.PO 0)
          (poolSlot v x (actSeq R W lam.PO 0) (R.bat W lam.P_row),
           poolSlot v y (actSeq R W lam.PO 0) R.id) J)
        u1 u2 u3 u4 u5 u6 ∧
      (∀ H ∈ pairLowQualTests bd, H.holds u1 (actSeq R J (actSeq R W lam.PO))) ∧
      (∀ H ∈ pairLowQualTests bd, H.holds u2 (actSeq R J (actSeq R W lam.PO))) ∧
      (∀ H ∈ pairLowQualTests bd, H.holds u3 (actSeq R J (actSeq R W lam.PO))) ∧
      (∀ H ∈ pairLowQualTests bd, H.holds u4 (actSeq R J (actSeq R W lam.PO))) ∧
      (∀ H ∈ pairLowQualTests bd, H.holds u5 (actSeq R J (actSeq R W lam.PO))) ∧
      (∀ H ∈ pairLowQualTests bd, H.holds u6 (actSeq R J (actSeq R W lam.PO))) ∧
      (PrefixTest.reject B_sign).holds
        (P.sys.actParam (actSeq R W lam.PO 0)
          (P.sys.slot (lam.O 0) lam.p_param (actSeq R W lam.PO 0) W) J, u6)
        (actSeq R J (actSeq R W lam.PO))

/-- Raw positive reading `R^+(Z(λ, v), x, y; T)` (`reading.tex` lines 33–44). -/
def rawReadPos {s : Nat} {R : RowSystem s} {bd : BaseData R}
    {P : PreorderedParams bd} (φ : Formula (P.prod (LabelPairParams bd)))
    (lam : RecordSource P) (v : Nat) (x y : Label s R) (T : Nat → Nat) : Prop :=
  InReadRange lam x y ∧
  ∃ W : R.M, readCommandWitness (readPrefixLen φ) (guardedPos φ) lam v x y T W

/-- Raw negative reading `R^-(Z(λ, v), x, y; T)` (`reading.tex` lines 33–44). -/
def rawReadNeg {s : Nat} {R : RowSystem s} {bd : BaseData R}
    {P : PreorderedParams bd} (φ : Formula (P.prod (LabelPairParams bd)))
    (lam : RecordSource P) (v : Nat) (x y : Label s R) (T : Nat → Nat) : Prop :=
  InReadRange lam x y →
  ∃ W : R.M, readCommandWitness (readPrefixLen φ) (guardedNeg φ) lam v x y T W

/-! ### Proofs of All Parts of `Lemma 7.1` (`read:test`, `reading.tex` lines 61–104) -/

/-- `Lemma 7.1` Part A: Witness monotonicity in `(x, y)` and terminal bound `T 2`
    (`reading.tex` lines 68–70). -/
theorem readWitness_mono_and_up {s : Nat} {R : RowSystem s} {bd : BaseData R}
    {P : PreorderedParams bd} {b : Nat}
    (B_sign : PrefixTest (P.sys.prod (LabelPairSys bd)))
    {lam : RecordSource P} (hlam : SourceValid bd P b lam)
    {v w : Nat} {T : Nat → Nat} (hvs : v < s) (hT2_w : T 2 ≤ w) (hws : w < s)
    {x₁ x₂ y₁ y₂ : Label s R}
    (hx₁ : IsLegalLabel bd v x₁) (hx₂ : IsLegalLabel bd v x₂)
    (hy₁ : IsLegalLabel bd v y₁) (hy₂ : IsLegalLabel bd v y₂)
    (hlex : LabelLe bd v x₁ x₂) (hley : LabelLe bd v y₁ y₂)
    {W : R.M} (hw : readCommandWitness b B_sign lam v x₁ y₁ T W) :
    readCommandWitness b B_sign lam v x₂ y₂ (setAt T 2 w) W := by
  rcases hw with ⟨hWin, hfixW, hWO0, hWO1, hWCb, hcmd⟩
  have h1ne2 : (1 : Nat) ≠ 2 := by decide
  refine ⟨hWin, hfixW, hWO0, ?_, ?_, ?_⟩
  · simp [setAt, h1ne2, hWO1]
  · simp only [setAt, ↓reduceIte]; omega
  · intro J hJ hJw ⟨u1, u2, u3, u4, u5, u6, hv1, hv2, hv3, hv4, hv5, hv6,
      hchain, hH1, hH2, hH3, hH4, hH5, hH6, hKB⟩
    simp only [setAt, ↓reduceIte] at hJw
    have hJT2 : R.act J (T 2) < s := by
      have hm := R.act_mono J hT2_w (by omega); omega
    let C := actSeq R W lam.PO
    have hC0_le_Cb : C 0 ≤ C b := by
      dsimp [C, actSeq]
      exact R.act_mono W (hlam.edge_b.2.1.entry_le_entry (Nat.zero_le b) (Nat.le_refl b))
        (Nat.le_of_lt hlam.r_lt_sat)
    have hC0_s : C 0 < s := by dsimp [C, actSeq] at hC0_le_Cb ⊢; omega
    have hWP_v : R.act (R.bat W lam.P_row) v = C 0 := by
      rw [← hWO0]
      have hO0_s : lam.O 0 ≤ s := by have := hlam.edge_b.1.entry_lt_sat (Nat.zero_le b); omega
      rw [R.act_bat_act W lam.P_row hO0_s, ← hlam.po_eq 0 (Nat.zero_le b)]
      rfl
    have hv_le_C0 : v ≤ C 0 := by
      have := R.act_infl (R.bat W lam.P_row) v (by omega)
      omega
    have hWP_in : InAct bd (R.bat W lam.P_row) := hWin.bat hlam.inAct_P
    let u_old : Label s R × Label s R :=
      (poolSlot v x₁ (C 0) (R.bat W lam.P_row), poolSlot v y₁ (C 0) R.id)
    let u_new : Label s R × Label s R :=
      (poolSlot v x₂ (C 0) (R.bat W lam.P_row), poolSlot v y₂ (C 0) R.id)
    have hu_old_val : (LabelPairSys bd).ValidAt (C 0) u_old :=
      ⟨(hx₁.slot_legal hWP_in (by omega) hC0_s).1,
       (hy₁.slot_legal (InAct.id bd) (by rw [R.act_id v (by omega)]; exact hv_le_C0) hC0_s).1⟩
    have hu_new_val : (LabelPairSys bd).ValidAt (C 0) u_new :=
      ⟨(hx₂.slot_legal hWP_in (by omega) hC0_s).1,
       (hy₂.slot_legal (InAct.id bd) (by rw [R.act_id v (by omega)]; exact hv_le_C0) hC0_s).1⟩
    have hu_le : PairLe bd (C 0) u_old u_new :=
      ⟨LabelLe.slot hx₁ hx₂ hlex hWP_in (by omega) hC0_s,
       LabelLe.slot hy₁ hy₂ hley (InAct.id bd)
         (by rw [R.act_id v (by omega)]; exact hv_le_C0) hC0_s⟩
    have hJC0_s : R.act J (C 0) < s := by
      have hm := R.act_mono J (Nat.le_trans hC0_le_Cb (Nat.le_of_lt hWCb)) (by omega)
      exact Nat.lt_of_le_of_lt hm hJT2
    have hJu_le : PairLe bd (R.act J (C 0))
        ((LabelPairSys bd).actParam (C 0) u_old J)
        ((LabelPairSys bd).actParam (C 0) u_new J) :=
      PairLe.slot hu_old_val hu_new_val hu_le hJ (Nat.le_refl _) hJC0_s
    apply hcmd J hJ hJT2
    exact ⟨u1, u2, u3, u4, u5, u6, hv1, hv2, hv3, hv4, hv5, hv6,
      ⟨PairLe.trans hJu_le hchain.1, hchain.2⟩,
      hH1, hH2, hH3, hH4, hH5, hH6, hKB⟩

/-- `Lemma 7.1` Part B: Covariance under `L ∈ Act` (`W ↦ L ⊳ W`, using
    `((L ⊳ W) ⊳ (L ⊳ P)) L = L (W ⊳ P)`, `reading.tex` lines 70–76). -/
theorem readWitness_cov {s : Nat} {R : RowSystem s} {bd : BaseData R}
    {P : PreorderedParams bd} {b : Nat}
    (B_sign : PrefixTest (P.sys.prod (LabelPairSys bd)))
    (hb_rk : 1 + B_sign.rk ≤ b) (hb1 : 1 ≤ b)
    {lam : RecordSource P} (hlam : SourceValid bd P b lam)
    {T : Nat → Nat} (hpre : IsPrefix s 2 T)
    {x y : Label s R} (hx : IsLegalLabel bd (T 0) x) (hy : IsLegalLabel bd (T 0) y)
    {L : R.M} (hL : InAct bd L) (hLT2 : R.act L (T 2) < s)
    {W : R.M} (hw : readCommandWitness b B_sign lam (T 0) x y T W) :
    readCommandWitness b B_sign (actSource L lam) (R.act L (T 0))
      (poolSlot (T 0) x (R.act L (T 0)) L)
      (poolSlot (T 0) y (R.act L (T 0)) L)
      (actSeq R L T) (R.bat L W) := by
  rcases hw with ⟨hWin, hfixW, hWO0, hWO1, hWCb, hcmd⟩
  obtain ⟨pc, Ac, hc_eq, hc_val⟩ := hlam.c_pos
  have hWin' : InAct bd (R.bat L W) := hL.bat hWin
  have hT2_s : T 2 < s := hpre.2
  have hT0_s : T 0 < s := hpre.entry_lt_sat (Nat.zero_le 2)
  have hO0_s : lam.O 0 ≤ s := by have := hlam.edge_b.1.entry_lt_sat (Nat.zero_le b); omega
  have hO1_s : lam.O 1 ≤ s := by have := hlam.edge_b.1.entry_lt_sat hb1; omega
  have hPOb_s : lam.PO b ≤ s := by have := hlam.r_lt_sat; omega
  refine ⟨hWin', ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [actSource]; rw [hc_eq]
    rw [hc_eq] at hfixW
    exact R.fix_bat L W (by dsimp [CellValid] at hc_val; omega) hfixW
  · dsimp [actSource, actSeq]
    rw [R.act_bat_act L W hO0_s, hWO0]
  · dsimp [actSource, actSeq]
    rw [R.act_bat_act L W hO1_s, hWO1]
  · dsimp [actSource, actSeq]
    rw [R.act_bat_act L W hPOb_s]
    exact R.act_strict_of_target_lt_sat L hWCb (by omega) hLT2
  · intro J hJ hJLT2 ⟨u1, u2, u3, u4, u5, u6, hv1, hv2, hv3, hv4, hv5, hv6,
      hchain, hH1, hH2, hH3, hH4, hH5, hH6, hKB⟩
    dsimp [actSeq] at hJLT2
    have hJL_in : InAct bd (R.comp J L) := hJ.comp hL
    have hJL_T2 : R.act (R.comp J L) (T 2) < s := by
      rw [R.act_comp J L (T 2) (by omega)]; exact hJLT2
    let C := actSeq R W lam.PO
    let C' := actSeq R (R.bat L W) (actSource L lam).PO
    have hC'_eq : ∀ i, i ≤ b → C' i = R.act L (C i) := by
      intro i hi
      dsimp [C', C, actSource, actSeq]
      have hPOi_s : lam.PO i ≤ s := by have := hlam.edge_b.2.1.entry_lt_sat hi; omega
      exact R.act_bat_act L W hPOi_s
    have hC'0 : C' 0 = R.act L (C 0) := hC'_eq 0 (Nat.zero_le b)
    have hC0_le_Cb : C 0 ≤ C b := by
      dsimp [C, actSeq]
      exact R.act_mono W (hlam.edge_b.2.1.entry_le_entry (Nat.zero_le b) (Nat.le_refl b)) hPOb_s
    have hCb_eq : C b = R.act W (lam.PO b) := rfl
    have hC0_s : C 0 < s := by omega
    have hLC0_s : R.act L (C 0) < s := by
      have hm := R.act_mono L (Nat.le_trans hC0_le_Cb (Nat.le_of_lt (by rw [hCb_eq]; exact hWCb)))
        (by omega)
      exact Nat.lt_of_le_of_lt hm hLT2
    have hJLC0_s : R.act J (C' 0) < s := by
      rw [hC'0]
      have hLCb_lt : R.act L (C b) < R.act L (T 2) :=
        R.act_strict_of_target_lt_sat L (by rw [hCb_eq]; exact hWCb) (by omega) hLT2
      have hLC0_le : R.act L (C 0) ≤ R.act L (C b) := R.act_mono L hC0_le_Cb (by omega)
      have hm := R.act_mono J (Nat.le_trans hLC0_le (Nat.le_of_lt hLCb_lt)) (by omega)
      exact Nat.lt_of_le_of_lt hm hJLT2
    have hJC'0_eq : R.act J (C' 0) = R.act (R.comp J L) (C 0) := by
      rw [hC'0, ← R.act_comp J L (C 0) (by omega)]
    have hWP_T0 : R.act (R.bat W lam.P_row) (T 0) = C 0 := by
      rw [← hWO0, R.act_bat_act W lam.P_row hO0_s, ← hlam.po_eq 0 (Nat.zero_le b)]; rfl
    have hT0_le_C0 : T 0 ≤ C 0 := by
      have := R.act_infl (R.bat W lam.P_row) (T 0) (by omega); omega
    have hW'P'_LT0 : R.act (R.bat (R.bat L W) (R.bat L lam.P_row)) (R.act L (T 0)) = C' 0 := by
      rw [hC'0, ← R.act_comp (R.bat (R.bat L W) (R.bat L lam.P_row)) L (T 0) (by omega),
        R.lemma71_cov_id L W lam.P_row, R.act_comp L (R.bat W lam.P_row) (T 0) (by omega), hWP_T0]
    have hu1_eq :
        poolSlot (R.act L (T 0)) (poolSlot (T 0) x (R.act L (T 0)) L) (C' 0)
          (R.bat (R.bat L W) (R.bat L lam.P_row)) =
        poolSlot (C 0) (poolSlot (T 0) x (C 0) (R.bat W lam.P_row)) (C' 0) L := by
      rw [hx.slot_comp hL (hWin'.bat (hL.bat hlam.inAct_P)) (Nat.le_refl _)
        (by rw [hW'P'_LT0]; exact Nat.le_refl _) (by rw [hC'0]; exact hLC0_s)]
      rw [R.lemma71_cov_id L W lam.P_row, hC'0]
      exact (hx.slot_comp (hWin.bat hlam.inAct_P) hL (by rw [hWP_T0]; exact Nat.le_refl _)
        (Nat.le_refl _) hLC0_s).symm
    have hLT0_s : R.act L (T 0) < s := by
      have hm := R.act_mono L (hpre.entry_le_entry (Nat.zero_le 2) (Nat.le_refl 2)) (by omega)
      exact Nat.lt_of_le_of_lt hm hLT2
    have hu2_eq :
        poolSlot (R.act L (T 0)) (poolSlot (T 0) y (R.act L (T 0)) L) (C' 0) R.id =
        poolSlot (C 0) (poolSlot (T 0) y (C 0) R.id) (C' 0) L := by
      have lhs_step :
          poolSlot (R.act L (T 0)) (poolSlot (T 0) y (R.act L (T 0)) L) (C' 0) R.id =
          poolSlot (T 0) y (R.act L (C 0)) L := by
        rw [hy.slot_comp hL (InAct.id bd) (Nat.le_refl _)
          (by rw [R.act_id _ (by omega), hC'0]; exact R.act_mono L hT0_le_C0 (by omega))
          (by rw [hC'0]; exact hLC0_s), R.id_comp, hC'0]
      have rhs_step :
          poolSlot (C 0) (poolSlot (T 0) y (C 0) R.id) (C' 0) L =
          poolSlot (T 0) y (R.act L (C 0)) L := by
        rw [hC'0, hy.slot_comp (InAct.id bd) hL
          (by rw [R.act_id _ (by omega)]; exact hT0_le_C0) (Nat.le_refl _) hLC0_s, R.comp_id]
      exact lhs_step.trans rhs_step.symm
    let u_orig : Label s R × Label s R :=
      (poolSlot (T 0) x (C 0) (R.bat W lam.P_row), poolSlot (T 0) y (C 0) R.id)
    have hu_orig_val : (LabelPairSys bd).ValidAt (C 0) u_orig :=
      ⟨(hx.slot_legal (hWin.bat hlam.inAct_P) (by rw [hWP_T0]; exact Nat.le_refl _) hC0_s).1,
       (hy.slot_legal (InAct.id bd) (by rw [R.act_id _ (by omega)]; exact hT0_le_C0) hC0_s).1⟩
    have hJu_eq :
        (LabelPairSys bd).actParam (C' 0)
          (poolSlot (R.act L (T 0)) (poolSlot (T 0) x (R.act L (T 0)) L) (C' 0)
            (R.bat (R.bat L W) (R.bat L lam.P_row)),
           poolSlot (R.act L (T 0)) (poolSlot (T 0) y (R.act L (T 0)) L) (C' 0) R.id) J =
        (LabelPairSys bd).actParam (C 0) u_orig (R.comp J L) := by
      rw [hu1_eq, hu2_eq]
      have hC'0_eq2 : C' 0 = R.act L (C 0) := hC'0
      revert hJLC0_s
      rw [hC'0_eq2]
      intro hJLC0_s'
      exact (LabelPairSys bd).actParam_comp hu_orig_val hL hJ
        (by rw [R.act_comp J L (C 0) (by omega)]; exact hJLC0_s')
    have hp_eq :
        P.sys.actParam (C' 0)
          (P.sys.slot (R.act L (lam.O 0)) (P.sys.actParam (lam.O 0) lam.p_param L) (C' 0) (R.bat L W)) J =
        P.sys.actParam (C 0) (P.sys.slot (lam.O 0) lam.p_param (C 0) W) (R.comp J L) := by
      have h1 : P.sys.slot (R.act L (lam.O 0)) (P.sys.actParam (lam.O 0) lam.p_param L) (C' 0) (R.bat L W) =
          P.sys.slot (lam.O 0) lam.p_param (C' 0) (R.comp (R.bat L W) L) :=
        P.sys.slot_comp hlam.param_valid hL hWin' (Nat.le_refl _)
          (by rw [R.act_bat_act L W hO0_s, hWO0, hC'0]; exact R.act_mono L hT0_le_C0 (by omega))
          (by rw [hC'0]; exact hLC0_s)
      rw [h1, R.bat_comp_self L W]
      unfold SlotSystem.actParam
      rw [P.sys.slot_comp hlam.param_valid (hL.comp hWin) hJ
        (by rw [R.act_comp L W (lam.O 0) hO0_s, hWO0, hC'0]; exact R.act_mono L hT0_le_C0 (by omega))
        (Nat.le_refl _) hJLC0_s]
      rw [P.sys.slot_comp hlam.param_valid hWin hJL_in
        (by rw [hWO0]; exact hT0_le_C0) (Nat.le_refl _)
        (by rw [← hJC'0_eq]; exact hJLC0_s)]
      rw [hJC'0_eq, R.comp_assoc]
    have hseq_eq : ∀ i, i ≤ b → actSeq R J C' i = actSeq R (R.comp J L) C i := by
      intro i hi
      dsimp [actSeq]
      rw [hC'_eq i hi]
      have hCi_le : C i ≤ C b := by
        dsimp [C, actSeq]
        exact R.act_mono W (hlam.edge_b.2.1.entry_le_entry hi (Nat.le_refl b)) hPOb_s
      exact (R.act_comp J L (C i) (by omega)).symm
    have hH_rk : ∀ H ∈ pairLowQualTests bd, H.rk ≤ b := by
      intro H hH
      rcases List.mem_append.mp hH with h1 | h2
      · rcases List.mem_map.mp h1 with ⟨D, hD, hHD⟩
        rw [← hHD]; have := PrefixTest.mem_rk_le_maxRank hD; rw [maxRank_lowQual] at this
        have hr : (D.wk (Z := LabelSlotSystem bd)).rk = D.rk := rfl; omega
      · rcases List.mem_map.mp h2 with ⟨D, hD, hHD⟩
        rw [← hHD]; have := PrefixTest.mem_rk_le_maxRank hD; rw [maxRank_lowQual] at this
        have hr : (D.snd (P := LabelSlotSystem bd)).rk = D.rk := rfl; omega
    apply hcmd (R.comp J L) hJL_in hJL_T2
    refine ⟨u1, u2, u3, u4, u5, u6,
      by rwa [← hJC'0_eq], by rwa [← hJC'0_eq], by rwa [← hJC'0_eq],
      by rwa [← hJC'0_eq], by rwa [← hJC'0_eq], by rwa [← hJC'0_eq],
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change CostChain6 bd (R.act (R.comp J L) (C 0))
          ((LabelPairSys bd).actParam (C 0) u_orig (R.comp J L)) u1 u2 u3 u4 u5 u6
      rw [← hJC'0_eq, ← hJu_eq]; exact hchain
    · intro H hH; exact H.ext_eq (fun i hi => hseq_eq i (Nat.le_trans hi (hH_rk H hH))) (hH1 H hH)
    · intro H hH; exact H.ext_eq (fun i hi => hseq_eq i (Nat.le_trans hi (hH_rk H hH))) (hH2 H hH)
    · intro H hH; exact H.ext_eq (fun i hi => hseq_eq i (Nat.le_trans hi (hH_rk H hH))) (hH3 H hH)
    · intro H hH; exact H.ext_eq (fun i hi => hseq_eq i (Nat.le_trans hi (hH_rk H hH))) (hH4 H hH)
    · intro H hH; exact H.ext_eq (fun i hi => hseq_eq i (Nat.le_trans hi (hH_rk H hH))) (hH5 H hH)
    · intro H hH; exact H.ext_eq (fun i hi => hseq_eq i (Nat.le_trans hi (hH_rk H hH))) (hH6 H hH)
    · rw [← hp_eq]
      exact (PrefixTest.reject B_sign).ext_eq
        (fun i hi => hseq_eq i (Nat.le_trans hi hb_rk)) hKB

/-- `Lemma 7.1` Part C: `\eqref{back}` (`reading.tex` lines 76–81):
    When `Fix(L, a_c)` holds (and `L r(λ) < s`), any reading witness `W` for `Lλ` at any common
    admissible time `v` yields witness `W · L` for `λ` at `v`! -/
theorem readWitness_back {s : Nat} {R : RowSystem s} {bd : BaseData R}
    {P : PreorderedParams bd} {b : Nat} (hb1 : 1 ≤ b)
    (B_sign : PrefixTest (P.sys.prod (LabelPairSys bd)))
    {lam : RecordSource P} (hlam : SourceValid bd P b lam)
    {pc : Nat} {Ac : Marker6} (hc_eq : lam.c = .pos pc Ac)
    {L : R.M} (hL : InAct bd L) (hfixL : R.Fix L Ac.a0) (hLr : R.act L (lam.r b) < s)
    {v : Nat} {T : Nat → Nat} (hvs : v < s) (hT2_s : T 2 < s)
    {x : Label s R} (_hx : IsLegalLabel bd v x) {y : Label s R}
    {W : R.M} (hw : readCommandWitness b B_sign (actSource L lam) v x y T W) :
    readCommandWitness b B_sign lam v x y T (R.comp W L) := by
  rcases hw with ⟨hWin, hfixW, hWO0, hWO1, hWCb, hcmd⟩
  obtain ⟨pc0, Ac0, hc0, hc_val⟩ := hlam.c_pos
  rw [hc_eq] at hc0; injection hc0 with hp0 hA0; subst hp0; subst hA0
  have hAc0_s : Ac.a0 ≤ s := by dsimp [CellValid] at hc_val; omega
  have hfixW_Ac : R.Fix W Ac.a0 := by
    dsimp [actSource] at hfixW; rw [hc_eq] at hfixW
    dsimp [actCell, Marker6.act] at hfixW
    exact R.fix_mono (R.act_infl L Ac.a0 hAc0_s) hfixW
  have hWL_in : InAct bd (R.comp W L) := hWin.comp hL
  have hWL_fix : R.Fix (R.comp W L) Ac.a0 := R.fix_comp hAc0_s hfixW_Ac hfixL
  have hO0_s : lam.O 0 ≤ s := by have := hlam.edge_b.1.entry_lt_sat (Nat.zero_le b); omega
  have hO1_s : lam.O 1 ≤ s := by have := hlam.edge_b.1.entry_lt_sat hb1; omega
  have hPO_le : ∀ i, lam.PO i ≤ s := by
    intro i
    by_cases hib : i ≤ b
    · exact Nat.le_of_lt (hlam.edge_b.2.1.entry_lt_sat hib)
    · rw [hlam.clamp_PO i (by omega)]; exact Nat.le_refl s
  have hC_eq : actSeq R (R.comp W L) lam.PO = actSeq R W (actSource L lam).PO := by
    funext i; dsimp [actSource, actSeq]; exact R.act_comp W L (lam.PO i) (hPO_le i)
  have hbat_eq : R.bat (R.comp W L) lam.P_row = R.bat W (R.bat L lam.P_row) :=
    R.comp_bat W L lam.P_row
  have hC0_s : actSeq R (R.comp W L) lam.PO 0 < s := by
    rw [hC_eq]
    have hLlam := hlam.act hL hLr
    have hle : (actSource L lam).PO 0 ≤ (actSource L lam).PO b :=
      hLlam.edge_b.2.1.entry_le_entry (Nat.zero_le b) (Nat.le_refl b)
    have hm := R.act_mono W hle (by have := hLlam.r_lt_sat; omega)
    dsimp [actSeq] at hWCb ⊢; omega
  have hp_eq :
      P.sys.slot (lam.O 0) lam.p_param (actSeq R (R.comp W L) lam.PO 0) (R.comp W L) =
      P.sys.slot (R.act L (lam.O 0)) (P.sys.actParam (lam.O 0) lam.p_param L)
        (actSeq R W (actSource L lam).PO 0) W := by
    rw [← hC_eq]
    have hv_le : R.act (R.comp W L) (lam.O 0) ≤ actSeq R (R.comp W L) lam.PO 0 := by
      rw [R.act_comp W L (lam.O 0) hO0_s]
      have h1 : R.act W (R.act L (lam.O 0)) = v := hWO0
      rw [h1, hC_eq]
      have hWP_v : R.act (R.bat W (R.bat L lam.P_row)) v = actSeq R W (actSource L lam).PO 0 := by
        have hLlam := hlam.act hL hLr
        rw [← h1]
        have hLO0_s : R.act L (lam.O 0) ≤ s := R.act_le_sat L (lam.O 0) hO0_s
        have hO0_L : (actSource L lam).O 0 ≤ s := hLO0_s
        change R.act (R.bat W (actSource L lam).P_row) (R.act W ((actSource L lam).O 0)) = _
        rw [R.act_bat_act W _ hO0_L, ← hLlam.po_eq 0 (Nat.zero_le b)]; rfl
      have := R.act_infl (R.bat W (R.bat L lam.P_row)) v (by omega)
      omega
    unfold SlotSystem.actParam
    exact (P.sys.slot_comp hlam.param_valid hL hWin (Nat.le_refl _)
      (by rw [← R.act_comp W L (lam.O 0) hO0_s]; exact hv_le) hC0_s).symm
  refine ⟨hWL_in, by rw [hc_eq]; exact hWL_fix, ?_, ?_, ?_, ?_⟩
  · rw [R.act_comp W L (lam.O 0) hO0_s]; exact hWO0
  · rw [R.act_comp W L (lam.O 1) hO1_s]; exact hWO1
  · rw [R.act_comp W L (lam.PO b) (hPO_le b)]; exact hWCb
  · intro J hJ hJT2
    rw [hp_eq, hC_eq, hbat_eq]
    exact hcmd J hJ hJT2

/-- Range equivalence for `\eqref{back}` when `Fix(L, a_c)`: `L d = d` and `b < L c ↔ b < c`
    (`labels.tex` line 75 & `reading.tex` line 78). -/
theorem inReadRange_back_iff {s : Nat} {R : RowSystem s} {bd : BaseData R}
    {P : PreorderedParams bd} {b : Nat} {lam : RecordSource P}
    (hlam : SourceValid bd P b lam)
    {pc : Nat} {Ac : Marker6} (hc_eq : lam.c = .pos pc Ac)
    {L : R.M} (hfixL : R.Fix L Ac.a0) (x y : Label s R) :
    InReadRange (actSource L lam) x y ↔ InReadRange lam x y := by
  obtain ⟨pc0, Ac0, hc0, hc_val⟩ := hlam.c_pos
  rw [hc_eq] at hc0; injection hc0 with hp0 hA0; subst hp0; subst hA0
  have hd_lt : CellLt lam.d (.pos pc Ac) := by have := hlam.d_lt_c; rwa [hc_eq] at this
  have hLd : actCell R L lam.d = lam.d := actCell_fix_of_lt_pos hlam.d_valid hc_val hd_lt hfixL
  dsimp [InReadRange, actSource]
  rw [hLd, hc_eq, cellLt_fix_ac_iff hc_val hfixL (poolCell y)]

/-- Top-level `rawReadPos`/`rawReadNeg` back-implication (`Lemma 7.1` `\eqref{back}`). -/
theorem rawRead_back {s : Nat} {R : RowSystem s} {bd : BaseData R}
    {P : PreorderedParams bd} (φ : Formula (P.prod (LabelPairParams bd)))
    {lam : RecordSource P} (hlam : SourceValid bd P (readPrefixLen φ) lam)
    {pc : Nat} {Ac : Marker6} (hc_eq : lam.c = .pos pc Ac)
    {L : R.M} (hL : InAct bd L) (hfixL : R.Fix L Ac.a0)
    (hLr : R.act L (lam.r (readPrefixLen φ)) < s)
    {v : Nat} {T : Nat → Nat} (hvs : v < s) (hT2_s : T 2 < s)
    {x : Label s R} (hx : IsLegalLabel bd v x) {y : Label s R} :
    (rawReadPos φ (actSource L lam) v x y T → rawReadPos φ lam v x y T) ∧
    (rawReadNeg φ (actSource L lam) v x y T → rawReadNeg φ lam v x y T) := by
  have hb1 : 1 ≤ readPrefixLen φ := by have := (readPrefixLen_bounds φ).1; omega
  have hr_iff := inReadRange_back_iff hlam hc_eq hfixL x y
  exact ⟨fun ⟨hr, W, hw⟩ =>
      ⟨hr_iff.mp hr, R.comp W L, readWitness_back hb1 (guardedPos φ) hlam hc_eq hL hfixL hLr hvs hT2_s hx hw⟩,
    fun h hr =>
      let ⟨W, hw⟩ := h (hr_iff.mpr hr)
      ⟨R.comp W L, readWitness_back hb1 (guardedNeg φ) hlam hc_eq hL hfixL hLr hvs hT2_s hx hw⟩⟩

/-- `Lemma 7.1` Part D (`Fix(L, u)` invariance with `r(λ) < u ≤ s`, `reading.tex` lines 83–104):
    Includes saturation `W u = s` AND later-slot saturation `J u = s`! -/
theorem readWitness_fix_iff {s : Nat} {R : RowSystem s} {bd : BaseData R}
    {P : PreorderedParams bd} {b : Nat}
    (B_sign : PrefixTest (P.sys.prod (LabelPairSys bd)))
    {lam : RecordSource P} (hlam : SourceValid bd P b lam)
    {u : Nat} (hru : lam.r b < u) (hus : u ≤ s)
    {L : R.M} (hL : InAct bd L) (hfixL : R.Fix L u)
    {v : Nat} {T : Nat → Nat} (hvs : v < s) (hT2_s : T 2 < s)
    {x : Label s R} (hx : IsLegalLabel bd v x) {y : Label s R} (W : R.M) :
    readCommandWitness b B_sign (actSource L lam) v x y T W ↔
      readCommandWitness b B_sign lam v x y T W := by
  rw [actSource_fix_fields hlam hL hru hus hfixL]
  suffices hslot_eq :
      InAct bd W → R.act W (lam.O 0) = v → R.act W (lam.PO b) < T 2 →
      poolSlot v x (R.act W (lam.PO 0)) (R.bat W (R.bat L lam.P_row)) =
        poolSlot v x (R.act W (lam.PO 0)) (R.bat W lam.P_row) by
    constructor <;> intro ⟨h1, h2, h3, h4, h5, h6⟩
    · refine ⟨h1, h2, h3, h4, h5, ?_⟩
      dsimp only [actSeq] at h6 ⊢
      rwa [hslot_eq h1 h3 h5] at h6
    · refine ⟨h1, h2, h3, h4, h5, ?_⟩
      dsimp only [actSeq] at h6 ⊢
      rwa [← hslot_eq h1 h3 h5] at h6
  intro hWin hWO0 hWCb
  let C0 := R.act W (lam.PO 0)
  have hPO0_le_b : lam.PO 0 ≤ lam.PO b :=
    hlam.edge_b.2.1.entry_le_entry (Nat.zero_le b) (Nat.le_refl b)
  have hC0_le_Cb : C0 ≤ R.act W (lam.PO b) :=
    R.act_mono W hPO0_le_b (Nat.le_of_lt hlam.r_lt_sat)
  have hCb_s : R.act W (lam.PO b) < s := by omega
  have hC0_s : C0 < s := by omega
  have hCb_lt_Wu : R.act W (lam.PO b) < R.act W u :=
    R.act_strict_lt W hru hus hCb_s
  have hC0_lt_Wu : C0 < R.act W u := by omega
  have hv_lt_C0 : v < C0 := by
    have hPO0_s : lam.PO 0 < s := hlam.edge_b.2.1.entry_lt_sat (Nat.zero_le b)
    rw [← hWO0]
    exact R.act_strict_of_target_lt_sat W (hlam.O_lt_PO (Nat.zero_le b) (Nat.zero_le b))
      (by omega) hC0_s
  have hWL_in : InAct bd (R.bat W L) := hWin.bat hL
  have hfix_WL : R.Fix (R.bat W L) (R.act W u) := R.fix_bat W L hus hfixL
  have hWL_v : R.act (R.bat W L) v = v := hfix_WL v (by omega)
  have hWL_C0 : R.act (R.bat W L) C0 = C0 := hfix_WL C0 hC0_lt_Wu
  have hWP_v : R.act (R.bat W lam.P_row) v = C0 := by
    rw [← hWO0]
    have hO0_s : lam.O 0 ≤ s := by have := hlam.edge_b.1.entry_lt_sat (Nat.zero_le b); omega
    rw [R.act_bat_act W lam.P_row hO0_s, ← hlam.po_eq 0 (Nat.zero_le b)]
  have hWP_in : InAct bd (R.bat W lam.P_row) := hWin.bat hlam.inAct_P
  have hWL_x : poolSlot v x v (R.bat W L) = x := by
    rw [hx.slot_fix hWL_in (R.fix_mono (by omega) hfix_WL) (by omega) hvs, hx.slot_id]
  have hWPx_leg : IsLegalLabel bd C0 (poolSlot v x C0 (R.bat W lam.P_row)) :=
    (hx.slot_legal hWP_in (by omega) hC0_s).1
  have hWL_WPx :
      poolSlot C0 (poolSlot v x C0 (R.bat W lam.P_row)) C0 (R.bat W L) =
        poolSlot v x C0 (R.bat W lam.P_row) := by
    rw [hWPx_leg.slot_fix hWL_in (R.fix_mono (by omega) hfix_WL) (by omega) hC0_s,
      hWPx_leg.slot_id]
  rw [R.bat_distrib W L lam.P_row]
  conv => lhs; rw [← hWL_x]
  have hbat2_C0 : R.act (R.bat (R.bat W L) (R.bat W lam.P_row)) v = C0 := by
    conv => lhs; rw [← hWL_v]
    rw [R.act_bat_act (R.bat W L) (R.bat W lam.P_row) (by omega), hWP_v, hWL_C0]
  rw [hx.slot_comp hWL_in (hWL_in.bat hWP_in) (by omega) (by omega) hC0_s]
  rw [R.bat_comp_self (R.bat W L) (R.bat W lam.P_row)]
  rw [← hx.slot_comp hWP_in hWL_in (by rw [hWP_v]; exact Nat.le_refl _)
    (by rw [hWL_C0]; exact Nat.le_refl _) hC0_s]
  exact hWL_WPx

/-- **`Lemma 7.1` (`read:test`, `reading.tex` lines 61–104)**:
    `Fix(L, u)` invariance (`r(λ) < u ≤ s`) in present and ALL subsequent slots `(w, J)`,
    even when `W u = s` or `J u = s` saturates! -/
theorem lemma71_read_invariance_all_slots {s : Nat} {R : RowSystem s} {bd : BaseData R}
    {P : PreorderedParams bd} (φ : Formula (P.prod (LabelPairParams bd)))
    {lam : RecordSource P} (hlam : SourceValid bd P (readPrefixLen φ) lam)
    {u : Nat} (hru : lam.r (readPrefixLen φ) < u) (hus : u ≤ s)
    {L : R.M} (hL : InAct bd L) (hfixL : R.Fix L u)
    {w : Nat} {J : R.M} (hJ : InAct bd J) (hJr : R.act J (lam.r (readPrefixLen φ)) < s)
    (hws : w < s) {T : Nat → Nat} (hT2_s : T 2 < s)
    {x : Label s R} (hx : IsLegalLabel bd w x) {y : Label s R} :
    (rawReadPos φ (actSource J (actSource L lam)) w x y T ↔
      rawReadPos φ (actSource J lam) w x y T) ∧
    (rawReadNeg φ (actSource J (actSource L lam)) w x y T ↔
      rawReadNeg φ (actSource J lam) w x y T) := by
  have hJLO0 : R.act (R.comp J L) (lam.O 0) < s := by
    have hO0_s : lam.O 0 ≤ s := by
      have := hlam.edge_b.1.entry_lt_sat (Nat.zero_le _); omega
    rw [R.act_comp J L (lam.O 0) hO0_s, hfixL (lam.O 0) (Nat.lt_trans hlam.O0_lt_r hru)]
    have hm := R.act_mono J (Nat.le_of_lt hlam.O0_lt_r) (Nat.le_of_lt hlam.r_lt_sat)
    exact Nat.lt_of_le_of_lt hm hJr
  rw [actSource_conj hlam hL hJ hJLO0]
  have hJlam : SourceValid bd P (readPrefixLen φ) (actSource J lam) := hlam.act hJ hJr
  have hJr_lt_Ju : (actSource J lam).r (readPrefixLen φ) < R.act J u :=
    R.act_strict_lt J hru hus hJr
  have hJu_s : R.act J u ≤ s := R.act_le_sat J u hus
  have hJL_in : InAct bd (R.bat J L) := hJ.bat hL
  have hfix_JL : R.Fix (R.bat J L) (R.act J u) := R.fix_bat J L hus hfixL
  have hrange_eq :
      InReadRange (actSource (R.bat J L) (actSource J lam)) x y ↔
        InReadRange (actSource J lam) x y := by
    rw [actSource_fix_fields hJlam hJL_in hJr_lt_Ju hJu_s hfix_JL]
    exact Iff.rfl
  constructor
  · dsimp [rawReadPos]
    rw [hrange_eq]
    exact ⟨fun ⟨hr, W, hw⟩ =>
        ⟨hr, W, (readWitness_fix_iff (guardedPos φ) hJlam hJr_lt_Ju hJu_s hJL_in hfix_JL hws hT2_s hx W).mp hw⟩,
      fun ⟨hr, W, hw⟩ =>
        ⟨hr, W, (readWitness_fix_iff (guardedPos φ) hJlam hJr_lt_Ju hJu_s hJL_in hfix_JL hws hT2_s hx W).mpr hw⟩⟩
  · dsimp [rawReadNeg]
    rw [hrange_eq]
    exact ⟨fun h hr =>
        let ⟨W, hw⟩ := h hr
        ⟨W, (readWitness_fix_iff (guardedNeg φ) hJlam hJr_lt_Ju hJu_s hJL_in hfix_JL hws hT2_s hx W).mp hw⟩,
      fun h hr =>
        let ⟨W, hw⟩ := h hr
        ⟨W, (readWitness_fix_iff (guardedNeg φ) hJlam hJr_lt_Ju hJu_s hJL_in hfix_JL hws hT2_s hx W).mpr hw⟩⟩

/-! ### §7.2 Stored Qualification Bits `S_1, S_2` `(7.2)`, `Lemma 7.2`, and `Proposition 7.3` -/

/-- Raw rejection `K R^+(Z(λ, T_0), x, y; T)` (rank 3). -/
def rawRejectPos {s : Nat} {R : RowSystem s} {bd : BaseData R}
    {P : PreorderedParams bd} (φ : Formula (P.prod (LabelPairParams bd)))
    (lam : RecordSource P) (x y : Label s R) (T : Nat → Nat) : Prop :=
  ∀ J : R.M, InAct bd J → R.act J (T 3) < s →
    ¬ rawReadPos φ (actSource J lam) (R.act J (T 0))
        (poolSlot (T 0) x (R.act J (T 0)) J)
        (poolSlot (T 0) y (R.act J (T 0)) J)
        (actSeq R J T)

/-- Raw rejection `K R^-(Z(λ, T_0), x, y; T)` (rank 3). -/
def rawRejectNeg {s : Nat} {R : RowSystem s} {bd : BaseData R}
    {P : PreorderedParams bd} (φ : Formula (P.prod (LabelPairParams bd)))
    (lam : RecordSource P) (x y : Label s R) (T : Nat → Nat) : Prop :=
  ∀ J : R.M, InAct bd J → R.act J (T 3) < s →
    ¬ rawReadNeg φ (actSource J lam) (R.act J (T 0))
        (poolSlot (T 0) x (R.act J (T 0)) J)
        (poolSlot (T 0) y (R.act J (T 0)) J)
        (actSeq R J T)

/-- Raw clash command `L_0 = [x, y < c; H_x, H_y, R^+, R^-]` (rank 3, `reading.tex` line 115). -/
def rawL0 {s : Nat} {R : RowSystem s} {bd : BaseData R}
    {P : PreorderedParams bd} (φ : Formula (P.prod (LabelPairParams bd)))
    (lam : RecordSource P) (T : Nat → Nat) : Prop :=
  ∀ J : R.M, InAct bd J → R.act J (T 3) < s →
    ¬ ∃ x y : Label s R,
      IsLegalLabel bd (R.act J (T 0)) x ∧
      IsLegalLabel bd (R.act J (T 0)) y ∧
      CellLt (poolCell x) (actCell R J lam.c) ∧
      CellLt (poolCell y) (actCell R J lam.c) ∧
      (∀ H ∈ lowQualTests bd, H.holds x (actSeq R J T)) ∧
      (∀ H ∈ lowQualTests bd, H.holds y (actSeq R J T)) ∧
      rawReadPos φ (actSource J lam) (R.act J (T 0)) x y (actSeq R J T) ∧
      rawReadNeg φ (actSource J lam) (R.act J (T 0)) x y (actSeq R J T)

/-- Raw clash rejection `D_1 = K L_0` (rank 4, `reading.tex` line 116). -/
def rawD1 {s : Nat} {R : RowSystem s} {bd : BaseData R}
    {P : PreorderedParams bd} (φ : Formula (P.prod (LabelPairParams bd)))
    (lam : RecordSource P) (T : Nat → Nat) : Prop :=
  ∀ J : R.M, InAct bd J → R.act J (T 4) < s →
    ¬ rawL0 φ (actSource J lam) (actSeq R J T)

/-- Raw dual-rejection command `D_2 = [x, y < c; H_x, H_y, KR^+, KR^-]` (rank 4, `reading.tex` line 116). -/
def rawD2 {s : Nat} {R : RowSystem s} {bd : BaseData R}
    {P : PreorderedParams bd} (φ : Formula (P.prod (LabelPairParams bd)))
    (lam : RecordSource P) (T : Nat → Nat) : Prop :=
  ∀ J : R.M, InAct bd J → R.act J (T 4) < s →
    ¬ ∃ x y : Label s R,
      IsLegalLabel bd (R.act J (T 0)) x ∧
      IsLegalLabel bd (R.act J (T 0)) y ∧
      CellLt (poolCell x) (actCell R J lam.c) ∧
      CellLt (poolCell y) (actCell R J lam.c) ∧
      (∀ H ∈ lowQualTests bd, H.holds x (actSeq R J T)) ∧
      (∀ H ∈ lowQualTests bd, H.holds y (actSeq R J T)) ∧
      rawRejectPos φ (actSource J lam) x y (actSeq R J T) ∧
      rawRejectNeg φ (actSource J lam) x y (actSeq R J T)

/-- Indexed `D_i` (`isOne = true` for `D_1`, `isOne = false` for `D_2`, both of rank 4). -/
def rawDi {s : Nat} {R : RowSystem s} {bd : BaseData R}
    {P : PreorderedParams bd} (φ : Formula (P.prod (LabelPairParams bd)))
    (isOne : Bool) (lam : RecordSource P) (T : Nat → Nat) : Prop :=
  if isOne then rawD1 φ lam T else rawD2 φ lam T

/-- Stored bit `S_i(Z(λ, v))` (`i = 1, 2`, `reading.tex` eq. (7.2) `\eqref{store}`). -/
def rawStoreBit {s : Nat} {R : RowSystem s} {bd : BaseData R}
    {P : PreorderedParams bd} (φ : Formula (P.prod (LabelPairParams bd)))
    (isOne : Bool) (lam : RecordSource P) (v : Nat) : Prop :=
  match lam.c with
  | .bot => False
  | .pos _ Ac =>
      ∃ W : R.M, InAct bd W ∧ R.Fix W Ac.a0 ∧
        lam.r (readPrefixLen φ) < R.act W Ac.a0 ∧
        R.act W Ac.a5 < v ∧
        rawDi φ isOne lam (actSeq R W Ac.get)

/-! ### Extensionality, Covariance, Back-Implication, and `Fix`-Invariance of `D_i` & `S_i` -/

theorem rawRead_ext {s : Nat} {R : RowSystem s} {bd : BaseData R}
    {P : PreorderedParams bd} (φ : Formula (P.prod (LabelPairParams bd)))
    (lam : RecordSource P) (v : Nat) (x y : Label s R)
    {T₁ T₂ : Nat → Nat} (heq : ∀ j, j ≤ 2 → T₁ j = T₂ j) :
    (rawReadPos φ lam v x y T₁ ↔ rawReadPos φ lam v x y T₂) ∧
    (rawReadNeg φ lam v x y T₁ ↔ rawReadNeg φ lam v x y T₂) := by
  have hw_iff : ∀ B_sign W,
      readCommandWitness (readPrefixLen φ) B_sign lam v x y T₁ W ↔
        readCommandWitness (readPrefixLen φ) B_sign lam v x y T₂ W := by
    intro B_sign W
    dsimp [readCommandWitness]
    rw [heq 1 (by decide), heq 2 (by decide)]
  exact ⟨⟨fun ⟨hr, W, hw⟩ => ⟨hr, W, (hw_iff _ W).mp hw⟩,
          fun ⟨hr, W, hw⟩ => ⟨hr, W, (hw_iff _ W).mpr hw⟩⟩,
         ⟨fun h hr => let ⟨W, hw⟩ := h hr; ⟨W, (hw_iff _ W).mp hw⟩,
          fun h hr => let ⟨W, hw⟩ := h hr; ⟨W, (hw_iff _ W).mpr hw⟩⟩⟩

theorem rawL0_ext {s : Nat} {R : RowSystem s} {bd : BaseData R}
    {P : PreorderedParams bd} (φ : Formula (P.prod (LabelPairParams bd)))
    (lam : RecordSource P) {T₁ T₂ : Nat → Nat} (heq : ∀ j, j ≤ 3 → T₁ j = T₂ j) :
    rawL0 φ lam T₁ → rawL0 φ lam T₂ := by
  intro h J hJ hJT3 ⟨x, y, hx, hy, hcx, hcy, hHx, hHy, hp, hn⟩
  rw [← heq 3 (Nat.le_refl 3)] at hJT3
  have h0 : T₁ 0 = T₂ 0 := heq 0 (Nat.zero_le 3)
  have hseq2 : ∀ j, j ≤ 2 → actSeq R J T₂ j = actSeq R J T₁ j := by
    intro j hj; dsimp [actSeq]; rw [heq j (by omega)]
  have hseq1 : ∀ j, j ≤ 1 → actSeq R J T₂ j = actSeq R J T₁ j :=
    fun j hj => hseq2 j (by omega)
  apply h J hJ hJT3
  refine ⟨x, y, by rwa [h0], by rwa [h0], hcx, hcy, ?_, ?_, ?_, ?_⟩
  · intro H hH
    have hrk : H.rk ≤ 1 := by have := PrefixTest.mem_rk_le_maxRank hH; simpa using this
    exact H.ext_eq (fun j hj => hseq1 j (Nat.le_trans hj hrk)) (hHx H hH)
  · intro H hH
    have hrk : H.rk ≤ 1 := by have := PrefixTest.mem_rk_le_maxRank hH; simpa using this
    exact H.ext_eq (fun j hj => hseq1 j (Nat.le_trans hj hrk)) (hHy H hH)
  · rw [h0]; exact (rawRead_ext φ (actSource J lam) (R.act J (T₂ 0)) x y hseq2).1.mp hp
  · rw [h0]; exact (rawRead_ext φ (actSource J lam) (R.act J (T₂ 0)) x y hseq2).2.mp hn

theorem rawDi_ext {s : Nat} {R : RowSystem s} {bd : BaseData R}
    {P : PreorderedParams bd} (φ : Formula (P.prod (LabelPairParams bd)))
    (isOne : Bool) (lam : RecordSource P) {T₁ T₂ : Nat → Nat}
    (heq : ∀ j, j ≤ 4 → T₁ j = T₂ j) :
    rawDi φ isOne lam T₁ → rawDi φ isOne lam T₂ := by
  cases isOne
  · intro h J hJ hJT4 ⟨x, y, hx, hy, hcx, hcy, hHx, hHy, hKp, hKn⟩
    rw [← heq 4 (Nat.le_refl 4)] at hJT4
    have h0 : T₁ 0 = T₂ 0 := heq 0 (Nat.zero_le 4)
    have hseq3 : ∀ j, j ≤ 3 → actSeq R J T₂ j = actSeq R J T₁ j := by
      intro j hj; dsimp [actSeq]; rw [heq j (by omega)]
    apply h J hJ hJT4
    refine ⟨x, y, by rwa [h0], by rwa [h0], hcx, hcy, ?_, ?_, ?_, ?_⟩
    · intro H hH
      have hrk : H.rk ≤ 1 := by have := PrefixTest.mem_rk_le_maxRank hH; simpa using this
      exact H.ext_eq (fun j hj => hseq3 j (by omega)) (hHx H hH)
    · intro H hH
      have hrk : H.rk ≤ 1 := by have := PrefixTest.mem_rk_le_maxRank hH; simpa using this
      exact H.ext_eq (fun j hj => hseq3 j (by omega)) (hHy H hH)
    · intro L hL hLJT3 hp'
      rw [← hseq3 3 (Nat.le_refl 3)] at hLJT3
      apply hKp L hL hLJT3
      dsimp [actSeq] at hp' ⊢
      rw [h0] at hp'
      exact (rawRead_ext φ _ _ _ _ (fun j hj => by
        dsimp [actSeq]; rw [heq j (by omega)])).1.mp hp'
    · intro L hL hLJT3 hn'
      rw [← hseq3 3 (Nat.le_refl 3)] at hLJT3
      apply hKn L hL hLJT3
      dsimp [actSeq] at hn' ⊢
      rw [h0] at hn'
      exact (rawRead_ext φ _ _ _ _ (fun j hj => by
        dsimp [actSeq]; rw [heq j (by omega)])).2.mp hn'
  · intro h J hJ hJT4 hl0
    rw [← heq 4 (Nat.le_refl 4)] at hJT4
    exact h J hJ hJT4 (rawL0_ext φ (actSource J lam)
      (fun j hj => by dsimp [actSeq]; rw [heq j (by omega)]) hl0)

theorem rawL0_cov {s : Nat} {R : RowSystem s} {bd : BaseData R}
    {P : PreorderedParams bd} (φ : Formula (P.prod (LabelPairParams bd)))
    {lam : RecordSource P} (hlam : SourceValid bd P (readPrefixLen φ) lam)
    {T : Nat → Nat} (hpre : IsPrefix s 3 T) (hrT : lam.r (readPrefixLen φ) < T 0)
    {L : R.M} (hL : InAct bd L) :
    rawL0 φ lam T → rawL0 φ (actSource L lam) (actSeq R L T) := by
  have hT_le : ∀ j, j ≤ 3 → T j ≤ s := fun j hj => Nat.le_of_lt (hpre.entry_lt_sat hj)
  intro h J hJ hJLT3 ⟨x, y, hx, hy, hcx, hcy, hHx, hHy, hp, hn⟩
  dsimp [actSeq] at hJLT3 hx hy
  have hJL_T3 : R.act (R.comp J L) (T 3) < s := by
    rw [R.act_comp J L (T 3) (hT_le 3 (Nat.le_refl 3))]; exact hJLT3
  have hJL_O0 : R.act (R.comp J L) (lam.O 0) < s := by
    have hO0_T3 : lam.O 0 ≤ T 3 :=
      Nat.le_trans (Nat.le_of_lt (Nat.lt_trans hlam.O0_lt_r hrT))
        (hpre.entry_le_entry (Nat.zero_le 3) (Nat.le_refl 3))
    exact Nat.lt_of_le_of_lt (R.act_mono (R.comp J L) hO0_T3 (hT_le 3 (Nat.le_refl 3))) hJL_T3
  obtain ⟨pc, Ac, hc_eq, hc_val⟩ := hlam.c_pos
  have hc_JL : actCell R J (actSource L lam).c = actCell R (R.comp J L) lam.c := by
    dsimp [actSource]; rw [hc_eq, actCell_comp hc_val J L]
  have hsrc_JL : actSource J (actSource L lam) = actSource (R.comp J L) lam :=
    (actSource_comp hlam hL hJ hJL_O0).symm
  have hseq_JL : ∀ j, j ≤ 3 → actSeq R J (actSeq R L T) j = actSeq R (R.comp J L) T j := by
    intro j hj; dsimp [actSeq]; rw [R.act_comp J L (T j) (hT_le j hj)]
  have h0_eq : R.act J (R.act L (T 0)) = R.act (R.comp J L) (T 0) :=
    (R.act_comp J L (T 0) (hT_le 0 (Nat.zero_le 3))).symm
  apply h (R.comp J L) (hJ.comp hL) hJL_T3
  refine ⟨x, y, by rwa [← h0_eq], by rwa [← h0_eq], by rwa [← hc_JL], by rwa [← hc_JL],
    ?_, ?_, ?_, ?_⟩
  · intro H hH
    have hrk : H.rk ≤ 1 := by have := PrefixTest.mem_rk_le_maxRank hH; simpa using this
    exact H.ext_eq (fun j hj => hseq_JL j (by omega)) (hHx H hH)
  · intro H hH
    have hrk : H.rk ≤ 1 := by have := PrefixTest.mem_rk_le_maxRank hH; simpa using this
    exact H.ext_eq (fun j hj => hseq_JL j (by omega)) (hHy H hH)
  · rw [← hsrc_JL, ← h0_eq]
    exact (rawRead_ext φ _ _ _ _ (fun j hj => hseq_JL j (by omega))).1.mp hp
  · rw [← hsrc_JL, ← h0_eq]
    exact (rawRead_ext φ _ _ _ _ (fun j hj => hseq_JL j (by omega))).2.mp hn

theorem rawDi_cov {s : Nat} {R : RowSystem s} {bd : BaseData R}
    {P : PreorderedParams bd} (φ : Formula (P.prod (LabelPairParams bd)))
    (isOne : Bool) {lam : RecordSource P}
    (hlam : SourceValid bd P (readPrefixLen φ) lam)
    {T : Nat → Nat} (hpre : IsPrefix s 4 T) (hrT : lam.r (readPrefixLen φ) < T 0)
    {L : R.M} (hL : InAct bd L) :
    rawDi φ isOne lam T → rawDi φ isOne (actSource L lam) (actSeq R L T) := by
  have hT_le : ∀ j, j ≤ 4 → T j ≤ s := fun j hj => Nat.le_of_lt (hpre.entry_lt_sat hj)
  cases isOne
  · -- `rawD2`:
    intro h J hJ hJLT4 ⟨x, y, hx, hy, hcx, hcy, hHx, hHy, hKp, hKn⟩
    dsimp [actSeq] at hJLT4 hx hy
    have hJL_T4 : R.act (R.comp J L) (T 4) < s := by
      rw [R.act_comp J L (T 4) (hT_le 4 (Nat.le_refl 4))]; exact hJLT4
    have hJL_O0 : R.act (R.comp J L) (lam.O 0) < s := by
      have hO0_T4 : lam.O 0 ≤ T 4 :=
        Nat.le_trans (Nat.le_of_lt (Nat.lt_trans hlam.O0_lt_r hrT))
          (hpre.entry_le_entry (Nat.zero_le 4) (Nat.le_refl 4))
      exact Nat.lt_of_le_of_lt (R.act_mono (R.comp J L) hO0_T4 (hT_le 4 (Nat.le_refl 4))) hJL_T4
    obtain ⟨pc, Ac, hc_eq, hc_val⟩ := hlam.c_pos
    have hc_JL : actCell R J (actSource L lam).c = actCell R (R.comp J L) lam.c := by
      dsimp [actSource]; rw [hc_eq, actCell_comp hc_val J L]
    have hsrc_JL : actSource J (actSource L lam) = actSource (R.comp J L) lam :=
      (actSource_comp hlam hL hJ hJL_O0).symm
    have hseq_JL : ∀ j, j ≤ 4 → actSeq R J (actSeq R L T) j = actSeq R (R.comp J L) T j := by
      intro j hj; dsimp [actSeq]; rw [R.act_comp J L (T j) (hT_le j hj)]
    have h0_eq : R.act J (R.act L (T 0)) = R.act (R.comp J L) (T 0) :=
      (R.act_comp J L (T 0) (hT_le 0 (Nat.zero_le 4))).symm
    apply h (R.comp J L) (hJ.comp hL) hJL_T4
    refine ⟨x, y, by rwa [← h0_eq], by rwa [← h0_eq], by rwa [← hc_JL], by rwa [← hc_JL],
      ?_, ?_, ?_, ?_⟩
    · intro H hH
      have hrk : H.rk ≤ 1 := by have := PrefixTest.mem_rk_le_maxRank hH; simpa using this
      exact H.ext_eq (fun j hj => hseq_JL j (by omega)) (hHx H hH)
    · intro H hH
      have hrk : H.rk ≤ 1 := by have := PrefixTest.mem_rk_le_maxRank hH; simpa using this
      exact H.ext_eq (fun j hj => hseq_JL j (by omega)) (hHy H hH)
    · intro K hK hK_T3 hp_K
      have hKT3' : R.act K (actSeq R J (actSeq R L T) 3) < s := by
        rwa [hseq_JL 3 (by decide)]
      apply hKp K hK hKT3'
      rw [hsrc_JL]
      change rawReadPos φ (actSource K (actSource (R.comp J L) lam))
        (R.act K (actSeq R J (actSeq R L T) 0)) _ _ (actSeq R K (actSeq R J (actSeq R L T)))
      have h0_s2 : actSeq R J (actSeq R L T) 0 = actSeq R (R.comp J L) T 0 :=
        hseq_JL 0 (Nat.zero_le 4)
      rw [h0_s2]
      exact (rawRead_ext φ _ _ _ _ (fun j hj => by
        show R.act K (actSeq R J (actSeq R L T) j) = R.act K (actSeq R (R.comp J L) T j)
        rw [hseq_JL j (by omega)])).1.mpr hp_K
    · intro K hK hK_T3 hn_K
      have hKT3' : R.act K (actSeq R J (actSeq R L T) 3) < s := by
        rwa [hseq_JL 3 (by decide)]
      apply hKn K hK hKT3'
      rw [hsrc_JL]
      change rawReadNeg φ (actSource K (actSource (R.comp J L) lam))
        (R.act K (actSeq R J (actSeq R L T) 0)) _ _ (actSeq R K (actSeq R J (actSeq R L T)))
      have h0_s2 : actSeq R J (actSeq R L T) 0 = actSeq R (R.comp J L) T 0 :=
        hseq_JL 0 (Nat.zero_le 4)
      rw [h0_s2]
      exact (rawRead_ext φ _ _ _ _ (fun j hj => by
        show R.act K (actSeq R J (actSeq R L T) j) = R.act K (actSeq R (R.comp J L) T j)
        rw [hseq_JL j (by omega)])).2.mpr hn_K
  · -- `rawD1 = K L_0`:
    intro h J hJ hJLT4 hl0
    dsimp [actSeq] at hJLT4
    have hJL_T4 : R.act (R.comp J L) (T 4) < s := by
      rw [R.act_comp J L (T 4) (hT_le 4 (Nat.le_refl 4))]; exact hJLT4
    have hJL_O0 : R.act (R.comp J L) (lam.O 0) < s := by
      have hO0_T4 : lam.O 0 ≤ T 4 :=
        Nat.le_trans (Nat.le_of_lt (Nat.lt_trans hlam.O0_lt_r hrT))
          (hpre.entry_le_entry (Nat.zero_le 4) (Nat.le_refl 4))
      exact Nat.lt_of_le_of_lt (R.act_mono (R.comp J L) hO0_T4 (hT_le 4 (Nat.le_refl 4))) hJL_T4
    have hsrc_JL : actSource J (actSource L lam) = actSource (R.comp J L) lam :=
      (actSource_comp hlam hL hJ hJL_O0).symm
    have hseq_JL : ∀ j, j ≤ 3 → actSeq R J (actSeq R L T) j = actSeq R (R.comp J L) T j := by
      intro j hj; dsimp [actSeq]; rw [R.act_comp J L (T j) (hT_le j (by omega))]
    rw [hsrc_JL] at hl0
    exact h (R.comp J L) (hJ.comp hL) hJL_T4 (rawL0_ext φ _ hseq_JL hl0)

/-- **`reading.tex` lines 130–137**:
    If `Fix(L, a_c)`, truth of `D_i` for `Lλ` implies truth for `λ` at the same common
    admissible prefix (`r(Lλ) < T 0`): each reading occurs inside two commands in `D_i`,
    so the two reversals preserve the direction of `rawRead_back`! -/
theorem rawDi_back {s : Nat} {R : RowSystem s} {bd : BaseData R}
    {P : PreorderedParams bd} (φ : Formula (P.prod (LabelPairParams bd)))
    (isOne : Bool) {lam : RecordSource P}
    (hlam : SourceValid bd P (readPrefixLen φ) lam)
    {pc : Nat} {Ac : Marker6} (hc_eq : lam.c = .pos pc Ac)
    {L : R.M} (hL : InAct bd L) (hfixL : R.Fix L Ac.a0)
    {T : Nat → Nat} (hpre : IsPrefix s 4 T)
    (hrLT : (actSource L lam).r (readPrefixLen φ) < T 0) :
    rawDi φ isOne (actSource L lam) T → rawDi φ isOne lam T := by
  obtain ⟨pc0, Ac0, hc0, hc_val⟩ := hlam.c_pos
  rw [hc_eq] at hc0; injection hc0 with hp0 hA0; subst hp0; subst hA0
  have hAc0_s : Ac.a0 ≤ s := by dsimp [CellValid] at hc_val; omega
  have hT0_s : T 0 < s := hpre.entry_lt_sat (Nat.zero_le 4)
  have hLr : R.act L (lam.r (readPrefixLen φ)) < s := Nat.lt_trans hrLT hT0_s
  cases isOne
  · -- `rawD2`: two command reversals (`D_2` and `K R^±`)!
    intro hD2 J hJ hJT4 ⟨x, y, hx, hy, hcx, hcy, hHx, hHy, hKp, hKn⟩
    have hJT0_s : R.act J (T 0) < s := by
      have hm := R.act_mono J (hpre.entry_le_entry (Nat.zero_le 4) (Nat.le_refl 4))
        (by have := hpre.2; omega)
      exact Nat.lt_of_le_of_lt hm hJT4
    have hJLO0_s : R.act (R.comp J L) (lam.O 0) < s := by
      have hLO0_lt : R.act L (lam.O 0) < T 0 :=
        Nat.lt_trans ((hlam.act hL hLr).O0_lt_r) hrLT
      have hO0_s : lam.O 0 ≤ s := by have := hlam.edge_b.1.entry_lt_sat (Nat.zero_le _); omega
      rw [R.act_comp J L (lam.O 0) hO0_s]
      exact Nat.lt_of_lt_of_le (R.act_strict_of_target_lt_sat J hLO0_lt (by omega) hJT0_s)
        (Nat.le_of_lt hJT0_s)
    --Wait: `lt_of_lt_of_le` with `le_of_lt` gives `< s`!
    have hJr_s : R.act J (lam.r (readPrefixLen φ)) < s := by
      have hinfl := R.act_infl L (lam.r (readPrefixLen φ)) (Nat.le_of_lt hlam.r_lt_sat)
      have hm := R.act_mono J (Nat.le_of_lt (Nat.lt_of_le_of_lt hinfl hrLT)) (by omega)
      exact Nat.lt_of_le_of_lt hm hJT0_s
    have hJlam : SourceValid bd P (readPrefixLen φ) (actSource J lam) := hlam.act hJ hJr_s
    have hJc_eq : (actSource J lam).c = .pos (R.act J pc) (Ac.act R J) := by
      dsimp [actSource]; rw [hc_eq]; rfl
    have hJc_val : CellValid bd (R.act J (T 0)) (.pos (R.act J pc) (Ac.act R J)) :=
      (hc_val.act hJ (Nat.le_refl _) (by
        have hm := R.act_mono J (Nat.le_of_lt hlam.O0_lt_r) (Nat.le_of_lt hlam.r_lt_sat)
        exact Nat.lt_of_le_of_lt hm hJr_s)).mono_time
        (R.act_mono J (Nat.le_trans (Nat.le_of_lt hlam.O0_lt_r)
          (Nat.le_trans (R.act_infl L _ (Nat.le_of_lt hlam.r_lt_sat)) (Nat.le_of_lt hrLT)))
          (by omega))
        hJT0_s
    have hJL_fix : R.Fix (R.bat J L) (Ac.act R J).a0 := R.fix_bat J L hAc0_s hfixL
    have hJlc_eq : actCell R J (actSource L lam).c = actCell R (R.bat J L) (.pos (R.act J pc) (Ac.act R J)) := by
      dsimp [actSource]; rw [hc_eq]
      rw [← actCell_comp hc_val J L, ← R.bat_comp_self J L, actCell_comp hc_val (R.bat J L) J]
      rfl
    apply hD2 J hJ hJT4
    refine ⟨x, y, hx, hy, ?_, ?_, hHx, hHy, ?_, ?_⟩
    · rw [hJlc_eq]; rw [hc_eq] at hcx
      exact (cellLt_fix_ac_iff hJc_val hJL_fix (poolCell x)).mpr hcx
    · rw [hJlc_eq]; rw [hc_eq] at hcy
      exact (cellLt_fix_ac_iff hJc_val hJL_fix (poolCell y)).mpr hcy
    · intro K hK hKJT3 hp_L
      apply hKp K hK hKJT3
      -- At level `K` of `J`: `K(J(Lλ)) = (K ⊳ (J ⊳ L))(K(Jλ))`!
      have hKJ_in : InAct bd (R.comp K J) := hK.comp hJ
      have hJT3_s : R.act J (T 3) < s := by
        have hm := R.act_mono J (hpre.entry_le_entry (by decide : 3 ≤ 4) (Nat.le_refl 4))
          (by have := hpre.2; omega)
        exact Nat.lt_of_le_of_lt hm hJT4
      have hKJT0_s : R.act K (R.act J (T 0)) < s := by
        have hJT_pre : IsPrefix s 3 (actSeq R J T) := (hpre.take (by decide)).act R J hJT3_s
        have hm := R.act_mono K (hJT_pre.entry_le_entry (Nat.zero_le 3) (Nat.le_refl 3))
          (by have := hJT_pre.2; omega)
        exact Nat.lt_of_le_of_lt hm hKJT3
      have hKJT2_s : R.act K (R.act J (T 2)) < s := by
        have hJT_pre : IsPrefix s 3 (actSeq R J T) := (hpre.take (by decide)).act R J hJT3_s
        have hm := R.act_mono K (hJT_pre.entry_le_entry (by decide : 2 ≤ 3) (Nat.le_refl 3))
          (by have := hJT_pre.2; omega)
        exact Nat.lt_of_le_of_lt hm hKJT3
      have hKJr_s : R.act K ((actSource J lam).r (readPrefixLen φ)) < s := by
        have hJr_JT0 : R.act J (lam.r (readPrefixLen φ)) < R.act J (T 0) := by
          have hinfl := R.act_infl L (lam.r (readPrefixLen φ)) (Nat.le_of_lt hlam.r_lt_sat)
          exact R.act_strict_of_target_lt_sat J (Nat.lt_of_le_of_lt hinfl hrLT) (by omega) hJT0_s
        exact Nat.lt_of_lt_of_le
          (R.act_strict_of_target_lt_sat K hJr_JT0 (by omega) hKJT0_s) (Nat.le_of_lt hKJT0_s)
      have hKJlam : SourceValid bd P (readPrefixLen φ) (actSource K (actSource J lam)) :=
        hJlam.act hK hKJr_s
      have hKJL_r_s : R.act (R.bat K (R.bat J L)) ((actSource K (actSource J lam)).r (readPrefixLen φ)) < s := by
        dsimp [RecordSource.r, actSource, actSeq]
        have hJrb_s : R.act J (lam.PO (readPrefixLen φ)) ≤ s :=
          R.act_le_sat J (lam.PO (readPrefixLen φ)) (Nat.le_of_lt hlam.r_lt_sat)
        rw [R.act_bat_act K (R.bat J L) hJrb_s,
          R.act_bat_act J L (Nat.le_of_lt hlam.r_lt_sat)]
        have hJLT0 : R.act J (R.act L (lam.PO (readPrefixLen φ))) < R.act J (T 0) :=
          R.act_strict_of_target_lt_sat J hrLT (by omega) hJT0_s
        exact Nat.lt_of_lt_of_le
          (R.act_strict_of_target_lt_sat K hJLT0 (by omega) hKJT0_s) (Nat.le_of_lt hKJT0_s)
      have hsrc_eq : actSource K (actSource J (actSource L lam)) =
          actSource (R.bat K (R.bat J L)) (actSource K (actSource J lam)) := by
        rw [actSource_conj hlam hL hJ hJLO0_s]
        have hKJL_O0 : R.act (R.comp K (R.bat J L)) ((actSource J lam).O 0) < s := by
          dsimp [actSource, actSeq]
          have hJO0_s : R.act J (lam.O 0) ≤ s :=
            R.act_le_sat J (lam.O 0) (Nat.le_of_lt (hlam.edge_b.1.entry_lt_sat (Nat.zero_le _)))
          rw [R.act_comp K (R.bat J L) _ hJO0_s,
            R.act_bat_act J L (by have := hlam.edge_b.1.entry_lt_sat (Nat.zero_le _); omega)]
          have hLO0_T0 : R.act L (lam.O 0) < T 0 := Nat.lt_trans (hlam.act hL hLr).O0_lt_r hrLT
          have hJLO0_JT0 := R.act_strict_of_target_lt_sat J hLO0_T0 (by omega) hJT0_s
          exact Nat.lt_of_lt_of_le
            (R.act_strict_of_target_lt_sat K hJLO0_JT0 (by omega) hKJT0_s) (Nat.le_of_lt hKJT0_s)
        exact actSource_conj hJlam (hJ.bat hL) hK hKJL_O0
      rw [hsrc_eq] at hp_L
      have hKJc_eq : (actSource K (actSource J lam)).c =
          .pos (R.act K (R.act J pc)) ((Ac.act R J).act R K) := by
        dsimp [actSource]; rw [hc_eq]; rfl
      have hKJL_fix : R.Fix (R.bat K (R.bat J L)) ((Ac.act R J).act R K).a0 :=
        R.fix_bat K (R.bat J L) (by dsimp [CellValid] at hJc_val; omega) hJL_fix
      have hKx_leg : IsLegalLabel bd (R.act K (R.act J (T 0)))
          (poolSlot (R.act J (T 0)) x (R.act K (R.act J (T 0))) K) :=
        (hx.slot_legal hK (Nat.le_refl _) hKJT0_s).1
      exact (rawRead_back φ hKJlam hKJc_eq (hK.bat (hJ.bat hL)) hKJL_fix hKJL_r_s
        hKJT0_s hKJT2_s hKx_leg).1 hp_L
    · intro K hK hKJT3 hn_L
      apply hKn K hK hKJT3
      have hJT3_s : R.act J (T 3) < s := by
        have hm := R.act_mono J (hpre.entry_le_entry (by decide : 3 ≤ 4) (Nat.le_refl 4))
          (by have := hpre.2; omega)
        exact Nat.lt_of_le_of_lt hm hJT4
      have hKJT0_s : R.act K (R.act J (T 0)) < s := by
        have hJT_pre : IsPrefix s 3 (actSeq R J T) := (hpre.take (by decide)).act R J hJT3_s
        have hm := R.act_mono K (hJT_pre.entry_le_entry (Nat.zero_le 3) (Nat.le_refl 3))
          (by have := hJT_pre.2; omega)
        exact Nat.lt_of_le_of_lt hm hKJT3
      have hKJT2_s : R.act K (R.act J (T 2)) < s := by
        have hJT_pre : IsPrefix s 3 (actSeq R J T) := (hpre.take (by decide)).act R J hJT3_s
        have hm := R.act_mono K (hJT_pre.entry_le_entry (by decide : 2 ≤ 3) (Nat.le_refl 3))
          (by have := hJT_pre.2; omega)
        exact Nat.lt_of_le_of_lt hm hKJT3
      have hKJr_s : R.act K ((actSource J lam).r (readPrefixLen φ)) < s := by
        have hJr_JT0 : R.act J (lam.r (readPrefixLen φ)) < R.act J (T 0) := by
          have hinfl := R.act_infl L (lam.r (readPrefixLen φ)) (Nat.le_of_lt hlam.r_lt_sat)
          exact R.act_strict_of_target_lt_sat J (Nat.lt_of_le_of_lt hinfl hrLT) (by omega) hJT0_s
        exact Nat.lt_of_lt_of_le
          (R.act_strict_of_target_lt_sat K hJr_JT0 (by omega) hKJT0_s) (Nat.le_of_lt hKJT0_s)
      have hKJlam : SourceValid bd P (readPrefixLen φ) (actSource K (actSource J lam)) :=
        hJlam.act hK hKJr_s
      have hKJL_r_s : R.act (R.bat K (R.bat J L)) ((actSource K (actSource J lam)).r (readPrefixLen φ)) < s := by
        dsimp [RecordSource.r, actSource, actSeq]
        have hJrb_s : R.act J (lam.PO (readPrefixLen φ)) ≤ s :=
          R.act_le_sat J (lam.PO (readPrefixLen φ)) (Nat.le_of_lt hlam.r_lt_sat)
        rw [R.act_bat_act K (R.bat J L) hJrb_s,
          R.act_bat_act J L (Nat.le_of_lt hlam.r_lt_sat)]
        have hJLT0 : R.act J (R.act L (lam.PO (readPrefixLen φ))) < R.act J (T 0) :=
          R.act_strict_of_target_lt_sat J hrLT (by omega) hJT0_s
        exact Nat.lt_of_lt_of_le
          (R.act_strict_of_target_lt_sat K hJLT0 (by omega) hKJT0_s) (Nat.le_of_lt hKJT0_s)
      have hsrc_eq : actSource K (actSource J (actSource L lam)) =
          actSource (R.bat K (R.bat J L)) (actSource K (actSource J lam)) := by
        rw [actSource_conj hlam hL hJ hJLO0_s]
        have hKJL_O0 : R.act (R.comp K (R.bat J L)) ((actSource J lam).O 0) < s := by
          dsimp [actSource, actSeq]
          have hJO0_s : R.act J (lam.O 0) ≤ s :=
            R.act_le_sat J (lam.O 0) (Nat.le_of_lt (hlam.edge_b.1.entry_lt_sat (Nat.zero_le _)))
          rw [R.act_comp K (R.bat J L) _ hJO0_s,
            R.act_bat_act J L (by have := hlam.edge_b.1.entry_lt_sat (Nat.zero_le _); omega)]
          have hLO0_T0 : R.act L (lam.O 0) < T 0 := Nat.lt_trans (hlam.act hL hLr).O0_lt_r hrLT
          have hJLO0_JT0 := R.act_strict_of_target_lt_sat J hLO0_T0 (by omega) hJT0_s
          exact Nat.lt_of_lt_of_le
            (R.act_strict_of_target_lt_sat K hJLO0_JT0 (by omega) hKJT0_s) (Nat.le_of_lt hKJT0_s)
        exact actSource_conj hJlam (hJ.bat hL) hK hKJL_O0
      rw [hsrc_eq] at hn_L
      have hKJc_eq : (actSource K (actSource J lam)).c =
          .pos (R.act K (R.act J pc)) ((Ac.act R J).act R K) := by
        dsimp [actSource]; rw [hc_eq]; rfl
      have hKJL_fix : R.Fix (R.bat K (R.bat J L)) ((Ac.act R J).act R K).a0 :=
        R.fix_bat K (R.bat J L) (by dsimp [CellValid] at hJc_val; omega) hJL_fix
      have hKx_leg : IsLegalLabel bd (R.act K (R.act J (T 0)))
          (poolSlot (R.act J (T 0)) x (R.act K (R.act J (T 0))) K) :=
        (hx.slot_legal hK (Nat.le_refl _) hKJT0_s).1
      exact (rawRead_back φ hKJlam hKJc_eq (hK.bat (hJ.bat hL)) hKJL_fix hKJL_r_s
        hKJT0_s hKJT2_s hKx_leg).2 hn_L
  · -- `rawD1 = K L_0`: two command reversals (`K` and `L_0`)!
    intro hD1 J hJ hJT4 hl0_orig
    apply hD1 J hJ hJT4
    intro K hK hKJT3 ⟨x, y, hx, hy, hcx, hcy, hHx, hHy, hp_L, hn_L⟩
    have hJT0_s : R.act J (T 0) < s := by
      have hm := R.act_mono J (hpre.entry_le_entry (Nat.zero_le 4) (Nat.le_refl 4))
        (by have := hpre.2; omega)
      exact Nat.lt_of_le_of_lt hm hJT4
    have hJT3_s : R.act J (T 3) < s := by
      have hm := R.act_mono J (hpre.entry_le_entry (by decide : 3 ≤ 4) (Nat.le_refl 4))
        (by have := hpre.2; omega)
      exact Nat.lt_of_le_of_lt hm hJT4
    have hJT_pre : IsPrefix s 3 (actSeq R J T) := (hpre.take (by decide)).act R J hJT3_s
    have hKJT0_s : R.act K (R.act J (T 0)) < s := by
      have hm := R.act_mono K (hJT_pre.entry_le_entry (Nat.zero_le 3) (Nat.le_refl 3))
        (by have := hJT_pre.2; omega)
      exact Nat.lt_of_le_of_lt hm hKJT3
    have hKJT2_s : R.act K (R.act J (T 2)) < s := by
      have hm := R.act_mono K (hJT_pre.entry_le_entry (by decide : 2 ≤ 3) (Nat.le_refl 3))
        (by have := hJT_pre.2; omega)
      exact Nat.lt_of_le_of_lt hm hKJT3
    have hJr_s : R.act J (lam.r (readPrefixLen φ)) < s := by
      have hinfl := R.act_infl L (lam.r (readPrefixLen φ)) (Nat.le_of_lt hlam.r_lt_sat)
      have hm := R.act_mono J (Nat.le_of_lt (Nat.lt_of_le_of_lt hinfl hrLT)) (by omega)
      exact Nat.lt_of_le_of_lt hm hJT0_s
    have hJlam : SourceValid bd P (readPrefixLen φ) (actSource J lam) := hlam.act hJ hJr_s
    have hKJr_s : R.act K ((actSource J lam).r (readPrefixLen φ)) < s := by
      have hJr_JT0 : R.act J (lam.r (readPrefixLen φ)) < R.act J (T 0) := by
        have hinfl := R.act_infl L (lam.r (readPrefixLen φ)) (Nat.le_of_lt hlam.r_lt_sat)
        exact R.act_strict_of_target_lt_sat J (Nat.lt_of_le_of_lt hinfl hrLT) (by omega) hJT0_s
      exact Nat.lt_of_lt_of_le
        (R.act_strict_of_target_lt_sat K hJr_JT0 (by omega) hKJT0_s) (Nat.le_of_lt hKJT0_s)
    have hKJlam : SourceValid bd P (readPrefixLen φ) (actSource K (actSource J lam)) :=
      hJlam.act hK hKJr_s
    have hJLO0_s : R.act (R.comp J L) (lam.O 0) < s := by
      have hLO0_lt : R.act L (lam.O 0) < T 0 := Nat.lt_trans ((hlam.act hL hLr).O0_lt_r) hrLT
      have hO0_s : lam.O 0 ≤ s := by have := hlam.edge_b.1.entry_lt_sat (Nat.zero_le _); omega
      rw [R.act_comp J L (lam.O 0) hO0_s]
      exact Nat.lt_of_lt_of_le (R.act_strict_of_target_lt_sat J hLO0_lt (by omega) hJT0_s)
        (Nat.le_of_lt hJT0_s)
    have hsrc_eq : actSource K (actSource J (actSource L lam)) =
        actSource (R.bat K (R.bat J L)) (actSource K (actSource J lam)) := by
      rw [actSource_conj hlam hL hJ hJLO0_s]
      have hKJL_O0 : R.act (R.comp K (R.bat J L)) ((actSource J lam).O 0) < s := by
        dsimp [actSource, actSeq]
        have hJO0_s : R.act J (lam.O 0) ≤ s :=
          R.act_le_sat J (lam.O 0) (Nat.le_of_lt (hlam.edge_b.1.entry_lt_sat (Nat.zero_le _)))
        rw [R.act_comp K (R.bat J L) _ hJO0_s,
          R.act_bat_act J L (by have := hlam.edge_b.1.entry_lt_sat (Nat.zero_le _); omega)]
        have hLO0_T0 : R.act L (lam.O 0) < T 0 := Nat.lt_trans (hlam.act hL hLr).O0_lt_r hrLT
        have hJLO0_JT0 := R.act_strict_of_target_lt_sat J hLO0_T0 (by omega) hJT0_s
        exact Nat.lt_of_lt_of_le
          (R.act_strict_of_target_lt_sat K hJLO0_JT0 (by omega) hKJT0_s) (Nat.le_of_lt hKJT0_s)
      exact actSource_conj hJlam (hJ.bat hL) hK hKJL_O0
    have hKJL_r_s : R.act (R.bat K (R.bat J L)) ((actSource K (actSource J lam)).r (readPrefixLen φ)) < s := by
      dsimp [RecordSource.r, actSource, actSeq]
      have hJrb_s : R.act J (lam.PO (readPrefixLen φ)) ≤ s :=
        R.act_le_sat J (lam.PO (readPrefixLen φ)) (Nat.le_of_lt hlam.r_lt_sat)
      rw [R.act_bat_act K (R.bat J L) hJrb_s,
        R.act_bat_act J L (Nat.le_of_lt hlam.r_lt_sat)]
      have hJLT0 : R.act J (R.act L (lam.PO (readPrefixLen φ))) < R.act J (T 0) :=
        R.act_strict_of_target_lt_sat J hrLT (by omega) hJT0_s
      exact Nat.lt_of_lt_of_le
        (R.act_strict_of_target_lt_sat K hJLT0 (by omega) hKJT0_s) (Nat.le_of_lt hKJT0_s)
    have hKJc_eq : (actSource K (actSource J lam)).c =
        .pos (R.act K (R.act J pc)) ((Ac.act R J).act R K) := by
      dsimp [actSource]; rw [hc_eq]; rfl
    have hKJc_val : CellValid bd (R.act K (R.act J (T 0)))
        (.pos (R.act K (R.act J pc)) ((Ac.act R J).act R K)) := by
      have hJc_val0 := hc_val.act hJ (Nat.le_refl _) (by
        have hm := R.act_mono J (Nat.le_of_lt hlam.O0_lt_r) (Nat.le_of_lt hlam.r_lt_sat)
        exact Nat.lt_of_le_of_lt hm hJr_s)
      have hJc_T0 := hJc_val0.mono_time
        (R.act_mono J (Nat.le_trans (Nat.le_of_lt hlam.O0_lt_r)
          (Nat.le_trans (R.act_infl L _ (Nat.le_of_lt hlam.r_lt_sat)) (Nat.le_of_lt hrLT)))
          (by omega)) hJT0_s
      exact hJc_T0.act hK (Nat.le_refl _) hKJT0_s
    have hJL_fix : R.Fix (R.bat J L) (Ac.act R J).a0 := R.fix_bat J L hAc0_s hfixL
    have hKJL_fix : R.Fix (R.bat K (R.bat J L)) ((Ac.act R J).act R K).a0 :=
      R.fix_bat K (R.bat J L) (R.act_le_sat J Ac.a0 hAc0_s) hJL_fix
    have hKJL_cell : actCell R K (actSource J (actSource L lam)).c =
        actCell R (R.bat K (R.bat J L)) (.pos (R.act K (R.act J pc)) ((Ac.act R J).act R K)) := by
      have h1 : actCell R K (actSource J (actSource L lam)).c =
          (actSource K (actSource J (actSource L lam))).c := rfl
      rw [h1, hsrc_eq]
      show actCell R (R.bat K (R.bat J L)) (actSource K (actSource J lam)).c = _
      rw [hKJc_eq]
    rw [hsrc_eq] at hp_L hn_L
    have ⟨hbp, hbn⟩ := rawRead_back φ hKJlam hKJc_eq (hK.bat (hJ.bat hL)) hKJL_fix hKJL_r_s
      (T := actSeq R K (actSeq R J T)) hKJT0_s hKJT2_s hx (y := y)
    apply hl0_orig K hK hKJT3
    refine ⟨x, y, hx, hy, ?_, ?_, hHx, hHy, hbp hp_L, hbn hn_L⟩
    · rw [hKJL_cell] at hcx
      have h2 := (cellLt_fix_ac_iff hKJc_val hKJL_fix (poolCell x)).mp hcx
      rwa [← hKJc_eq] at h2
    · rw [hKJL_cell] at hcy
      have h2 := (cellLt_fix_ac_iff hKJc_val hKJL_fix (poolCell y)).mp hcy
      rwa [← hKJc_eq] at h2

/-- `Fix(L, u)` invariance (`r(λ) < u ≤ s`) for `rawDi` at any prefix `T` (`r(λ) < T 0`, `IsPrefix s 4 T`). -/
theorem rawDi_fix_iff {s : Nat} {R : RowSystem s} {bd : BaseData R}
    {P : PreorderedParams bd} (φ : Formula (P.prod (LabelPairParams bd)))
    (isOne : Bool) {lam : RecordSource P}
    (hlam : SourceValid bd P (readPrefixLen φ) lam)
    {u : Nat} (hru : lam.r (readPrefixLen φ) < u) (hus : u ≤ s)
    {L : R.M} (hL : InAct bd L) (hfixL : R.Fix L u)
    {T : Nat → Nat} (hpre : IsPrefix s 4 T) (hrT : lam.r (readPrefixLen φ) < T 0) :
    rawDi φ isOne (actSource L lam) T ↔ rawDi φ isOne lam T := by
  have hc_fix : (actSource L lam).c = lam.c := by
    rw [actSource_fix_fields hlam hL hru hus hfixL]
  have hL0_iff : ∀ (J : R.M) (S : Nat → Nat),
      InAct bd J → IsPrefix s 3 S → R.act J (lam.r (readPrefixLen φ)) < S 0 →
      (rawL0 φ (actSource J (actSource L lam)) S ↔ rawL0 φ (actSource J lam) S) := by
    intro J S hJ hSpre hJrS
    constructor <;> intro hl0 K hK hKS3 ⟨x, y, hx, hy, hcx, hcy, hHx, hHy, hp, hn⟩
    · have hKS0_s : R.act K (S 0) < s := by
        have hm := R.act_mono K (hSpre.entry_le_entry (Nat.zero_le 3) (Nat.le_refl 3))
          (by have := hSpre.2; omega)
        exact Nat.lt_of_le_of_lt hm hKS3
      have hKS2_s : R.act K (S 2) < s := by
        have hm := R.act_mono K (hSpre.entry_le_entry (by decide : 2 ≤ 3) (Nat.le_refl 3))
          (by have := hSpre.2; omega)
        exact Nat.lt_of_le_of_lt hm hKS3
      have hKJ_r : R.act (R.comp K J) (lam.r (readPrefixLen φ)) < s := by
        rw [R.act_comp K J _ (Nat.le_of_lt hlam.r_lt_sat)]
        exact Nat.lt_of_lt_of_le
          (R.act_strict_of_target_lt_sat K hJrS (by have := hSpre.entry_lt_sat (Nat.zero_le 3); omega) hKS0_s)
          (Nat.le_of_lt hKS0_s)
      have hKJ_O0 : R.act (R.comp K J) (lam.O 0) < s := by
        have hm := R.act_mono (R.comp K J) (Nat.le_of_lt hlam.O0_lt_r) (Nat.le_of_lt hlam.r_lt_sat)
        exact Nat.lt_of_le_of_lt hm hKJ_r
      have hJLO0 : R.act (R.comp J L) (lam.O 0) < s := by
        have hO0_s : lam.O 0 ≤ s := by have := hlam.edge_b.1.entry_lt_sat (Nat.zero_le _); omega
        rw [R.act_comp J L _ hO0_s, hfixL (lam.O 0) (Nat.lt_trans hlam.O0_lt_r hru)]
        have hJr_s : R.act J (lam.r (readPrefixLen φ)) < s :=
          Nat.lt_trans hJrS (hSpre.entry_lt_sat (Nat.zero_le 3))
        exact Nat.lt_of_le_of_lt (R.act_mono J (Nat.le_of_lt hlam.O0_lt_r) (Nat.le_of_lt hlam.r_lt_sat)) hJr_s
      have hKJLO0 : R.act (R.comp K (R.comp J L)) (lam.O 0) < s := by
        rw [← R.comp_assoc]
        have hO0_s : lam.O 0 ≤ s := by have := hlam.edge_b.1.entry_lt_sat (Nat.zero_le _); omega
        rw [R.act_comp (R.comp K J) L _ hO0_s, hfixL (lam.O 0) (Nat.lt_trans hlam.O0_lt_r hru)]
        exact hKJ_O0
      have hsrc1 : actSource K (actSource J (actSource L lam)) =
          actSource (R.comp K J) (actSource L lam) := by
        rw [← actSource_comp hlam hL hJ hJLO0, ← actSource_comp hlam hL (hK.comp hJ)
          (by rw [R.comp_assoc]; exact hKJLO0), R.comp_assoc,
          actSource_comp hlam (hJ.comp hL) hK hKJLO0]
      have hsrc2 : actSource K (actSource J lam) = actSource (R.comp K J) lam :=
        (actSource_comp hlam hJ hK hKJ_O0).symm
      have ⟨hiffP, hiffN⟩ := lemma71_read_invariance_all_slots φ hlam hru hus hL hfixL
        (hK.comp hJ) hKJ_r hKS0_s (T := actSeq R K S) hKS2_s hx (y := y)
      have hc_eqJ : (actSource J (actSource L lam)).c = (actSource J lam).c := by
        show actCell R J (actSource L lam).c = actCell R J lam.c; rw [hc_fix]
      apply hl0 K hK hKS3
      refine ⟨x, y, hx, hy, by rwa [hc_eqJ], by rwa [hc_eqJ], hHx, hHy, ?_, ?_⟩
      · rw [hsrc1]; exact hiffP.mpr (by rwa [← hsrc2])
      · rw [hsrc1]; exact hiffN.mpr (by rwa [← hsrc2])
    · have hKS0_s : R.act K (S 0) < s := by
        have hm := R.act_mono K (hSpre.entry_le_entry (Nat.zero_le 3) (Nat.le_refl 3))
          (by have := hSpre.2; omega)
        exact Nat.lt_of_le_of_lt hm hKS3
      have hKS2_s : R.act K (S 2) < s := by
        have hm := R.act_mono K (hSpre.entry_le_entry (by decide : 2 ≤ 3) (Nat.le_refl 3))
          (by have := hSpre.2; omega)
        exact Nat.lt_of_le_of_lt hm hKS3
      have hKJ_r : R.act (R.comp K J) (lam.r (readPrefixLen φ)) < s := by
        rw [R.act_comp K J _ (Nat.le_of_lt hlam.r_lt_sat)]
        exact Nat.lt_of_lt_of_le
          (R.act_strict_of_target_lt_sat K hJrS (by have := hSpre.entry_lt_sat (Nat.zero_le 3); omega) hKS0_s)
          (Nat.le_of_lt hKS0_s)
      have hKJ_O0 : R.act (R.comp K J) (lam.O 0) < s := by
        have hm := R.act_mono (R.comp K J) (Nat.le_of_lt hlam.O0_lt_r) (Nat.le_of_lt hlam.r_lt_sat)
        exact Nat.lt_of_le_of_lt hm hKJ_r
      have hJLO0 : R.act (R.comp J L) (lam.O 0) < s := by
        have hO0_s : lam.O 0 ≤ s := by have := hlam.edge_b.1.entry_lt_sat (Nat.zero_le _); omega
        rw [R.act_comp J L _ hO0_s, hfixL (lam.O 0) (Nat.lt_trans hlam.O0_lt_r hru)]
        have hJr_s : R.act J (lam.r (readPrefixLen φ)) < s :=
          Nat.lt_trans hJrS (hSpre.entry_lt_sat (Nat.zero_le 3))
        exact Nat.lt_of_le_of_lt (R.act_mono J (Nat.le_of_lt hlam.O0_lt_r) (Nat.le_of_lt hlam.r_lt_sat)) hJr_s
      have hKJLO0 : R.act (R.comp K (R.comp J L)) (lam.O 0) < s := by
        rw [← R.comp_assoc]
        have hO0_s : lam.O 0 ≤ s := by have := hlam.edge_b.1.entry_lt_sat (Nat.zero_le _); omega
        rw [R.act_comp (R.comp K J) L _ hO0_s, hfixL (lam.O 0) (Nat.lt_trans hlam.O0_lt_r hru)]
        exact hKJ_O0
      have hsrc1 : actSource K (actSource J (actSource L lam)) =
          actSource (R.comp K J) (actSource L lam) := by
        rw [← actSource_comp hlam hL hJ hJLO0, ← actSource_comp hlam hL (hK.comp hJ)
          (by rw [R.comp_assoc]; exact hKJLO0), R.comp_assoc,
          actSource_comp hlam (hJ.comp hL) hK hKJLO0]
      have hsrc2 : actSource K (actSource J lam) = actSource (R.comp K J) lam :=
        (actSource_comp hlam hJ hK hKJ_O0).symm
      have ⟨hiffP, hiffN⟩ := lemma71_read_invariance_all_slots φ hlam hru hus hL hfixL
        (hK.comp hJ) hKJ_r hKS0_s (T := actSeq R K S) hKS2_s hx (y := y)
      have hc_eqJ : (actSource J (actSource L lam)).c = (actSource J lam).c := by
        show actCell R J (actSource L lam).c = actCell R J lam.c; rw [hc_fix]
      apply hl0 K hK hKS3
      refine ⟨x, y, hx, hy, by rwa [← hc_eqJ], by rwa [← hc_eqJ], hHx, hHy, ?_, ?_⟩
      · rw [hsrc2]; exact hiffP.mp (by rwa [← hsrc1])
      · rw [hsrc2]; exact hiffN.mp (by rwa [← hsrc1])
  cases isOne
  · -- `rawD2`:
    constructor <;> intro hD2 J hJ hJT4 ⟨x, y, hx, hy, hcx, hcy, hHx, hHy, hKp, hKn⟩
    ·
      have hJT3_s : R.act J (T 3) < s :=
        Nat.lt_of_le_of_lt (R.act_mono J (hpre.entry_le_entry (by decide : 3 ≤ 4) (Nat.le_refl 4))
          (by have := hpre.2; omega)) hJT4
      have hJT0_s : R.act J (T 0) < s :=
        Nat.lt_of_le_of_lt (R.act_mono J (hpre.entry_le_entry (Nat.zero_le 4) (Nat.le_refl 4))
          (by have := hpre.2; omega)) hJT4
      have hJT_pre : IsPrefix s 3 (actSeq R J T) := (hpre.take (by decide)).act R J hJT3_s
      apply hD2 J hJ hJT4
      refine ⟨x, y, hx, hy, by rwa [hc_fix], by rwa [hc_fix], hHx, hHy, ?_, ?_⟩
      · intro K hK hKJT3 hp_L
        apply hKp K hK hKJT3
        have hKJT0_s : R.act K (R.act J (T 0)) < s :=
          Nat.lt_of_le_of_lt (R.act_mono K (hJT_pre.entry_le_entry (Nat.zero_le 3) (Nat.le_refl 3))
            (by have := hJT_pre.2; omega)) hKJT3
        have hKJT2_s : R.act K (R.act J (T 2)) < s :=
          Nat.lt_of_le_of_lt (R.act_mono K (hJT_pre.entry_le_entry (by decide : 2 ≤ 3) (Nat.le_refl 3))
            (by have := hJT_pre.2; omega)) hKJT3
        have hKJ_r : R.act (R.comp K J) (lam.r (readPrefixLen φ)) < s := by
          rw [R.act_comp K J _ (Nat.le_of_lt hlam.r_lt_sat)]
          have hT0_s : T 0 < s := hpre.entry_lt_sat (Nat.zero_le 4)
          have hJrT0 := R.act_strict_of_target_lt_sat J hrT (by omega) hJT0_s
          exact Nat.lt_of_lt_of_le (R.act_strict_of_target_lt_sat K hJrT0 (by omega) hKJT0_s)
            (Nat.le_of_lt hKJT0_s)
        have hKJ_O0 : R.act (R.comp K J) (lam.O 0) < s :=
          Nat.lt_of_le_of_lt (R.act_mono (R.comp K J) (Nat.le_of_lt hlam.O0_lt_r)
            (Nat.le_of_lt hlam.r_lt_sat)) hKJ_r
        have hJLO0 : R.act (R.comp J L) (lam.O 0) < s := by
          rw [R.act_comp J L _ (by have := hlam.edge_b.1.entry_lt_sat (Nat.zero_le _); omega),
            hfixL (lam.O 0) (Nat.lt_trans hlam.O0_lt_r hru)]
          have hT0_s : T 0 < s := hpre.entry_lt_sat (Nat.zero_le 4)
          exact Nat.lt_of_le_of_lt (R.act_mono J (Nat.le_of_lt (Nat.lt_trans hlam.O0_lt_r hrT))
            (by omega)) hJT0_s
        have hKJLO0 : R.act (R.comp K (R.comp J L)) (lam.O 0) < s := by
          rw [← R.comp_assoc, R.act_comp (R.comp K J) L _
            (by have := hlam.edge_b.1.entry_lt_sat (Nat.zero_le _); omega),
            hfixL (lam.O 0) (Nat.lt_trans hlam.O0_lt_r hru)]
          exact hKJ_O0
        have hsrc1 : actSource K (actSource J (actSource L lam)) =
            actSource (R.comp K J) (actSource L lam) := by
          rw [← actSource_comp hlam hL hJ hJLO0, ← actSource_comp hlam hL (hK.comp hJ)
            (by rw [R.comp_assoc]; exact hKJLO0), R.comp_assoc,
            actSource_comp hlam (hJ.comp hL) hK hKJLO0]
        have hsrc2 : actSource K (actSource J lam) = actSource (R.comp K J) lam :=
          (actSource_comp hlam hJ hK hKJ_O0).symm
        have hKx_leg := (hx.slot_legal hK (Nat.le_refl _) hKJT0_s).1
        rw [hsrc1] at hp_L; rw [hsrc2]
        exact (lemma71_read_invariance_all_slots φ hlam hru hus hL hfixL
          (hK.comp hJ) hKJ_r hKJT0_s hKJT2_s hKx_leg).1.mp hp_L
      · intro K hK hKJT3 hn_L
        apply hKn K hK hKJT3
        have hKJT0_s : R.act K (R.act J (T 0)) < s :=
          Nat.lt_of_le_of_lt (R.act_mono K (hJT_pre.entry_le_entry (Nat.zero_le 3) (Nat.le_refl 3))
            (by have := hJT_pre.2; omega)) hKJT3
        have hKJT2_s : R.act K (R.act J (T 2)) < s :=
          Nat.lt_of_le_of_lt (R.act_mono K (hJT_pre.entry_le_entry (by decide : 2 ≤ 3) (Nat.le_refl 3))
            (by have := hJT_pre.2; omega)) hKJT3
        have hKJ_r : R.act (R.comp K J) (lam.r (readPrefixLen φ)) < s := by
          rw [R.act_comp K J _ (Nat.le_of_lt hlam.r_lt_sat)]
          have hT0_s : T 0 < s := hpre.entry_lt_sat (Nat.zero_le 4)
          have hJrT0 := R.act_strict_of_target_lt_sat J hrT (by omega) hJT0_s
          exact Nat.lt_of_lt_of_le (R.act_strict_of_target_lt_sat K hJrT0 (by omega) hKJT0_s)
            (Nat.le_of_lt hKJT0_s)
        have hKJ_O0 : R.act (R.comp K J) (lam.O 0) < s :=
          Nat.lt_of_le_of_lt (R.act_mono (R.comp K J) (Nat.le_of_lt hlam.O0_lt_r)
            (Nat.le_of_lt hlam.r_lt_sat)) hKJ_r
        have hJLO0 : R.act (R.comp J L) (lam.O 0) < s := by
          rw [R.act_comp J L _ (by have := hlam.edge_b.1.entry_lt_sat (Nat.zero_le _); omega),
            hfixL (lam.O 0) (Nat.lt_trans hlam.O0_lt_r hru)]
          have hT0_s : T 0 < s := hpre.entry_lt_sat (Nat.zero_le 4)
          exact Nat.lt_of_le_of_lt (R.act_mono J (Nat.le_of_lt (Nat.lt_trans hlam.O0_lt_r hrT))
            (by omega)) hJT0_s
        have hKJLO0 : R.act (R.comp K (R.comp J L)) (lam.O 0) < s := by
          rw [← R.comp_assoc, R.act_comp (R.comp K J) L _
            (by have := hlam.edge_b.1.entry_lt_sat (Nat.zero_le _); omega),
            hfixL (lam.O 0) (Nat.lt_trans hlam.O0_lt_r hru)]
          exact hKJ_O0
        have hsrc1 : actSource K (actSource J (actSource L lam)) =
            actSource (R.comp K J) (actSource L lam) := by
          rw [← actSource_comp hlam hL hJ hJLO0, ← actSource_comp hlam hL (hK.comp hJ)
            (by rw [R.comp_assoc]; exact hKJLO0), R.comp_assoc,
            actSource_comp hlam (hJ.comp hL) hK hKJLO0]
        have hsrc2 : actSource K (actSource J lam) = actSource (R.comp K J) lam :=
          (actSource_comp hlam hJ hK hKJ_O0).symm
        have hKx_leg := (hx.slot_legal hK (Nat.le_refl _) hKJT0_s).1
        rw [hsrc1] at hn_L; rw [hsrc2]
        exact (lemma71_read_invariance_all_slots φ hlam hru hus hL hfixL
          (hK.comp hJ) hKJ_r hKJT0_s hKJT2_s hKx_leg).2.mp hn_L
    ·
      have hJT3_s : R.act J (T 3) < s :=
        Nat.lt_of_le_of_lt (R.act_mono J (hpre.entry_le_entry (by decide : 3 ≤ 4) (Nat.le_refl 4))
          (by have := hpre.2; omega)) hJT4
      have hJT0_s : R.act J (T 0) < s :=
        Nat.lt_of_le_of_lt (R.act_mono J (hpre.entry_le_entry (Nat.zero_le 4) (Nat.le_refl 4))
          (by have := hpre.2; omega)) hJT4
      have hJT_pre : IsPrefix s 3 (actSeq R J T) := (hpre.take (by decide)).act R J hJT3_s
      apply hD2 J hJ hJT4
      refine ⟨x, y, hx, hy, by rwa [← hc_fix], by rwa [← hc_fix], hHx, hHy, ?_, ?_⟩
      · intro K hK hKJT3 hp_0
        apply hKp K hK hKJT3
        have hKJT0_s : R.act K (R.act J (T 0)) < s :=
          Nat.lt_of_le_of_lt (R.act_mono K (hJT_pre.entry_le_entry (Nat.zero_le 3) (Nat.le_refl 3))
            (by have := hJT_pre.2; omega)) hKJT3
        have hKJT2_s : R.act K (R.act J (T 2)) < s :=
          Nat.lt_of_le_of_lt (R.act_mono K (hJT_pre.entry_le_entry (by decide : 2 ≤ 3) (Nat.le_refl 3))
            (by have := hJT_pre.2; omega)) hKJT3
        have hKJ_r : R.act (R.comp K J) (lam.r (readPrefixLen φ)) < s := by
          rw [R.act_comp K J _ (Nat.le_of_lt hlam.r_lt_sat)]
          have hT0_s : T 0 < s := hpre.entry_lt_sat (Nat.zero_le 4)
          have hJrT0 := R.act_strict_of_target_lt_sat J hrT (by omega) hJT0_s
          exact Nat.lt_of_lt_of_le (R.act_strict_of_target_lt_sat K hJrT0 (by omega) hKJT0_s)
            (Nat.le_of_lt hKJT0_s)
        have hKJ_O0 : R.act (R.comp K J) (lam.O 0) < s :=
          Nat.lt_of_le_of_lt (R.act_mono (R.comp K J) (Nat.le_of_lt hlam.O0_lt_r)
            (Nat.le_of_lt hlam.r_lt_sat)) hKJ_r
        have hJLO0 : R.act (R.comp J L) (lam.O 0) < s := by
          rw [R.act_comp J L _ (by have := hlam.edge_b.1.entry_lt_sat (Nat.zero_le _); omega),
            hfixL (lam.O 0) (Nat.lt_trans hlam.O0_lt_r hru)]
          have hT0_s : T 0 < s := hpre.entry_lt_sat (Nat.zero_le 4)
          exact Nat.lt_of_le_of_lt (R.act_mono J (Nat.le_of_lt (Nat.lt_trans hlam.O0_lt_r hrT))
            (by omega)) hJT0_s
        have hKJLO0 : R.act (R.comp K (R.comp J L)) (lam.O 0) < s := by
          rw [← R.comp_assoc, R.act_comp (R.comp K J) L _
            (by have := hlam.edge_b.1.entry_lt_sat (Nat.zero_le _); omega),
            hfixL (lam.O 0) (Nat.lt_trans hlam.O0_lt_r hru)]
          exact hKJ_O0
        have hsrc1 : actSource K (actSource J (actSource L lam)) =
            actSource (R.comp K J) (actSource L lam) := by
          rw [← actSource_comp hlam hL hJ hJLO0, ← actSource_comp hlam hL (hK.comp hJ)
            (by rw [R.comp_assoc]; exact hKJLO0), R.comp_assoc,
            actSource_comp hlam (hJ.comp hL) hK hKJLO0]
        have hsrc2 : actSource K (actSource J lam) = actSource (R.comp K J) lam :=
          (actSource_comp hlam hJ hK hKJ_O0).symm
        have hKx_leg := (hx.slot_legal hK (Nat.le_refl _) hKJT0_s).1
        rw [hsrc2] at hp_0; rw [hsrc1]
        exact (lemma71_read_invariance_all_slots φ hlam hru hus hL hfixL
          (hK.comp hJ) hKJ_r hKJT0_s hKJT2_s hKx_leg).1.mpr hp_0
      · intro K hK hKJT3 hn_0
        apply hKn K hK hKJT3
        have hKJT0_s : R.act K (R.act J (T 0)) < s :=
          Nat.lt_of_le_of_lt (R.act_mono K (hJT_pre.entry_le_entry (Nat.zero_le 3) (Nat.le_refl 3))
            (by have := hJT_pre.2; omega)) hKJT3
        have hKJT2_s : R.act K (R.act J (T 2)) < s :=
          Nat.lt_of_le_of_lt (R.act_mono K (hJT_pre.entry_le_entry (by decide : 2 ≤ 3) (Nat.le_refl 3))
            (by have := hJT_pre.2; omega)) hKJT3
        have hKJ_r : R.act (R.comp K J) (lam.r (readPrefixLen φ)) < s := by
          rw [R.act_comp K J _ (Nat.le_of_lt hlam.r_lt_sat)]
          have hT0_s : T 0 < s := hpre.entry_lt_sat (Nat.zero_le 4)
          have hJrT0 := R.act_strict_of_target_lt_sat J hrT (by omega) hJT0_s
          exact Nat.lt_of_lt_of_le (R.act_strict_of_target_lt_sat K hJrT0 (by omega) hKJT0_s)
            (Nat.le_of_lt hKJT0_s)
        have hKJ_O0 : R.act (R.comp K J) (lam.O 0) < s :=
          Nat.lt_of_le_of_lt (R.act_mono (R.comp K J) (Nat.le_of_lt hlam.O0_lt_r)
            (Nat.le_of_lt hlam.r_lt_sat)) hKJ_r
        have hJLO0 : R.act (R.comp J L) (lam.O 0) < s := by
          rw [R.act_comp J L _ (by have := hlam.edge_b.1.entry_lt_sat (Nat.zero_le _); omega),
            hfixL (lam.O 0) (Nat.lt_trans hlam.O0_lt_r hru)]
          have hT0_s : T 0 < s := hpre.entry_lt_sat (Nat.zero_le 4)
          exact Nat.lt_of_le_of_lt (R.act_mono J (Nat.le_of_lt (Nat.lt_trans hlam.O0_lt_r hrT))
            (by omega)) hJT0_s
        have hKJLO0 : R.act (R.comp K (R.comp J L)) (lam.O 0) < s := by
          rw [← R.comp_assoc, R.act_comp (R.comp K J) L _
            (by have := hlam.edge_b.1.entry_lt_sat (Nat.zero_le _); omega),
            hfixL (lam.O 0) (Nat.lt_trans hlam.O0_lt_r hru)]
          exact hKJ_O0
        have hsrc1 : actSource K (actSource J (actSource L lam)) =
            actSource (R.comp K J) (actSource L lam) := by
          rw [← actSource_comp hlam hL hJ hJLO0, ← actSource_comp hlam hL (hK.comp hJ)
            (by rw [R.comp_assoc]; exact hKJLO0), R.comp_assoc,
            actSource_comp hlam (hJ.comp hL) hK hKJLO0]
        have hsrc2 : actSource K (actSource J lam) = actSource (R.comp K J) lam :=
          (actSource_comp hlam hJ hK hKJ_O0).symm
        have hKx_leg := (hx.slot_legal hK (Nat.le_refl _) hKJT0_s).1
        rw [hsrc2] at hn_0; rw [hsrc1]
        exact (lemma71_read_invariance_all_slots φ hlam hru hus hL hfixL
          (hK.comp hJ) hKJ_r hKJT0_s hKJT2_s hKx_leg).2.mpr hn_0
  · -- `rawD1 = K L_0`:
    constructor <;> intro hD1 J hJ hJT4 hl0
    · have hJT3_s : R.act J (T 3) < s :=
        Nat.lt_of_le_of_lt (R.act_mono J (hpre.entry_le_entry (by decide : 3 ≤ 4) (Nat.le_refl 4))
          (by have := hpre.2; omega)) hJT4
      have hJT0_s : R.act J (T 0) < s :=
        Nat.lt_of_le_of_lt (R.act_mono J (hpre.entry_le_entry (Nat.zero_le 4) (Nat.le_refl 4))
          (by have := hpre.2; omega)) hJT4
      exact hD1 J hJ hJT4 ((hL0_iff J (actSeq R J T) hJ ((hpre.take (by decide)).act R J hJT3_s)
        (R.act_strict_of_target_lt_sat J hrT (by have := hpre.entry_lt_sat (Nat.zero_le 4); omega) hJT0_s)).mpr hl0)
    · have hJT3_s : R.act J (T 3) < s :=
        Nat.lt_of_le_of_lt (R.act_mono J (hpre.entry_le_entry (by decide : 3 ≤ 4) (Nat.le_refl 4))
          (by have := hpre.2; omega)) hJT4
      have hJT0_s : R.act J (T 0) < s :=
        Nat.lt_of_le_of_lt (R.act_mono J (hpre.entry_le_entry (Nat.zero_le 4) (Nat.le_refl 4))
          (by have := hpre.2; omega)) hJT4
      exact hD1 J hJ hJT4 ((hL0_iff J (actSeq R J T) hJ ((hpre.take (by decide)).act R J hJT3_s)
        (R.act_strict_of_target_lt_sat J hrT (by have := hpre.entry_lt_sat (Nat.zero_le 4); omega) hJT0_s)).mp hl0)

theorem marker6_isPrefix5 {s t p : Nat} {A : Marker6} {R : RowSystem s} {bd : BaseData R}
    (hc : CellValid bd t (.pos p A)) : IsPrefix s 5 A.get := by
  dsimp [CellValid] at hc
  refine ⟨fun i hi => ?_, by simp only [Marker6.get]; omega⟩
  match i, hi with
  | 0, _ => simp only [Marker6.get]; omega
  | 1, _ => simp only [Marker6.get]; omega
  | 2, _ => simp only [Marker6.get]; omega
  | 3, _ => simp only [Marker6.get]; omega
  | 4, _ => simp only [Marker6.get]; omega

/-- Stored bits `rawStoreBit` persist under extension, are covariant under `L ∈ Act`,
    and are invariant under `Fix(L, u)` for `r(λ) < u ≤ s` (`reading.tex` lines 139–144). -/
theorem rawStoreBit_up {s : Nat} {R : RowSystem s} {bd : BaseData R}
    {P : PreorderedParams bd} (φ : Formula (P.prod (LabelPairParams bd)))
    (isOne : Bool) (lam : RecordSource P) {v w : Nat} (hvw : v ≤ w) :
    rawStoreBit φ isOne lam v → rawStoreBit φ isOne lam w := by
  dsimp [rawStoreBit]
  cases lam.c with
  | bot => intro h; exact h
  | pos _ Ac =>
    intro ⟨W, hW, hfix, hr, hlt, hD⟩
    exact ⟨W, hW, hfix, hr, Nat.lt_of_lt_of_le hlt hvw, hD⟩

theorem rawStoreBit_cov {s : Nat} {R : RowSystem s} {bd : BaseData R}
    {P : PreorderedParams bd} (φ : Formula (P.prod (LabelPairParams bd)))
    (isOne : Bool) {lam : RecordSource P}
    (hlam : SourceValid bd P (readPrefixLen φ) lam)
    {v : Nat} (hvs : v < s) {L : R.M} (hL : InAct bd L) (hLv : R.act L v < s) :
    rawStoreBit φ isOne lam v → rawStoreBit φ isOne (actSource L lam) (R.act L v) := by
  obtain ⟨pc, Ac, hc_eq, hc_val⟩ := hlam.c_pos
  have hcL : (actSource L lam).c = .pos (R.act L pc) (Ac.act R L) := by
    dsimp [actSource]; rw [hc_eq]; rfl
  unfold rawStoreBit
  rw [hc_eq, hcL]
  dsimp only
  intro ⟨W, hWin, hfixW, hrW, hW5_v, hD⟩
  have hAc_pre5 : IsPrefix s 5 Ac.get := marker6_isPrefix5 hc_val
  have hW5_s : R.act W (Ac.get 5) < s := by simp only [Marker6.get]; omega
  have hWAc_pre4 : IsPrefix s 4 (actSeq R W Ac.get) := (hAc_pre5.act R W hW5_s).take (by decide)
  have hW0_le_W5 : R.act W Ac.a0 ≤ R.act W Ac.a5 :=
    R.act_mono W (by dsimp [CellValid] at hc_val; omega) (by dsimp [CellValid] at hc_val; omega)
  have hLW5_lt : R.act L (R.act W Ac.a5) < R.act L v :=
    R.act_strict_of_target_lt_sat L hW5_v (by omega) hLv
  have hLW0_le_LW5 : R.act L (R.act W Ac.a0) ≤ R.act L (R.act W Ac.a5) :=
    R.act_mono L hW0_le_W5 (by omega)
  have hD_L := rawDi_cov φ isOne hlam hWAc_pre4 (by simp only [actSeq, Marker6.get]; exact hrW) hL hD
  refine ⟨R.bat L W, hL.bat hWin,
    R.fix_bat L W (by dsimp [CellValid] at hc_val; omega) hfixW, ?_, ?_, ?_⟩
  · show R.act L (lam.PO (readPrefixLen φ)) < R.act (R.bat L W) (R.act L Ac.a0)
    rw [R.act_bat_act L W (by dsimp [CellValid] at hc_val; omega)]
    exact R.act_strict_of_target_lt_sat L hrW (by omega) (by omega)
  · show R.act (R.bat L W) (R.act L Ac.a5) < R.act L v
    rw [R.act_bat_act L W (by dsimp [CellValid] at hc_val; omega)]
    exact hLW5_lt
  · refine rawDi_ext φ isOne (actSource L lam) (fun j hj => ?_) hD_L
    dsimp [actSeq]
    rw [actCell_get]
    exact (R.act_bat_act L W (by
      have hb := hc_val.get_bounds j; have ht := hc_val.time_bounds; omega)).symm

theorem rawStoreBit_fix_iff {s : Nat} {R : RowSystem s} {bd : BaseData R}
    {P : PreorderedParams bd} (φ : Formula (P.prod (LabelPairParams bd)))
    (isOne : Bool) {lam : RecordSource P}
    (hlam : SourceValid bd P (readPrefixLen φ) lam)
    {u : Nat} (hru : lam.r (readPrefixLen φ) < u) (hus : u ≤ s)
    {L : R.M} (hL : InAct bd L) (hfixL : R.Fix L u)
    {v : Nat} (hvs : v < s) :
    rawStoreBit φ isOne (actSource L lam) v ↔ rawStoreBit φ isOne lam v := by
  obtain ⟨pc, Ac, hc_eq, hc_val⟩ := hlam.c_pos
  have hAc_pre5 : IsPrefix s 5 Ac.get := marker6_isPrefix5 hc_val
  have hc_L : (actSource L lam).c = .pos pc Ac := by
    rw [actSource_fix_fields hlam hL hru hus hfixL, hc_eq]
  have hr_L : (actSource L lam).r (readPrefixLen φ) = lam.r (readPrefixLen φ) := by
    rw [actSource_fix_fields hlam hL hru hus hfixL]
  dsimp [rawStoreBit]
  rw [hc_L, hc_eq, hr_L]
  constructor <;> intro ⟨W, hWin, hfixW, hrW, hW5_v, hD⟩
  · have hWAc_pre4 : IsPrefix s 4 (actSeq R W Ac.get) :=
      (hAc_pre5.act R W (by simp only [Marker6.get]; omega)).take (by decide)
    exact ⟨W, hWin, hfixW, hrW, hW5_v,
      (rawDi_fix_iff φ isOne hlam hru hus hL hfixL hWAc_pre4
        (by simp only [actSeq, Marker6.get]; exact hrW)).mp hD⟩
  · have hWAc_pre4 : IsPrefix s 4 (actSeq R W Ac.get) :=
      (hAc_pre5.act R W (by simp only [Marker6.get]; omega)).take (by decide)
    exact ⟨W, hWin, hfixW, hrW, hW5_v,
      (rawDi_fix_iff φ isOne hlam hru hus hL hfixL hWAc_pre4
        (by simp only [actSeq, Marker6.get]; exact hrW)).mpr hD⟩

/-- **`Lemma 7.2` (`extract`, `reading.tex` lines 145–167)**:
    Suppose `E_c(T)` and `r(λ) < T_0` (with `IsPrefix s 6 T`). Then for `i = 1, 2`:
    1. `D_i(Z; T)` and `T → V` (even `T 5 < V 0`) ⟹ `S_i(Z(λ, V_0))`.
    2. `S_i(Z(λ, T_0))` ⟹ `¬ K D_i(Z; T)` (`∃ I ∈ Act, I(T 5) < s ∧ Fix(I, T 0) ∧ D_i(Iλ; I T)`). -/
theorem lemma72_extract_store {s : Nat} {R : RowSystem s} {bd : BaseData R}
    {P : PreorderedParams bd} (φ : Formula (P.prod (LabelPairParams bd)))
    (isOne : Bool) {lam : RecordSource P}
    (hlam : SourceValid bd P (readPrefixLen φ) lam)
    {T : Nat → Nat} (helig : CellElig bd lam.c T)
    (hrT : lam.r (readPrefixLen φ) < T 0)
    (hDi : rawDi φ isOne lam T)
    {v_next : Nat} (hT5_next : T 5 < v_next) :
    rawStoreBit φ isOne lam v_next := by
  obtain ⟨pc, Ac, hc_eq, _⟩ := hlam.c_pos
  rw [hc_eq] at helig
  obtain ⟨Q, hQin, hfixQ, hmatchQ, _⟩ := helig
  dsimp [rawStoreBit]
  rw [hc_eq]
  have hQ0 : R.act Q Ac.a0 = T 0 := hmatchQ 0 (by decide)
  have hQ5 : R.act Q Ac.a5 = T 5 := hmatchQ 5 (by decide)
  refine ⟨Q, hQin, hfixQ, by omega, by omega, ?_⟩
  refine rawDi_ext φ isOne lam (fun j hj => ?_) hDi
  dsimp [actSeq]
  exact (hmatchQ j (by omega)).symm

theorem lemma72_extract_recover {s : Nat} {R : RowSystem s} {bd : BaseData R}
    {P : PreorderedParams bd} (φ : Formula (P.prod (LabelPairParams bd)))
    (isOne : Bool) {lam : RecordSource P}
    (hlam : SourceValid bd P (readPrefixLen φ) lam)
    {T : Nat → Nat} (hpre6 : IsPrefix s 6 T) (helig : CellElig bd lam.c T)
    (hrT : lam.r (readPrefixLen φ) < T 0)
    (hSi : rawStoreBit φ isOne lam (T 0)) :
    ¬ (∀ J : R.M, InAct bd J → R.act J (T 5) < s →
        ¬ rawDi φ isOne (actSource J lam) (actSeq R J T)) := by
  obtain ⟨pc, Ac, hc_eq, hc_val⟩ := hlam.c_pos
  dsimp [rawStoreBit] at hSi
  rw [hc_eq] at hSi helig
  obtain ⟨W, hWin, hfixW, hrW, hW5_T0, hDi_W⟩ := hSi
  obtain ⟨Q, hQin, hfixQ, hmatchQ, hcapQ⟩ := helig
  -- `Q(W Ac_5) < Q(T 0) ≤ Q(T 5) ≤ T 6 < s` (`reading.tex` line 159)!
  have hT6_s : T 6 < s := hpre6.2
  have hT0_le_T5 : T 0 ≤ T 5 := hpre6.entry_le_entry (Nat.zero_le 5) (by decide)
  have hQT0_le_T6 : R.act Q (T 0) ≤ T 6 :=
    Nat.le_trans (R.act_mono Q hT0_le_T5 (by have := hpre6.entry_lt_sat (i := 5) (by decide); omega)) hcapQ
  have hT0_s : T 0 < s := hpre6.entry_lt_sat (Nat.zero_le 6)
  have hQT0_s : R.act Q (T 0) < s := by omega
  have hQW5_lt_QT0 : R.act Q (R.act W Ac.a5) < R.act Q (T 0) :=
    R.act_strict_of_target_lt_sat Q hW5_T0 (by omega) hQT0_s
  have hQW5_s : R.act Q (R.act W Ac.a5) < s := by omega
  -- Transport `rawDi` from `W Ac` by `Q` to `Q (W Ac)` for `Qλ`:
  have hAc_pre5 : IsPrefix s 5 Ac.get := marker6_isPrefix5 hc_val
  have hWAc_pre4 : IsPrefix s 4 (actSeq R W Ac.get) :=
    (hAc_pre5.act R W (by simp only [Marker6.get]; omega)).take (by decide)
  have hQW_pre4 : IsPrefix s 4 (actSeq R Q (actSeq R W Ac.get)) := by
    have h45 : actSeq R W Ac.get 4 ≤ R.act W Ac.a5 := by
      dsimp [actSeq]; simp only [Marker6.get]
      exact R.act_mono W (by dsimp [CellValid] at hc_val; omega) (by dsimp [CellValid] at hc_val; omega)
    exact hWAc_pre4.act R Q (Nat.lt_of_le_of_lt (R.act_mono Q h45 (by omega)) hQW5_s)
  have hDi_Q := rawDi_cov φ isOne hlam hWAc_pre4 (by simp only [actSeq, Marker6.get]; exact hrW) hQin hDi_W
  -- Change source back from `Qλ` to `λ` by `rawDi_back` since `Fix(Q, Ac.a0)` (`reading.tex` line 161)!
  have hW0_le_W5 : R.act W Ac.a0 ≤ R.act W Ac.a5 :=
    R.act_mono W (by dsimp [CellValid] at hc_val; omega) (by dsimp [CellValid] at hc_val; omega)
  have hQW0_le_QW5 : R.act Q (R.act W Ac.a0) ≤ R.act Q (R.act W Ac.a5) :=
    R.act_mono Q hW0_le_W5 (by omega)
  have hrQ_lt : (actSource Q lam).r (readPrefixLen φ) < actSeq R Q (actSeq R W Ac.get) 0 := by
    dsimp [RecordSource.r, actSource, actSeq]
    simp only [Marker6.get]
    exact R.act_strict_of_target_lt_sat Q hrW (by omega) (by omega)
  have hDi_orig := rawDi_back φ isOne hlam hc_eq hQin hfixQ hQW_pre4 hrQ_lt hDi_Q
  -- Set `I = Q ⊳ W`: `Fix(I, Q Ac.a0) = Fix(I, T 0)`, and `I T_j = Q(W Ac_j)` for `j ≤ 5`!
  let I := R.bat Q W
  have hI_in : InAct bd I := hQin.bat hWin
  have hfix_I : R.Fix I (T 0) := by
    have hQ0 : R.act Q Ac.a0 = T 0 := by simpa [Marker6.get] using hmatchQ 0 (by decide)
    rw [← hQ0]
    exact R.fix_bat Q W (by dsimp [CellValid] at hc_val; omega) hfixW
  have hIT_eq : ∀ j, j < 6 → actSeq R I T j = actSeq R Q (actSeq R W Ac.get) j := by
    intro j hj
    dsimp [I, actSeq]
    rw [← hmatchQ j hj]
    exact R.act_bat_act Q W (by
      have hb := hc_val.get_bounds j; have ht := hc_val.time_bounds; omega)
  have hIT5_s : R.act I (T 5) < s := by
    have h5 := hIT_eq 5 (by decide)
    dsimp [actSeq] at h5; simp only [Marker6.get] at h5
    omega
  have hIT_pre4 : IsPrefix s 4 (actSeq R I T) :=
    (hpre6.take (by decide : 4 ≤ 6)).act R I (by
      have h45 := hpre6.entry_le_entry (i := 4) (j := 5) (by decide) (by decide)
      have hm := R.act_mono I h45 (by have := hpre6.entry_lt_sat (i := 5) (by decide); omega)
      omega)
  have hDi_IT : rawDi φ isOne lam (actSeq R I T) :=
    rawDi_ext φ isOne lam (fun j hj => (hIT_eq j (by omega)).symm) hDi_orig
  intro hKD
  have hr_IT0' : lam.r (readPrefixLen φ) < actSeq R I T 0 := by
    dsimp [actSeq]
    have hinfl := R.act_infl I (T 0) (by have := hpre6.entry_lt_sat (Nat.zero_le 6); omega)
    omega
  have hDi_Ilam : rawDi φ isOne (actSource I lam) (actSeq R I T) :=
    (rawDi_fix_iff φ isOne hlam hrT (by have := hpre6.entry_lt_sat (Nat.zero_le 6); omega)
      hI_in hfix_I hIT_pre4 hr_IT0').mpr hDi_IT
  exact hKD I hI_in hIT5_s hDi_Ilam

/-! ### Construction of `Z(λ, v)` Inside `Label s R` and `Proposition 7.3` (`record:legal`) -/

/-- Helper 3-entry sequence `(v, t1, t2)` for current truth-table evaluation at `(v, t1, t2)`. -/
def mkTripleSeq (v t1 t2 : Nat) : Nat → Nat
  | 0 => v
  | 1 => t1
  | _ => t2

/-- Single step of descending record construction `Z(λ, v)` given strict-future table `prev`
    (`reading.tex` lines 31–35, 120–126, 184–191). -/
noncomputable def mkRecordStep {s : Nat} {R : RowSystem s} (bd : BaseData R)
    {P : PreorderedParams bd} (φ : Formula (P.prod (LabelPairParams bd)))
    (prev : Nat → RecordSource P → Label s R)
    (v : Nat) (lam : RecordSource P) : Label s R :=
  match lam.c with
  | .bot => betaLabel 0
  | .pos pc Ac =>
      let k := posStage s v Ac
      if hk : k + 1 ≤ s * s then
        have hk0 : k ≤ s * s := Nat.le_of_lt hk
        let s1_val : Bool :=
          @decide (rawStoreBit φ true lam v) (Classical.propDecidable _)
        let s2_val : Bool :=
          @decide (rawStoreBit φ false lam v) (Classical.propDecidable _)
        let node : PosNode R.M (Pool R.M k) := {
          time := v
          cell := .pos pc Ac
          s1 := s1_val
          s2 := s2_val
          curPos := fun x₀ y₀ t1 t2 =>
            (LegalPool bd k v x₀ ∧ LegalPool bd k v y₀ ∧
              CellLt (poolCell x₀) (.pos pc Ac) ∧ CellLt (poolCell y₀) (.pos pc Ac) ∧
              v < t1 ∧ t1 < t2 ∧ t2 < s) ∧
            rawReadPos φ lam v (embedPool hk0 x₀) (embedPool hk0 y₀) (mkTripleSeq v t1 t2)
          curNeg := fun x₀ y₀ t1 t2 =>
            (LegalPool bd k v x₀ ∧ LegalPool bd k v y₀ ∧
              CellLt (poolCell x₀) (.pos pc Ac) ∧ CellLt (poolCell y₀) (.pos pc Ac) ∧
              v < t1 ∧ t1 < t2 ∧ t2 < s) →
            rawReadNeg φ lam v (embedPool hk0 x₀) (embedPool hk0 y₀) (mkTripleSeq v t1 t2)
          future := fun w J =>
            if v < w ∧ w < s ∧ InAct bd J ∧ R.act J v ≤ w then
              projPool hk0 (prev w (actSource J lam))
            else
              betaPool k 0
        }
        embedPool hk (inrPool node)
      else
        betaLabel 0

/-- Descending recursion table over `rem = 0 .. s` (`s - 1 - v ≤ rem`). -/
noncomputable def mkRecordTable {s : Nat} {R : RowSystem s} (bd : BaseData R)
    {P : PreorderedParams bd} (φ : Formula (P.prod (LabelPairParams bd))) :
    Nat → (Nat → RecordSource P → Label s R)
  | 0 => mkRecordStep bd φ (fun _ _ => betaLabel 0)
  | rem + 1 =>
      let prev := mkRecordTable bd φ rem
      fun v lam =>
        if s - 1 - v ≤ rem then prev v lam
        else mkRecordStep bd φ prev v lam

/-- Proposed record `Z(λ, v) : Label s R` (`reading.tex` line 31). -/
noncomputable def mkRecord {s : Nat} {R : RowSystem s} (bd : BaseData R)
    {P : PreorderedParams bd} (φ : Formula (P.prod (LabelPairParams bd)))
    (lam : RecordSource P) (v : Nat) : Label s R :=
  mkRecordTable bd φ s v lam

theorem mkRecordTable_stable {s : Nat} {R : RowSystem s} (bd : BaseData R)
    {P : PreorderedParams bd} (φ : Formula (P.prod (LabelPairParams bd)))
    (rem v : Nat) (lam : RecordSource P) (hrem : s - 1 - v ≤ rem) :
    mkRecordTable bd φ rem v lam = mkRecordTable bd φ (s - 1 - v) v lam := by
  induction rem with
  | zero =>
    have h0 : s - 1 - v = 0 := Nat.eq_zero_of_le_zero hrem
    rw [h0]
  | succ r ih =>
    dsimp only [mkRecordTable]
    split
    · next hr => exact ih hr
    · next hr =>
      have heq : s - 1 - v = r + 1 := by omega
      rw [heq]
      dsimp only [mkRecordTable]
      split
      · next hbad => omega
      · rfl

theorem mkRecord_unfold {s : Nat} {R : RowSystem s} (bd : BaseData R)
    {P : PreorderedParams bd} (φ : Formula (P.prod (LabelPairParams bd)))
    (lam : RecordSource P) (v : Nat) :
    mkRecord bd φ lam v =
      mkRecordStep bd φ
        (fun w lam' => if v < w ∧ w < s then mkRecord bd φ lam' w else betaLabel 0)
        v lam := by
  unfold mkRecord
  rw [mkRecordTable_stable bd φ s v lam (by omega)]
  rcases hrem : s - 1 - v with _ | r
  · -- `s - 1 - v = 0`: no `w` can satisfy `v < w ∧ w < s`!
    dsimp [mkRecordTable, mkRecordStep]
    cases lam.c with
    | bot => rfl
    | pos pc Ac =>
      dsimp
      split
      · congr 2
        apply congrArg (PosNode.mk _ _ _ _ _ _)
        funext w J
        split
        · next hdom =>
          split
          · next hvw => omega
          · rfl
        · rfl
      · rfl
  · -- `s - 1 - v = r + 1`: for `v < w < s`, `s - 1 - w ≤ r`, so `mkRecordTable r w = mkRecordTable s w`!
    dsimp only [mkRecordTable]
    split
    · next hbad => omega
    · dsimp [mkRecordStep]
      cases lam.c with
      | bot => rfl
      | pos pc Ac =>
        dsimp
        split
        · congr 2
          apply congrArg (PosNode.mk _ _ _ _ _ _)
          funext w J
          split
          · next hdom =>
            split
            · congr 1
              have hw_le : s - 1 - w ≤ r := by omega
              rw [mkRecordTable_stable bd φ r w _ hw_le,
                mkRecordTable_stable bd φ s w _ (by omega)]
            · next hnotvw => exact False.elim (hnotvw ⟨hdom.1, hdom.2.1⟩)
          · rfl
        · rfl


/-! ### Simultaneous Descending Induction for `Proposition 7.3` (`record:legal`) -/

/-- Bundle of legality, field evaluation, `Fix`-equality, and slot-composition properties
    proved simultaneously by descending induction on `v` (`rem ≥ s - 1 - v`). -/
structure RecordProp {s : Nat} {R : RowSystem s} (bd : BaseData R)
    {P : PreorderedParams bd} (φ : Formula (P.prod (LabelPairParams bd)))
    (v : Nat) (lam : RecordSource P) : Prop where
  legal : IsLegalLabel bd v (mkRecord bd φ lam v)
  cell_eq : poolCell (mkRecord bd φ lam v) = lam.c
  s1_iff : poolS1 (mkRecord bd φ lam v) = true ↔ rawStoreBit φ true lam v
  s2_iff : poolS2 (mkRecord bd φ lam v) = true ↔ rawStoreBit φ false lam v
  read_iff : ∀ (x y : Label s R) (T : Nat → Nat),
    T 0 = v → IsPrefix s 2 T →
    IsLegalLabel bd v x → IsLegalLabel bd v y →
    CellLt (poolCell x) lam.c → CellLt (poolCell y) lam.c →
      (poolReadPos (mkRecord bd φ lam v) x y T ↔ rawReadPos φ lam v x y T) ∧
      (poolReadNeg (mkRecord bd φ lam v) x y T ↔ rawReadNeg φ lam v x y T)
  fix_eq : ∀ (u : Nat) (L : R.M),
    lam.r (readPrefixLen φ) < u → u ≤ s → InAct bd L → R.Fix L u →
      mkRecord bd φ (actSource L lam) v = mkRecord bd φ lam v
  slot_eq : ∀ (w : Nat) (J : R.M),
    InAct bd J → R.act J v ≤ w → w < s →
      poolSlot v (mkRecord bd φ lam v) w J = mkRecord bd φ (actSource J lam) w

private theorem mkTripleSeq_agree2 {T : Nat → Nat} {v : Nat} (hT0 : T 0 = v) :
    ∀ j, j ≤ 2 → mkTripleSeq v (T 1) (T 2) j = T j := by
  intro j hj
  match j, hj with
  | 0, _ => exact hT0.symm
  | 1, _ => rfl
  | 2, _ => rfl

private theorem if_true_eq {α : Type} {P : Prop} [Decidable P] (h : P) (a b : α) :
    (if P then a else b) = a := by
  split
  · rfl
  · next hn => exact False.elim (hn h)

/-- Explicit `PosNode` constructed at stage `k = posStage s v Ac` for `mkRecord bd φ lam v`
    when `lam.c = .pos pc Ac` and `k + 1 ≤ s * s`. -/
noncomputable def mkRecordPosNode {s : Nat} {R : RowSystem s} (bd : BaseData R)
    {P : PreorderedParams bd} (φ : Formula (P.prod (LabelPairParams bd)))
    (v pc : Nat) (Ac : Marker6) (hk0 : posStage s v Ac ≤ s * s)
    (lam : RecordSource P) : PosNode R.M (Pool R.M (posStage s v Ac)) where
  time := v
  cell := .pos pc Ac
  s1 := @decide (rawStoreBit φ true lam v) (Classical.propDecidable _)
  s2 := @decide (rawStoreBit φ false lam v) (Classical.propDecidable _)
  curPos := fun x₀ y₀ t1 t2 =>
    (LegalPool bd (posStage s v Ac) v x₀ ∧ LegalPool bd (posStage s v Ac) v y₀ ∧
      CellLt (poolCell x₀) (.pos pc Ac) ∧ CellLt (poolCell y₀) (.pos pc Ac) ∧
      v < t1 ∧ t1 < t2 ∧ t2 < s) ∧
    rawReadPos φ lam v (embedPool hk0 x₀) (embedPool hk0 y₀) (mkTripleSeq v t1 t2)
  curNeg := fun x₀ y₀ t1 t2 =>
    (LegalPool bd (posStage s v Ac) v x₀ ∧ LegalPool bd (posStage s v Ac) v y₀ ∧
      CellLt (poolCell x₀) (.pos pc Ac) ∧ CellLt (poolCell y₀) (.pos pc Ac) ∧
      v < t1 ∧ t1 < t2 ∧ t2 < s) →
    rawReadNeg φ lam v (embedPool hk0 x₀) (embedPool hk0 y₀) (mkTripleSeq v t1 t2)
  future := fun w J =>
    if v < w ∧ w < s ∧ InAct bd J ∧ R.act J v ≤ w then
      projPool hk0 (if v < w ∧ w < s then mkRecord bd φ (actSource J lam) w else betaLabel 0)
    else
      betaPool (posStage s v Ac) 0

theorem mkRecord_pos_eq {s : Nat} {R : RowSystem s} (bd : BaseData R)
    {P : PreorderedParams bd} (φ : Formula (P.prod (LabelPairParams bd)))
    (v pc : Nat) (Ac : Marker6) (lam : RecordSource P)
    (hc_eq : lam.c = .pos pc Ac) (hk : posStage s v Ac + 1 ≤ s * s) :
    mkRecord bd φ lam v =
      embedPool hk (inrPool (mkRecordPosNode bd φ v pc Ac (Nat.le_of_lt hk) lam)) := by
  rw [mkRecord_unfold bd φ lam v]
  dsimp [mkRecordStep]
  rw [hc_eq]
  dsimp only
  split
  · rfl
  · next hbad => exact False.elim (hbad hk)

/-- Core stage-at-time-`v` lemma: assuming `RecordProp` holds at all strictly later times `w > v`
    (`v < w < s`), `mkRecordPosNode` satisfies `PosNodeLegal` and `mkRecord bd φ lam v` satisfies
    legality, cell, bits, and readings. -/
private theorem mkRecord_stage_at_time {s : Nat} {R : RowSystem s} (bd : BaseData R)
    {P : PreorderedParams bd} (φ : Formula (P.prod (LabelPairParams bd)))
    (v : Nat) (hvs : v < s)
    (ih : ∀ w lam', v < w → w < s →
      SourceValid bd P (readPrefixLen φ) lam' →
      lam'.r (readPrefixLen φ) < w → RecordProp bd φ w lam')
    (lam : RecordSource P)
    (hlam : SourceValid bd P (readPrefixLen φ) lam)
    (hrv : lam.r (readPrefixLen φ) < v)
    (pc : Nat) (Ac : Marker6) (hc_eq : lam.c = .pos pc Ac)
    (hc_val : CellValid bd v (.pos pc Ac)) :
    PosNodeLegal bd (posStage s v Ac) (LegalPool bd (posStage s v Ac))
      (mkRecordPosNode bd φ v pc Ac (Nat.le_of_lt (posStage_lt_sq hc_val)) lam) ∧
    IsLegalLabel bd v (mkRecord bd φ lam v) ∧
    poolCell (mkRecord bd φ lam v) = lam.c ∧
    (poolS1 (mkRecord bd φ lam v) = true ↔ rawStoreBit φ true lam v) ∧
    (poolS2 (mkRecord bd φ lam v) = true ↔ rawStoreBit φ false lam v) ∧
    (∀ (x y : Label s R) (T : Nat → Nat),
      T 0 = v → IsPrefix s 2 T →
      IsLegalLabel bd v x → IsLegalLabel bd v y →
      CellLt (poolCell x) lam.c → CellLt (poolCell y) lam.c →
        (poolReadPos (mkRecord bd φ lam v) x y T ↔ rawReadPos φ lam v x y T) ∧
        (poolReadNeg (mkRecord bd φ lam v) x y T ↔ rawReadNeg φ lam v x y T)) := by
  have hO0_lt_v : lam.O 0 < v := Nat.lt_trans hlam.O0_lt_r hrv
  have hrv_PO : lam.PO (readPrefixLen φ) < v := hrv
  have hr_s : lam.PO (readPrefixLen φ) < s := hlam.r_lt_sat
  have hk_lt : posStage s v Ac < s * s := posStage_lt_sq hc_val
  have hk : posStage s v Ac + 1 ≤ s * s := hk_lt
  have hk0 : posStage s v Ac ≤ s * s := Nat.le_of_lt hk_lt
  have hb_bounds := readPrefixLen_bounds φ
  have hb1 : 1 ≤ readPrefixLen φ := by omega
  have hb_Bp : 1 + (guardedPos φ).rk ≤ readPrefixLen φ := by omega
  have hb_Bn : 1 + (guardedNeg φ).rk ≤ readPrefixLen φ := by omega
  have hmk_eq : mkRecord bd φ lam v =
      embedPool hk (inrPool (mkRecordPosNode bd φ v pc Ac hk0 lam)) :=
    mkRecord_pos_eq bd φ v pc Ac lam hc_eq hk
  have hfut_props : ∀ (w : Nat) (J : R.M),
      v < w → w < s → InAct bd J → R.act J v ≤ w →
        SourceValid bd P (readPrefixLen φ) (actSource J lam) ∧
        (actSource J lam).r (readPrefixLen φ) < w ∧
        RecordProp bd φ w (actSource J lam) ∧
        embedPool hk0 ((mkRecordPosNode bd φ v pc Ac hk0 lam).future w J) =
          mkRecord bd φ (actSource J lam) w ∧
        LegalPool bd (posStage s v Ac) w ((mkRecordPosNode bd φ v pc Ac hk0 lam).future w J) := by
    intro w J hvw hws hJ hJv
    have hJr_lt_Jv : R.act J (lam.PO (readPrefixLen φ)) < R.act J v :=
      R.act_strict_of_target_lt_sat J hrv_PO (by omega) (by omega)
    have hJr_lt_w : (actSource J lam).r (readPrefixLen φ) < w := by
      show R.act J (lam.PO (readPrefixLen φ)) < w; omega
    have hJlam : SourceValid bd P (readPrefixLen φ) (actSource J lam) :=
      hlam.act hJ (by show R.act J (lam.PO (readPrefixLen φ)) < s; omega)
    have hRP := ih w (actSource J lam) hvw hws hJlam hJr_lt_w
    have hfut_def : (mkRecordPosNode bd φ v pc Ac hk0 lam).future w J =
        projPool hk0 (mkRecord bd φ (actSource J lam) w) := by
      dsimp only [mkRecordPosNode]
      have hdom : v < w ∧ w < s ∧ InAct bd J ∧ R.act J v ≤ w := ⟨hvw, hws, hJ, hJv⟩
      split
      · rw [if_true_eq ⟨hvw, hws⟩]
      · next hn => exact False.elim (hn hdom)
    have hstage_w : match poolCell (mkRecord bd φ (actSource J lam) w) with
        | .bot => True
        | .pos _ Aw => posStage s w Aw < posStage s v Ac := by
      rw [hRP.cell_eq]
      dsimp [actSource]; rw [hc_eq]; dsimp [actCell]
      have hJcv : CellValid bd w (.pos (R.act J pc) (Ac.act R J)) := by
        have := hRP.legal.cell_valid
        rw [hRP.cell_eq] at this; dsimp [actSource] at this; rw [hc_eq] at this; exact this
      exact posStage_lt_of_gt_time hc_val hJcv hvw
    have ⟨hround, hleg_k⟩ := hRP.legal.proj_roundtrip hk0 hstage_w
    rw [← hfut_def] at hround hleg_k
    exact ⟨hJlam, hJr_lt_w, hRP, hround, hleg_k⟩
  have hinl_embed : ∀ z : Pool R.M (posStage s v Ac),
      embedPool hk (inlPool z) = embedPool hk0 z := by
    intro z; rw [inlPool_eq_embedSucc z, embedPool_trans (Nat.le_succ _) hk z]
  have hnode_legal : PosNodeLegal bd (posStage s v Ac) (LegalPool bd (posStage s v Ac))
      (mkRecordPosNode bd φ v pc Ac hk0 lam) := {
    cell_pos := ⟨pc, Ac, rfl, hc_val, rfl⟩
    norm_cur := fun x₀ y₀ t1 t2 hnot => by
      dsimp only [mkRecordPosNode]
      exact ⟨⟨fun h => hnot h.1, False.elim⟩, ⟨fun _ => trivial, fun _ h => False.elim (hnot h)⟩⟩
    norm_future := fun w J hnot => by
      dsimp only [mkRecordPosNode]
      split
      · next hdom => exact False.elim (hnot hdom)
      · rfl
    future_legal := fun w J hvw hws hJ hJv => by
      obtain ⟨_, _, hRP, hround, hleg_k⟩ := hfut_props w J hvw hws hJ hJv
      refine ⟨hleg_k, ?_⟩
      rw [← poolCell_embed hk0 ((mkRecordPosNode bd φ v pc Ac hk0 lam).future w J),
        hround, hRP.cell_eq]
      dsimp [actSource]; rw [hc_eq]; rfl
    slot_comp_law := fun u w J K hJ hK hJv hKu hws => by
      dsimp only [mkRecordPosNode] at hJv ⊢
      have hus : u < s := R.lt_sat_of_act_lt_sat K (Nat.lt_of_le_of_lt hKu hws)
      have hinflJ : v ≤ R.act J v := R.act_infl J v (by omega)
      have hvu : v ≤ u := by omega
      have hinflK : u ≤ R.act K u := R.act_infl K u (by omega)
      have huw : u ≤ w := by omega
      have hKJ_v : R.act (R.comp K J) v ≤ w := by
        rw [R.act_comp K J v (by omega)]
        exact Nat.le_trans (R.act_mono K hJv (by omega)) hKu
      by_cases hvu_lt : v < u
      · have hvw_lt : v < w := by omega
        obtain ⟨hJlam, _, hRP_u, hround_u, _⟩ := hfut_props u J hvu_lt hus hJ hJv
        obtain ⟨_, _, _, hround_w, _⟩ := hfut_props w (R.comp K J) hvw_lt hws (hK.comp hJ) hKJ_v
        apply embedPool_inj hk
        change embedPool hk (poolSlot u (if v < u then inlPool ((mkRecordPosNode bd φ v pc Ac hk0 lam).future u J) else _) w K) =
          embedPool hk (if v < w then inlPool ((mkRecordPosNode bd φ v pc Ac hk0 lam).future w (R.comp K J)) else _)
        simp only [hvu_lt, hvw_lt, ↓reduceIte]
        change embedPool hk (inlPool (poolSlot u ((mkRecordPosNode bd φ v pc Ac hk0 lam).future u J) w K)) =
          embedPool hk (inlPool ((mkRecordPosNode bd φ v pc Ac hk0 lam).future w (R.comp K J)))
        rw [hinl_embed, hinl_embed, ← poolSlot_embed hk0 u _ w K,
          hround_u, hround_w, hRP_u.slot_eq w K hK hKu hws]
        have hKJ_O0 : R.act (R.comp K J) (lam.O 0) < s := by
          have hm := R.act_mono (R.comp K J) (Nat.le_of_lt hO0_lt_v) (by omega)
          omega
        rw [actSource_comp hlam hJ hK hKJ_O0]
      · have hueq : u = v := by omega
        rw [hueq] at hJv hKu ⊢
        have hJveq : R.act J v = v := by omega
        have hfixJ : R.Fix J (v + 1) := (R.act_eq_iff_fix_succ J hvs).mp hJveq
        have hnot_vv : ¬ (v < v) := Nat.lt_irrefl v
        by_cases hvw_lt : v < w
        · change poolSlot v (if v < v then _ else inrPool (mkRecordPosNode bd φ v pc Ac hk0 lam)) w K =
            (if v < w then inlPool ((mkRecordPosNode bd φ v pc Ac hk0 lam).future w (R.comp K J)) else _)
          simp only [hnot_vv, hvw_lt, ↓reduceIte]
          change (if v < w then inlPool ((mkRecordPosNode bd φ v pc Ac hk0 lam).future w K) else _) = _
          simp only [hvw_lt, ↓reduceIte]
          apply embedPool_inj hk
          rw [hinl_embed, hinl_embed]
          obtain ⟨_, hKr_w, hRP_Kw, hround_Kw, _⟩ := hfut_props w K hvw_lt hws hK hKu
          obtain ⟨_, _, _, hround_KJw, _⟩ :=
            hfut_props w (R.comp K J) hvw_lt hws (hK.comp hJ) hKJ_v
          rw [hround_Kw, hround_KJw]
          have hKJ_O0 : R.act (R.comp K J) (lam.O 0) < s := by
            have hm := R.act_mono (R.comp K J) (Nat.le_of_lt hO0_lt_v) (by omega)
            omega
          rw [actSource_comp hlam hJ hK hKJ_O0, actSource_conj hlam hJ hK hKJ_O0]
          have hKr_s : R.act K (lam.PO (readPrefixLen φ)) < s := by
            show (actSource K lam).r (readPrefixLen φ) < s
            exact Nat.lt_trans hKr_w hws
          have hKr_lt_Kv1 : (actSource K lam).r (readPrefixLen φ) < R.act K (v + 1) :=
            R.act_strict_lt K (by omega : lam.PO (readPrefixLen φ) < v + 1) (by omega) hKr_s
          exact (hRP_Kw.fix_eq (R.act K (v + 1)) (R.bat K J) hKr_lt_Kv1
            (R.act_le_sat K (v + 1) (by omega)) (hK.bat hJ)
            (R.fix_bat K J (by omega) hfixJ)).symm
        · have hweq : w = v := by omega
          rw [hweq]
          change poolSlot v (if v < v then _ else inrPool _) v K =
            (if v < v then _ else inrPool _)
          simp only [hnot_vv, ↓reduceIte]
          change (if v < v then _ else inrPool _) = inrPool _
          simp only [hnot_vv, ↓reduceIte]
    slot_fix_law := fun w J hJ hfixJ hJv hws => by
      dsimp only [mkRecordPosNode] at hfixJ hJv ⊢
      have hinflJ : v ≤ R.act J v := R.act_infl J v (by omega)
      by_cases hvw_lt : v < w
      · change (if v < w then inlPool ((mkRecordPosNode bd φ v pc Ac hk0 lam).future w J) else _) =
          (if v < w then inlPool ((mkRecordPosNode bd φ v pc Ac hk0 lam).future w R.id) else _)
        simp only [hvw_lt, ↓reduceIte]
        apply embedPool_inj hk
        rw [hinl_embed, hinl_embed]
        obtain ⟨_, _, _, hround_Jw, _⟩ := hfut_props w J hvw_lt hws hJ hJv
        obtain ⟨_, _, _, hround_idw, _⟩ :=
          hfut_props w R.id hvw_lt hws (InAct.id bd) (by rw [R.act_id v (by omega)]; omega)
        rw [hround_Jw, hround_idw, actSource_id hlam]
        have hRP_w := ih w lam hvw_lt hws hlam (Nat.lt_trans hrv hvw_lt)
        exact hRP_w.fix_eq v J hrv (by omega) hJ hfixJ
      · have hweq : w = v := by omega
        rw [hweq]
        have hnot_vv : ¬ (v < v) := Nat.lt_irrefl v
        change (if v < v then _ else inrPool _) = (if v < v then _ else inrPool _)
        simp only [hnot_vv, ↓reduceIte]
    s1_cov := fun J hJ hJv hs1 => by
      dsimp only [mkRecordPosNode] at hJv hs1 ⊢
      have hS1_raw : rawStoreBit φ true lam v := of_decide_eq_true hs1
      have hinfl : v ≤ R.act J v := R.act_infl J v (by omega)
      by_cases hlt : v < R.act J v
      · change poolS1 (if v < R.act J v then inlPool ((mkRecordPosNode bd φ v pc Ac hk0 lam).future (R.act J v) J) else _) = true
        simp only [hlt, ↓reduceIte]
        obtain ⟨_, _, hRP, hround, _⟩ := hfut_props (R.act J v) J hlt hJv hJ (Nat.le_refl _)
        change poolS1 ((mkRecordPosNode bd φ v pc Ac hk0 lam).future (R.act J v) J) = true
        rw [← poolS1_embed hk0 _, hround]
        exact hRP.s1_iff.mpr (rawStoreBit_cov φ true hlam hvs hJ hJv hS1_raw)
      · have hnot : ¬ (v < R.act J v) := hlt
        change poolS1 (if v < R.act J v then _ else inrPool (mkRecordPosNode bd φ v pc Ac hk0 lam)) = true
        simp only [hnot, ↓reduceIte]
        exact hs1
    s1_up := fun w hvw hws hs1 => by
      dsimp only [mkRecordPosNode] at hvw hs1 ⊢
      have hS1_raw : rawStoreBit φ true lam v := of_decide_eq_true hs1
      by_cases hlt : v < w
      · change poolS1 (if v < w then inlPool ((mkRecordPosNode bd φ v pc Ac hk0 lam).future w R.id) else _) = true
        simp only [hlt, ↓reduceIte]
        obtain ⟨_, _, hRP, hround, _⟩ :=
          hfut_props w R.id hlt hws (InAct.id bd) (by rw [R.act_id v (by omega)]; exact hvw)
        change poolS1 ((mkRecordPosNode bd φ v pc Ac hk0 lam).future w R.id) = true
        rw [← poolS1_embed hk0 _, hround]
        apply hRP.s1_iff.mpr
        rw [actSource_id hlam]
        exact rawStoreBit_up φ true lam hvw hS1_raw
      · have hnot : ¬ (v < w) := hlt
        change poolS1 (if v < w then _ else inrPool (mkRecordPosNode bd φ v pc Ac hk0 lam)) = true
        simp only [hnot, ↓reduceIte]
        exact hs1
    s2_cov := fun J hJ hJv hs2 => by
      dsimp only [mkRecordPosNode] at hJv hs2 ⊢
      have hS2_raw : rawStoreBit φ false lam v := of_decide_eq_true hs2
      have hinfl : v ≤ R.act J v := R.act_infl J v (by omega)
      by_cases hlt : v < R.act J v
      · change poolS2 (if v < R.act J v then inlPool ((mkRecordPosNode bd φ v pc Ac hk0 lam).future (R.act J v) J) else _) = true
        simp only [hlt, ↓reduceIte]
        obtain ⟨_, _, hRP, hround, _⟩ := hfut_props (R.act J v) J hlt hJv hJ (Nat.le_refl _)
        change poolS2 ((mkRecordPosNode bd φ v pc Ac hk0 lam).future (R.act J v) J) = true
        rw [← poolS2_embed hk0 _, hround]
        exact hRP.s2_iff.mpr (rawStoreBit_cov φ false hlam hvs hJ hJv hS2_raw)
      · have hnot : ¬ (v < R.act J v) := hlt
        change poolS2 (if v < R.act J v then _ else inrPool (mkRecordPosNode bd φ v pc Ac hk0 lam)) = true
        simp only [hnot, ↓reduceIte]
        exact hs2
    s2_up := fun w hvw hws hs2 => by
      dsimp only [mkRecordPosNode] at hvw hs2 ⊢
      have hS2_raw : rawStoreBit φ false lam v := of_decide_eq_true hs2
      by_cases hlt : v < w
      · change poolS2 (if v < w then inlPool ((mkRecordPosNode bd φ v pc Ac hk0 lam).future w R.id) else _) = true
        simp only [hlt, ↓reduceIte]
        obtain ⟨_, _, hRP, hround, _⟩ :=
          hfut_props w R.id hlt hws (InAct.id bd) (by rw [R.act_id v (by omega)]; exact hvw)
        change poolS2 ((mkRecordPosNode bd φ v pc Ac hk0 lam).future w R.id) = true
        rw [← poolS2_embed hk0 _, hround]
        apply hRP.s2_iff.mpr
        rw [actSource_id hlam]
        exact rawStoreBit_up φ false lam hvw hS2_raw
      · have hnot : ¬ (v < w) := hlt
        change poolS2 (if v < w then _ else inrPool (mkRecordPosNode bd φ v pc Ac hk0 lam)) = true
        simp only [hnot, ↓reduceIte]
        exact hs2
    read_cov := fun T J x₀ y₀ hT0 hpre hJ hJT2 hx₀ hy₀ hcx₀ hcy₀ => by
      have hT0_v : T 0 = v := hT0
      have hx₀_v : LegalPool bd (posStage s v Ac) v x₀ := hx₀
      have hy₀_v : LegalPool bd (posStage s v Ac) v y₀ := hy₀
      have hcx₀_v : CellLt (poolCell x₀) (.pos pc Ac) := hcx₀
      have hcy₀_v : CellLt (poolCell y₀) (.pos pc Ac) := hcy₀
      have hx_full : IsLegalLabel bd v (embedPool hk0 x₀) :=
        (LegalPool.embed_iff hk0 v x₀).mpr hx₀_v
      have hy_full : IsLegalLabel bd v (embedPool hk0 y₀) :=
        (LegalPool.embed_iff hk0 v y₀).mpr hy₀_v
      have hT_ag := mkTripleSeq_agree2 hT0_v
      have hJv_s : R.act J v < s := by
        rw [← hT0_v]
        exact Nat.lt_of_le_of_lt (R.act_mono J (hpre.entry_le_entry (Nat.zero_le 2) (Nat.le_refl 2))
          (by have := hpre.2; omega)) hJT2
      have hJT_pre : IsPrefix s 2 (actSeq R J T) := hpre.act R J hJT2
      have hJx₀_leg : LegalPool bd (posStage s v Ac) (R.act J v) (poolSlot v x₀ (R.act J v) J) :=
        (hx₀_v.slot_legal hJ (Nat.le_refl _) hJv_s).1
      have hJy₀_leg : LegalPool bd (posStage s v Ac) (R.act J v) (poolSlot v y₀ (R.act J v) J) :=
        (hy₀_v.slot_legal hJ (Nat.le_refl _) hJv_s).1
      have hJx_emb : embedPool hk0 (poolSlot v x₀ (R.act J v) J) =
          poolSlot v (embedPool hk0 x₀) (R.act J v) J :=
        (poolSlot_embed hk0 v x₀ (R.act J v) J).symm
      have hJy_emb : embedPool hk0 (poolSlot v y₀ (R.act J v) J) =
          poolSlot v (embedPool hk0 y₀) (R.act J v) J :=
        (poolSlot_embed hk0 v y₀ (R.act J v) J).symm
      have hcov_pos : rawReadPos φ lam v (embedPool hk0 x₀) (embedPool hk0 y₀) T →
          rawReadPos φ (actSource J lam) (R.act J v)
            (poolSlot v (embedPool hk0 x₀) (R.act J v) J)
            (poolSlot v (embedPool hk0 y₀) (R.act J v) J) (actSeq R J T) := by
        intro ⟨⟨hxd, hyd⟩, W, hw⟩
        have hxd' : CellLe (poolCell (poolSlot v (embedPool hk0 x₀) (R.act J v) J))
            (actCell R J lam.d) := by
          rw [(hx_full.slot_legal hJ (Nat.le_refl _) hJv_s).2]
          exact (cellLe_act_iff hx_full.cell_valid
            (hlam.d_valid.mono_time (Nat.le_of_lt hO0_lt_v) hvs) hJv_s).mpr hxd
        have hyd' : CellLt (poolCell (poolSlot v (embedPool hk0 y₀) (R.act J v) J))
            (actCell R J lam.c) := by
          rw [(hy_full.slot_legal hJ (Nat.le_refl _) hJv_s).2, hc_eq]
          rw [hc_eq] at hyd
          exact (cellLt_act_iff hy_full.cell_valid hc_val hJv_s).mpr hyd
        have hx_T0 : IsLegalLabel bd (T 0) (embedPool hk0 x₀) := by rwa [hT0_v]
        have hy_T0 : IsLegalLabel bd (T 0) (embedPool hk0 y₀) := by rwa [hT0_v]
        have hw_T0 : readCommandWitness (readPrefixLen φ) (guardedPos φ) lam (T 0)
            (embedPool hk0 x₀) (embedPool hk0 y₀) T W := by rwa [hT0_v]
        have hw' := readWitness_cov (guardedPos φ) hb_Bp hb1 hlam hpre hx_T0 hy_T0 hJ hJT2 hw_T0
        rw [hT0_v] at hw'
        exact ⟨⟨hxd', hyd'⟩, R.bat J W, hw'⟩
      have hcov_neg : rawReadNeg φ lam v (embedPool hk0 x₀) (embedPool hk0 y₀) T →
          rawReadNeg φ (actSource J lam) (R.act J v)
            (poolSlot v (embedPool hk0 x₀) (R.act J v) J)
            (poolSlot v (embedPool hk0 y₀) (R.act J v) J) (actSeq R J T) := by
        intro hneg ⟨hxd', hyd'⟩
        have hxd : CellLe (poolCell (embedPool hk0 x₀)) lam.d := by
          rw [(hx_full.slot_legal hJ (Nat.le_refl _) hJv_s).2] at hxd'
          exact (cellLe_act_iff hx_full.cell_valid
            (hlam.d_valid.mono_time (Nat.le_of_lt hO0_lt_v) hvs) hJv_s).mp hxd'
        have hyd : CellLt (poolCell (embedPool hk0 y₀)) lam.c := by
          change CellLt _ (actCell R J lam.c) at hyd'
          rw [(hy_full.slot_legal hJ (Nat.le_refl _) hJv_s).2, hc_eq] at hyd'
          rw [hc_eq]
          exact (cellLt_act_iff hy_full.cell_valid hc_val hJv_s).mp hyd'
        obtain ⟨W, hw⟩ := hneg ⟨hxd, hyd⟩
        have hx_T0 : IsLegalLabel bd (T 0) (embedPool hk0 x₀) := by rwa [hT0_v]
        have hy_T0 : IsLegalLabel bd (T 0) (embedPool hk0 y₀) := by rwa [hT0_v]
        have hw_T0 : readCommandWitness (readPrefixLen φ) (guardedNeg φ) lam (T 0)
            (embedPool hk0 x₀) (embedPool hk0 y₀) T W := by rwa [hT0_v]
        have hw' := readWitness_cov (guardedNeg φ) hb_Bn hb1 hlam hpre hx_T0 hy_T0 hJ hJT2 hw_T0
        rw [hT0_v] at hw'
        exact ⟨R.bat J W, hw'⟩
      have hinfl : v ≤ R.act J v := R.act_infl J v (by omega)
      by_cases hlt : v < R.act J v
      · obtain ⟨_, _, hRP_J, hround_J, _⟩ := hfut_props (R.act J v) J hlt hJv_s hJ (Nat.le_refl _)
        have hslot_node : poolSlot (mkRecordPosNode bd φ v pc Ac hk0 lam).time
            (inrPool (mkRecordPosNode bd φ v pc Ac hk0 lam))
            (R.act J (mkRecordPosNode bd φ v pc Ac hk0 lam).time) J =
            inlPool ((mkRecordPosNode bd φ v pc Ac hk0 lam).future (R.act J v) J) := by
          change (if v < R.act J v then inlPool _ else _) = _
          simp only [hlt, ↓reduceIte]; rfl
        rw [hslot_node]
        have hcxJ : CellLt (poolCell (embedPool hk0 (poolSlot v x₀ (R.act J v) J)))
            (actSource J lam).c := by
          rw [poolCell_embed, (hx₀_v.slot_legal hJ (Nat.le_refl _) hJv_s).2]
          dsimp [actSource]; rw [hc_eq]
          exact (cellLt_act_iff hx₀_v.cell_valid hc_val hJv_s).mpr hcx₀_v
        have hcyJ : CellLt (poolCell (embedPool hk0 (poolSlot v y₀ (R.act J v) J)))
            (actSource J lam).c := by
          rw [poolCell_embed, (hy₀_v.slot_legal hJ (Nat.le_refl _) hJv_s).2]
          dsimp [actSource]; rw [hc_eq]
          exact (cellLt_act_iff hy₀_v.cell_valid hc_val hJv_s).mpr hcy₀_v
        have ⟨hiffP, hiffN⟩ := hRP_J.read_iff
          (embedPool hk0 (poolSlot v x₀ (R.act J v) J))
          (embedPool hk0 (poolSlot v y₀ (R.act J v) J))
          (actSeq R J T)
          (by dsimp [actSeq]; rw [hT0_v]) hJT_pre
          ((LegalPool.embed_iff hk0 _ _).mpr hJx₀_leg)
          ((LegalPool.embed_iff hk0 _ _).mpr hJy₀_leg)
          hcxJ hcyJ
        have hP_emb := poolReadPos_embed hk
          (inlPool ((mkRecordPosNode bd φ v pc Ac hk0 lam).future (R.act J v) J))
          (inlPool (poolSlot v x₀ (R.act J v) J))
          (inlPool (poolSlot v y₀ (R.act J v) J)) (actSeq R J T)
        have hN_emb := poolReadNeg_embed hk
          (inlPool ((mkRecordPosNode bd φ v pc Ac hk0 lam).future (R.act J v) J))
          (inlPool (poolSlot v x₀ (R.act J v) J))
          (inlPool (poolSlot v y₀ (R.act J v) J)) (actSeq R J T)
        rw [hinl_embed, hinl_embed, hinl_embed, hround_J] at hP_emb hN_emb
        constructor
        · intro hcur
          have hraw := (rawRead_ext φ lam v _ _ hT_ag).1.mp hcur.2
          have hrawJ := hcov_pos hraw
          rw [← hJx_emb, ← hJy_emb] at hrawJ
          exact hP_emb.mp (hiffP.mpr hrawJ)
        · intro hcur
          have h01 : v < T 1 := by rw [← hT0_v]; exact hpre.1 0 (by decide)
          have h12 : T 1 < T 2 := hpre.1 1 (by decide)
          have hraw := (rawRead_ext φ lam v _ _ hT_ag).2.mp
            (hcur ⟨hx₀_v, hy₀_v, hcx₀_v, hcy₀_v, h01, h12, hpre.2⟩)
          have hrawJ := hcov_neg hraw
          rw [← hJx_emb, ← hJy_emb] at hrawJ
          exact hN_emb.mp (hiffN.mpr hrawJ)
      · have heq : R.act J v = v := by omega
        have hfixJ : R.Fix J (v + 1) := (R.act_eq_iff_fix_succ J hvs).mp heq
        have hslot_node : poolSlot (mkRecordPosNode bd φ v pc Ac hk0 lam).time
            (inrPool (mkRecordPosNode bd φ v pc Ac hk0 lam))
            (R.act J (mkRecordPosNode bd φ v pc Ac hk0 lam).time) J =
            inrPool (mkRecordPosNode bd φ v pc Ac hk0 lam) := by
          change (if v < R.act J v then _ else inrPool _) = _
          simp only [hlt, ↓reduceIte]
        rw [hslot_node]
        have hJx₀_eq : poolSlot v x₀ (R.act J v) J = x₀ := by
          rw [heq, hx₀_v.slot_fix hJ (R.fix_mono (by omega) hfixJ) (by rw [heq]; exact Nat.le_refl v) hvs,
            hx₀_v.slot_id]
        have hJy₀_eq : poolSlot v y₀ (R.act J v) J = y₀ := by
          rw [heq, hy₀_v.slot_fix hJ (R.fix_mono (by omega) hfixJ) (by rw [heq]; exact Nat.le_refl v) hvs,
            hy₀_v.slot_id]
        have ⟨hinvP, hinvN⟩ := lemma71_read_invariance_all_slots φ hlam
          (u := v + 1) (by omega) (by omega) hJ hfixJ (InAct.id bd)
          (by rw [R.act_id _ (Nat.le_of_lt hr_s)]; exact hr_s)
          hvs (T := actSeq R J T) hJT2 hx_full (y := embedPool hk0 y₀)
        rw [actSource_id (hlam.act hJ (by
          rw [hfixJ _ (Nat.lt_trans hrv_PO (Nat.lt_succ_self v))]; exact hr_s)),
          actSource_id hlam] at hinvP hinvN
        have hJT0 : actSeq R J T 0 = v := by dsimp [actSeq]; rw [hT0_v, heq]
        have hJT_ag := mkTripleSeq_agree2 hJT0
        have h01' : v < R.act J (T 1) := by rw [← hJT0]; exact hJT_pre.1 0 (by decide)
        have h12' : R.act J (T 1) < R.act J (T 2) := hJT_pre.1 1 (by decide)
        constructor
        · intro hcur
          have hraw := (rawRead_ext φ lam v _ _ hT_ag).1.mp hcur.2
          have hrawJ := hcov_pos hraw
          rw [← hJx_emb, ← hJy_emb, hJx₀_eq, hJy₀_eq, heq] at hrawJ
          have hraw0 := hinvP.mp hrawJ
          have hraw_tr := (rawRead_ext φ lam v _ _ hJT_ag).1.mpr hraw0
          change poolReadPos (inrPool (mkRecordPosNode bd φ v pc Ac hk0 lam))
            (inlPool (poolSlot v x₀ (R.act J v) J)) (inlPool (poolSlot v y₀ (R.act J v) J)) _
          rw [hJx₀_eq, hJy₀_eq]
          exact ⟨hcx₀_v, hcy₀_v, ⟨hx₀_v, hy₀_v, hcx₀_v, hcy₀_v, h01', h12', hJT2⟩, hraw_tr⟩
        · intro hcur
          have h01 : v < T 1 := by rw [← hT0_v]; exact hpre.1 0 (by decide)
          have h12 : T 1 < T 2 := hpre.1 1 (by decide)
          have hraw := (rawRead_ext φ lam v _ _ hT_ag).2.mp
            (hcur ⟨hx₀_v, hy₀_v, hcx₀_v, hcy₀_v, h01, h12, hpre.2⟩)
          have hrawJ := hcov_neg hraw
          rw [← hJx_emb, ← hJy_emb, hJx₀_eq, hJy₀_eq, heq] at hrawJ
          have hraw0 := hinvN.mp hrawJ
          have hraw_tr := (rawRead_ext φ lam v _ _ hJT_ag).2.mpr hraw0
          change poolReadNeg (inrPool (mkRecordPosNode bd φ v pc Ac hk0 lam))
            (inlPool (poolSlot v x₀ (R.act J v) J)) (inlPool (poolSlot v y₀ (R.act J v) J)) _
          rw [hJx₀_eq, hJy₀_eq]
          intro _ _; exact hraw_tr
    read_up := fun t1 t2 w x₀ y₀ h01 h12 h2w hws hx₀ hy₀ hcx₀ hcy₀ => by
      have hx_full : IsLegalLabel bd v (embedPool hk0 x₀) :=
        (LegalPool.embed_iff hk0 v x₀).mpr hx₀
      have hy_full : IsLegalLabel bd v (embedPool hk0 y₀) :=
        (LegalPool.embed_iff hk0 v y₀).mpr hy₀
      have hset_eq : ∀ j, j ≤ 2 →
          setAt (mkTripleSeq v t1 t2) 2 w j = mkTripleSeq v t1 w j := by
        intro j hj
        match j, hj with
        | 0, _ => rfl
        | 1, _ => rfl
        | 2, _ => rfl
      constructor
      · intro ⟨_, hr, W, hw⟩
        have hw' := readWitness_mono_and_up (guardedPos φ) hlam hvs h2w hws
          hx_full hx_full hy_full hy_full (LabelLe.refl hx_full) (LabelLe.refl hy_full) hw
        exact ⟨⟨hx₀, hy₀, hcx₀, hcy₀, h01, by omega, hws⟩,
          (rawRead_ext φ lam v _ _ hset_eq).1.mp ⟨hr, W, hw'⟩⟩
      · intro hcur _
        have hraw := hcur ⟨hx₀, hy₀, hcx₀, hcy₀, h01, h12, by omega⟩
        intro hr
        obtain ⟨W, hw⟩ := hraw hr
        have hw' := readWitness_mono_and_up (guardedNeg φ) hlam hvs h2w hws
          hx_full hx_full hy_full hy_full (LabelLe.refl hx_full) (LabelLe.refl hy_full) hw
        exact ((rawRead_ext φ lam v _ _ hset_eq).2.mp (fun _ => ⟨W, hw'⟩)) hr
    read_mono := fun t1 t2 x₁ x₂ y₁ y₂ h01 h12 h2s hx₁ hx₂ hy₁ hy₂ hcx₁ hcy₁ hlex₀ hley₀ => by
      have hx₁_f : IsLegalLabel bd v (embedPool hk0 x₁) := (LegalPool.embed_iff hk0 v x₁).mpr hx₁
      have hx₂_f : IsLegalLabel bd v (embedPool hk0 x₂) := (LegalPool.embed_iff hk0 v x₂).mpr hx₂
      have hy₁_f : IsLegalLabel bd v (embedPool hk0 y₁) := (LegalPool.embed_iff hk0 v y₁).mpr hy₁
      have hy₂_f : IsLegalLabel bd v (embedPool hk0 y₂) := (LegalPool.embed_iff hk0 v y₂).mpr hy₂
      have hcx₂ : CellLt (poolCell x₂) (.pos pc Ac) := by rwa [← hlex₀.1]
      have hcy₂ : CellLt (poolCell y₂) (.pos pc Ac) := by rwa [← hley₀.1]
      have hst_x : match poolCell x₁ with | .bot => True | .pos _ Ax => posStage s v Ax ≤ posStage s v Ac := by
        cases hcx : poolCell x₁ with
        | bot => trivial
        | pos px Ax =>
          have hxv : CellValid bd v (.pos px Ax) := by have := hx₁.cell_valid; rwa [hcx] at this
          rw [hcx] at hcx₁
          exact Nat.le_of_lt (posStage_lt_of_cellLt hxv hc_val hcx₁)
      have hst_y : match poolCell y₁ with | .bot => True | .pos _ Ay => posStage s v Ay ≤ posStage s v Ac := by
        cases hcy : poolCell y₁ with
        | bot => trivial
        | pos py Ay =>
          have hyv : CellValid bd v (.pos py Ay) := by have := hy₁.cell_valid; rwa [hcy] at this
          rw [hcy] at hcy₁
          exact Nat.le_of_lt (posStage_lt_of_cellLt hyv hc_val hcy₁)
      have hlex : LabelLe bd v (embedPool hk0 x₁) (embedPool hk0 x₂) :=
        (poolPreorder_embed_iff hk0 hx₁ hx₂ hst_x).mpr hlex₀
      have hley : LabelLe bd v (embedPool hk0 y₁) (embedPool hk0 y₂) :=
        (poolPreorder_embed_iff hk0 hy₁ hy₂ hst_y).mpr hley₀
      have hset_self : ∀ j, j ≤ 2 →
          setAt (mkTripleSeq v t1 t2) 2 t2 j = mkTripleSeq v t1 t2 j := by
        intro j hj
        match j, hj with
        | 0, _ => rfl
        | 1, _ => rfl
        | 2, _ => rfl
      have hrange_eq : InReadRange lam (embedPool hk0 x₁) (embedPool hk0 y₁) ↔
          InReadRange lam (embedPool hk0 x₂) (embedPool hk0 y₂) := by
        dsimp [InReadRange]
        rw [poolCell_embed, poolCell_embed, poolCell_embed, poolCell_embed, hlex₀.1, hley₀.1]
      constructor
      · intro ⟨_, hr, W, hw⟩
        have hw' := readWitness_mono_and_up (guardedPos φ) hlam hvs (Nat.le_refl t2) h2s
          hx₁_f hx₂_f hy₁_f hy₂_f hlex hley hw
        exact ⟨⟨hx₂, hy₂, hcx₂, hcy₂, h01, h12, h2s⟩,
          (rawRead_ext φ lam v _ _ hset_self).1.mp ⟨hrange_eq.mp hr, W, hw'⟩⟩
      · intro hcur _ hr₂
        have hraw₁ := hcur ⟨hx₁, hy₁, hcx₁, hcy₁, h01, h12, h2s⟩ (hrange_eq.mpr hr₂)
        obtain ⟨W, hw⟩ := hraw₁
        have hw' := readWitness_mono_and_up (guardedNeg φ) hlam hvs (Nat.le_refl t2) h2s
          hx₁_f hx₂_f hy₁_f hy₂_f hlex hley hw
        exact ((rawRead_ext φ lam v _ _ hset_self).2.mp (fun _ => ⟨W, hw'⟩)) hr₂
    back_law := fun p0 A0 hc0 L w T x₀ y₀ hL hfixL hLv hws hT0 hpre hx₀ hy₀ hcx₀ hcy₀ => by
      dsimp only [mkRecordPosNode] at hc0 hLv
      injection hc0 with hp0 hA0; subst hp0; subst hA0
      have hinfl : v ≤ R.act L v := R.act_infl L v (by omega)
      by_cases hvw_lt : v < w
      · have hslotL : poolSlot v (inrPool (mkRecordPosNode bd φ v pc Ac hk0 lam)) w L =
            inlPool ((mkRecordPosNode bd φ v pc Ac hk0 lam).future w L) := by
          change (if v < w then inlPool _ else _) = _; simp only [hvw_lt, ↓reduceIte]
        have hslotId : poolSlot v (inrPool (mkRecordPosNode bd φ v pc Ac hk0 lam)) w R.id =
            inlPool ((mkRecordPosNode bd φ v pc Ac hk0 lam).future w R.id) := by
          change (if v < w then inlPool _ else _) = _; simp only [hvw_lt, ↓reduceIte]
        change (poolReadPos (poolSlot v (inrPool (mkRecordPosNode bd φ v pc Ac hk0 lam)) w L) (inlPool x₀) (inlPool y₀) T →
            poolReadPos (poolSlot v (inrPool (mkRecordPosNode bd φ v pc Ac hk0 lam)) w R.id) (inlPool x₀) (inlPool y₀) T) ∧
          (poolReadNeg (poolSlot v (inrPool (mkRecordPosNode bd φ v pc Ac hk0 lam)) w L) (inlPool x₀) (inlPool y₀) T →
            poolReadNeg (poolSlot v (inrPool (mkRecordPosNode bd φ v pc Ac hk0 lam)) w R.id) (inlPool x₀) (inlPool y₀) T)
        rw [hslotL, hslotId]
        obtain ⟨_, hLr_w, hRP_Lw, hround_Lw, _⟩ := hfut_props w L hvw_lt hws hL hLv
        obtain ⟨_, _, hRP_idw, hround_idw, _⟩ :=
          hfut_props w R.id hvw_lt hws (InAct.id bd) (by rw [R.act_id v (by omega)]; omega)
        have hc_w : CellValid bd w (.pos pc Ac) := hc_val.mono_time (Nat.le_of_lt hvw_lt) hws
        have hcx_L : CellLt (poolCell (embedPool hk0 x₀)) (actSource L lam).c := by
          rw [poolCell_embed]; dsimp [actSource]; rw [hc_eq]
          exact (cellLt_fix_ac_iff hc_w hfixL _).mpr hcx₀
        have hcy_L : CellLt (poolCell (embedPool hk0 y₀)) (actSource L lam).c := by
          rw [poolCell_embed]; dsimp [actSource]; rw [hc_eq]
          exact (cellLt_fix_ac_iff hc_w hfixL _).mpr hcy₀
        have hcx_id : CellLt (poolCell (embedPool hk0 x₀)) (actSource R.id lam).c := by
          rw [actSource_id hlam, poolCell_embed, hc_eq]; exact hcx₀
        have hcy_id : CellLt (poolCell (embedPool hk0 y₀)) (actSource R.id lam).c := by
          rw [actSource_id hlam, poolCell_embed, hc_eq]; exact hcy₀
        have hx_f : IsLegalLabel bd w (embedPool hk0 x₀) := (LegalPool.embed_iff hk0 w x₀).mpr hx₀
        have hy_f : IsLegalLabel bd w (embedPool hk0 y₀) := (LegalPool.embed_iff hk0 w y₀).mpr hy₀
        have ⟨hiffLP, hiffLN⟩ := hRP_Lw.read_iff _ _ T hT0 hpre hx_f hy_f hcx_L hcy_L
        have ⟨hiffIdP, hiffIdN⟩ := hRP_idw.read_iff _ _ T hT0 hpre hx_f hy_f hcx_id hcy_id
        have eLP := poolReadPos_embed hk
          (inlPool ((mkRecordPosNode bd φ v pc Ac hk0 lam).future w L)) (inlPool x₀) (inlPool y₀) T
        have eLN := poolReadNeg_embed hk
          (inlPool ((mkRecordPosNode bd φ v pc Ac hk0 lam).future w L)) (inlPool x₀) (inlPool y₀) T
        have eIP := poolReadPos_embed hk
          (inlPool ((mkRecordPosNode bd φ v pc Ac hk0 lam).future w R.id)) (inlPool x₀) (inlPool y₀) T
        have eIN := poolReadNeg_embed hk
          (inlPool ((mkRecordPosNode bd φ v pc Ac hk0 lam).future w R.id)) (inlPool x₀) (inlPool y₀) T
        rw [hinl_embed, hinl_embed, hinl_embed, hround_Lw] at eLP eLN
        rw [hinl_embed, hinl_embed, hinl_embed, hround_idw] at eIP eIN
        have hLr_s : R.act L (lam.r (readPrefixLen φ)) < s := by
          show (actSource L lam).r (readPrefixLen φ) < s; exact Nat.lt_trans hLr_w hws
        have ⟨hbP, hbN⟩ := rawRead_back φ hlam hc_eq hL hfixL hLr_s hws hpre.2 hx_f
          (y := embedPool hk0 y₀) (T := T)
        rw [actSource_id hlam] at hiffIdP hiffIdN eIP eIN
        exact ⟨fun h => eIP.mp (hiffIdP.mpr (hbP (hiffLP.mp (eLP.mpr h)))),
               fun h => eIN.mp (hiffIdN.mpr (hbN (hiffLN.mp (eLN.mpr h))))⟩
      · have hweq : w = v := by omega
        rw [hweq]
        have hnot_vv : ¬ (v < v) := Nat.lt_irrefl v
        change (poolReadPos (if v < v then _ else inrPool _) _ _ T →
            poolReadPos (if v < v then _ else inrPool _) _ _ T) ∧
          (poolReadNeg (if v < v then _ else inrPool _) _ _ T →
            poolReadNeg (if v < v then _ else inrPool _) _ _ T)
        simp only [hnot_vv, ↓reduceIte]
        exact ⟨id, id⟩
    filter_reject_clash := fun T x₀ y₀ hT hT0 hx₀ hy₀ hcx₀ hcy₀ hGZ hGx hGy hKp hKn => by
      have hT0_v : T 0 = v := hT0
      have hx₀_v : LegalPool bd (posStage s v Ac) v x₀ := hx₀
      have hy₀_v : LegalPool bd (posStage s v Ac) v y₀ := hy₀
      have hcx₀_v : CellLt (poolCell x₀) (.pos pc Ac) := hcx₀
      have hcy₀_v : CellLt (poolCell y₀) (.pos pc Ac) := hcy₀
      have hS2_raw : rawStoreBit φ false lam (T 0) := by
        rw [hT0_v]; exact of_decide_eq_true hGZ.1.2
      have helig : CellElig bd lam.c T := by
        have h := hGZ.2; dsimp [poolCell, mkRecordPosNode] at h; rwa [hc_eq]
      have hnot_KD2 := lemma72_extract_recover φ false hlam (hT.isCol.take bd.hH) helig
        (by rw [hT0_v]; exact hrv) hS2_raw
      apply hnot_KD2
      intro J hJ hJT5 hD2_J
      have hT_pre5 : IsPrefix s 5 T := hT.isCol.take (by have := bd.hH; omega)
      have hJT4_s : R.act J (T 4) < s :=
        Nat.lt_of_le_of_lt (R.act_mono J (hT_pre5.entry_le_entry (by decide : 4 ≤ 5) (Nat.le_refl 5))
          (by have := hT_pre5.2; omega)) hJT5
      have hJT0_s : R.act J (T 0) < s :=
        Nat.lt_of_le_of_lt (R.act_mono J (hT_pre5.entry_le_entry (Nat.zero_le 5) (Nat.le_refl 5))
          (by have := hT_pre5.2; omega)) hJT5
      have hJr_s : R.act J (lam.PO (readPrefixLen φ)) < s := by
        have hr_T0 : lam.PO (readPrefixLen φ) < T 0 := by rw [hT0_v]; exact hrv_PO
        exact Nat.lt_trans (R.act_strict_of_target_lt_sat J hr_T0
          (Nat.le_of_lt (hT_pre5.entry_lt_sat (Nat.zero_le 5))) hJT0_s) hJT0_s
      have hJlam : SourceValid bd P (readPrefixLen φ) (actSource J lam) := hlam.act hJ hJr_s
      have hx_f : IsLegalLabel bd (T 0) (embedPool hk0 x₀) :=
        by rw [hT0_v]; exact (LegalPool.embed_iff hk0 v x₀).mpr hx₀_v
      have hy_f : IsLegalLabel bd (T 0) (embedPool hk0 y₀) :=
        by rw [hT0_v]; exact (LegalPool.embed_iff hk0 v y₀).mpr hy₀_v
      let xJ := poolSlot (T 0) (embedPool hk0 x₀) (R.act J (T 0)) J
      let yJ := poolSlot (T 0) (embedPool hk0 y₀) (R.act J (T 0)) J
      have hxJ_leg : IsLegalLabel bd (R.act J (T 0)) xJ :=
        (hx_f.slot_legal hJ (Nat.le_refl _) hJT0_s).1
      have hyJ_leg : IsLegalLabel bd (R.act J (T 0)) yJ :=
        (hy_f.slot_legal hJ (Nat.le_refl _) hJT0_s).1
      have hlow_f : ∀ z₀ : Pool R.M (posStage s v Ac),
          LegalPool bd (posStage s v Ac) v z₀ → poolFullQual bd z₀ T →
          ∀ H ∈ lowQualTests bd,
            H.holds (poolSlot (T 0) (embedPool hk0 z₀) (R.act J (T 0)) J) (actSeq R J T) := by
        intro z₀ hz₀ hGz H hH
        have hz_f : IsLegalLabel bd (T 0) (embedPool hk0 z₀) :=
          by rw [hT0_v]; exact (LegalPool.embed_iff hk0 v z₀).mpr hz₀
        have hHz_T : H.holds (embedPool hk0 z₀) T := by
          rcases List.mem_cons.mp hH with rfl | h1
          · intro K hK hKT1 hbad
            change poolS1 (poolSlot (T 0) (embedPool hk0 z₀) (R.act K (T 0)) K) = true at hbad
            rw [poolSlot_embed, poolS1_embed] at hbad
            exact hGz.1.1 K hK hKT1 hbad
          · rcases List.mem_cons.mp h1 with rfl | h2
            · change poolS2 (embedPool hk0 z₀) = true
              rw [poolS2_embed]; exact hGz.1.2
            · cases h2
        have hrk : H.rk ≤ 1 := by have := PrefixTest.mem_rk_le_maxRank hH; simpa using this
        have hJT_rk : R.act J (T H.rk) < s :=
          Nat.lt_of_le_of_lt (R.act_mono J (hT_pre5.entry_le_entry (by omega) (Nat.le_refl 5))
            (by have := hT_pre5.2; omega)) hJT5
        exact H.cov hT.above_base (hT.isCol.take (Nat.le_trans hrk (by have := bd.hH; omega)))
          hz_f hJ hJT_rk hHz_T
      apply hD2_J R.id (InAct.id bd)
        (by dsimp [actSeq]; rw [R.act_id _ (by omega)]; exact hJT4_s)
      have hId_T0 : R.act R.id (actSeq R J T 0) = R.act J (T 0) :=
        R.act_id _ (Nat.le_of_lt hJT0_s)
      have hId_c : actCell R R.id (actSource J lam).c = (actSource J lam).c := by
        obtain ⟨pJ, AJ, hcJ, hvJ⟩ := hJlam.c_pos
        rw [hcJ]; exact actCell_id hvJ
      have hId_seq : ∀ j, j ≤ 4 → actSeq R R.id (actSeq R J T) j = actSeq R J T j := by
        intro j hj
        have hJTj_s : R.act J (T j) < s :=
          Nat.lt_of_le_of_lt (R.act_mono J (hT_pre5.entry_le_entry (by omega) (Nat.le_refl 5))
            (by have := hT_pre5.2; omega)) hJT5
        dsimp [actSeq]; exact R.act_id _ (by omega)
      refine ⟨xJ, yJ, by rwa [hId_T0], by rwa [hId_T0], ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hId_c]; dsimp [xJ, actSource]
        rw [(hx_f.slot_legal hJ (Nat.le_refl _) hJT0_s).2, poolCell_embed, hc_eq]
        exact (cellLt_act_iff (by rw [hT0_v]; exact hx₀_v.cell_valid)
          (by rw [hT0_v]; exact hc_val) hJT0_s).mpr hcx₀_v
      · rw [hId_c]; dsimp [yJ, actSource]
        rw [(hy_f.slot_legal hJ (Nat.le_refl _) hJT0_s).2, poolCell_embed, hc_eq]
        exact (cellLt_act_iff (by rw [hT0_v]; exact hy₀_v.cell_valid)
          (by rw [hT0_v]; exact hc_val) hJT0_s).mpr hcy₀_v
      · intro H hH
        have hrk : H.rk ≤ 1 := by have := PrefixTest.mem_rk_le_maxRank hH; simpa using this
        exact H.ext_eq (fun j hj => (hId_seq j (by omega)).symm) (hlow_f x₀ hx₀_v hGx H hH)
      · intro H hH
        have hrk : H.rk ≤ 1 := by have := PrefixTest.mem_rk_le_maxRank hH; simpa using this
        exact H.ext_eq (fun j hj => (hId_seq j (by omega)).symm) (hlow_f y₀ hy₀_v hGy H hH)
      · rw [actSource_id hJlam]
        intro K hK hKJT3 hp_KJ
        have hKT3_eq : actSeq R R.id (actSeq R J T) 3 = R.act J (T 3) := hId_seq 3 (by decide)
        rw [hKT3_eq] at hKJT3
        have hKJ_T3 : R.act (R.comp K J) (T 3) < s := by
          rw [R.act_comp K J (T 3) (Nat.le_of_lt (hT_pre5.entry_lt_sat (by decide : 3 ≤ 5)))]
          exact hKJT3
        have hKJ_in : InAct bd (R.comp K J) := hK.comp hJ
        have hKJ_T0_s : R.act (R.comp K J) (T 0) < s :=
          Nat.lt_of_le_of_lt (R.act_mono (R.comp K J)
            (hT_pre5.entry_le_entry (Nat.zero_le 3) (by decide : 3 ≤ 5))
            (Nat.le_of_lt (hT_pre5.entry_lt_sat (by decide : 3 ≤ 5)))) hKJ_T3
        have hKJ_T2_s : R.act (R.comp K J) (T 2) < s :=
          Nat.lt_of_le_of_lt (R.act_mono (R.comp K J)
            (hT_pre5.entry_le_entry (by decide : 2 ≤ 3) (by decide : 3 ≤ 5))
            (Nat.le_of_lt (hT_pre5.entry_lt_sat (by decide : 3 ≤ 5)))) hKJ_T3
        have hKJT0_eq : R.act K (actSeq R R.id (actSeq R J T) 0) = R.act (R.comp K J) (T 0) := by
          rw [hId_seq 0 (Nat.zero_le 4)]
          exact (R.act_comp K J (T 0) (Nat.le_of_lt (hT_pre5.entry_lt_sat (Nat.zero_le 5)))).symm
        have hKJ_O0 : R.act (R.comp K J) (lam.O 0) < s := by
          have hO0_T0 : lam.O 0 ≤ T 0 := by rw [hT0_v]; exact Nat.le_of_lt hO0_lt_v
          exact Nat.lt_of_le_of_lt (R.act_mono (R.comp K J) hO0_T0
            (Nat.le_of_lt (hT_pre5.entry_lt_sat (Nat.zero_le 5)))) hKJ_T0_s
        have hsrc_KJ : actSource K (actSource J lam) = actSource (R.comp K J) lam :=
          (actSource_comp hlam hJ hK hKJ_O0).symm
        have hKxJ : poolSlot (actSeq R R.id (actSeq R J T) 0) xJ
            (R.act K (actSeq R R.id (actSeq R J T) 0)) K =
            embedPool hk0 (poolSlot (T 0) x₀ (R.act (R.comp K J) (T 0)) (R.comp K J)) := by
          have h0_eq : actSeq R R.id (actSeq R J T) 0 = R.act J (T 0) := hId_seq 0 (Nat.zero_le 4)
          revert hp_KJ; rw [h0_eq]; intro _
          have hcomp_x := hx_f.slot_comp hJ hK (Nat.le_refl _) (Nat.le_refl _)
            (by rw [← R.act_comp K J (T 0) (Nat.le_of_lt (hT_pre5.entry_lt_sat (Nat.zero_le 5)))]; exact hKJ_T0_s)
          dsimp [xJ]
          rw [hcomp_x, R.act_comp K J (T 0) (Nat.le_of_lt (hT_pre5.entry_lt_sat (Nat.zero_le 5))),
            poolSlot_embed]
        have hKyJ : poolSlot (actSeq R R.id (actSeq R J T) 0) yJ
            (R.act K (actSeq R R.id (actSeq R J T) 0)) K =
            embedPool hk0 (poolSlot (T 0) y₀ (R.act (R.comp K J) (T 0)) (R.comp K J)) := by
          have h0_eq : actSeq R R.id (actSeq R J T) 0 = R.act J (T 0) := hId_seq 0 (Nat.zero_le 4)
          revert hp_KJ; rw [h0_eq]; intro _
          have hcomp_y := hy_f.slot_comp hJ hK (Nat.le_refl _) (Nat.le_refl _)
            (by rw [← R.act_comp K J (T 0) (Nat.le_of_lt (hT_pre5.entry_lt_sat (Nat.zero_le 5)))]; exact hKJ_T0_s)
          dsimp [yJ]
          rw [hcomp_y, R.act_comp K J (T 0) (Nat.le_of_lt (hT_pre5.entry_lt_sat (Nat.zero_le 5))),
            poolSlot_embed]
        have hseq_KJ : ∀ j, j ≤ 2 →
            actSeq R K (actSeq R R.id (actSeq R J T)) j = actSeq R (R.comp K J) T j := by
          intro j hj; dsimp [actSeq]
          have h1 := hId_seq j (by omega); dsimp [actSeq] at h1
          rw [h1, R.act_comp K J (T j) (Nat.le_of_lt (hT_pre5.entry_lt_sat (by omega)))]
        rw [hKxJ, hKyJ, hKJT0_eq, hsrc_KJ] at hp_KJ
        have hp_KJ' : rawReadPos φ (actSource (R.comp K J) lam) (R.act (R.comp K J) (T 0))
            (embedPool hk0 (poolSlot (T 0) x₀ (R.act (R.comp K J) (T 0)) (R.comp K J)))
            (embedPool hk0 (poolSlot (T 0) y₀ (R.act (R.comp K J) (T 0)) (R.comp K J)))
            (actSeq R (R.comp K J) T) :=
          (rawRead_ext φ _ _ _ _ hseq_KJ).1.mp hp_KJ
        apply hKp (R.comp K J) hKJ_in hKJ_T3
        have hinfl_KJ : v ≤ R.act (R.comp K J) v := R.act_infl (R.comp K J) v (by omega)
        by_cases hlt_KJ : v < R.act (R.comp K J) v
        · rw [hT0_v] at hp_KJ' hKJ_T0_s ⊢
          obtain ⟨_, _, hRP_KJ, hround_KJ, _⟩ :=
            hfut_props (R.act (R.comp K J) v) (R.comp K J) hlt_KJ hKJ_T0_s hKJ_in (Nat.le_refl _)
          have hsl_node : poolSlot v (inrPool (mkRecordPosNode bd φ v pc Ac hk0 lam))
              (R.act (R.comp K J) v) (R.comp K J) =
              inlPool ((mkRecordPosNode bd φ v pc Ac hk0 lam).future (R.act (R.comp K J) v) (R.comp K J)) := by
            change (if v < R.act (R.comp K J) v then inlPool _ else _) = _
            simp only [hlt_KJ, ↓reduceIte]
          have hsl_x : poolSlot v (inlPool x₀) (R.act (R.comp K J) v) (R.comp K J) =
              inlPool (poolSlot v x₀ (R.act (R.comp K J) v) (R.comp K J)) := rfl
          have hsl_y : poolSlot v (inlPool y₀) (R.act (R.comp K J) v) (R.comp K J) =
              inlPool (poolSlot v y₀ (R.act (R.comp K J) v) (R.comp K J)) := rfl
          rw [hsl_node, hsl_x, hsl_y]
          have hKJT_pre : IsPrefix s 2 (actSeq R (R.comp K J) T) :=
            (hT_pre5.take (by decide)).act R (R.comp K J) hKJ_T2_s
          have hxKJ_l := (hx₀_v.slot_legal hKJ_in (Nat.le_refl _) hKJ_T0_s).1
          have hyKJ_l := (hy₀_v.slot_legal hKJ_in (Nat.le_refl _) hKJ_T0_s).1
          have hcxKJ : CellLt (poolCell (embedPool hk0 (poolSlot v x₀ (R.act (R.comp K J) v) (R.comp K J))))
              (actSource (R.comp K J) lam).c := by
            rw [poolCell_embed, (hx₀_v.slot_legal hKJ_in (Nat.le_refl _) hKJ_T0_s).2]
            dsimp [actSource]; rw [hc_eq]
            exact (cellLt_act_iff hx₀_v.cell_valid hc_val hKJ_T0_s).mpr hcx₀_v
          have hcyKJ : CellLt (poolCell (embedPool hk0 (poolSlot v y₀ (R.act (R.comp K J) v) (R.comp K J))))
              (actSource (R.comp K J) lam).c := by
            rw [poolCell_embed, (hy₀_v.slot_legal hKJ_in (Nat.le_refl _) hKJ_T0_s).2]
            dsimp [actSource]; rw [hc_eq]
            exact (cellLt_act_iff hy₀_v.cell_valid hc_val hKJ_T0_s).mpr hcy₀_v
          have hiff := (hRP_KJ.read_iff _ _ (actSeq R (R.comp K J) T)
            (by dsimp [actSeq]; rw [hT0_v]) hKJT_pre
            ((LegalPool.embed_iff hk0 _ _).mpr hxKJ_l)
            ((LegalPool.embed_iff hk0 _ _).mpr hyKJ_l)
            hcxKJ hcyKJ).1
          have hP_emb := poolReadPos_embed hk
            (inlPool ((mkRecordPosNode bd φ v pc Ac hk0 lam).future (R.act (R.comp K J) v) (R.comp K J)))
            (inlPool (poolSlot v x₀ (R.act (R.comp K J) v) (R.comp K J)))
            (inlPool (poolSlot v y₀ (R.act (R.comp K J) v) (R.comp K J)))
            (actSeq R (R.comp K J) T)
          rw [hinl_embed, hinl_embed, hinl_embed, hround_KJ] at hP_emb
          exact hP_emb.mp (hiff.mpr hp_KJ')
        · have heq_KJ : R.act (R.comp K J) v = v := by omega
          have hfix_KJ : R.Fix (R.comp K J) (v + 1) :=
            (R.act_eq_iff_fix_succ (R.comp K J) hvs).mp heq_KJ
          rw [hT0_v] at hp_KJ' ⊢
          rw [heq_KJ] at hp_KJ' ⊢
          have hsl_node : poolSlot v (inrPool (mkRecordPosNode bd φ v pc Ac hk0 lam)) v (R.comp K J) =
              inrPool (mkRecordPosNode bd φ v pc Ac hk0 lam) := by
            change (if v < v then _ else inrPool _) = _; simp only [Nat.lt_irrefl v, ↓reduceIte]
          have hsl_x0 : poolSlot v x₀ v (R.comp K J) = x₀ := by
            rw [hx₀_v.slot_fix hKJ_in (R.fix_mono (by omega) hfix_KJ) (by rw [heq_KJ]; exact Nat.le_refl v) hvs,
              hx₀_v.slot_id]
          have hsl_y0 : poolSlot v y₀ v (R.comp K J) = y₀ := by
            rw [hy₀_v.slot_fix hKJ_in (R.fix_mono (by omega) hfix_KJ) (by rw [heq_KJ]; exact Nat.le_refl v) hvs,
              hy₀_v.slot_id]
          change poolReadPos (poolSlot v (inrPool (mkRecordPosNode bd φ v pc Ac hk0 lam)) v (R.comp K J))
            (inlPool (poolSlot v x₀ v (R.comp K J)))
            (inlPool (poolSlot v y₀ v (R.comp K J))) (actSeq R (R.comp K J) T)
          rw [hsl_node, hsl_x0, hsl_y0]
          rw [hsl_x0, hsl_y0] at hp_KJ'
          have hinv := (lemma71_read_invariance_all_slots φ hlam
            (u := v + 1) (by omega) (by omega) hKJ_in hfix_KJ (InAct.id bd)
            (by rw [R.act_id _ (Nat.le_of_lt hr_s)]; exact hr_s)
            hvs (T := actSeq R (R.comp K J) T) hKJ_T2_s
            ((LegalPool.embed_iff hk0 v x₀).mpr hx₀_v) (y := embedPool hk0 y₀)).1
          rw [actSource_id (hlam.act hKJ_in (by
            rw [hfix_KJ _ (Nat.lt_trans hrv_PO (Nat.lt_succ_self v))]; exact hr_s)),
            actSource_id hlam] at hinv
          have hp0 := hinv.mp hp_KJ'
          have hKJT_pre : IsPrefix s 2 (actSeq R (R.comp K J) T) :=
            (hT_pre5.take (by decide)).act R (R.comp K J) hKJ_T2_s
          have hKJT0 : actSeq R (R.comp K J) T 0 = v := by dsimp [actSeq]; rw [hT0_v, heq_KJ]
          have h01' : v < R.act (R.comp K J) (T 1) := by rw [← hKJT0]; exact hKJT_pre.1 0 (by decide)
          have h12' : R.act (R.comp K J) (T 1) < R.act (R.comp K J) (T 2) := hKJT_pre.1 1 (by decide)
          exact ⟨hcx₀_v, hcy₀_v, ⟨hx₀_v, hy₀_v, hcx₀_v, hcy₀_v, h01', h12', hKJ_T2_s⟩,
            (rawRead_ext φ lam v _ _ (mkTripleSeq_agree2 hKJT0)).1.mpr hp0⟩
      · rw [actSource_id hJlam]
        intro K hK hKJT3 hn_KJ
        have hKT3_eq : actSeq R R.id (actSeq R J T) 3 = R.act J (T 3) := hId_seq 3 (by decide)
        rw [hKT3_eq] at hKJT3
        have hKJ_T3 : R.act (R.comp K J) (T 3) < s := by
          rw [R.act_comp K J (T 3) (Nat.le_of_lt (hT_pre5.entry_lt_sat (by decide : 3 ≤ 5)))]
          exact hKJT3
        have hKJ_in : InAct bd (R.comp K J) := hK.comp hJ
        have hKJ_T0_s : R.act (R.comp K J) (T 0) < s :=
          Nat.lt_of_le_of_lt (R.act_mono (R.comp K J)
            (hT_pre5.entry_le_entry (Nat.zero_le 3) (by decide : 3 ≤ 5))
            (Nat.le_of_lt (hT_pre5.entry_lt_sat (by decide : 3 ≤ 5)))) hKJ_T3
        have hKJ_T2_s : R.act (R.comp K J) (T 2) < s :=
          Nat.lt_of_le_of_lt (R.act_mono (R.comp K J)
            (hT_pre5.entry_le_entry (by decide : 2 ≤ 3) (by decide : 3 ≤ 5))
            (Nat.le_of_lt (hT_pre5.entry_lt_sat (by decide : 3 ≤ 5)))) hKJ_T3
        have hKJT0_eq : R.act K (actSeq R R.id (actSeq R J T) 0) = R.act (R.comp K J) (T 0) := by
          rw [hId_seq 0 (Nat.zero_le 4)]
          exact (R.act_comp K J (T 0) (Nat.le_of_lt (hT_pre5.entry_lt_sat (Nat.zero_le 5)))).symm
        have hKJ_O0 : R.act (R.comp K J) (lam.O 0) < s := by
          have hO0_T0 : lam.O 0 ≤ T 0 := by rw [hT0_v]; exact Nat.le_of_lt hO0_lt_v
          exact Nat.lt_of_le_of_lt (R.act_mono (R.comp K J) hO0_T0
            (Nat.le_of_lt (hT_pre5.entry_lt_sat (Nat.zero_le 5)))) hKJ_T0_s
        have hsrc_KJ : actSource K (actSource J lam) = actSource (R.comp K J) lam :=
          (actSource_comp hlam hJ hK hKJ_O0).symm
        have hKxJ : poolSlot (actSeq R R.id (actSeq R J T) 0) xJ
            (R.act K (actSeq R R.id (actSeq R J T) 0)) K =
            embedPool hk0 (poolSlot (T 0) x₀ (R.act (R.comp K J) (T 0)) (R.comp K J)) := by
          have h0_eq : actSeq R R.id (actSeq R J T) 0 = R.act J (T 0) := hId_seq 0 (Nat.zero_le 4)
          revert hn_KJ; rw [h0_eq]; intro _
          have hcomp_x := hx_f.slot_comp hJ hK (Nat.le_refl _) (Nat.le_refl _)
            (by rw [← R.act_comp K J (T 0) (Nat.le_of_lt (hT_pre5.entry_lt_sat (Nat.zero_le 5)))]; exact hKJ_T0_s)
          dsimp [xJ]
          rw [hcomp_x, R.act_comp K J (T 0) (Nat.le_of_lt (hT_pre5.entry_lt_sat (Nat.zero_le 5))),
            poolSlot_embed]
        have hKyJ : poolSlot (actSeq R R.id (actSeq R J T) 0) yJ
            (R.act K (actSeq R R.id (actSeq R J T) 0)) K =
            embedPool hk0 (poolSlot (T 0) y₀ (R.act (R.comp K J) (T 0)) (R.comp K J)) := by
          have h0_eq : actSeq R R.id (actSeq R J T) 0 = R.act J (T 0) := hId_seq 0 (Nat.zero_le 4)
          revert hn_KJ; rw [h0_eq]; intro _
          have hcomp_y := hy_f.slot_comp hJ hK (Nat.le_refl _) (Nat.le_refl _)
            (by rw [← R.act_comp K J (T 0) (Nat.le_of_lt (hT_pre5.entry_lt_sat (Nat.zero_le 5)))]; exact hKJ_T0_s)
          dsimp [yJ]
          rw [hcomp_y, R.act_comp K J (T 0) (Nat.le_of_lt (hT_pre5.entry_lt_sat (Nat.zero_le 5))),
            poolSlot_embed]
        have hseq_KJ : ∀ j, j ≤ 2 →
            actSeq R K (actSeq R R.id (actSeq R J T)) j = actSeq R (R.comp K J) T j := by
          intro j hj; dsimp [actSeq]
          have h1 := hId_seq j (by omega); dsimp [actSeq] at h1
          rw [h1, R.act_comp K J (T j) (Nat.le_of_lt (hT_pre5.entry_lt_sat (by omega)))]
        rw [hKxJ, hKyJ, hKJT0_eq, hsrc_KJ] at hn_KJ
        have hn_KJ' : rawReadNeg φ (actSource (R.comp K J) lam) (R.act (R.comp K J) (T 0))
            (embedPool hk0 (poolSlot (T 0) x₀ (R.act (R.comp K J) (T 0)) (R.comp K J)))
            (embedPool hk0 (poolSlot (T 0) y₀ (R.act (R.comp K J) (T 0)) (R.comp K J)))
            (actSeq R (R.comp K J) T) :=
          (rawRead_ext φ _ _ _ _ hseq_KJ).2.mp hn_KJ
        apply hKn (R.comp K J) hKJ_in hKJ_T3
        have hinfl_KJ : v ≤ R.act (R.comp K J) v := R.act_infl (R.comp K J) v (by omega)
        by_cases hlt_KJ : v < R.act (R.comp K J) v
        · rw [hT0_v] at hn_KJ' hKJ_T0_s ⊢
          obtain ⟨_, _, hRP_KJ, hround_KJ, _⟩ :=
            hfut_props (R.act (R.comp K J) v) (R.comp K J) hlt_KJ hKJ_T0_s hKJ_in (Nat.le_refl _)
          have hsl_node : poolSlot v (inrPool (mkRecordPosNode bd φ v pc Ac hk0 lam))
              (R.act (R.comp K J) v) (R.comp K J) =
              inlPool ((mkRecordPosNode bd φ v pc Ac hk0 lam).future (R.act (R.comp K J) v) (R.comp K J)) := by
            change (if v < R.act (R.comp K J) v then inlPool _ else _) = _
            simp only [hlt_KJ, ↓reduceIte]
          have hsl_x : poolSlot v (inlPool x₀) (R.act (R.comp K J) v) (R.comp K J) =
              inlPool (poolSlot v x₀ (R.act (R.comp K J) v) (R.comp K J)) := rfl
          have hsl_y : poolSlot v (inlPool y₀) (R.act (R.comp K J) v) (R.comp K J) =
              inlPool (poolSlot v y₀ (R.act (R.comp K J) v) (R.comp K J)) := rfl
          rw [hsl_node, hsl_x, hsl_y]
          have hKJT_pre : IsPrefix s 2 (actSeq R (R.comp K J) T) :=
            (hT_pre5.take (by decide)).act R (R.comp K J) hKJ_T2_s
          have hxKJ_l := (hx₀_v.slot_legal hKJ_in (Nat.le_refl _) hKJ_T0_s).1
          have hyKJ_l := (hy₀_v.slot_legal hKJ_in (Nat.le_refl _) hKJ_T0_s).1
          have hcxKJ : CellLt (poolCell (embedPool hk0 (poolSlot v x₀ (R.act (R.comp K J) v) (R.comp K J))))
              (actSource (R.comp K J) lam).c := by
            rw [poolCell_embed, (hx₀_v.slot_legal hKJ_in (Nat.le_refl _) hKJ_T0_s).2]
            dsimp [actSource]; rw [hc_eq]
            exact (cellLt_act_iff hx₀_v.cell_valid hc_val hKJ_T0_s).mpr hcx₀_v
          have hcyKJ : CellLt (poolCell (embedPool hk0 (poolSlot v y₀ (R.act (R.comp K J) v) (R.comp K J))))
              (actSource (R.comp K J) lam).c := by
            rw [poolCell_embed, (hy₀_v.slot_legal hKJ_in (Nat.le_refl _) hKJ_T0_s).2]
            dsimp [actSource]; rw [hc_eq]
            exact (cellLt_act_iff hy₀_v.cell_valid hc_val hKJ_T0_s).mpr hcy₀_v
          have hiff := (hRP_KJ.read_iff _ _ (actSeq R (R.comp K J) T)
            (by dsimp [actSeq]; rw [hT0_v]) hKJT_pre
            ((LegalPool.embed_iff hk0 _ _).mpr hxKJ_l)
            ((LegalPool.embed_iff hk0 _ _).mpr hyKJ_l)
            hcxKJ hcyKJ).2
          have hN_emb := poolReadNeg_embed hk
            (inlPool ((mkRecordPosNode bd φ v pc Ac hk0 lam).future (R.act (R.comp K J) v) (R.comp K J)))
            (inlPool (poolSlot v x₀ (R.act (R.comp K J) v) (R.comp K J)))
            (inlPool (poolSlot v y₀ (R.act (R.comp K J) v) (R.comp K J)))
            (actSeq R (R.comp K J) T)
          rw [hinl_embed, hinl_embed, hinl_embed, hround_KJ] at hN_emb
          exact hN_emb.mp (hiff.mpr hn_KJ')
        · have heq_KJ : R.act (R.comp K J) v = v := by omega
          have hfix_KJ : R.Fix (R.comp K J) (v + 1) :=
            (R.act_eq_iff_fix_succ (R.comp K J) hvs).mp heq_KJ
          rw [hT0_v] at hn_KJ' ⊢
          rw [heq_KJ] at hn_KJ' ⊢
          have hsl_node : poolSlot v (inrPool (mkRecordPosNode bd φ v pc Ac hk0 lam)) v (R.comp K J) =
              inrPool (mkRecordPosNode bd φ v pc Ac hk0 lam) := by
            change (if v < v then _ else inrPool _) = _; simp only [Nat.lt_irrefl v, ↓reduceIte]
          have hsl_x0 : poolSlot v x₀ v (R.comp K J) = x₀ := by
            rw [hx₀_v.slot_fix hKJ_in (R.fix_mono (by omega) hfix_KJ) (by rw [heq_KJ]; exact Nat.le_refl v) hvs,
              hx₀_v.slot_id]
          have hsl_y0 : poolSlot v y₀ v (R.comp K J) = y₀ := by
            rw [hy₀_v.slot_fix hKJ_in (R.fix_mono (by omega) hfix_KJ) (by rw [heq_KJ]; exact Nat.le_refl v) hvs,
              hy₀_v.slot_id]
          change poolReadNeg (poolSlot v (inrPool (mkRecordPosNode bd φ v pc Ac hk0 lam)) v (R.comp K J))
            (inlPool (poolSlot v x₀ v (R.comp K J)))
            (inlPool (poolSlot v y₀ v (R.comp K J))) (actSeq R (R.comp K J) T)
          rw [hsl_node, hsl_x0, hsl_y0]
          rw [hsl_x0, hsl_y0] at hn_KJ'
          have hinv := (lemma71_read_invariance_all_slots φ hlam
            (u := v + 1) (by omega) (by omega) hKJ_in hfix_KJ (InAct.id bd)
            (by rw [R.act_id _ (Nat.le_of_lt hr_s)]; exact hr_s)
            hvs (T := actSeq R (R.comp K J) T) hKJ_T2_s
            ((LegalPool.embed_iff hk0 v x₀).mpr hx₀_v) (y := embedPool hk0 y₀)).2
          rw [actSource_id (hlam.act hKJ_in (by
            rw [hfix_KJ _ (Nat.lt_trans hrv_PO (Nat.lt_succ_self v))]; exact hr_s)),
            actSource_id hlam] at hinv
          have hn0 := hinv.mp hn_KJ'
          have hKJT0 : actSeq R (R.comp K J) T 0 = v := by dsimp [actSeq]; rw [hT0_v, heq_KJ]
          intro _ _
          exact (rawRead_ext φ lam v _ _ (mkTripleSeq_agree2 hKJT0)).2.mpr hn0
    filter_reading_clash := fun T V x₀ y₀ hT hTV hT0 hx₀ hy₀ hcx₀ hcy₀ hGZ hGx hGy hcurP hcurN => by
      have hT0_v : T 0 = v := hT0
      have hx₀_v : LegalPool bd (posStage s v Ac) v x₀ := hx₀
      have hy₀_v : LegalPool bd (posStage s v Ac) v y₀ := hy₀
      have hcx₀_v : CellLt (poolCell x₀) (.pos pc Ac) := hcx₀
      have hcy₀_v : CellLt (poolCell y₀) (.pos pc Ac) := hcy₀
      have hT_pre5 : IsPrefix s 5 T := hT.isCol.take (by have := bd.hH; omega)
      have hT_pre2 : IsPrefix s 2 T := hT_pre5.take (by decide)
      have hx_f : IsLegalLabel bd (T 0) (embedPool hk0 x₀) :=
        by rw [hT0_v]; exact (LegalPool.embed_iff hk0 v x₀).mpr hx₀_v
      have hy_f : IsLegalLabel bd (T 0) (embedPool hk0 y₀) :=
        by rw [hT0_v]; exact (LegalPool.embed_iff hk0 v y₀).mpr hy₀_v
      have hrawP_T : rawReadPos φ lam (T 0) (embedPool hk0 x₀) (embedPool hk0 y₀) T := by
        have hp := (rawRead_ext φ lam v _ _ (mkTripleSeq_agree2 hT0_v)).1.mp hcurP.2
        rw [hT0_v]; exact hp
      have hrawN_T : rawReadNeg φ lam (T 0) (embedPool hk0 x₀) (embedPool hk0 y₀) T := by
        have h01 : v < T 1 := by rw [← hT0_v]; exact hT_pre2.1 0 (by decide)
        have h12 : T 1 < T 2 := hT_pre2.1 1 (by decide)
        have hn := (rawRead_ext φ lam v _ _ (mkTripleSeq_agree2 hT0_v)).2.mp
          (hcurN ⟨hx₀_v, hy₀_v, hcx₀_v, hcy₀_v, h01, h12, hT_pre2.2⟩)
        rw [hT0_v]; exact hn
      have hD1_T : rawD1 φ lam T := by
        intro J hJ hJT4 hl0_J
        have hJT3_s : R.act J (T 3) < s :=
          Nat.lt_of_le_of_lt (R.act_mono J (hT_pre5.entry_le_entry (by decide : 3 ≤ 4) (by decide : 4 ≤ 5))
            (Nat.le_of_lt (hT_pre5.entry_lt_sat (by decide : 4 ≤ 5)))) hJT4
        have hJT2_s : R.act J (T 2) < s :=
          Nat.lt_of_le_of_lt (R.act_mono J (hT_pre5.entry_le_entry (by decide : 2 ≤ 4) (by decide : 4 ≤ 5))
            (Nat.le_of_lt (hT_pre5.entry_lt_sat (by decide : 4 ≤ 5)))) hJT4
        have hJT0_s : R.act J (T 0) < s :=
          Nat.lt_of_le_of_lt (R.act_mono J (hT_pre5.entry_le_entry (Nat.zero_le 4) (by decide : 4 ≤ 5))
            (Nat.le_of_lt (hT_pre5.entry_lt_sat (by decide : 4 ≤ 5)))) hJT4
        have hJr_s : R.act J (lam.PO (readPrefixLen φ)) < s := by
          have hr_T0 : lam.PO (readPrefixLen φ) < T 0 := by rw [hT0_v]; exact hrv_PO
          exact Nat.lt_trans (R.act_strict_of_target_lt_sat J hr_T0
            (Nat.le_of_lt (hT_pre5.entry_lt_sat (Nat.zero_le 5))) hJT0_s) hJT0_s
        have hJlam : SourceValid bd P (readPrefixLen φ) (actSource J lam) := hlam.act hJ hJr_s
        let xJ := poolSlot (T 0) (embedPool hk0 x₀) (R.act J (T 0)) J
        let yJ := poolSlot (T 0) (embedPool hk0 y₀) (R.act J (T 0)) J
        have hxJ_leg : IsLegalLabel bd (R.act J (T 0)) xJ :=
          (hx_f.slot_legal hJ (Nat.le_refl _) hJT0_s).1
        have hyJ_leg : IsLegalLabel bd (R.act J (T 0)) yJ :=
          (hy_f.slot_legal hJ (Nat.le_refl _) hJT0_s).1
        have hlow_f : ∀ z₀ : Pool R.M (posStage s v Ac),
            LegalPool bd (posStage s v Ac) v z₀ → poolFullQual bd z₀ T →
            ∀ H ∈ lowQualTests bd,
              H.holds (poolSlot (T 0) (embedPool hk0 z₀) (R.act J (T 0)) J) (actSeq R J T) := by
          intro z₀ hz₀ hGz H hH
          have hz_f : IsLegalLabel bd (T 0) (embedPool hk0 z₀) :=
            by rw [hT0_v]; exact (LegalPool.embed_iff hk0 v z₀).mpr hz₀
          have hHz_T : H.holds (embedPool hk0 z₀) T := by
            rcases List.mem_cons.mp hH with rfl | h1
            · intro K hK hKT1 hbad
              change poolS1 (poolSlot (T 0) (embedPool hk0 z₀) (R.act K (T 0)) K) = true at hbad
              rw [poolSlot_embed, poolS1_embed] at hbad
              exact hGz.1.1 K hK hKT1 hbad
            · rcases List.mem_cons.mp h1 with rfl | h2
              · change poolS2 (embedPool hk0 z₀) = true
                rw [poolS2_embed]; exact hGz.1.2
              · cases h2
          have hrk : H.rk ≤ 1 := by have := PrefixTest.mem_rk_le_maxRank hH; simpa using this
          have hJT_rk : R.act J (T H.rk) < s :=
            Nat.lt_of_le_of_lt (R.act_mono J (hT_pre5.entry_le_entry (by omega) (by decide : 4 ≤ 5))
              (Nat.le_of_lt (hT_pre5.entry_lt_sat (by decide : 4 ≤ 5)))) hJT4
          exact H.cov hT.above_base (hT.isCol.take (Nat.le_trans hrk (by have := bd.hH; omega)))
            hz_f hJ hJT_rk hHz_T
        apply hl0_J R.id (InAct.id bd)
          (by dsimp [actSeq]; rw [R.act_id _ (by omega)]; exact hJT3_s)
        have hId_T0 : R.act R.id (actSeq R J T 0) = R.act J (T 0) :=
          R.act_id _ (Nat.le_of_lt hJT0_s)
        have hId_c : actCell R R.id (actSource J lam).c = (actSource J lam).c := by
          obtain ⟨pJ, AJ, hcJ, hvJ⟩ := hJlam.c_pos
          rw [hcJ]; exact actCell_id hvJ
        have hId_seq : ∀ j, j ≤ 3 → actSeq R R.id (actSeq R J T) j = actSeq R J T j := by
          intro j hj
          have hJTj_s : R.act J (T j) < s :=
            Nat.lt_of_le_of_lt (R.act_mono J (hT_pre5.entry_le_entry (by omega) (by decide : 4 ≤ 5))
              (Nat.le_of_lt (hT_pre5.entry_lt_sat (by decide : 4 ≤ 5)))) hJT4
          dsimp [actSeq]; exact R.act_id _ (by omega)
        refine ⟨xJ, yJ, by rwa [hId_T0], by rwa [hId_T0], ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hId_c]; dsimp [xJ, actSource]
          rw [(hx_f.slot_legal hJ (Nat.le_refl _) hJT0_s).2, poolCell_embed, hc_eq]
          exact (cellLt_act_iff (by rw [hT0_v]; exact hx₀_v.cell_valid)
            (by rw [hT0_v]; exact hc_val) hJT0_s).mpr hcx₀_v
        · rw [hId_c]; dsimp [yJ, actSource]
          rw [(hy_f.slot_legal hJ (Nat.le_refl _) hJT0_s).2, poolCell_embed, hc_eq]
          exact (cellLt_act_iff (by rw [hT0_v]; exact hy₀_v.cell_valid)
            (by rw [hT0_v]; exact hc_val) hJT0_s).mpr hcy₀_v
        · intro H hH
          have hrk : H.rk ≤ 1 := by have := PrefixTest.mem_rk_le_maxRank hH; simpa using this
          exact H.ext_eq (fun j hj => (hId_seq j (by omega)).symm) (hlow_f x₀ hx₀_v hGx H hH)
        · intro H hH
          have hrk : H.rk ≤ 1 := by have := PrefixTest.mem_rk_le_maxRank hH; simpa using this
          exact H.ext_eq (fun j hj => (hId_seq j (by omega)).symm) (hlow_f y₀ hy₀_v hGy H hH)
        · rw [actSource_id hJlam, hId_T0]
          rcases hrawP_T with ⟨⟨hxd, hyd⟩, W, hw⟩
          have hxd' : CellLe (poolCell xJ) (actCell R J lam.d) := by
            rw [(hx_f.slot_legal hJ (Nat.le_refl _) hJT0_s).2]
            exact (cellLe_act_iff hx_f.cell_valid
              (hlam.d_valid.mono_time (by rw [hT0_v]; exact Nat.le_of_lt hO0_lt_v) (by rw [hT0_v]; exact hvs))
              hJT0_s).mpr hxd
          have hyd' : CellLt (poolCell yJ) (actCell R J lam.c) := by
            rw [(hy_f.slot_legal hJ (Nat.le_refl _) hJT0_s).2, hc_eq]
            rw [hc_eq] at hyd
            exact (cellLt_act_iff hy_f.cell_valid (by rw [hT0_v]; exact hc_val) hJT0_s).mpr hyd
          have hw' := readWitness_cov (guardedPos φ) hb_Bp hb1 hlam hT_pre2 hx_f hy_f hJ hJT2_s hw
          exact (rawRead_ext φ _ _ _ _ (fun j hj => (hId_seq j (by omega)).symm)).1.mp
            ⟨⟨hxd', hyd'⟩, R.bat J W, hw'⟩
        · rw [actSource_id hJlam, hId_T0]
          have hn_J : rawReadNeg φ (actSource J lam) (R.act J (T 0)) xJ yJ (actSeq R J T) := by
            intro ⟨hxd', hyd'⟩
            have hxd : CellLe (poolCell (embedPool hk0 x₀)) lam.d := by
              rw [(hx_f.slot_legal hJ (Nat.le_refl _) hJT0_s).2] at hxd'
              exact (cellLe_act_iff hx_f.cell_valid
                (hlam.d_valid.mono_time (by rw [hT0_v]; exact Nat.le_of_lt hO0_lt_v) (by rw [hT0_v]; exact hvs))
                hJT0_s).mp hxd'
            have hyd : CellLt (poolCell (embedPool hk0 y₀)) lam.c := by
              change CellLt _ (actCell R J lam.c) at hyd'
              rw [(hy_f.slot_legal hJ (Nat.le_refl _) hJT0_s).2, hc_eq] at hyd'
              rw [hc_eq]
              exact (cellLt_act_iff hy_f.cell_valid (by rw [hT0_v]; exact hc_val) hJT0_s).mp hyd'
            obtain ⟨W, hw⟩ := hrawN_T ⟨hxd, hyd⟩
            exact ⟨R.bat J W, readWitness_cov (guardedNeg φ) hb_Bn hb1 hlam hT_pre2 hx_f hy_f hJ hJT2_s hw⟩
          exact (rawRead_ext φ _ _ _ _ (fun j hj => (hId_seq j (by omega)).symm)).2.mp hn_J
      have helig : CellElig bd lam.c T := by
        have h := hGZ.2; dsimp [poolCell, mkRecordPosNode] at h; rwa [hc_eq]
      have hT5_V0 : T 5 < V 0 := by
        have h5H := hT.isCol.entry_le_entry (by have := bd.hH; omega : 5 ≤ bd.H) (Nat.le_refl bd.H)
        have hgap := hTV.2.2.1; omega
      have hS1_V0 : rawStoreBit φ true lam (V 0) :=
        lemma72_extract_store φ true hlam helig (by rw [hT0_v]; exact hrv) hD1_T hT5_V0
      obtain ⟨Q, hfixQ, hmatchQ, hcapQ⟩ := hTV.2.2.2 1 (by decide) (by have := bd.hH; omega)
      have hQin : InAct bd Q := hT.witness_inAct hfixQ
      have hQT0 : R.act Q (T 0) = V 0 := hmatchQ 0 (by decide)
      have hV1_s : V 1 < s := hTV.2.1.entry_lt_sat (by have := bd.hH; omega : 1 ≤ bd.H)
      have hV0_s : V 0 < s := hTV.2.1.entry_lt_sat (Nat.zero_le bd.H)
      have hT1_V0 : T 1 < V 0 := by
        have h1H := hT.isCol.entry_le_entry (by have := bd.hH; omega : 1 ≤ bd.H) (Nat.le_refl bd.H)
        have hgap := hTV.2.2.1; omega
      have hQV0_le_V1 : R.act Q (V 0) ≤ V 1 := hcapQ
      have hQT1_s : R.act Q (T 1) < s := by
        have hQV0_s : R.act Q (V 0) < s := by omega
        exact Nat.lt_trans (R.act_strict_of_target_lt_sat Q hT1_V0 (by omega) hQV0_s) hQV0_s
      have hnot_S1 := hGZ.1.1 Q hQin hQT1_s
      apply hnot_S1
      have hv_lt_V0 : v < V 0 := by
        have h0H := hT.isCol.entry_le_entry (Nat.zero_le bd.H) (Nat.le_refl bd.H)
        have hgap := hTV.2.2.1; omega
      rw [hT0_v] at hQT0 hfixQ ⊢
      rw [hQT0]
      change poolS1 (if v < V 0 then inlPool ((mkRecordPosNode bd φ v pc Ac hk0 lam).future (V 0) Q) else _) = true
      simp only [hv_lt_V0, ↓reduceIte]
      obtain ⟨_, _, hRP_QV, hround_QV, _⟩ :=
        hfut_props (V 0) Q hv_lt_V0 hV0_s hQin (by rw [hQT0]; exact Nat.le_refl _)
      change poolS1 ((mkRecordPosNode bd φ v pc Ac hk0 lam).future (V 0) Q) = true
      rw [← poolS1_embed hk0 _, hround_QV]
      apply hRP_QV.s1_iff.mpr
      exact (rawStoreBit_fix_iff φ true hlam hrv (by omega) hQin hfixQ hV0_s).mpr hS1_V0
  }
  have hleg_full : IsLegalLabel bd v (mkRecord bd φ lam v) := by
    rw [hmk_eq]
    exact (LegalPool.embed_iff hk v _).mpr ⟨rfl, hnode_legal⟩
  have hcell_full : poolCell (mkRecord bd φ lam v) = lam.c := by
    rw [hmk_eq, poolCell_embed, hc_eq]; rfl
  have hs1_full : poolS1 (mkRecord bd φ lam v) = true ↔ rawStoreBit φ true lam v := by
    rw [hmk_eq, poolS1_embed]
    exact decide_eq_true_iff
  have hs2_full : poolS2 (mkRecord bd φ lam v) = true ↔ rawStoreBit φ false lam v := by
    rw [hmk_eq, poolS2_embed]
    exact decide_eq_true_iff
  have hread_full : ∀ (x y : Label s R) (T : Nat → Nat),
      T 0 = v → IsPrefix s 2 T →
      IsLegalLabel bd v x → IsLegalLabel bd v y →
      CellLt (poolCell x) lam.c → CellLt (poolCell y) lam.c →
        (poolReadPos (mkRecord bd φ lam v) x y T ↔ rawReadPos φ lam v x y T) ∧
        (poolReadNeg (mkRecord bd φ lam v) x y T ↔ rawReadNeg φ lam v x y T) := by
    intro x y T hT0 hpre hx hy hcx hcy
    rw [hc_eq] at hcx hcy
    have hst_x : match poolCell x with | .bot => True | .pos _ Ax => posStage s v Ax < posStage s v Ac := by
      cases hcx_eq : poolCell x with
      | bot => trivial
      | pos px Ax =>
        have hxv : CellValid bd v (.pos px Ax) := by have := hx.cell_valid; rwa [hcx_eq] at this
        rw [hcx_eq] at hcx
        exact posStage_lt_of_cellLt hxv hc_val hcx
    have hst_y : match poolCell y with | .bot => True | .pos _ Ay => posStage s v Ay < posStage s v Ac := by
      cases hcy_eq : poolCell y with
      | bot => trivial
      | pos py Ay =>
        have hyv : CellValid bd v (.pos py Ay) := by have := hy.cell_valid; rwa [hcy_eq] at this
        rw [hcy_eq] at hcy
        exact posStage_lt_of_cellLt hyv hc_val hcy
    obtain ⟨x₀, rfl, hx₀⟩ := hx.exists_lower hk0 hst_x
    obtain ⟨y₀, rfl, hy₀⟩ := hy.exists_lower hk0 hst_y
    rw [poolCell_embed] at hcx hcy
    have hemb1 : ∀ z : Pool R.M (posStage s v Ac), embedPool hk0 z = embedPool hk (inlPool z) :=
      fun z => (hinl_embed z).symm
    rw [hmk_eq, hemb1 x₀, hemb1 y₀]
    have eP := poolReadPos_embed hk
      (inrPool (mkRecordPosNode bd φ v pc Ac hk0 lam)) (inlPool x₀) (inlPool y₀) T
    have eN := poolReadNeg_embed hk
      (inrPool (mkRecordPosNode bd φ v pc Ac hk0 lam)) (inlPool x₀) (inlPool y₀) T
    rw [eP, eN, ← hemb1 x₀, ← hemb1 y₀]
    have h01 : v < T 1 := by rw [← hT0]; exact hpre.1 0 (by decide)
    have h12 : T 1 < T 2 := hpre.1 1 (by decide)
    have hdom : LegalPool bd (posStage s v Ac) v x₀ ∧ LegalPool bd (posStage s v Ac) v y₀ ∧
        CellLt (poolCell x₀) (.pos pc Ac) ∧ CellLt (poolCell y₀) (.pos pc Ac) ∧
        v < T 1 ∧ T 1 < T 2 ∧ T 2 < s :=
      ⟨hx₀, hy₀, hcx, hcy, h01, h12, hpre.2⟩
    have hraw_ag := rawRead_ext φ lam v (embedPool hk0 x₀) (embedPool hk0 y₀)
      (mkTripleSeq_agree2 hT0)
    constructor
    · exact ⟨fun ⟨_, _, _, hrP⟩ => hraw_ag.1.mp hrP,
             fun hrP => ⟨hcx, hcy, hdom, hraw_ag.1.mpr hrP⟩⟩
    · exact ⟨fun hn => hraw_ag.2.mp (hn ⟨hcx, hcy⟩ hdom),
             fun hrN _ _ => hraw_ag.2.mpr hrN⟩
  exact ⟨hnode_legal, hleg_full, hcell_full, hs1_full, hs2_full, hread_full⟩

/-- Complete descending induction over `rem` proving `RecordProp` for all `v` (`s - 1 - v ≤ rem`). -/
theorem mkRecord_props_aux {s : Nat} {R : RowSystem s} (bd : BaseData R)
    {P : PreorderedParams bd} (φ : Formula (P.prod (LabelPairParams bd)))
    (rem : Nat) :
    ∀ (v : Nat) (lam : RecordSource P),
      s - 1 - v ≤ rem → v < s →
      SourceValid bd P (readPrefixLen φ) lam →
      lam.r (readPrefixLen φ) < v →
        RecordProp bd φ v lam := by
  induction rem with
  | zero =>
    intro v lam hrem hvs hlam hrv
    have hv_no_fut : ∀ w lam', v < w → w < s →
        SourceValid bd P (readPrefixLen φ) lam' →
        lam'.r (readPrefixLen φ) < w → RecordProp bd φ w lam' := by
      intro w _ hvw hws _ _; omega
    obtain ⟨pc, Ac, hc_eq, hc_val0⟩ := hlam.c_pos
    have hc_val : CellValid bd v (.pos pc Ac) :=
      hc_val0.mono_time (Nat.le_of_lt (Nat.lt_trans hlam.O0_lt_r hrv)) hvs
    have ⟨hn_leg, hleg, hcell, hs1, hs2, hread⟩ :=
      mkRecord_stage_at_time bd φ v hvs hv_no_fut lam hlam hrv pc Ac hc_eq hc_val
    have hfix : ∀ (u : Nat) (L : R.M),
        lam.r (readPrefixLen φ) < u → u ≤ s → InAct bd L → R.Fix L u →
          mkRecord bd φ (actSource L lam) v = mkRecord bd φ lam v := by
      intro u L hru hus hL hfixL
      have hLr_s : R.act L (lam.PO (readPrefixLen φ)) < s := by
        rw [hfixL _ hru]; exact hlam.r_lt_sat
      have hLlam : SourceValid bd P (readPrefixLen φ) (actSource L lam) := hlam.act hL hLr_s
      have hLrv : (actSource L lam).r (readPrefixLen φ) < v := by
        show R.act L (lam.PO (readPrefixLen φ)) < v; rw [hfixL _ hru]; exact hrv
      have hcL_eq : (actSource L lam).c = .pos pc Ac := by
        rw [actSource_fix_fields hlam hL hru hus hfixL, hc_eq]
      have ⟨hnL_leg, _, _, _, _, _⟩ :=
        mkRecord_stage_at_time bd φ v hvs hv_no_fut (actSource L lam) hLlam hLrv pc Ac hcL_eq hc_val
      have hk : posStage s v Ac + 1 ≤ s * s := posStage_lt_sq hc_val
      rw [mkRecord_pos_eq bd φ v pc Ac (actSource L lam) hcL_eq hk,
          mkRecord_pos_eq bd φ v pc Ac lam hc_eq hk]
      congr 2
      apply posNode_dup_removal hnL_leg hn_leg rfl rfl
      · apply Bool.eq_iff_iff.mpr
        simp only [mkRecordPosNode, decide_eq_true_iff]
        exact rawStoreBit_fix_iff φ true hlam hru hus hL hfixL hvs
      · apply Bool.eq_iff_iff.mpr
        simp only [mkRecordPosNode, decide_eq_true_iff]
        exact rawStoreBit_fix_iff φ false hlam hru hus hL hfixL hvs
      · intro x₀ y₀ t1 t2 hx₀ hy₀ hcx₀ hcy₀ h01 h12 h2s
        have hdom : LegalPool bd (posStage s v Ac) v x₀ ∧ LegalPool bd (posStage s v Ac) v y₀ ∧
            CellLt (poolCell x₀) (.pos pc Ac) ∧ CellLt (poolCell y₀) (.pos pc Ac) ∧
            v < t1 ∧ t1 < t2 ∧ t2 < s := ⟨hx₀, hy₀, hcx₀, hcy₀, h01, h12, h2s⟩
        have ⟨hinvP, hinvN⟩ := lemma71_read_invariance_all_slots φ hlam hru hus hL hfixL
          (InAct.id bd) (by rw [R.act_id _ (Nat.le_of_lt hlam.r_lt_sat)]; exact hlam.r_lt_sat)
          hvs (T := mkTripleSeq v t1 t2) h2s
          ((LegalPool.embed_iff (Nat.le_of_lt hk) v x₀).mpr hx₀)
          (y := embedPool (Nat.le_of_lt hk) y₀)
        rw [actSource_id hLlam, actSource_id hlam] at hinvP hinvN
        exact ⟨⟨fun h => ⟨hdom, hinvP.mp h.2⟩, fun h => ⟨hdom, hinvP.mpr h.2⟩⟩,
               ⟨fun h _ => hinvN.mp (h hdom), fun h _ => hinvN.mpr (h hdom)⟩⟩
      · intro w _ hvw hws _ _
        have hvw' : v < w := hvw; omega
    have hslot : ∀ (w : Nat) (J : R.M),
        InAct bd J → R.act J v ≤ w → w < s →
          poolSlot v (mkRecord bd φ lam v) w J = mkRecord bd φ (actSource J lam) w := by
      intro w J hJ hJv hws
      have hinfl : v ≤ R.act J v := R.act_infl J v (by omega)
      have hweq : w = v := by omega
      rw [hweq] at hJv ⊢
      have hJveq : R.act J v = v := by omega
      have hfixJ : R.Fix J (v + 1) := (R.act_eq_iff_fix_succ J hvs).mp hJveq
      rw [hleg.slot_fix hJ (R.fix_mono (by omega) hfixJ) (by omega) hvs, hleg.slot_id]
      exact (hfix (v + 1) J (by show lam.PO (readPrefixLen φ) < v + 1; have : lam.PO (readPrefixLen φ) < v := hrv; omega)
        (by omega) hJ hfixJ).symm
    exact ⟨hleg, hcell, hs1, hs2, hread, hfix, hslot⟩
  | succ r ih =>
    intro v lam hrem hvs hlam hrv
    by_cases hr : s - 1 - v ≤ r
    · exact ih v lam hr hvs hlam hrv
    · have hv_fut : ∀ w lam', v < w → w < s →
          SourceValid bd P (readPrefixLen φ) lam' →
          lam'.r (readPrefixLen φ) < w → RecordProp bd φ w lam' := by
        intro w lam' hvw hws hlam' hrv'
        exact ih w lam' (by omega) hws hlam' hrv'
      obtain ⟨pc, Ac, hc_eq, hc_val0⟩ := hlam.c_pos
      have hc_val : CellValid bd v (.pos pc Ac) :=
        hc_val0.mono_time (Nat.le_of_lt (Nat.lt_trans hlam.O0_lt_r hrv)) hvs
      have ⟨hn_leg, hleg, hcell, hs1, hs2, hread⟩ :=
        mkRecord_stage_at_time bd φ v hvs hv_fut lam hlam hrv pc Ac hc_eq hc_val
      have hfix : ∀ (u : Nat) (L : R.M),
          lam.r (readPrefixLen φ) < u → u ≤ s → InAct bd L → R.Fix L u →
            mkRecord bd φ (actSource L lam) v = mkRecord bd φ lam v := by
        intro u L hru hus hL hfixL
        have hLr_s : R.act L (lam.PO (readPrefixLen φ)) < s := by
          rw [hfixL _ hru]; exact hlam.r_lt_sat
        have hLlam : SourceValid bd P (readPrefixLen φ) (actSource L lam) := hlam.act hL hLr_s
        have hLrv : (actSource L lam).r (readPrefixLen φ) < v := by
          show R.act L (lam.PO (readPrefixLen φ)) < v; rw [hfixL _ hru]; exact hrv
        have hcL_eq : (actSource L lam).c = .pos pc Ac := by
          rw [actSource_fix_fields hlam hL hru hus hfixL, hc_eq]
        have ⟨hnL_leg, _, _, _, _, _⟩ :=
          mkRecord_stage_at_time bd φ v hvs hv_fut (actSource L lam) hLlam hLrv pc Ac hcL_eq hc_val
        have hk : posStage s v Ac + 1 ≤ s * s := posStage_lt_sq hc_val
        rw [mkRecord_pos_eq bd φ v pc Ac (actSource L lam) hcL_eq hk,
            mkRecord_pos_eq bd φ v pc Ac lam hc_eq hk]
        congr 2
        apply posNode_dup_removal hnL_leg hn_leg rfl rfl
        · apply Bool.eq_iff_iff.mpr
          simp only [mkRecordPosNode, decide_eq_true_iff]
          exact rawStoreBit_fix_iff φ true hlam hru hus hL hfixL hvs
        · apply Bool.eq_iff_iff.mpr
          simp only [mkRecordPosNode, decide_eq_true_iff]
          exact rawStoreBit_fix_iff φ false hlam hru hus hL hfixL hvs
        · intro x₀ y₀ t1 t2 hx₀ hy₀ hcx₀ hcy₀ h01 h12 h2s
          have hdom : LegalPool bd (posStage s v Ac) v x₀ ∧ LegalPool bd (posStage s v Ac) v y₀ ∧
              CellLt (poolCell x₀) (.pos pc Ac) ∧ CellLt (poolCell y₀) (.pos pc Ac) ∧
              v < t1 ∧ t1 < t2 ∧ t2 < s := ⟨hx₀, hy₀, hcx₀, hcy₀, h01, h12, h2s⟩
          have ⟨hinvP, hinvN⟩ := lemma71_read_invariance_all_slots φ hlam hru hus hL hfixL
            (InAct.id bd) (by rw [R.act_id _ (Nat.le_of_lt hlam.r_lt_sat)]; exact hlam.r_lt_sat)
            hvs (T := mkTripleSeq v t1 t2) h2s
            ((LegalPool.embed_iff (Nat.le_of_lt hk) v x₀).mpr hx₀)
            (y := embedPool (Nat.le_of_lt hk) y₀)
          rw [actSource_id hLlam, actSource_id hlam] at hinvP hinvN
          exact ⟨⟨fun h => ⟨hdom, hinvP.mp h.2⟩, fun h => ⟨hdom, hinvP.mpr h.2⟩⟩,
                 ⟨fun h _ => hinvN.mp (h hdom), fun h _ => hinvN.mpr (h hdom)⟩⟩
        · intro w J hvw hws hJ hJv
          show (mkRecordPosNode bd φ v pc Ac _ (actSource L lam)).future w J =
            (mkRecordPosNode bd φ v pc Ac _ lam).future w J
          have hvw' : v < w := hvw
          have hJv' : R.act J v ≤ w := hJv
          have hdom : v < w ∧ w < s ∧ InAct bd J ∧ R.act J v ≤ w := ⟨hvw', hws, hJ, hJv'⟩
          dsimp only [mkRecordPosNode]
          split
          · rw [if_true_eq ⟨hvw', hws⟩, if_true_eq ⟨hvw', hws⟩]
            congr 1
            have hJLO0 : R.act (R.comp J L) (lam.O 0) < s := by
              rw [R.act_comp J L _ (Nat.le_of_lt (hlam.edge_b.1.entry_lt_sat (Nat.zero_le _))),
                hfixL (lam.O 0) (Nat.lt_trans hlam.O0_lt_r hru)]
              exact Nat.lt_of_le_of_lt (R.act_mono J
                (Nat.le_of_lt (Nat.lt_trans hlam.O0_lt_r hrv)) (by omega)) (by omega)
            rw [actSource_conj hlam hL hJ hJLO0]
            have hrv_PO : lam.PO (readPrefixLen φ) < v := hrv
            have hJr_lt_Jv : R.act J (lam.PO (readPrefixLen φ)) < R.act J v :=
              R.act_strict_of_target_lt_sat J hrv_PO (by omega) (by omega)
            have hJlam := hlam.act hJ (by show R.act J (lam.PO (readPrefixLen φ)) < s; omega)
            have hRP_Jw := hv_fut w (actSource J lam) hvw' hws hJlam
              (by show R.act J (lam.PO (readPrefixLen φ)) < w; omega)
            have hJr_lt_Ju : (actSource J lam).r (readPrefixLen φ) < R.act J u :=
              R.act_strict_lt J hru hus (by show R.act J (lam.PO (readPrefixLen φ)) < s; omega)
            exact hRP_Jw.fix_eq (R.act J u) (R.bat J L) hJr_lt_Ju
              (R.act_le_sat J u hus) (hJ.bat hL) (R.fix_bat J L hus hfixL)
          · next hn => exact False.elim (hn hdom)
      have hslot : ∀ (w : Nat) (J : R.M),
          InAct bd J → R.act J v ≤ w → w < s →
            poolSlot v (mkRecord bd φ lam v) w J = mkRecord bd φ (actSource J lam) w := by
        intro w J hJ hJv hws
        have hinfl : v ≤ R.act J v := R.act_infl J v (by omega)
        by_cases hvw_lt : v < w
        · have hk : posStage s v Ac + 1 ≤ s * s := posStage_lt_sq hc_val
          have hk0 : posStage s v Ac ≤ s * s := Nat.le_of_lt hk
          rw [mkRecord_pos_eq bd φ v pc Ac lam hc_eq hk, poolSlot_embed hk]
          change embedPool hk (if v < w then inlPool ((mkRecordPosNode bd φ v pc Ac hk0 lam).future w J) else _) = _
          simp only [hvw_lt, ↓reduceIte]
          rw [inlPool_eq_embedSucc, embedPool_trans (Nat.le_succ _) hk]
          have hdom : v < w ∧ w < s ∧ InAct bd J ∧ R.act J v ≤ w := ⟨hvw_lt, hws, hJ, hJv⟩
          dsimp only [mkRecordPosNode]
          split
          · rw [if_true_eq ⟨hvw_lt, hws⟩]
            have hrv_PO : lam.PO (readPrefixLen φ) < v := hrv
            have hJr_lt_Jv : R.act J (lam.PO (readPrefixLen φ)) < R.act J v :=
              R.act_strict_of_target_lt_sat J hrv_PO (by omega) (by omega)
            have hJlam := hlam.act hJ (by show R.act J (lam.PO (readPrefixLen φ)) < s; omega)
            have hRP_Jw := hv_fut w (actSource J lam) hvw_lt hws hJlam
              (by show R.act J (lam.PO (readPrefixLen φ)) < w; omega)
            have hstage_w : match poolCell (mkRecord bd φ (actSource J lam) w) with
                | .bot => True
                | .pos _ Aw => posStage s w Aw < posStage s v Ac := by
              rw [hRP_Jw.cell_eq]
              dsimp [actSource]; rw [hc_eq]; dsimp [actCell]
              have hJcv : CellValid bd w (.pos (R.act J pc) (Ac.act R J)) := by
                have := hRP_Jw.legal.cell_valid
                rw [hRP_Jw.cell_eq] at this; dsimp [actSource] at this; rw [hc_eq] at this; exact this
              exact posStage_lt_of_gt_time hc_val hJcv hvw_lt
            exact (hRP_Jw.legal.proj_roundtrip hk0 hstage_w).1
          · next hn => exact False.elim (hn hdom)
        · have hweq : w = v := by omega
          rw [hweq] at hJv ⊢
          have hJveq : R.act J v = v := by omega
          have hfixJ : R.Fix J (v + 1) := (R.act_eq_iff_fix_succ J hvs).mp hJveq
          rw [hleg.slot_fix hJ (R.fix_mono (by omega) hfixJ) (by omega) hvs, hleg.slot_id]
          exact (hfix (v + 1) J (by show lam.PO (readPrefixLen φ) < v + 1; have : lam.PO (readPrefixLen φ) < v := hrv; omega)
            (by omega) hJ hfixJ).symm
      exact ⟨hleg, hcell, hs1, hs2, hread, hfix, hslot⟩

/-- **`Proposition 7.3` Part 1 (`record:legal`, `reading.tex` lines 169–191)**:
    Every proposed record `Z(λ, v)` (`SourceValid`, `r(λ) < v < s`) occurs in the canonical §6.1
    label enumeration, satisfies all field equivalences, `Fix`-equality, and exact slot transport! -/
theorem prop73_record_legal {s : Nat} {R : RowSystem s} (bd : BaseData R)
    {P : PreorderedParams bd} (φ : Formula (P.prod (LabelPairParams bd)))
    {lam : RecordSource P} (hlam : SourceValid bd P (readPrefixLen φ) lam)
    {v : Nat} (hrv : lam.r (readPrefixLen φ) < v) (hvs : v < s) :
    RecordProp bd φ v lam :=
  mkRecord_props_aux bd φ s v lam (by omega) hvs hlam hrv

/-! ### `PrefixTest` Forms of `L_0, D_1, D_2` and 2-Edge Full Qualification (`Proposition 7.3` Part 2) -/

/-- Rank-0 test `Cell(x) < Cell(Z)` on `(Z, (x, y)) : LabelTriple bd`. -/
def tripleCellLtFirst {s : Nat} {R : RowSystem s} (bd : BaseData R) :
    PrefixTest (LabelTriple bd) where
  rk := 0
  holds q _ := CellLt (poolCell q.2.1) (poolCell q.1)
  ext_eq _ h := h
  cov {q T J} _ _ hq hJ hJT0 hlt := by
    change CellLt (poolCell (poolSlot (T 0) q.2.1 (R.act J (T 0)) J))
      (poolCell (poolSlot (T 0) q.1 (R.act J (T 0)) J))
    rw [(hq.2.1.slot_legal hJ (Nat.le_refl _) hJT0).2,
        (hq.1.slot_legal hJ (Nat.le_refl _) hJT0).2]
    change CellLt (poolCell q.2.1) (poolCell q.1) at hlt
    cases hcZ : poolCell q.1 with
    | bot => rw [hcZ] at hlt; exact False.elim hlt
    | pos p A =>
      have hZv : CellValid bd (T 0) (.pos p A) := by
        have hv : CellValid bd (T 0) (poolCell q.1) := hq.1.cell_valid
        rwa [hcZ] at hv
      rw [hcZ] at hlt
      exact (cellLt_act_iff hq.2.1.cell_valid hZv hJT0).mpr hlt
  up_zero _ {q T w} _ htw hws hq hlt := by
    have hts : T 0 < s := (hq.1.time_bounds).2
    change CellLt (poolCell (poolSlot (T 0) q.2.1 w R.id)) (poolCell (poolSlot (T 0) q.1 w R.id))
    rw [(hq.2.1.slot_legal (InAct.id bd) (by rw [R.act_id _ (by omega)]; exact htw) hws).2,
        (hq.1.slot_legal (InAct.id bd) (by rw [R.act_id _ (by omega)]; exact htw) hws).2,
        actCell_id hq.2.1.cell_valid, actCell_id hq.1.cell_valid]
    exact hlt
  up_pos hrk := by omega

/-- Rank-0 test `Cell(y) < Cell(Z)` on `(Z, (x, y)) : LabelTriple bd`. -/
def tripleCellLtSecond {s : Nat} {R : RowSystem s} (bd : BaseData R) :
    PrefixTest (LabelTriple bd) where
  rk := 0
  holds q _ := CellLt (poolCell q.2.2) (poolCell q.1)
  ext_eq _ h := h
  cov {q T J} _ _ hq hJ hJT0 hlt := by
    change CellLt (poolCell (poolSlot (T 0) q.2.2 (R.act J (T 0)) J))
      (poolCell (poolSlot (T 0) q.1 (R.act J (T 0)) J))
    rw [(hq.2.2.slot_legal hJ (Nat.le_refl _) hJT0).2,
        (hq.1.slot_legal hJ (Nat.le_refl _) hJT0).2]
    change CellLt (poolCell q.2.2) (poolCell q.1) at hlt
    cases hcZ : poolCell q.1 with
    | bot => rw [hcZ] at hlt; exact False.elim hlt
    | pos p A =>
      have hZv : CellValid bd (T 0) (.pos p A) := by
        have hv : CellValid bd (T 0) (poolCell q.1) := hq.1.cell_valid
        rwa [hcZ] at hv
      rw [hcZ] at hlt
      exact (cellLt_act_iff hq.2.2.cell_valid hZv hJT0).mpr hlt
  up_zero _ {q T w} _ htw hws hq hlt := by
    have hts : T 0 < s := (hq.1.time_bounds).2
    change CellLt (poolCell (poolSlot (T 0) q.2.2 w R.id)) (poolCell (poolSlot (T 0) q.1 w R.id))
    rw [(hq.2.2.slot_legal (InAct.id bd) (by rw [R.act_id _ (by omega)]; exact htw) hws).2,
        (hq.1.slot_legal (InAct.id bd) (by rw [R.act_id _ (by omega)]; exact htw) hws).2,
        actCell_id hq.2.2.cell_valid, actCell_id hq.1.cell_valid]
    exact hlt
  up_pos hrk := by omega

/-- Rank-3 clash command `L_0(Z) = [x, y < Cell(Z); H_x, H_y, R^+(Z, x, y), R^-(Z, x, y)]`
    (`reading.tex` line 115). -/
def testL0 {s : Nat} {R : RowSystem s} (bd : BaseData R) :
    PrefixTest (LabelSlotSystem bd) :=
  PrefixTest.mkCommand (LabelSlotSystem bd) (LabelPairSys bd)
    (tripleCellLtFirst bd :: tripleCellLtSecond bd ::
      ((pairLowQualTests bd).map (PrefixTest.snd (P := LabelSlotSystem bd)) ++
       [readPosTest bd, readNegTest bd]))

/-- Rank-4 clash rejection `D_1(Z) = K L_0(Z)` (`reading.tex` line 116). -/
def testD1 {s : Nat} {R : RowSystem s} (bd : BaseData R) :
    PrefixTest (LabelSlotSystem bd) :=
  PrefixTest.reject (testL0 bd)

/-- Rank-4 dual-rejection command `D_2(Z) = [x, y < Cell(Z); H_x, H_y, KR^+(Z, x, y), KR^-(Z, x, y)]`
    (`reading.tex` line 116). -/
def testD2 {s : Nat} {R : RowSystem s} (bd : BaseData R) :
    PrefixTest (LabelSlotSystem bd) :=
  PrefixTest.mkCommand (LabelSlotSystem bd) (LabelPairSys bd)
    (tripleCellLtFirst bd :: tripleCellLtSecond bd ::
      ((pairLowQualTests bd).map (PrefixTest.snd (P := LabelSlotSystem bd)) ++
       [PrefixTest.reject (readPosTest bd), PrefixTest.reject (readNegTest bd)]))

theorem testL0_rk {s : Nat} {R : RowSystem s} (bd : BaseData R) :
    (testL0 bd).rk = 3 := by
  dsimp [testL0, PrefixTest.mkCommand, pairLowQualTests, lowQualTests, PrefixTest.maxRank,
    tripleCellLtFirst, tripleCellLtSecond, readPosTest, readNegTest,
    PrefixTest.wk, PrefixTest.snd, PrefixTest.contramap, PrefixTest.reject,
    bit1Test, bit2Test, List.map, List.append]
  decide

theorem testD1_rk {s : Nat} {R : RowSystem s} (bd : BaseData R) :
    (testD1 bd).rk = 4 := by
  show 1 + (testL0 bd).rk = 4
  rw [testL0_rk]

theorem testD2_rk {s : Nat} {R : RowSystem s} (bd : BaseData R) :
    (testD2 bd).rk = 4 := by
  dsimp [testD2, PrefixTest.mkCommand, pairLowQualTests, lowQualTests, PrefixTest.maxRank,
    tripleCellLtFirst, tripleCellLtSecond, readPosTest, readNegTest,
    PrefixTest.wk, PrefixTest.snd, PrefixTest.contramap, PrefixTest.reject,
    bit1Test, bit2Test, List.map, List.append]
  decide

/-- Equivalence between `testL0 bd` on `mkRecord bd φ lam (T 0)` and `rawL0 φ lam T`. -/
theorem testL0_iff_rawL0 {s : Nat} {R : RowSystem s} (bd : BaseData R)
    {P : PreorderedParams bd} (φ : Formula (P.prod (LabelPairParams bd)))
    {lam : RecordSource P} (hlam : SourceValid bd P (readPrefixLen φ) lam)
    {T : Nat → Nat} (hpre : IsPrefix s 3 T)
    (hrT : lam.r (readPrefixLen φ) < T 0) :
    (testL0 bd).holds (mkRecord bd φ lam (T 0)) T ↔ rawL0 φ lam T := by
  have hT0_s : T 0 < s := hpre.entry_lt_sat (Nat.zero_le 3)
  have hRP0 := prop73_record_legal bd φ hlam hrT hT0_s
  constructor
  · intro h J hJ hJT3 ⟨x, y, hx, hy, hcx, hcy, hHx, hHy, hp, hn⟩
    have hJT0_s : R.act J (T 0) < s :=
      Nat.lt_of_le_of_lt (R.act_mono J (hpre.entry_le_entry (Nat.zero_le 3) (Nat.le_refl 3))
        (by have := hpre.2; omega)) hJT3
    have hJT2_s : R.act J (T 2) < s :=
      Nat.lt_of_le_of_lt (R.act_mono J (hpre.entry_le_entry (by decide : 2 ≤ 3) (Nat.le_refl 3))
        (by have := hpre.2; omega)) hJT3
    have hJr_JT0 : (actSource J lam).r (readPrefixLen φ) < R.act J (T 0) :=
      R.act_strict_of_target_lt_sat J hrT (by omega) hJT0_s
    have hJlam := hlam.act hJ (Nat.lt_trans hJr_JT0 hJT0_s)
    have hRP_J := prop73_record_legal bd φ hJlam hJr_JT0 hJT0_s
    have hsl_Z : poolSlot (T 0) (mkRecord bd φ lam (T 0)) (R.act J (T 0)) J =
        mkRecord bd φ (actSource J lam) (R.act J (T 0)) :=
      hRP0.slot_eq (R.act J (T 0)) J hJ (Nat.le_refl _) hJT0_s
    have hJT_pre2 : IsPrefix s 2 (actSeq R J T) := (hpre.take (by decide)).act R J hJT2_s
    have ⟨hiffP, hiffN⟩ := hRP_J.read_iff x y (actSeq R J T) rfl hJT_pre2 hx hy hcx hcy
    have hJT3' : R.act J (T (testL0 bd).rk) < s := by rwa [testL0_rk bd]
    apply h J hJ hJT3'
    refine ⟨(x, y), ⟨hx, hy⟩, ?_⟩
    intro A hA
    rcases List.mem_cons.mp hA with rfl | h1
    · dsimp [tripleCellLtFirst]
      change CellLt (poolCell x) (poolCell (poolSlot (T 0) (mkRecord bd φ lam (T 0)) (R.act J (T 0)) J))
      rw [hsl_Z, hRP_J.cell_eq]; exact hcx
    · rcases List.mem_cons.mp h1 with rfl | h2
      · dsimp [tripleCellLtSecond]
        change CellLt (poolCell y) (poolCell (poolSlot (T 0) (mkRecord bd φ lam (T 0)) (R.act J (T 0)) J))
        rw [hsl_Z, hRP_J.cell_eq]; exact hcy
      · rcases List.mem_append.mp h2 with h3 | h4
        · rcases List.mem_map.mp h3 with ⟨B, hB, rfl⟩
          rcases List.mem_append.mp hB with h5 | h6
          · rcases List.mem_map.mp h5 with ⟨H, hH, rfl⟩; exact hHx H hH
          · rcases List.mem_map.mp h6 with ⟨H, hH, rfl⟩; exact hHy H hH
        · rcases List.mem_cons.mp h4 with rfl | h5
          · change poolReadPos (poolSlot (T 0) (mkRecord bd φ lam (T 0)) (R.act J (T 0)) J) x y (actSeq R J T)
            rw [hsl_Z]; exact hiffP.mpr hp
          · rcases List.mem_cons.mp h5 with rfl | h6
            · change poolReadNeg (poolSlot (T 0) (mkRecord bd φ lam (T 0)) (R.act J (T 0)) J) x y (actSeq R J T)
              rw [hsl_Z]; exact hiffN.mpr hn
            · cases h6
  · intro h J hJ hJT3' ⟨⟨x, y⟩, ⟨hx, hy⟩, hall⟩
    have hJT3 : R.act J (T 3) < s := by have hr := testL0_rk bd; change R.act J (T (testL0 bd).rk) < s at hJT3'; rwa [hr] at hJT3'
    have hJT0_s : R.act J (T 0) < s :=
      Nat.lt_of_le_of_lt (R.act_mono J (hpre.entry_le_entry (Nat.zero_le 3) (Nat.le_refl 3))
        (by have := hpre.2; omega)) hJT3
    have hJT2_s : R.act J (T 2) < s :=
      Nat.lt_of_le_of_lt (R.act_mono J (hpre.entry_le_entry (by decide : 2 ≤ 3) (Nat.le_refl 3))
        (by have := hpre.2; omega)) hJT3
    have hJr_JT0 : (actSource J lam).r (readPrefixLen φ) < R.act J (T 0) :=
      R.act_strict_of_target_lt_sat J hrT (by omega) hJT0_s
    have hJlam := hlam.act hJ (Nat.lt_trans hJr_JT0 hJT0_s)
    have hRP_J := prop73_record_legal bd φ hJlam hJr_JT0 hJT0_s
    have hsl_Z : poolSlot (T 0) (mkRecord bd φ lam (T 0)) (R.act J (T 0)) J =
        mkRecord bd φ (actSource J lam) (R.act J (T 0)) :=
      hRP0.slot_eq (R.act J (T 0)) J hJ (Nat.le_refl _) hJT0_s
    have hcx : CellLt (poolCell x) (actCell R J lam.c) := by
      have h1 := hall (tripleCellLtFirst bd) (List.Mem.head _)
      dsimp [tripleCellLtFirst] at h1
      change CellLt (poolCell x) (poolCell (poolSlot (T 0) (mkRecord bd φ lam (T 0)) (R.act J (T 0)) J)) at h1
      rwa [hsl_Z, hRP_J.cell_eq] at h1
    have hcy : CellLt (poolCell y) (actCell R J lam.c) := by
      have h1 := hall (tripleCellLtSecond bd) (List.Mem.tail _ (List.Mem.head _))
      dsimp [tripleCellLtSecond] at h1
      change CellLt (poolCell y) (poolCell (poolSlot (T 0) (mkRecord bd φ lam (T 0)) (R.act J (T 0)) J)) at h1
      rwa [hsl_Z, hRP_J.cell_eq] at h1
    have hJT_pre2 : IsPrefix s 2 (actSeq R J T) := (hpre.take (by decide)).act R J hJT2_s
    have ⟨hiffP, hiffN⟩ := hRP_J.read_iff x y (actSeq R J T) rfl hJT_pre2 hx hy hcx hcy
    apply h J hJ hJT3
    refine ⟨x, y, hx, hy, hcx, hcy, ?_, ?_, ?_, ?_⟩
    · intro H hH
      have hmem : ((H.wk (Z := LabelSlotSystem bd)).snd (P := LabelSlotSystem bd)) ∈
          (pairLowQualTests bd).map (PrefixTest.snd (P := LabelSlotSystem bd)) :=
        List.mem_map_of_mem (List.mem_append_left _ (List.mem_map_of_mem hH))
      exact hall _ (List.Mem.tail _ (List.Mem.tail _ (List.mem_append_left _ hmem)))
    · intro H hH
      have hmem : ((H.snd (P := LabelSlotSystem bd)).snd (P := LabelSlotSystem bd)) ∈
          (pairLowQualTests bd).map (PrefixTest.snd (P := LabelSlotSystem bd)) :=
        List.mem_map_of_mem (List.mem_append_right _ (List.mem_map_of_mem hH))
      exact hall _ (List.Mem.tail _ (List.Mem.tail _ (List.mem_append_left _ hmem)))
    · have hp := hall (readPosTest bd)
        (List.Mem.tail _ (List.Mem.tail _ (List.mem_append_right _ (List.Mem.head _))))
      change poolReadPos (poolSlot (T 0) (mkRecord bd φ lam (T 0)) (R.act J (T 0)) J) x y (actSeq R J T) at hp
      rw [hsl_Z] at hp; exact hiffP.mp hp
    · have hn := hall (readNegTest bd)
        (List.Mem.tail _ (List.Mem.tail _ (List.mem_append_right _ (List.Mem.tail _ (List.Mem.head _)))))
      change poolReadNeg (poolSlot (T 0) (mkRecord bd φ lam (T 0)) (R.act J (T 0)) J) x y (actSeq R J T) at hn
      rw [hsl_Z] at hn; exact hiffN.mp hn

theorem testD1_iff_rawD1 {s : Nat} {R : RowSystem s} (bd : BaseData R)
    {P : PreorderedParams bd} (φ : Formula (P.prod (LabelPairParams bd)))
    {lam : RecordSource P} (hlam : SourceValid bd P (readPrefixLen φ) lam)
    {T : Nat → Nat} (hpre : IsPrefix s 4 T)
    (hrT : lam.r (readPrefixLen φ) < T 0) :
    (testD1 bd).holds (mkRecord bd φ lam (T 0)) T ↔ rawD1 φ lam T := by
  have hT0_s : T 0 < s := hpre.entry_lt_sat (Nat.zero_le 4)
  have hRP0 := prop73_record_legal bd φ hlam hrT hT0_s
  constructor
  · intro h J hJ hJT4' hl0
    have hJT4 : R.act J (T 4) < s := hJT4'
    have hJT3_s : R.act J (T 3) < s :=
      Nat.lt_of_le_of_lt (R.act_mono J (hpre.entry_le_entry (by decide : 3 ≤ 4) (Nat.le_refl 4))
        (by have := hpre.2; omega)) hJT4
    have hJT0_s : R.act J (T 0) < s :=
      Nat.lt_of_le_of_lt (R.act_mono J (hpre.entry_le_entry (Nat.zero_le 4) (Nat.le_refl 4))
        (by have := hpre.2; omega)) hJT4
    have hJr_JT0 : (actSource J lam).r (readPrefixLen φ) < R.act J (T 0) :=
      R.act_strict_of_target_lt_sat J hrT (by omega) hJT0_s
    have hJlam := hlam.act hJ (Nat.lt_trans hJr_JT0 hJT0_s)
    have hJT_pre3 : IsPrefix s 3 (actSeq R J T) := (hpre.take (by decide)).act R J hJT3_s
    have hJT4' : R.act J (T (1 + (testL0 bd).rk)) < s := by rwa [testL0_rk bd]
    apply h J hJ hJT4'
    change (testL0 bd).holds (poolSlot (T 0) (mkRecord bd φ lam (T 0)) (R.act J (T 0)) J) (actSeq R J T)
    rw [hRP0.slot_eq (R.act J (T 0)) J hJ (Nat.le_refl _) hJT0_s]
    exact (testL0_iff_rawL0 bd φ hJlam hJT_pre3 hJr_JT0).mpr hl0
  · intro h J hJ hJT4 hl0
    have hJT3_s : R.act J (T 3) < s :=
      Nat.lt_of_le_of_lt (R.act_mono J (hpre.entry_le_entry (by decide : 3 ≤ 4) (Nat.le_refl 4))
        (by have := hpre.2; omega)) hJT4
    have hJT0_s : R.act J (T 0) < s :=
      Nat.lt_of_le_of_lt (R.act_mono J (hpre.entry_le_entry (Nat.zero_le 4) (Nat.le_refl 4))
        (by have := hpre.2; omega)) hJT4
    have hJr_JT0 : (actSource J lam).r (readPrefixLen φ) < R.act J (T 0) :=
      R.act_strict_of_target_lt_sat J hrT (by omega) hJT0_s
    have hJlam := hlam.act hJ (Nat.lt_trans hJr_JT0 hJT0_s)
    have hJT_pre3 : IsPrefix s 3 (actSeq R J T) := (hpre.take (by decide)).act R J hJT3_s
    change (testL0 bd).holds (poolSlot (T 0) (mkRecord bd φ lam (T 0)) (R.act J (T 0)) J) (actSeq R J T) at hl0
    rw [hRP0.slot_eq (R.act J (T 0)) J hJ (Nat.le_refl _) hJT0_s] at hl0
    exact h J hJ hJT4 ((testL0_iff_rawL0 bd φ hJlam hJT_pre3 hJr_JT0).mp hl0)

theorem testD2_iff_rawD2 {s : Nat} {R : RowSystem s} (bd : BaseData R)
    {P : PreorderedParams bd} (φ : Formula (P.prod (LabelPairParams bd)))
    {lam : RecordSource P} (hlam : SourceValid bd P (readPrefixLen φ) lam)
    {T : Nat → Nat} (hpre : IsPrefix s 4 T)
    (hrT : lam.r (readPrefixLen φ) < T 0) :
    (testD2 bd).holds (mkRecord bd φ lam (T 0)) T ↔ rawD2 φ lam T := by
  have hT0_s : T 0 < s := hpre.entry_lt_sat (Nat.zero_le 4)
  have hRP0 := prop73_record_legal bd φ hlam hrT hT0_s
  constructor
  · intro h J hJ hJT4 ⟨x, y, hx, hy, hcx, hcy, hHx, hHy, hKp, hKn⟩
    have hJT3_s : R.act J (T 3) < s :=
      Nat.lt_of_le_of_lt (R.act_mono J (hpre.entry_le_entry (by decide : 3 ≤ 4) (Nat.le_refl 4))
        (by have := hpre.2; omega)) hJT4
    have hJT0_s : R.act J (T 0) < s :=
      Nat.lt_of_le_of_lt (R.act_mono J (hpre.entry_le_entry (Nat.zero_le 4) (Nat.le_refl 4))
        (by have := hpre.2; omega)) hJT4
    have hJr_JT0 : (actSource J lam).r (readPrefixLen φ) < R.act J (T 0) :=
      R.act_strict_of_target_lt_sat J hrT (by omega) hJT0_s
    have hJlam := hlam.act hJ (Nat.lt_trans hJr_JT0 hJT0_s)
    have hRP_J := prop73_record_legal bd φ hJlam hJr_JT0 hJT0_s
    have hsl_Z : poolSlot (T 0) (mkRecord bd φ lam (T 0)) (R.act J (T 0)) J =
        mkRecord bd φ (actSource J lam) (R.act J (T 0)) :=
      hRP0.slot_eq (R.act J (T 0)) J hJ (Nat.le_refl _) hJT0_s
    have hJT_pre3 : IsPrefix s 3 (actSeq R J T) := (hpre.take (by decide)).act R J hJT3_s
    have hJT4' : R.act J (T (testD2 bd).rk) < s := by rwa [testD2_rk bd]
    apply h J hJ hJT4'
    refine ⟨(x, y), ⟨hx, hy⟩, ?_⟩
    intro A hA
    rcases List.mem_cons.mp hA with rfl | h1
    · dsimp [tripleCellLtFirst]
      change CellLt (poolCell x) (poolCell (poolSlot (T 0) (mkRecord bd φ lam (T 0)) (R.act J (T 0)) J))
      rw [hsl_Z, hRP_J.cell_eq]; exact hcx
    · rcases List.mem_cons.mp h1 with rfl | h2
      · dsimp [tripleCellLtSecond]
        change CellLt (poolCell y) (poolCell (poolSlot (T 0) (mkRecord bd φ lam (T 0)) (R.act J (T 0)) J))
        rw [hsl_Z, hRP_J.cell_eq]; exact hcy
      · rcases List.mem_append.mp h2 with h3 | h4
        · rcases List.mem_map.mp h3 with ⟨B, hB, rfl⟩
          rcases List.mem_append.mp hB with h5 | h6
          · rcases List.mem_map.mp h5 with ⟨H, hH, rfl⟩; exact hHx H hH
          · rcases List.mem_map.mp h6 with ⟨H, hH, rfl⟩; exact hHy H hH
        · rcases List.mem_cons.mp h4 with rfl | h5
          · intro K hK hKJT3 hp_K
            change R.act K (actSeq R J T 3) < s at hKJT3
            have hKJT0_s : R.act K (R.act J (T 0)) < s :=
              Nat.lt_of_le_of_lt (R.act_mono K (hJT_pre3.entry_le_entry (Nat.zero_le 3) (Nat.le_refl 3))
                (by have := hJT_pre3.2; omega)) hKJT3
            have hKJT2_s : R.act K (R.act J (T 2)) < s :=
              Nat.lt_of_le_of_lt (R.act_mono K (hJT_pre3.entry_le_entry (by decide : 2 ≤ 3) (Nat.le_refl 3))
                (by have := hJT_pre3.2; omega)) hKJT3
            have hKJr : (actSource K (actSource J lam)).r (readPrefixLen φ) < R.act K (R.act J (T 0)) :=
              R.act_strict_of_target_lt_sat K hJr_JT0 (by omega) hKJT0_s
            have hKJlam := hJlam.act hK (Nat.lt_trans hKJr hKJT0_s)
            have hRP_KJ := prop73_record_legal bd φ hKJlam hKJr hKJT0_s
            change poolReadPos
              (poolSlot (R.act J (T 0)) (poolSlot (T 0) (mkRecord bd φ lam (T 0)) (R.act J (T 0)) J)
                (R.act K (R.act J (T 0))) K)
              (poolSlot (R.act J (T 0)) x (R.act K (R.act J (T 0))) K)
              (poolSlot (R.act J (T 0)) y (R.act K (R.act J (T 0))) K)
              (actSeq R K (actSeq R J T)) at hp_K
            rw [hsl_Z, hRP_J.slot_eq _ K hK (Nat.le_refl _) hKJT0_s] at hp_K
            obtain ⟨pc, Ac, hc_eq, _⟩ := hlam.c_pos
            have hJc_val : CellValid bd (R.act J (T 0)) (actCell R J lam.c) := by
              have := hRP_J.legal.cell_valid; rwa [hRP_J.cell_eq] at this
            have hcxK : CellLt (poolCell (poolSlot (R.act J (T 0)) x (R.act K (R.act J (T 0))) K))
                (actSource K (actSource J lam)).c := by
              rw [(hx.slot_legal hK (Nat.le_refl _) hKJT0_s).2]
              dsimp [actSource] at hJc_val ⊢; rw [hc_eq] at hcx hJc_val ⊢
              exact (cellLt_act_iff hx.cell_valid hJc_val hKJT0_s).mpr hcx
            have hcyK : CellLt (poolCell (poolSlot (R.act J (T 0)) y (R.act K (R.act J (T 0))) K))
                (actSource K (actSource J lam)).c := by
              rw [(hy.slot_legal hK (Nat.le_refl _) hKJT0_s).2]
              dsimp [actSource] at hJc_val ⊢; rw [hc_eq] at hcy hJc_val ⊢
              exact (cellLt_act_iff hy.cell_valid hJc_val hKJT0_s).mpr hcy
            have hrawP := (hRP_KJ.read_iff _ _ (actSeq R K (actSeq R J T)) rfl
              ((hJT_pre3.take (by decide)).act R K hKJT2_s)
              (hx.slot_legal hK (Nat.le_refl _) hKJT0_s).1
              (hy.slot_legal hK (Nat.le_refl _) hKJT0_s).1 hcxK hcyK).1.mp hp_K
            exact hKp K hK hKJT3 hrawP
          · rcases List.mem_cons.mp h5 with rfl | h6
            · intro K hK hKJT3 hn_K
              change R.act K (actSeq R J T 3) < s at hKJT3
              have hKJT0_s : R.act K (R.act J (T 0)) < s :=
                Nat.lt_of_le_of_lt (R.act_mono K (hJT_pre3.entry_le_entry (Nat.zero_le 3) (Nat.le_refl 3))
                  (by have := hJT_pre3.2; omega)) hKJT3
              have hKJT2_s : R.act K (R.act J (T 2)) < s :=
                Nat.lt_of_le_of_lt (R.act_mono K (hJT_pre3.entry_le_entry (by decide : 2 ≤ 3) (Nat.le_refl 3))
                  (by have := hJT_pre3.2; omega)) hKJT3
              have hKJr : (actSource K (actSource J lam)).r (readPrefixLen φ) < R.act K (R.act J (T 0)) :=
                R.act_strict_of_target_lt_sat K hJr_JT0 (by omega) hKJT0_s
              have hKJlam := hJlam.act hK (Nat.lt_trans hKJr hKJT0_s)
              have hRP_KJ := prop73_record_legal bd φ hKJlam hKJr hKJT0_s
              change poolReadNeg
                (poolSlot (R.act J (T 0)) (poolSlot (T 0) (mkRecord bd φ lam (T 0)) (R.act J (T 0)) J)
                  (R.act K (R.act J (T 0))) K)
                (poolSlot (R.act J (T 0)) x (R.act K (R.act J (T 0))) K)
                (poolSlot (R.act J (T 0)) y (R.act K (R.act J (T 0))) K)
                (actSeq R K (actSeq R J T)) at hn_K
              rw [hsl_Z, hRP_J.slot_eq _ K hK (Nat.le_refl _) hKJT0_s] at hn_K
              obtain ⟨pc, Ac, hc_eq, _⟩ := hlam.c_pos
              have hJc_val : CellValid bd (R.act J (T 0)) (actCell R J lam.c) := by
                have := hRP_J.legal.cell_valid; rwa [hRP_J.cell_eq] at this
              have hcxK : CellLt (poolCell (poolSlot (R.act J (T 0)) x (R.act K (R.act J (T 0))) K))
                  (actSource K (actSource J lam)).c := by
                rw [(hx.slot_legal hK (Nat.le_refl _) hKJT0_s).2]
                dsimp [actSource] at hJc_val ⊢; rw [hc_eq] at hcx hJc_val ⊢
                exact (cellLt_act_iff hx.cell_valid hJc_val hKJT0_s).mpr hcx
              have hcyK : CellLt (poolCell (poolSlot (R.act J (T 0)) y (R.act K (R.act J (T 0))) K))
                  (actSource K (actSource J lam)).c := by
                rw [(hy.slot_legal hK (Nat.le_refl _) hKJT0_s).2]
                dsimp [actSource] at hJc_val ⊢; rw [hc_eq] at hcy hJc_val ⊢
                exact (cellLt_act_iff hy.cell_valid hJc_val hKJT0_s).mpr hcy
              have hrawN := (hRP_KJ.read_iff _ _ (actSeq R K (actSeq R J T)) rfl
                ((hJT_pre3.take (by decide)).act R K hKJT2_s)
                (hx.slot_legal hK (Nat.le_refl _) hKJT0_s).1
                (hy.slot_legal hK (Nat.le_refl _) hKJT0_s).1 hcxK hcyK).2.mp hn_K
              exact hKn K hK hKJT3 hrawN
            · cases h6
  · intro h J hJ hJT4' ⟨⟨x, y⟩, ⟨hx, hy⟩, hall⟩
    have hJT4 : R.act J (T 4) < s := by have hr := testD2_rk bd; change R.act J (T (testD2 bd).rk) < s at hJT4'; rwa [hr] at hJT4'
    have hJT3_s : R.act J (T 3) < s :=
      Nat.lt_of_le_of_lt (R.act_mono J (hpre.entry_le_entry (by decide : 3 ≤ 4) (Nat.le_refl 4))
        (by have := hpre.2; omega)) hJT4
    have hJT0_s : R.act J (T 0) < s :=
      Nat.lt_of_le_of_lt (R.act_mono J (hpre.entry_le_entry (Nat.zero_le 4) (Nat.le_refl 4))
        (by have := hpre.2; omega)) hJT4
    have hJr_JT0 : (actSource J lam).r (readPrefixLen φ) < R.act J (T 0) :=
      R.act_strict_of_target_lt_sat J hrT (by omega) hJT0_s
    have hJlam := hlam.act hJ (Nat.lt_trans hJr_JT0 hJT0_s)
    have hRP_J := prop73_record_legal bd φ hJlam hJr_JT0 hJT0_s
    have hsl_Z : poolSlot (T 0) (mkRecord bd φ lam (T 0)) (R.act J (T 0)) J =
        mkRecord bd φ (actSource J lam) (R.act J (T 0)) :=
      hRP0.slot_eq (R.act J (T 0)) J hJ (Nat.le_refl _) hJT0_s
    have hcx : CellLt (poolCell x) (actCell R J lam.c) := by
      have h1 := hall (tripleCellLtFirst bd) (List.Mem.head _)
      dsimp [tripleCellLtFirst] at h1
      change CellLt (poolCell x) (poolCell (poolSlot (T 0) (mkRecord bd φ lam (T 0)) (R.act J (T 0)) J)) at h1
      rwa [hsl_Z, hRP_J.cell_eq] at h1
    have hcy : CellLt (poolCell y) (actCell R J lam.c) := by
      have h1 := hall (tripleCellLtSecond bd) (List.Mem.tail _ (List.Mem.head _))
      dsimp [tripleCellLtSecond] at h1
      change CellLt (poolCell y) (poolCell (poolSlot (T 0) (mkRecord bd φ lam (T 0)) (R.act J (T 0)) J)) at h1
      rwa [hsl_Z, hRP_J.cell_eq] at h1
    have hJT_pre3 : IsPrefix s 3 (actSeq R J T) := (hpre.take (by decide)).act R J hJT3_s
    apply h J hJ hJT4
    refine ⟨x, y, hx, hy, hcx, hcy, ?_, ?_, ?_, ?_⟩
    · intro H hH
      have hmem : ((H.wk (Z := LabelSlotSystem bd)).snd (P := LabelSlotSystem bd)) ∈
          (pairLowQualTests bd).map (PrefixTest.snd (P := LabelSlotSystem bd)) :=
        List.mem_map_of_mem (List.mem_append_left _ (List.mem_map_of_mem hH))
      exact hall _ (List.Mem.tail _ (List.Mem.tail _ (List.mem_append_left _ hmem)))
    · intro H hH
      have hmem : ((H.snd (P := LabelSlotSystem bd)).snd (P := LabelSlotSystem bd)) ∈
          (pairLowQualTests bd).map (PrefixTest.snd (P := LabelSlotSystem bd)) :=
        List.mem_map_of_mem (List.mem_append_right _ (List.mem_map_of_mem hH))
      exact hall _ (List.Mem.tail _ (List.Mem.tail _ (List.mem_append_left _ hmem)))
    · have hKp := hall (PrefixTest.reject (readPosTest bd))
        (List.Mem.tail _ (List.Mem.tail _ (List.mem_append_right _ (List.Mem.head _))))
      intro K hK hKJT3 hrawP
      have hKJT0_s : R.act K (R.act J (T 0)) < s :=
        Nat.lt_of_le_of_lt (R.act_mono K (hJT_pre3.entry_le_entry (Nat.zero_le 3) (Nat.le_refl 3))
          (by have := hJT_pre3.2; omega)) hKJT3
      have hKJT2_s : R.act K (R.act J (T 2)) < s :=
        Nat.lt_of_le_of_lt (R.act_mono K (hJT_pre3.entry_le_entry (by decide : 2 ≤ 3) (Nat.le_refl 3))
          (by have := hJT_pre3.2; omega)) hKJT3
      have hKJr : (actSource K (actSource J lam)).r (readPrefixLen φ) < R.act K (R.act J (T 0)) :=
        R.act_strict_of_target_lt_sat K hJr_JT0 (by omega) hKJT0_s
      have hKJlam := hJlam.act hK (Nat.lt_trans hKJr hKJT0_s)
      have hRP_KJ := prop73_record_legal bd φ hKJlam hKJr hKJT0_s
      obtain ⟨pc, Ac, hc_eq, _⟩ := hlam.c_pos
      have hJc_val : CellValid bd (R.act J (T 0)) (actCell R J lam.c) := by
        have := hRP_J.legal.cell_valid; rwa [hRP_J.cell_eq] at this
      have hcxK : CellLt (poolCell (poolSlot (R.act J (T 0)) x (R.act K (R.act J (T 0))) K))
          (actSource K (actSource J lam)).c := by
        rw [(hx.slot_legal hK (Nat.le_refl _) hKJT0_s).2]
        dsimp [actSource] at hJc_val ⊢; rw [hc_eq] at hcx hJc_val ⊢
        exact (cellLt_act_iff hx.cell_valid hJc_val hKJT0_s).mpr hcx
      have hcyK : CellLt (poolCell (poolSlot (R.act J (T 0)) y (R.act K (R.act J (T 0))) K))
          (actSource K (actSource J lam)).c := by
        rw [(hy.slot_legal hK (Nat.le_refl _) hKJT0_s).2]
        dsimp [actSource] at hJc_val ⊢; rw [hc_eq] at hcy hJc_val ⊢
        exact (cellLt_act_iff hy.cell_valid hJc_val hKJT0_s).mpr hcy
      have hp_K := (hRP_KJ.read_iff _ _ (actSeq R K (actSeq R J T)) rfl
        ((hJT_pre3.take (by decide)).act R K hKJT2_s)
        (hx.slot_legal hK (Nat.le_refl _) hKJT0_s).1
        (hy.slot_legal hK (Nat.le_refl _) hKJT0_s).1 hcxK hcyK).1.mpr hrawP
      apply hKp K hK hKJT3
      change poolReadPos
        (poolSlot (R.act J (T 0)) (poolSlot (T 0) (mkRecord bd φ lam (T 0)) (R.act J (T 0)) J)
          (R.act K (R.act J (T 0))) K) _ _ _
      rw [hsl_Z, hRP_J.slot_eq _ K hK (Nat.le_refl _) hKJT0_s]
      exact hp_K
    · have hKn := hall (PrefixTest.reject (readNegTest bd))
        (List.Mem.tail _ (List.Mem.tail _ (List.mem_append_right _ (List.Mem.tail _ (List.Mem.head _)))))
      intro K hK hKJT3 hrawN
      have hKJT0_s : R.act K (R.act J (T 0)) < s :=
        Nat.lt_of_le_of_lt (R.act_mono K (hJT_pre3.entry_le_entry (Nat.zero_le 3) (Nat.le_refl 3))
          (by have := hJT_pre3.2; omega)) hKJT3
      have hKJT2_s : R.act K (R.act J (T 2)) < s :=
        Nat.lt_of_le_of_lt (R.act_mono K (hJT_pre3.entry_le_entry (by decide : 2 ≤ 3) (Nat.le_refl 3))
          (by have := hJT_pre3.2; omega)) hKJT3
      have hKJr : (actSource K (actSource J lam)).r (readPrefixLen φ) < R.act K (R.act J (T 0)) :=
        R.act_strict_of_target_lt_sat K hJr_JT0 (by omega) hKJT0_s
      have hKJlam := hJlam.act hK (Nat.lt_trans hKJr hKJT0_s)
      have hRP_KJ := prop73_record_legal bd φ hKJlam hKJr hKJT0_s
      obtain ⟨pc, Ac, hc_eq, _⟩ := hlam.c_pos
      have hJc_val : CellValid bd (R.act J (T 0)) (actCell R J lam.c) := by
        have := hRP_J.legal.cell_valid; rwa [hRP_J.cell_eq] at this
      have hcxK : CellLt (poolCell (poolSlot (R.act J (T 0)) x (R.act K (R.act J (T 0))) K))
          (actSource K (actSource J lam)).c := by
        rw [(hx.slot_legal hK (Nat.le_refl _) hKJT0_s).2]
        dsimp [actSource] at hJc_val ⊢; rw [hc_eq] at hcx hJc_val ⊢
        exact (cellLt_act_iff hx.cell_valid hJc_val hKJT0_s).mpr hcx
      have hcyK : CellLt (poolCell (poolSlot (R.act J (T 0)) y (R.act K (R.act J (T 0))) K))
          (actSource K (actSource J lam)).c := by
        rw [(hy.slot_legal hK (Nat.le_refl _) hKJT0_s).2]
        dsimp [actSource] at hJc_val ⊢; rw [hc_eq] at hcy hJc_val ⊢
        exact (cellLt_act_iff hy.cell_valid hJc_val hKJT0_s).mpr hcy
      have hn_K := (hRP_KJ.read_iff _ _ (actSeq R K (actSeq R J T)) rfl
        ((hJT_pre3.take (by decide)).act R K hKJT2_s)
        (hx.slot_legal hK (Nat.le_refl _) hKJT0_s).1
        (hy.slot_legal hK (Nat.le_refl _) hKJT0_s).1 hcxK hcyK).2.mpr hrawN
      apply hKn K hK hKJT3
      change poolReadNeg
        (poolSlot (R.act J (T 0)) (poolSlot (T 0) (mkRecord bd φ lam (T 0)) (R.act J (T 0)) J)
          (R.act K (R.act J (T 0))) K) _ _ _
      rw [hsl_Z, hRP_J.slot_eq _ K hK (Nat.le_refl _) hKJT0_s]
      exact hn_K

/-- Source-carrying `ChainContext` for `Proposition 7.3` (`reading.tex` lines 171, 196–197):
    both `SourceValid` and `r(λ) < T_0` persist under extension and simultaneous action! -/
@[reducible] def recordSourceContext {s : Nat} {R : RowSystem s} (bd : BaseData R)
    {P : PreorderedParams bd} (φ : Formula (P.prod (LabelPairParams bd))) :
    PrefixTest.ChainContext (LabelSlotSystem bd) where
  Ok ch Z := ∃ lam : RecordSource P,
    SourceValid bd P (readPrefixLen φ) lam ∧
    lam.r (readPrefixLen φ) < ch.col 0 0 ∧
    Z = mkRecord bd φ lam (ch.col 0 0)
  take := by intro _ _ _ _ _ h; exact h
  act := fun {m} ch {Z L} hL hnsat _hZ ⟨lam, hlam, hr0, hZ_eq⟩ => by
    have h0_le : ch.col 0 0 ≤ ch.col m bd.H := by
      have h1 := ch.avail_zero.isCol.entry_le_entry (Nat.zero_le bd.H) (Nat.le_refl bd.H)
      have h2 := ch.time_le (Nat.zero_le m) (Nat.le_refl m)
      have h3 := (ch.avail_at (Nat.le_refl m)).isCol.entry_le_entry (Nat.zero_le bd.H) (Nat.le_refl bd.H)
      omega
    have hL0_s : R.act L (ch.col 0 0) < s :=
      Nat.lt_of_le_of_lt (R.act_mono L h0_le (by have := (ch.avail_at (Nat.le_refl m)).isCol.2; omega)) hnsat
    have h0_s : ch.col 0 0 < s := ch.avail_zero.isCol.entry_lt_sat (Nat.zero_le bd.H)
    have hLr_L0 : (actSource L lam).r (readPrefixLen φ) < R.act L (ch.col 0 0) :=
      R.act_strict_of_target_lt_sat L hr0 (by omega) hL0_s
    have hRP := prop73_record_legal bd φ hlam hr0 h0_s
    refine ⟨actSource L lam, hlam.act hL (Nat.lt_trans hLr_L0 hL0_s), hLr_L0, ?_⟩
    change poolSlot (ch.col 0 0) Z (R.act L (ch.col 0 0)) L = _
    rw [hZ_eq]
    exact hRP.slot_eq (R.act L (ch.col 0 0)) L hL (Nat.le_refl _) hL0_s

/-- **`Proposition 7.3` Part 2 (`record:legal`, `reading.tex` lines 171–172, 193–199)**:
    In a chain carrying source data (`recordSourceContext bd φ`), `E_c, L_0, D_2` give
    full qualification `G_Z` (`fullQualTests bd`) after at most **2 more edges**! -/
theorem prop73_qualify_in_two_edges {s : Nat} {R : RowSystem s} (bd : BaseData R)
    {P : PreorderedParams bd} (φ : Formula (P.prod (LabelPairParams bd))) :
    ∀ G ∈ fullQualTests bd,
      PrefixTest.FinConseq (recordSourceContext bd φ)
        [labelCellEligTest bd, testL0 bd, testD2 bd] G 2 := by
  have hH_E : (labelCellEligTest bd).rk ≤ bd.H := bd.hH
  have hH_L0 : (testL0 bd).rk ≤ bd.H := by rw [testL0_rk]; have := bd.hH; omega
  have hH_D1 : (testD1 bd).rk ≤ bd.H := by rw [testD1_rk]; have := bd.hH; omega
  have hH_D2 : (testD2 bd).rk ≤ bd.H := by rw [testD2_rk]; have := bd.hH; omega
  have hH_KD1 : (PrefixTest.reject (testD1 bd)).rk ≤ bd.H := by
    show 1 + (testD1 bd).rk ≤ bd.H; rw [testD1_rk]; have := bd.hH; omega
  have hH_KS1 : (PrefixTest.reject (bit1Test bd)).rk ≤ bd.H := by
    show 1 + 0 ≤ bd.H; have := bd.hH; omega
  have hKD1_1 : PrefixTest.FinConseq (recordSourceContext bd φ)
      [testL0 bd] (PrefixTest.reject (testD1 bd)) 1 := by
    apply PrefixTest.lemma53_compression_reject (recordSourceContext bd φ)
      [testL0 bd] (testD1 bd) 0
    · intro A hA; simp only [List.mem_singleton] at hA; subst hA; exact hH_L0
    · exact hH_KD1
    · intro ch0 Z hZ _ hL0 hD1
      exact PrefixTest.reject_close_immediate (testL0 bd)
        (ch0.avail_zero.isCol.take hH_D1) hZ hD1 (hL0 _ (List.Mem.head _))
  have hKS1_1 : PrefixTest.FinConseq (recordSourceContext bd φ)
      [PrefixTest.reject (testD1 bd), labelCellEligTest bd]
      (PrefixTest.reject (bit1Test bd)) 1 := by
    apply PrefixTest.lemma53_compression_reject (recordSourceContext bd φ)
      [PrefixTest.reject (testD1 bd), labelCellEligTest bd] (bit1Test bd) 0
    · intro A hA
      rcases List.mem_cons.mp hA with rfl | h1
      · exact hH_KD1
      · simp only [List.mem_singleton] at h1; subst h1; exact hH_E
    · exact hH_KS1
    · intro ch0 Z _hZ ⟨lam, hlam, hr0, hZ_eq⟩ h0 hS1_0
      have h0_s : ch0.col 0 0 < s := ch0.avail_zero.isCol.entry_lt_sat (Nat.zero_le bd.H)
      have hRP := prop73_record_legal bd φ hlam hr0 h0_s
      have hS1_raw : rawStoreBit φ true lam (ch0.col 0 0) := by
        change poolS1 Z = true at hS1_0
        rw [hZ_eq] at hS1_0
        exact hRP.s1_iff.mp hS1_0
      have helig : CellElig bd lam.c (ch0.col 0) := by
        have he := h0 (labelCellEligTest bd) (List.Mem.tail _ (List.Mem.head _))
        change CellElig bd (poolCell Z) (ch0.col 0) at he
        rwa [hZ_eq, hRP.cell_eq] at he
      have hKD1_Z := h0 (PrefixTest.reject (testD1 bd)) (List.Mem.head _)
      apply lemma72_extract_recover φ true hlam (ch0.avail_zero.isCol.take bd.hH) helig hr0 hS1_raw
      intro J hJ hJT5 hD1_J
      have hJT0_s : R.act J (ch0.col 0 0) < s :=
        Nat.lt_of_le_of_lt (R.act_mono J
          (ch0.avail_zero.isCol.entry_le_entry (Nat.zero_le 5) (by have := bd.hH; omega : 5 ≤ bd.H))
          (Nat.le_of_lt (ch0.avail_zero.isCol.entry_lt_sat (by have := bd.hH; omega)))) hJT5
      have hJT4_s : R.act J (ch0.col 0 4) < s :=
        Nat.lt_of_le_of_lt (R.act_mono J
          (ch0.avail_zero.isCol.entry_le_entry (by decide : 4 ≤ 5) (by have := bd.hH; omega : 5 ≤ bd.H))
          (Nat.le_of_lt (ch0.avail_zero.isCol.entry_lt_sat (by have := bd.hH; omega)))) hJT5
      have hJr_JT0 : (actSource J lam).r (readPrefixLen φ) < R.act J (ch0.col 0 0) :=
        R.act_strict_of_target_lt_sat J hr0 (by omega) hJT0_s
      have hJlam := hlam.act hJ (Nat.lt_trans hJr_JT0 hJT0_s)
      have hJT_pre4 : IsPrefix s 4 (actSeq R J (ch0.col 0)) :=
        (ch0.avail_zero.isCol.take (by have := bd.hH; omega : 4 ≤ bd.H)).act R J hJT4_s
      have hJT5' : R.act J (ch0.col 0 (1 + (testD1 bd).rk)) < s := by rwa [testD1_rk bd]
      apply hKD1_Z J hJ hJT5'
      change (testD1 bd).holds (poolSlot (ch0.col 0 0) Z (R.act J (ch0.col 0 0)) J) (actSeq R J (ch0.col 0))
      rw [hZ_eq, hRP.slot_eq _ J hJ (Nat.le_refl _) hJT0_s]
      exact (testD1_iff_rawD1 bd φ hJlam hJT_pre4 hJr_JT0).mpr hD1_J
  intro G hG ch Z hZ ⟨lam, hlam, hr0, hZ_eq⟩ hall
  let ch1 := ch.take (m' := 1) (by decide)
  let ch2 := ch.drop 1 1 (by decide)
  have h0_s : ch.col 0 0 < s := ch.avail_zero.isCol.entry_lt_sat (Nat.zero_le bd.H)
  have hav1 := ch.avail_at (by decide : 1 ≤ 2)
  have hav2 := ch.avail_at (Nat.le_refl 2)
  have hs1 := hav1.isCol.entry_lt_sat (Nat.zero_le bd.H)
  have hs2 := hav2.isCol.entry_lt_sat (Nat.zero_le bd.H)
  have h01 := ch.time_le (Nat.zero_le 1) (by decide : 1 ≤ 2)
  have h12 := ch.time_le (by decide : 1 ≤ 2) (Nat.le_refl 2)
  have hRP0 := prop73_record_legal bd φ hlam hr0 h0_s
  have hE0 := hall (labelCellEligTest bd) (List.Mem.head _)
  have hL0_0 := hall (testL0 bd) (List.Mem.tail _ (List.Mem.head _))
  have hD2_0 := hall (testD2 bd) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
  have hZ1_eq : (LabelSlotSystem bd).extParam (ch.col 0 0) Z (ch.col 1 0) =
      mkRecord bd φ lam (ch.col 1 0) := by
    change poolSlot (ch.col 0 0) Z (ch.col 1 0) R.id = _
    rw [hZ_eq, hRP0.slot_eq (ch.col 1 0) R.id (InAct.id bd)
      (by rw [R.act_id _ (by omega)]; exact h01) hs1, actSource_id hlam]
  rcases List.mem_cons.mp hG with rfl | h1
  · have hKD1_at1 := hKD1_1 ch1 Z hZ ⟨lam, hlam, hr0, hZ_eq⟩
      (fun A hA => by simp only [List.mem_singleton] at hA; subst hA; exact hL0_0)
    have hE_at1 := PrefixTest.pass_chain (labelCellEligTest bd) ch1 hH_E hZ hE0
    have hKS1_raw := hKS1_1 ch2
      ((LabelSlotSystem bd).extParam (ch.col 0 0) Z (ch.col 1 0))
      ((LabelSlotSystem bd).extParam_valid hZ h01 hs1)
      ⟨lam, hlam, Nat.lt_of_lt_of_le hr0 h01, hZ1_eq⟩
      (fun A hA => by
        rcases List.mem_cons.mp hA with rfl | hr
        · exact hKD1_at1
        · simp only [List.mem_singleton] at hr; subst hr; exact hE_at1)
    change (PrefixTest.reject (bit1Test bd)).holds
      ((LabelSlotSystem bd).extParam (ch.col 1 0)
        ((LabelSlotSystem bd).extParam (ch.col 0 0) Z (ch.col 1 0)) (ch.col (1 + 1) 0))
      (ch.col (1 + 1)) at hKS1_raw
    rwa [(LabelSlotSystem bd).extParam_trans hZ h01 h12 hs2] at hKS1_raw
  · rcases List.mem_cons.mp h1 with rfl | h2
    · have helig0 : CellElig bd lam.c (ch.col 0) := by
        change CellElig bd (poolCell Z) (ch.col 0) at hE0
        rwa [hZ_eq, hRP0.cell_eq] at hE0
      have hD2_raw : rawD2 φ lam (ch.col 0) := by
        rw [hZ_eq] at hD2_0
        exact (testD2_iff_rawD2 bd φ hlam
          (ch.avail_zero.isCol.take (by have := bd.hH; omega : 4 ≤ bd.H)) hr0).mp hD2_0
      have hT5_lt_1 : ch.col 0 5 < ch.col 1 0 := by
        have h5H := ch.avail_zero.isCol.entry_le_entry (by have := bd.hH; omega : 5 ≤ bd.H) (Nat.le_refl bd.H)
        have hgap : ch.col 0 bd.H < ch.col 1 0 := (ch.step 0 (by decide)).2.2.1; omega
      have hS2_raw1 := lemma72_extract_store φ false hlam helig0 hr0 hD2_raw hT5_lt_1
      have hRP1 := prop73_record_legal bd φ hlam (Nat.lt_of_lt_of_le hr0 h01) hs1
      have hS2_at1 : (bit2Test bd).holds ((LabelSlotSystem bd).extParam (ch.col 0 0) Z (ch.col 1 0)) (ch.col 1) := by
        rw [hZ1_eq]; exact hRP1.s2_iff.mpr hS2_raw1
      have hS2_at2 := PrefixTest.pass_chain (bit2Test bd) ch2 (by show 0 ≤ bd.H; omega)
        ((LabelSlotSystem bd).extParam_valid hZ h01 hs1) hS2_at1
      change (bit2Test bd).holds
        ((LabelSlotSystem bd).extParam (ch.col 1 0)
          ((LabelSlotSystem bd).extParam (ch.col 0 0) Z (ch.col 1 0)) (ch.col (1 + 1) 0))
        (ch.col (1 + 1)) at hS2_at2
      rwa [(LabelSlotSystem bd).extParam_trans hZ h01 h12 hs2] at hS2_at2
    · rcases List.mem_cons.mp h2 with rfl | h3
      · exact PrefixTest.pass_chain (labelCellEligTest bd) ch hH_E hZ hE0
      · cases h3

/-! ### §7.3 Comparison on a Synchronized Chain, `(7.4)` Closures, and `(7.5)` 7-Column Zigzag -/

/-- Sign-indexed guarded sign `B^ε` (`isPos = true` is `B^+`, `isPos = false` is `B^-`). -/
local macro "zomega" : tactic => `(tactic| (dsimp +zetaDelta -failIfUnchanged only [actSeq] at *; omega))

def guardedSign {s : Nat} {R : RowSystem s} {bd : BaseData R}
    {P : PreorderedParams bd} (φ : Formula (P.prod (LabelPairParams bd))) (isPos : Bool) :
    PrefixTest (P.sys.prod (LabelPairSys bd)) :=
  if isPos then guardedPos φ else guardedNeg φ

/-- Sign-indexed reading test `R^ε` (`isPos = true` is `R^+`, `isPos = false` is `R^-`). -/
def readSignTest {s : Nat} {R : RowSystem s} (bd : BaseData R) (isPos : Bool) :
    PrefixTest (LabelTriple bd) :=
  if isPos then readPosTest bd else readNegTest bd

@[simp] theorem readSignTest_rk {s : Nat} {R : RowSystem s} (bd : BaseData R) (isPos : Bool) :
    (readSignTest bd isPos).rk = 2 := by
  cases isPos <;> rfl

theorem guardedSign_rk_le {s : Nat} {R : RowSystem s} {bd : BaseData R}
    {P : PreorderedParams bd} (φ : Formula (P.prod (LabelPairParams bd))) (isPos : Bool) :
    2 + (guardedSign φ isPos).rk ≤ readPrefixLen φ := by
  have hb := readPrefixLen_bounds φ
  cases isPos <;> dsimp [guardedSign] <;> zomega

theorem guardedSign_mono {s : Nat} {R : RowSystem s} {bd : BaseData R}
    {P : PreorderedParams bd} (φ : Formula (P.prod (LabelPairParams bd))) (isPos : Bool) :
    IsParamMono (P := P.prod (LabelPairParams bd)) (guardedSign φ isPos) := by
  have hm := guarded_signs_mono φ
  cases isPos
  · change IsParamMono (P := P.prod (LabelPairParams bd)) (guardedNeg φ); exact hm.2
  · change IsParamMono (P := P.prod (LabelPairParams bd)) (guardedPos φ); exact hm.1

theorem Complementary.symm {s : Nat} {R : RowSystem s} {bd : BaseData R}
    {P : SlotSystem bd} {Γ : List (PrefixTest P)} {A B : PrefixTest P} {m : Nat}
    (h : Complementary Γ A B m) : Complementary Γ B A m := by
  refine ⟨?_, ?_⟩
  · intro ch p hp _ h0
    apply h.1 ch p hp trivial
    intro G hG
    rcases List.mem_cons.mp hG with hGA | h1
    · rw [hGA]; exact h0 A (List.Mem.tail _ (List.Mem.head _))
    · rcases List.mem_cons.mp h1 with hGB | h2
      · rw [hGB]; exact h0 B (List.Mem.head _)
      · exact h0 G (List.Mem.tail _ (List.Mem.tail _ h2))
  · intro ch p hp _ h0
    apply h.2 ch p hp trivial
    intro G hG
    rcases List.mem_cons.mp hG with hGA | h1
    · rw [hGA]; exact h0 (PrefixTest.reject A) (List.Mem.tail _ (List.Mem.head _))
    · rcases List.mem_cons.mp h1 with hGB | h2
      · rw [hGB]; exact h0 (PrefixTest.reject B) (List.Mem.head _)
      · exact h0 G (List.Mem.tail _ (List.Mem.tail _ h2))

theorem guardedSign_complementary {s : Nat} {R : RowSystem s} {bd : BaseData R}
    {P : PreorderedParams bd} (φ : Formula (P.prod (LabelPairParams bd)))
    (hbH : readPrefixLen φ ≤ bd.H) (isPos : Bool) :
    Complementary (guardedLowPremises P)
      (guardedSign φ isPos) (guardedSign φ (!isPos)) (guardBound φ) := by
  have hb := readPrefixLen_bounds φ
  have hc := guarded_complementary φ (by zomega) (by zomega)
  cases isPos
  · exact hc.symm
  · exact hc

/-- Inside `InReadRange lam x y`, `(readSignTest bd isPos).holds` on `Z(λ, T_0)` is equivalent
    to existence of a `readCommandWitness` for `guardedSign φ isPos`. -/
theorem readSign_iff_witness {s : Nat} {R : RowSystem s} (bd : BaseData R)
    {P : PreorderedParams bd} (φ : Formula (P.prod (LabelPairParams bd))) (isPos : Bool)
    {lam : RecordSource P} (hlam : SourceValid bd P (readPrefixLen φ) lam)
    {T : Nat → Nat} (hpre : IsPrefix s 2 T) (hrT : lam.r (readPrefixLen φ) < T 0)
    {x y : Label s R} (hx : IsLegalLabel bd (T 0) x) (hy : IsLegalLabel bd (T 0) y)
    (hrange : InReadRange lam x y) :
    (readSignTest bd isPos).holds (mkRecord bd φ lam (T 0), (x, y)) T ↔
      ∃ W : R.M, readCommandWitness (readPrefixLen φ) (guardedSign φ isPos) lam (T 0) x y T W := by
  have hT0_s : T 0 < s := hpre.entry_lt_sat (Nat.zero_le 2)
  have ⟨hcx, hcy⟩ := hrange.both_lt_c hlam hrT hT0_s hx
  have hRP := prop73_record_legal bd φ hlam hrT hT0_s
  have ⟨hp, hn⟩ := hRP.read_iff x y T rfl hpre hx hy hcx hcy
  cases isPos
  · dsimp [readSignTest, guardedSign, readNegTest]
    exact ⟨fun h => (hn.mp h) hrange, fun h => hn.mpr (fun _ => h)⟩
  · dsimp [readSignTest, guardedSign, readPosTest]
    exact ⟨fun h => (hp.mp h).2, fun h => hp.mpr ⟨hrange, h⟩⟩

/-- Prefix-level edge passage (`reading.tex` lines 303–311):
    Any `PrefixTest` `A` of rank `A.rk ≤ b` passes along a prefix edge `Edge R b S T`
    whenever `bd.B bd.H < S 0` (without needing full height `bd.H` or `Avail bd S`). -/
theorem pass_prefix_edge {s : Nat} {R : RowSystem s} {bd : BaseData R}
    {P : SlotSystem bd} (A : PrefixTest P) {b : Nat}
    {S T : Nat → Nat} (hBS : bd.B bd.H < S 0) (hST : Edge R b S T)
    (hrk : A.rk ≤ b) {p : P.Carrier} (hp : P.ValidAt (S 0) p)
    (hholds : A.holds p S) :
    A.holds (P.extParam (S 0) p (T 0)) T := by
  rcases hST with ⟨hScol, hTcol, hgap, hwit⟩
  have hS0_le_Sb : S 0 ≤ S b := hScol.entry_le_entry (Nat.zero_le b) (Nat.le_refl b)
  have hS0_le_T0 : S 0 ≤ T 0 := by zomega
  have hBT : bd.B bd.H < T 0 := by zomega
  have hT0_s : T 0 < s := hTcol.entry_lt_sat (Nat.zero_le b)
  by_cases hr0 : A.rk = 0
  · have hup := A.up_zero hr0 hBS hS0_le_T0 hT0_s hp hholds
    refine A.ext_eq ?_ hup
    intro i hi
    have hi0 : i = 0 := by zomega
    subst hi0
    simp [setAt]
  · have hrpos : 0 < A.rk := by zomega
    obtain ⟨Q, hfixQ, hmatchQ, hcapQ⟩ := hwit A.rk (by zomega) hrk
    have hQin : InAct bd Q := R.fix_mono (by zomega) hfixQ
    have hQS0 : R.act Q (S 0) = T 0 := hmatchQ 0 hrpos
    have hSr_lt_T0 : S A.rk < T 0 := by
      have := hScol.entry_le_entry hrk (Nat.le_refl b); zomega
    have hTr_s : T A.rk < s := hTcol.entry_lt_sat hrk
    have hQSr_lt_Tr : R.act Q (S A.rk) < T A.rk := by
      have hT0_le_Tr1 : T 0 ≤ T (A.rk - 1) :=
        hTcol.entry_le_entry (Nat.zero_le _) (by zomega)
      have hm := R.act_mono Q hT0_le_Tr1
        (by have := hTcol.entry_lt_sat (i := A.rk - 1) (by zomega); zomega)
      have hQT0_le : R.act Q (T 0) ≤ T A.rk := by zomega
      have hst := R.act_strict_of_target_lt_sat Q hSr_lt_T0 (by zomega) (by zomega)
      zomega
    have hcov := A.cov hBS (hScol.take hrk) hp hQin (by zomega) hholds
    have hp_ext : P.actParam (S 0) p Q = P.extParam (S 0) p (T 0) := by
      rw [P.actParam_fix_eq_ext hp hQin hfixQ (by rw [hQS0]; exact hT0_s), hQS0]
    rw [hp_ext] at hcov
    have h0ne : (0 : Nat) ≠ A.rk := by zomega
    have hcov' : A.holds (P.extParam (S 0) p (T 0)) (setAt T A.rk (R.act Q (S A.rk))) := by
      refine A.ext_eq ?_ hcov
      intro i hi
      rcases Nat.eq_or_lt_of_le hi with rfl | hlt
      · simp [actSeq, setAt]
      · have hine : i ≠ A.rk := by zomega
        simp [actSeq, setAt, hine, hmatchQ i hlt]
    have hTQS_pre : IsPrefix s A.rk (setAt T A.rk (R.act Q (S A.rk))) := by
      refine ⟨?_, by simp [setAt]; zomega⟩
      intro i hi
      by_cases hi1 : i + 1 = A.rk
      · have hine : i ≠ A.rk := by zomega
        simp only [setAt, hine, hi1, ↓reduceIte]
        have hSi_lt_Sr : S i < S A.rk := hScol.entry_lt_entry (by zomega) hrk
        rw [← hmatchQ i (by zomega)]
        exact R.act_strict_of_target_lt_sat Q hSi_lt_Sr (by zomega) (by zomega)
      · have hine1 : i ≠ A.rk := by zomega
        simp only [setAt, hine1, hi1, ↓reduceIte]
        exact hTcol.1 i (by zomega)
    have hTQS0 : setAt T A.rk (R.act Q (S A.rk)) 0 = T 0 := by simp [setAt, h0ne]
    have hp_T0 : P.ValidAt (T 0) (P.extParam (S 0) p (T 0)) :=
      P.extParam_valid hp hS0_le_T0 hT0_s
    have hup := A.up_pos hrpos
      (by rw [hTQS0]; exact hBT)
      hTQS_pre
      (by simp [setAt]; zomega)
      hTr_s
      (by rw [hTQS0]; exact hp_T0)
      hcov'
    refine A.ext_eq ?_ hup
    intro i hi
    rcases Nat.eq_or_lt_of_le hi with rfl | hlt
    · simp [setAt]
    · have hine : i ≠ A.rk := by zomega
      simp [setAt, hine]

/-- Helper passing low qualification `H ∈ lowQualTests bd` from `(S 0, S)` to `(T 0, T)`
    via a row `K ∈ Act` fixing `S 0`, sending `S 0 ↦ T 0`, and sending `S 1 ≤ T 1 < s`
    (`reading.tex` lines 336–348: used for both `Q ⊳ Q` and `Q ⊳ D_1`). -/
theorem pass_lowQual_via_row {s : Nat} {R : RowSystem s} {bd : BaseData R}
    {S T : Nat → Nat} (hBS : bd.B bd.H < S 0)
    (hS : IsPrefix s 1 S) (hT : IsPrefix s 1 T)
    {X : Label s R} (hX : IsLegalLabel bd (S 0) X)
    {K : R.M} (hK : InAct bd K) (hfixK : R.Fix K (S 0))
    (hK0 : R.act K (S 0) = T 0) (hK1 : R.act K (S 1) ≤ T 1)
    (hlow : ∀ H ∈ lowQualTests bd, H.holds X S) :
    ∀ H ∈ lowQualTests bd, H.holds (poolSlot (S 0) X (T 0) R.id) T := by
  have hS0_le_T0 : S 0 ≤ T 0 := by
    have := R.act_infl K (S 0) (Nat.le_of_lt (hS.entry_lt_sat (Nat.zero_le 1))); zomega
  have hBT : bd.B bd.H < T 0 := by zomega
  have hT0_s : T 0 < s := hT.entry_lt_sat (Nat.zero_le 1)
  have hT1_s : T 1 < s := hT.2
  have hKS1_s : R.act K (S 1) < s := by zomega
  have hKS_pre : IsPrefix s 1 (actSeq R K S) := hS.act R K hKS1_s
  have hslot_eq : poolSlot (S 0) X (R.act K (S 0)) K = poolSlot (S 0) X (T 0) R.id := by
    rw [hX.slot_fix hK hfixK (Nat.le_refl _) (by rw [hK0]; exact hT0_s), hK0]
  intro H hH
  rcases List.mem_cons.mp hH with rfl | hrest
  · -- `H = K S_1` (rank 1):
    have h0 := hlow (PrefixTest.reject (bit1Test bd)) (List.Mem.head _)
    have hcov := (PrefixTest.reject (bit1Test bd)).cov hBS hS hX hK hKS1_s h0
    change (PrefixTest.reject (bit1Test bd)).holds
      (poolSlot (S 0) X (R.act K (S 0)) K) (actSeq R K S) at hcov
    rw [hslot_eq] at hcov
    have hXT : IsLegalLabel bd (T 0) (poolSlot (S 0) X (T 0) R.id) :=
      (LabelSlotSystem bd).extParam_valid hX hS0_le_T0 hT0_s
    have hup := (PrefixTest.reject (bit1Test bd)).up_pos (by decide : 0 < 1)
      (by dsimp [actSeq]; rw [hK0]; exact hBT)
      hKS_pre hK1 hT1_s
      (by dsimp [actSeq]; rw [hK0]; exact hXT)
      hcov
    have hrk1 : (PrefixTest.reject (bit1Test bd)).rk = 1 := rfl
    refine (PrefixTest.reject (bit1Test bd)).ext_eq ?_ hup
    intro i hi
    rw [hrk1] at hi ⊢
    rcases (by zomega : i = 0 ∨ i = 1) with rfl | rfl
    · dsimp [setAt, actSeq]; exact hK0
    · simp [setAt]
  · simp only [List.mem_singleton] at hrest
    subst hrest
    -- `H = S_2` (rank 0):
    have h0 := hlow (bit2Test bd) (List.Mem.tail _ (List.Mem.head _))
    have hup := (bit2Test bd).up_zero rfl hBS hS0_le_T0 hT0_s hX h0
    have hrk0 : (bit2Test bd).rk = 0 := rfl
    exact (bit2Test bd).ext_eq (fun i hi => by
      rw [hrk0] at hi
      have hi0 : i = 0 := by zomega
      subst hi0; simp [setAt]) hup

/-- `actSource L` commutes with `mkSource` whenever `O_col` is unsaturated up to `b`. -/
theorem actSource_mkSource {s : Nat} {R : RowSystem s} {bd : BaseData R}
    (P : PreorderedParams bd) (b : Nat)
    (O_col : Nat → Nat) (P_row : R.M) (p_param : P.sys.Carrier) (d c : RawCell)
    (L : R.M) :
    actSource L (mkSource P b O_col P_row p_param d c) =
      mkSource P b (actSeq R L O_col) (R.bat L P_row)
        (P.sys.actParam (O_col 0) p_param L) (actCell R L d) (actCell R L c) := by
  have hO : actSeq R L (clampPrefix s b O_col) = clampPrefix s b (actSeq R L O_col) := by
    funext i
    dsimp [actSeq, clampPrefix]
    by_cases hi : i ≤ b
    · simp [hi]
    · simp [hi, R.act_sat]
  have hPO : actSeq R L (clampPrefix s b (actSeq R P_row O_col)) =
      clampPrefix s b (actSeq R (R.bat L P_row) (actSeq R L O_col)) := by
    funext i
    dsimp [actSeq, clampPrefix]
    by_cases hi : i ≤ b
    · simp only [hi, ↓reduceIte]
      by_cases hOi_s : O_col i ≤ s
      · exact (R.act_bat_act L P_row hOi_s).symm
      · have h1 := R.act_ge_sat P_row (O_col i) (Nat.le_of_lt (Nat.lt_of_not_ge hOi_s))
        have h2 := R.act_ge_sat L (O_col i) (Nat.le_of_lt (Nat.lt_of_not_ge hOi_s))
        rw [h1, h2, R.act_sat, R.act_sat]
    · simp [hi, R.act_sat]
  have hO0 : clampPrefix s b O_col 0 = O_col 0 := by simp [clampPrefix]
  dsimp [actSource, mkSource]
  rw [hO, hPO, hO0]

/-- Synchronized chain with shift row `P_row`: `T^{k+1} = P_row T^k` (`trials.tex` Def. 5.2). -/
def IsSyncChain {s : Nat} {R : RowSystem s} {bd : BaseData R} {m : Nat}
    (P_row : R.M) (ch : AvailChain bd m) : Prop :=
  ∀ k, k < m → ch.col (k + 1) = actSeq R P_row (ch.col k)

theorem IsSyncChain.take {s : Nat} {R : RowSystem s} {bd : BaseData R} {m m' : Nat}
    {P_row : R.M} {ch : AvailChain bd m} (h : IsSyncChain P_row ch) (hm : m' ≤ m) :
    IsSyncChain P_row (ch.take hm) :=
  fun k hk => h k (Nat.lt_of_lt_of_le hk hm)

theorem IsSyncChain.drop {s : Nat} {R : RowSystem s} {bd : BaseData R} {m : Nat}
    {P_row : R.M} {ch : AvailChain bd m} (h : IsSyncChain P_row ch)
    (d m' : Nat) (hdm : d + m' ≤ m) :
    IsSyncChain P_row (ch.drop d m' hdm) := by
  intro k hk
  show ch.col (d + (k + 1)) = actSeq R P_row (ch.col (d + k))
  have heq : d + (k + 1) = (d + k) + 1 := by zomega
  rw [heq]
  exact h (d + k) (by zomega)

theorem IsSyncChain.act {s : Nat} {R : RowSystem s} {bd : BaseData R} {m : Nat}
    {P_row : R.M} {ch : AvailChain bd m} (h : IsSyncChain P_row ch)
    {L : R.M} (hL : InAct bd L) (hnsat : R.act L (ch.col m bd.H) < s) :
    IsSyncChain (R.bat L P_row) (ch.act hL hnsat) := by
  intro k hk
  funext i
  change R.act L (ch.col (k + 1) i) = R.act (R.bat L P_row) (R.act L (ch.col k i))
  rw [h k hk]
  dsimp [actSeq]
  by_cases hle : ch.col k i ≤ s
  · exact (R.act_bat_act L P_row hle).symm
  · have h1 := R.act_ge_sat P_row (ch.col k i) (Nat.le_of_lt (Nat.lt_of_not_ge hle))
    have h2 := R.act_ge_sat L (ch.col k i) (Nat.le_of_lt (Nat.lt_of_not_ge hle))
    rw [h1, h2, R.act_sat, R.act_sat]

/-- 5-component parameter system `(p_T, (Z_T, (x_T, (x', y_T))))` at column `T`
    for the two closures `(7.4)` (`reading.tex` lines 224–234). -/
abbrev TrialTupleSys {s : Nat} {R : RowSystem s} (bd : BaseData R) (P : SlotSystem bd) :
    SlotSystem bd :=
  P.prod ((LabelSlotSystem bd).prod
    ((LabelSlotSystem bd).prod ((LabelSlotSystem bd).prod (LabelSlotSystem bd))))

def liftTrialGuarded {s : Nat} {R : RowSystem s} {bd : BaseData R} {P : SlotSystem bd}
    (A : PrefixTest (P.prod (LabelPairSys bd))) : PrefixTest (TrialTupleSys bd P) :=
  A.contramap (fun q => (q.1, (q.2.2.2.1, q.2.2.2.2)))
    (fun h => ⟨h.1, h.2.2.2.1, h.2.2.2.2⟩) (fun _ _ _ _ => rfl)

def liftTrialRead {s : Nat} {R : RowSystem s} {bd : BaseData R} {P : SlotSystem bd}
    (A : PrefixTest (LabelTriple bd)) : PrefixTest (TrialTupleSys bd P) :=
  A.contramap (fun q => (q.2.1, (q.2.2.1, q.2.2.2.2)))
    (fun h => ⟨h.2.1, h.2.2.1, h.2.2.2.2⟩) (fun _ _ _ _ => rfl)

def liftTrialParam {s : Nat} {R : RowSystem s} {bd : BaseData R} {P : SlotSystem bd}
    (A : PrefixTest P) : PrefixTest (TrialTupleSys bd P) :=
  A.contramap (fun q => q.1) (fun h => h.1) (fun _ _ _ _ => rfl)

def liftTrialXT {s : Nat} {R : RowSystem s} {bd : BaseData R} {P : SlotSystem bd}
    (A : PrefixTest (LabelSlotSystem bd)) : PrefixTest (TrialTupleSys bd P) :=
  A.contramap (fun q => q.2.2.1) (fun h => h.2.2.1) (fun _ _ _ _ => rfl)

def liftTrialXPrime {s : Nat} {R : RowSystem s} {bd : BaseData R} {P : SlotSystem bd}
    (A : PrefixTest (LabelSlotSystem bd)) : PrefixTest (TrialTupleSys bd P) :=
  A.contramap (fun q => q.2.2.2.1) (fun h => h.2.2.2.1) (fun _ _ _ _ => rfl)

def liftTrialYT {s : Nat} {R : RowSystem s} {bd : BaseData R} {P : SlotSystem bd}
    (A : PrefixTest (LabelSlotSystem bd)) : PrefixTest (TrialTupleSys bd P) :=
  A.contramap (fun q => q.2.2.2.2) (fun h => h.2.2.2.2) (fun _ _ _ _ => rfl)

/-- Low-qualification premise list at `T` for `(p_T, Z_T, x_T, x', y_T)`:
    `P.qual` on `p_T`, plus `lowQualTests` on `x_T`, `x'`, and `y_T`. -/
def trialLowPremises {s : Nat} {R : RowSystem s} (bd : BaseData R) (P : PreorderedParams bd) :
    List (PrefixTest (TrialTupleSys bd P.sys)) :=
  P.qual.map liftTrialParam ++
    ((lowQualTests bd).map liftTrialXT ++
     (lowQualTests bd).map liftTrialXPrime ++
     (lowQualTests bd).map liftTrialYT)

theorem trialLowPremises_rk {s : Nat} {R : RowSystem s} (bd : BaseData R)
    (P : PreorderedParams bd) :
    ∀ G ∈ trialLowPremises bd P, G.rk ≤ bd.H := by
  intro G hG
  rcases List.mem_append.mp hG with hP | hrest
  · rcases List.mem_map.mp hP with ⟨Q, hQ, rfl⟩
    exact Nat.le_trans (P.qual_rk Q hQ) bd.hH
  · rcases List.mem_append.mp hrest with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2 <;>
      · rcases List.mem_map.mp ‹_› with ⟨H, hH, rfl⟩
        have := PrefixTest.mem_rk_le_maxRank hH
        rw [maxRank_lowQual] at this
        change H.rk ≤ bd.H; have := bd.hH; zomega
    · rcases List.mem_map.mp h3 with ⟨H, hH, rfl⟩
      have := PrefixTest.mem_rk_le_maxRank hH
      rw [maxRank_lowQual] at this
      change H.rk ≤ bd.H; have := bd.hH; zomega

/-- Past-carrying `ChainContext` at `T = ch.col 0` (`reading.tex` lines 232–240):
    carries full-height columns `O_col → PO_col → U_col → T` (`PO_col = P_row O_col`,
    `T_0 = P_row U_0`), `lam = mkSource P b O_col P_row p_param d c`, and inputs `x_U, y_U`
    at `U_col 0` inside `InReadRange lam x_U y_U` with `x' = P_row x_U`. -/
structure PastTrialWitness {s : Nat} {R : RowSystem s} (bd : BaseData R)
    {P : PreorderedParams bd} (φ : Formula (P.prod (LabelPairParams bd)))
    (T : Nat → Nat) (q : (TrialTupleSys bd P.sys).Carrier) : Prop where
  exists_past :
    ∃ (O_col U_col : Nat → Nat) (P_row : R.M) (p_param : P.sys.Carrier)
      (d c : RawCell) (x_U y_U : Label s R),
      let b := readPrefixLen φ
      let PO_col := actSeq R P_row O_col
      let lam := mkSource P b O_col P_row p_param d c
      b ≤ bd.H ∧
      bd.B bd.H < O_col 0 ∧
      InAct bd P_row ∧
      Edge R bd.H O_col PO_col ∧
      Edge R bd.H PO_col U_col ∧
      Edge R bd.H U_col T ∧
      R.act P_row (U_col 0) = T 0 ∧
      P.sys.ValidAt (O_col 0) p_param ∧
      CellValid bd (O_col 0) d ∧
      CellValid bd (O_col 0) c ∧
      CellLt d c ∧
      CellLt (actCell R P_row d) c ∧
      IsLegalLabel bd (U_col 0) x_U ∧
      IsLegalLabel bd (U_col 0) y_U ∧
      InReadRange lam x_U y_U ∧
      q.1 = P.sys.extParam (O_col 0) p_param (T 0) ∧
      q.2.1 = mkRecord bd φ lam (T 0) ∧
      q.2.2.1 = poolSlot (U_col 0) x_U (T 0) R.id ∧
      q.2.2.2.1 = poolSlot (U_col 0) x_U (T 0) P_row ∧
      q.2.2.2.2 = poolSlot (U_col 0) y_U (T 0) R.id

@[reducible] def pastTrialContext {s : Nat} {R : RowSystem s} (bd : BaseData R)
    {P : PreorderedParams bd} (φ : Formula (P.prod (LabelPairParams bd))) :
    PrefixTest.ChainContext (TrialTupleSys bd P.sys) where
  Ok ch q := PastTrialWitness bd φ (ch.col 0) q
  take := by intro _ _ _ _ _ h; exact h
  act := fun {m} ch {q L} hL hnsat _hq ⟨⟨O_col, U_col, P_row, p_param, d, c, x_U, y_U,
      hbH, hBO, hP, hO_PO, hPO_U, hU_T, hPU0, hp_val, hd_val, hc_val, hdc, hPdc,
      hx_U, hy_U, hrange, hq1, hq2, hq3, hq4, hq5⟩⟩ => by
    let b := readPrefixLen φ
    let PO_col := actSeq R P_row O_col
    let lam := mkSource P b O_col P_row p_param d c
    have hT0H_le : ch.col 0 bd.H ≤ ch.col m bd.H := by
      rcases Nat.eq_zero_or_pos m with rfl | hpos
      · exact Nat.le_refl _
      · have he := ch.edge_between hpos (Nat.le_refl m)
        have h1 := he.2.2.1
        have h2 := he.2.1.entry_le_entry (Nat.zero_le bd.H) (Nat.le_refl bd.H)
        zomega
    have hTm_s : ch.col m bd.H < s := (ch.avail_at (Nat.le_refl m)).isCol.2
    have hLT_H : R.act L (ch.col 0 bd.H) < s :=
      Nat.lt_of_le_of_lt (R.act_mono L hT0H_le (by zomega)) hnsat
    have hUH_lt_TH : U_col bd.H < ch.col 0 bd.H :=
      Nat.lt_of_lt_of_le hU_T.2.2.1 (hU_T.2.1.entry_le_entry (Nat.zero_le bd.H) (Nat.le_refl bd.H))
    have hLU_H : R.act L (U_col bd.H) < s :=
      Nat.lt_of_le_of_lt (R.act_mono L (Nat.le_of_lt hUH_lt_TH) (by zomega)) hLT_H
    have hPOH_lt_UH : PO_col bd.H < U_col bd.H :=
      Nat.lt_of_lt_of_le hPO_U.2.2.1 (hPO_U.2.1.entry_le_entry (Nat.zero_le bd.H) (Nat.le_refl bd.H))
    have hLPO_H : R.act L (PO_col bd.H) < s :=
      Nat.lt_of_le_of_lt (R.act_mono L (Nat.le_of_lt hPOH_lt_UH) (by zomega)) hLU_H
    have hOH_lt_POH : O_col bd.H < PO_col bd.H :=
      Nat.lt_of_lt_of_le hO_PO.2.2.1 (hO_PO.2.1.entry_le_entry (Nat.zero_le bd.H) (Nat.le_refl bd.H))
    have hLO_H : R.act L (O_col bd.H) < s :=
      Nat.lt_of_le_of_lt (R.act_mono L (Nat.le_of_lt hOH_lt_POH) (by zomega)) hLPO_H
    have hLO0_s : R.act L (O_col 0) < s :=
      Nat.lt_of_le_of_lt (R.act_mono L (hO_PO.1.entry_le_entry (Nat.zero_le bd.H) (Nat.le_refl bd.H))
        (by zomega)) hLO_H
    have hLPO0_s : R.act L (PO_col 0) < s :=
      Nat.lt_of_le_of_lt (R.act_mono L (hO_PO.2.1.entry_le_entry (Nat.zero_le bd.H) (Nat.le_refl bd.H))
        (by zomega)) hLPO_H
    have hLU0_s : R.act L (U_col 0) < s :=
      Nat.lt_of_le_of_lt (R.act_mono L (hPO_U.2.1.entry_le_entry (Nat.zero_le bd.H) (Nat.le_refl bd.H))
        (by zomega)) hLU_H
    have hLT0_s : R.act L (ch.col 0 0) < s :=
      Nat.lt_of_le_of_lt (R.act_mono L (hU_T.2.1.entry_le_entry (Nat.zero_le bd.H) (Nat.le_refl bd.H))
        (by zomega)) hLT_H
    have hO0_s : O_col 0 < s := hO_PO.1.entry_lt_sat (Nat.zero_le bd.H)
    have hU0_s : U_col 0 < s := hPO_U.2.1.entry_lt_sat (Nat.zero_le bd.H)
    have hT0_s : ch.col 0 0 < s := hU_T.2.1.entry_lt_sat (Nat.zero_le bd.H)
    have hO0_lt_T0 : O_col 0 < ch.col 0 0 := by
      have h1 := hO_PO.1.entry_le_entry (Nat.zero_le bd.H) (Nat.le_refl bd.H)
      have h2 := hO_PO.2.2.1
      have h3 := hO_PO.2.1.entry_le_entry (Nat.zero_le bd.H) (Nat.le_refl bd.H)
      have h4 := hPO_U.2.2.1
      have h5 := hPO_U.2.1.entry_le_entry (Nat.zero_le bd.H) (Nat.le_refl bd.H)
      have h6 := hU_T.2.2.1
      zomega
    have hO0_lt_U0 : O_col 0 < U_col 0 := by
      have h1 := hO_PO.1.entry_le_entry (Nat.zero_le bd.H) (Nat.le_refl bd.H)
      have h2 := hO_PO.2.2.1
      have h3 := hO_PO.2.1.entry_le_entry (Nat.zero_le bd.H) (Nat.le_refl bd.H)
      have h4 := hPO_U.2.2.1
      zomega
    have hU0_lt_T0 : U_col 0 < ch.col 0 0 := by
      have h1 := hPO_U.2.1.entry_le_entry (Nat.zero_le bd.H) (Nat.le_refl bd.H)
      have h2 := hU_T.2.2.1; zomega
    have hPO_eq_bat : actSeq R (R.bat L P_row) (actSeq R L O_col) = actSeq R L PO_col := by
      funext i
      dsimp [PO_col, actSeq]
      by_cases hle : O_col i ≤ s
      · exact R.act_bat_act L P_row hle
      · have h1 := R.act_ge_sat P_row (O_col i) (Nat.le_of_lt (Nat.lt_of_not_ge hle))
        have h2 := R.act_ge_sat L (O_col i) (Nat.le_of_lt (Nat.lt_of_not_ge hle))
        rw [h1, h2, R.act_sat, R.act_sat]
    -- `SourceValid` for `lam` without needing `Avail bd O_col` directly:
    have hlam_valid : SourceValid bd P b lam := by
      have hc_pos : ∃ pc Ac, c = .pos pc Ac ∧ CellValid bd (O_col 0) (.pos pc Ac) := by
        cases c with
        | bot => exact False.elim hdc
        | pos pc Ac => exact ⟨pc, Ac, rfl, hc_val⟩
      have hO0_eq : clampPrefix s b O_col 0 = O_col 0 := by simp [clampPrefix]
      have htr : Edge R b O_col PO_col := hO_PO.truncate hbH
      have hEdge_cl : Edge R b (clampPrefix s b O_col) (clampPrefix s b PO_col) := by
        rcases htr with ⟨hc1, hc2, hgap, hwit⟩
        refine ⟨⟨fun i hi => by
            have h1 : i ≤ b := by zomega
            have h2 : i + 1 ≤ b := by zomega
            simp [clampPrefix, h1, h2, hc1.1 i hi], by simp [clampPrefix, hc1.2]⟩,
          ⟨fun i hi => by
            have h1 : i ≤ b := by zomega
            have h2 : i + 1 ≤ b := by zomega
            simp [clampPrefix, h1, h2, hc2.1 i hi], by simp [clampPrefix, hc2.2]⟩,
          by simp [clampPrefix, hgap],
          fun r hr1 hr2 => by
            obtain ⟨D, hfD, hmD, hcD⟩ := hwit r hr1 hr2
            refine ⟨D, by simpa [clampPrefix] using hfD,
              fun i hi => by have hib : i ≤ b := (by zomega); simp [clampPrefix, hib, hmD i hi],
              by have hr1b : r - 1 ≤ b := (by zomega); simp [clampPrefix, hr1b, hr2, hcD]⟩⟩
      exact {
        above_base := by dsimp [lam, mkSource]; rw [hO0_eq]; exact hBO
        edge_b := hEdge_cl
        clamp_O := fun i hi => by have hn : ¬ i ≤ b := (by zomega); dsimp [lam, mkSource]; simp [clampPrefix, hn]
        clamp_PO := fun i hi => by have hn : ¬ i ≤ b := (by zomega); dsimp [lam, mkSource]; simp [clampPrefix, hn]
        inAct_P := hP
        po_eq := fun i hi => by dsimp [lam, mkSource]; simp [clampPrefix, hi, actSeq]
        param_valid := by dsimp [lam, mkSource]; rwa [hO0_eq]
        d_valid := by dsimp [lam, mkSource]; rwa [hO0_eq]
        c_pos := by dsimp [lam, mkSource]; rwa [hO0_eq]
        d_lt_c := hdc
        Pd_lt_c := hPdc
      }
    have hr_lt_T0 : lam.r b < ch.col 0 0 := by
      dsimp [RecordSource.r, lam, mkSource]
      simp only [clampPrefix, Nat.le_refl, ↓reduceIte]
      have h1 := hO_PO.2.1.entry_le_entry hbH (Nat.le_refl bd.H)
      have h2 := hPO_U.2.2.1
      have h3 := hPO_U.2.1.entry_le_entry (Nat.zero_le bd.H) (Nat.le_refl bd.H)
      have h4 := hU_T.2.2.1
      zomega
    have hRP_T := prop73_record_legal bd φ hlam_valid hr_lt_T0 hT0_s
    refine ⟨⟨actSeq R L O_col, actSeq R L U_col, R.bat L P_row,
      P.sys.actParam (O_col 0) p_param L, actCell R L d, actCell R L c,
      poolSlot (U_col 0) x_U (R.act L (U_col 0)) L,
      poolSlot (U_col 0) y_U (R.act L (U_col 0)) L,
      hbH, ?_, hL.bat hP, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      (hx_U.slot_legal hL (Nat.le_refl _) hLU0_s).1,
      (hy_U.slot_legal hL (Nat.le_refl _) hLU0_s).1,
      ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · dsimp [actSeq]
      have := R.act_infl L (O_col 0) (by zomega); zomega
    · rw [hPO_eq_bat]; exact hO_PO.act L hLPO_H
    · rw [hPO_eq_bat]; exact hPO_U.act L hLU_H
    · exact hU_T.act L hLT_H
    · change R.act (R.bat L P_row) (R.act L (U_col 0)) = R.act L (ch.col 0 0)
      rw [R.act_bat_act L P_row (by zomega), hPU0]
    · exact P.sys.actParam_valid hp_val hL hLO0_s
    · exact hd_val.act hL (Nat.le_refl _) hLO0_s
    · exact hc_val.act hL (Nat.le_refl _) hLO0_s
    · exact (cellLt_act_iff hd_val hc_val hLO0_s).mpr hdc
    · have hbat_d : actCell R (R.bat L P_row) (actCell R L d) =
          actCell R L (actCell R P_row d) := by
        rw [← actCell_comp hd_val (R.bat L P_row) L, R.bat_comp_self L P_row,
          actCell_comp hd_val L P_row]
      rw [hbat_d]
      have hPd_val : CellValid bd (PO_col 0) (actCell R P_row d) :=
        hd_val.act hP (Nat.le_refl _) (hO_PO.2.1.entry_lt_sat (Nat.zero_le bd.H))
      have hc_PO0 : CellValid bd (PO_col 0) c :=
        hc_val.mono_time (by
          have h1 := hO_PO.1.entry_le_entry (Nat.zero_le bd.H) (Nat.le_refl bd.H)
          have h2 := hO_PO.2.2.1; zomega) (hO_PO.2.1.entry_lt_sat (Nat.zero_le bd.H))
      exact (cellLt_act_iff hPd_val hc_PO0 hLPO0_s).mpr hPdc
    · refine ⟨?_, ?_⟩
      · rw [(hx_U.slot_legal hL (Nat.le_refl _) hLU0_s).2]
        have hd_U : CellValid bd (U_col 0) d := hd_val.mono_time (by zomega) hU0_s
        exact (cellLe_act_iff hx_U.cell_valid hd_U hLU0_s).mpr hrange.1
      · rw [(hy_U.slot_legal hL (Nat.le_refl _) hLU0_s).2]
        have hc_U : CellValid bd (U_col 0) c := hc_val.mono_time (by zomega) hU0_s
        exact (cellLt_act_iff hy_U.cell_valid hc_U hLU0_s).mpr hrange.2
    · change P.sys.actParam (ch.col 0 0) q.1 L =
        P.sys.extParam (R.act L (O_col 0)) (P.sys.actParam (O_col 0) p_param L) (R.act L (ch.col 0 0))
      rw [hq1]
      unfold SlotSystem.actParam SlotSystem.extParam
      rw [P.sys.slot_comp hp_val (InAct.id bd) hL
        (by rw [R.act_id _ (by zomega)]; exact Nat.le_of_lt hO0_lt_T0) (Nat.le_refl _) hLT0_s,
        P.sys.slot_comp hp_val hL (InAct.id bd) (Nat.le_refl _)
        (by rw [R.act_id _ (by zomega)]; exact R.act_mono L (Nat.le_of_lt hO0_lt_T0) (by zomega)) hLT0_s,
        R.comp_id, R.id_comp]
    · change poolSlot (ch.col 0 0) q.2.1 (R.act L (ch.col 0 0)) L =
        mkRecord bd φ (mkSource P b (actSeq R L O_col) (R.bat L P_row)
          (P.sys.actParam (O_col 0) p_param L) (actCell R L d) (actCell R L c)) (R.act L (ch.col 0 0))
      rw [hq2, hRP_T.slot_eq (R.act L (ch.col 0 0)) L hL (Nat.le_refl _) hLT0_s]
      dsimp [lam]; rw [actSource_mkSource]
    · change poolSlot (ch.col 0 0) q.2.2.1 (R.act L (ch.col 0 0)) L =
        poolSlot (R.act L (U_col 0)) (poolSlot (U_col 0) x_U (R.act L (U_col 0)) L) (R.act L (ch.col 0 0)) R.id
      rw [hq3,
        hx_U.slot_comp (InAct.id bd) hL (by rw [R.act_id _ (by zomega)]; exact Nat.le_of_lt hU0_lt_T0)
          (Nat.le_refl _) hLT0_s,
        hx_U.slot_comp hL (InAct.id bd) (Nat.le_refl _)
          (by rw [R.act_id _ (by zomega)]; exact R.act_mono L (Nat.le_of_lt hU0_lt_T0) (by zomega)) hLT0_s,
        R.comp_id, R.id_comp]
    · change poolSlot (ch.col 0 0) q.2.2.2.1 (R.act L (ch.col 0 0)) L =
        poolSlot (R.act L (U_col 0)) (poolSlot (U_col 0) x_U (R.act L (U_col 0)) L) (R.act L (ch.col 0 0)) (R.bat L P_row)
      rw [hq4,
        hx_U.slot_comp hP hL (by rw [hPU0]; exact Nat.le_refl _) (Nat.le_refl _) hLT0_s,
        hx_U.slot_comp hL (hL.bat hP) (Nat.le_refl _)
          (by rw [R.act_bat_act L P_row (by zomega), hPU0]; exact Nat.le_refl _) hLT0_s,
        R.bat_comp_self L P_row]
    · change poolSlot (ch.col 0 0) q.2.2.2.2 (R.act L (ch.col 0 0)) L =
        poolSlot (R.act L (U_col 0)) (poolSlot (U_col 0) y_U (R.act L (U_col 0)) L) (R.act L (ch.col 0 0)) R.id
      rw [hq5,
        hy_U.slot_comp (InAct.id bd) hL (by rw [R.act_id _ (by zomega)]; exact Nat.le_of_lt hU0_lt_T0)
          (Nat.le_refl _) hLT0_s,
        hy_U.slot_comp hL (InAct.id bd) (Nat.le_refl _)
          (by rw [R.act_id _ (by zomega)]; exact R.act_mono L (Nat.le_of_lt hU0_lt_T0) (by zomega)) hLT0_s,
        R.comp_id, R.id_comp]

private theorem pastWitness_sourceValid {s : Nat} {R : RowSystem s} {bd : BaseData R}
    {P : PreorderedParams bd} {b : Nat} (hbH : b ≤ bd.H)
    {O_col : Nat → Nat} {P_row : R.M} {p_param : P.sys.Carrier} {d c : RawCell}
    (hBO : bd.B bd.H < O_col 0) (hP : InAct bd P_row)
    (hO_PO : Edge R bd.H O_col (actSeq R P_row O_col))
    (hp_val : P.sys.ValidAt (O_col 0) p_param)
    (hd_val : CellValid bd (O_col 0) d) (hc_val : CellValid bd (O_col 0) c)
    (hdc : CellLt d c) (hPdc : CellLt (actCell R P_row d) c) :
    SourceValid bd P b (mkSource P b O_col P_row p_param d c) := by
  have hc_pos : ∃ pc Ac, c = .pos pc Ac ∧ CellValid bd (O_col 0) (.pos pc Ac) := by
    cases c with
    | bot => exact False.elim hdc
    | pos pc Ac => exact ⟨pc, Ac, rfl, hc_val⟩
  have hO0_eq : clampPrefix s b O_col 0 = O_col 0 := by simp [clampPrefix]
  have htr : Edge R b O_col (actSeq R P_row O_col) := hO_PO.truncate hbH
  have hEdge_cl : Edge R b (clampPrefix s b O_col) (clampPrefix s b (actSeq R P_row O_col)) := by
    rcases htr with ⟨hc1, hc2, hgap, hwit⟩
    refine ⟨⟨fun i hi => by
        have h1 : i ≤ b := by zomega
        have h2 : i + 1 ≤ b := by zomega
        simp [clampPrefix, h1, h2, hc1.1 i hi], by simp [clampPrefix, hc1.2]⟩,
      ⟨fun i hi => by
        have h1 : i ≤ b := by zomega
        have h2 : i + 1 ≤ b := by zomega
        simp [clampPrefix, h1, h2, hc2.1 i hi], by simp [clampPrefix, hc2.2]⟩,
      by simp [clampPrefix, hgap],
      fun r hr1 hr2 => by
        obtain ⟨D, hfD, hmD, hcD⟩ := hwit r hr1 hr2
        refine ⟨D, by simpa [clampPrefix] using hfD,
          fun i hi => by have hib : i ≤ b := (by zomega); simp [clampPrefix, hib, hmD i hi],
          by have hr1b : r - 1 ≤ b := (by zomega); simp [clampPrefix, hr1b, hr2, hcD]⟩⟩
  exact {
    above_base := by dsimp [mkSource]; rw [hO0_eq]; exact hBO
    edge_b := hEdge_cl
    clamp_O := fun i hi => by have hn : ¬ i ≤ b := (by zomega); dsimp [mkSource]; simp [clampPrefix, hn]
    clamp_PO := fun i hi => by have hn : ¬ i ≤ b := (by zomega); dsimp [mkSource]; simp [clampPrefix, hn]
    inAct_P := hP
    po_eq := fun i hi => by dsimp [mkSource]; simp [clampPrefix, hi, actSeq]
    param_valid := by dsimp [mkSource]; rwa [hO0_eq]
    d_valid := by dsimp [mkSource]; rwa [hO0_eq]
    c_pos := by dsimp [mkSource]; rwa [hO0_eq]
    d_lt_c := hdc
    Pd_lt_c := hPdc
  }

/-- **Closure 1 of `(7.4)` (`reading.tex` lines 229, 244–281)**:
    *From a guarded sign to a reading*: `B^ε(p_T, x', y_T), K R^ε(Z_T, x_T, y_T)` closes in
    **`N + 1` edges** (`N = zigzagBound (guardBound φ)`) under `pastTrialContext bd φ`. -/
theorem closure1_guarded_to_reading {s : Nat} {R : RowSystem s} (bd : BaseData R)
    {P : PreorderedParams bd} (φ : Formula (P.prod (LabelPairParams bd)))
    (hbH : readPrefixLen φ ≤ bd.H) (isPos : Bool) :
    PrefixTest.FinCloses (pastTrialContext bd φ)
      (liftTrialGuarded (guardedSign φ isPos) ::
       liftTrialRead (PrefixTest.reject (readSignTest bd isPos)) ::
       trialLowPremises bd P)
      (zigzagBound (guardBound φ) + 1) := by
  let b := readPrefixLen φ
  let g := guardBound φ
  let N := zigzagBound g
  let B_sign := guardedSign φ isPos
  let B_opp := guardedSign φ (!isPos)
  let R_sign := readSignTest bd isPos
  have hb_bounds := readPrefixLen_bounds φ
  have hB_rk_b : 2 + B_sign.rk ≤ b := guardedSign_rk_le φ isPos
  have hH_KB : 1 + B_sign.rk ≤ bd.H := by zomega
  have hH_KB_opp : 1 + B_opp.rk ≤ bd.H := by have := guardedSign_rk_le φ (!isPos); zomega
  have hH_KR : (PrefixTest.reject R_sign).rk ≤ bd.H := by
    show 1 + R_sign.rk ≤ bd.H; rw [readSignTest_rk]; zomega
  intro ch q hq ⟨⟨O_col, U_col, P_row, p_param, d, c, x_U, y_U,
      _hbH, hBO, hP, hO_PO, hPO_U, hU_T, hPU0, hp_val, hd_val, hc_val, hdc, hPdc,
      hx_U, hy_U, hrange, hq1, hq2, hq3, hq4, hq5⟩⟩ hall
  let PO_col := actSeq R P_row O_col
  let lam := mkSource P b O_col P_row p_param d c
  let T := ch.col 0
  let F := ch.col (N + 1)
  have hlam : SourceValid bd P b lam :=
    pastWitness_sourceValid hbH hBO hP hO_PO hp_val hd_val hc_val hdc hPdc
  have hav_T : Avail bd T := ch.avail_zero
  have hav_TN : Avail bd (ch.col N) := ch.avail_at (Nat.le_succ N)
  have hav_F : Avail bd F := ch.avail_at (Nat.le_refl (N + 1))
  have hTF_edge : Edge R bd.H T F := ch.edge_between (Nat.zero_lt_succ N) (Nat.le_refl (N + 1))
  have hO_F : Edge R bd.H O_col F :=
    Edge.trans (Edge.trans (Edge.trans hO_PO hPO_U) hU_T) hTF_edge
  have hPO_T_b : Edge R b lam.PO T := by
    have hPO_T_full : Edge R bd.H PO_col T := Edge.trans hPO_U hU_T
    have htr := hPO_T_full.truncate hbH
    rcases htr with ⟨hc1, hc2, hgap, hwit⟩
    refine ⟨⟨fun i hi => by
        have h1 : i ≤ b := by zomega
        have h2 : i + 1 ≤ b := by zomega
        dsimp [lam, mkSource, PO_col] at hc1 ⊢; simp [clampPrefix, h1, h2]; exact hc1.1 i hi,
      by dsimp [lam, mkSource, PO_col] at hc1 ⊢; simp [clampPrefix]; exact hc1.2⟩, hc2,
      by dsimp [lam, mkSource, PO_col] at hgap ⊢; simp [clampPrefix]; exact hgap,
      fun r hr1 hr2 => by
        obtain ⟨D, hfD, hmD, hcD⟩ := hwit r hr1 hr2
        refine ⟨D, by dsimp [lam, mkSource, PO_col] at hfD ⊢; simpa [clampPrefix] using hfD,
          fun i hi => by
            have hib : i ≤ b := by zomega
            dsimp [lam, mkSource, PO_col] at hmD ⊢; simp [clampPrefix, hib]; exact hmD i hi,
          hcD⟩⟩
  -- Pass `K R^ε` along `T → ... → F` (`N + 1` edges):
  have hB_at_T : B_sign.holds (q.1, (q.2.2.2.1, q.2.2.2.2)) T :=
    hall (liftTrialGuarded B_sign) (List.Mem.head _)
  have hKR_at_T : (PrefixTest.reject R_sign).holds (q.2.1, (q.2.2.1, q.2.2.2.2)) T :=
    hall (liftTrialRead (PrefixTest.reject R_sign)) (List.Mem.tail _ (List.Mem.head _))
  have hKR_at_F := PrefixTest.pass_chain (PrefixTest.reject R_sign) ch hH_KR
    (p := (q.2.1, (q.2.2.1, q.2.2.2.2))) ⟨hq.2.1, hq.2.2.1, hq.2.2.2.2⟩ hKR_at_T
  -- Position `r = 2` witness `W` of `O_col → F`:
  obtain ⟨W, hfixW_O0, hmatchW, hcapW⟩ := hO_F.2.2.2 2 (by decide) (by zomega)
  have hWin : InAct bd W := R.fix_mono (by zomega) hfixW_O0
  have hWO0 : R.act W (lam.O 0) = F 0 := by
    dsimp [lam, mkSource]; simp [clampPrefix, hmatchW 0 (by decide)]
  have hWO1 : R.act W (lam.O 1) = F 1 := by
    have h1b : 1 ≤ b := by zomega
    dsimp [lam, mkSource]; simp [clampPrefix, h1b, hmatchW 1 (by decide)]
  -- Check `W T^N_H < W F_0 ≤ W F_1 ≤ F_2 < s` (`reading.tex` line 249):
  have hTNH_lt_F0 : ch.col N bd.H < F 0 := (ch.step N (Nat.lt_succ_self N)).2.2.1
  have hF0_lt_F1 : F 0 < F 1 := hav_F.isCol.1 0 (by zomega)
  have hWF1_le_F2 : R.act W (F 1) ≤ F 2 := hcapW
  have hF2_s : F 2 < s := hav_F.isCol.entry_lt_sat (by zomega : 2 ≤ bd.H)
  have hF1_le_F2 : F 1 ≤ F 2 := hav_F.isCol.entry_le_entry (by decide) (by zomega)
  have hWF1_s : R.act W (F 1) < s := by zomega
  have hWF0_le_WF1 : R.act W (F 0) ≤ R.act W (F 1) :=
    R.act_mono W (Nat.le_of_lt hF0_lt_F1) (by zomega)
  have hWTNH_lt_WF0 : R.act W (ch.col N bd.H) < R.act W (F 0) :=
    R.act_strict_of_target_lt_sat W hTNH_lt_F0 (by zomega) (by zomega)
  have hWTNH_lt_F2 : R.act W (ch.col N bd.H) < F 2 := by zomega
  -- Time ladder `O_0 < PO_0 ≤ PO_b < U_0 < T_0 ≤ T^N_H < F_0`:
  have hO0_lt_PO0 : O_col 0 < PO_col 0 := by
    have := hO_PO.1.entry_le_entry (Nat.zero_le bd.H) (Nat.le_refl bd.H)
    have := hO_PO.2.2.1; zomega
  have hPO0_le_POb : PO_col 0 ≤ PO_col b :=
    hO_PO.2.1.entry_le_entry (Nat.zero_le b) hbH
  have hPOb_lt_U0 : PO_col b < U_col 0 := by
    have := hO_PO.2.1.entry_le_entry hbH (Nat.le_refl bd.H)
    have := hPO_U.2.2.1; zomega
  have hU0_lt_T0 : U_col 0 < T 0 := by
    have := hPO_U.2.1.entry_le_entry (Nat.zero_le bd.H) (Nat.le_refl bd.H)
    have := hU_T.2.2.1; zomega
  have hT0_le_TNH : T 0 ≤ ch.col N bd.H := by
    have h1 := ch.time_le (Nat.zero_le N) (Nat.le_succ N)
    have h2 := hav_TN.isCol.entry_le_entry (Nat.zero_le bd.H) (Nat.le_refl bd.H)
    zomega
  have hWPOb_lt_F2 : R.act W (lam.PO b) < F 2 := by
    have hPOb_eq : lam.PO b = PO_col b := by dsimp [lam, mkSource, PO_col]; simp [clampPrefix]
    rw [hPOb_eq]
    have hm := R.act_mono W (by zomega : PO_col b ≤ ch.col N bd.H) (by have := hav_TN.isCol.2; zomega)
    zomega
  -- Extended triple `(Z_F, (x_F, y_F))` at `F`:
  have hT0_le_F0 : T 0 ≤ F 0 := ch.time_le (Nat.zero_le _) (Nat.le_refl _)
  have hT0_s : T 0 < s := hav_T.isCol.entry_lt_sat (Nat.zero_le bd.H)
  have hF0_s : F 0 < s := hav_F.isCol.entry_lt_sat (Nat.zero_le bd.H)
  have hU0_s : U_col 0 < s := by zomega
  have hO0_s : O_col 0 < s := by zomega
  have hr_lt_T0 : lam.r b < T 0 := by
    dsimp [RecordSource.r, lam, mkSource]; simp only [clampPrefix, Nat.le_refl, ↓reduceIte]; zomega
  have hr_lt_F0 : lam.r b < F 0 := Nat.lt_of_lt_of_le hr_lt_T0 hT0_le_F0
  have hRP_T := prop73_record_legal bd φ hlam hr_lt_T0 hT0_s
  let x_F := poolSlot (T 0) q.2.2.1 (F 0) R.id
  let y_F := poolSlot (T 0) q.2.2.2.2 (F 0) R.id
  have hZ_F_eq : poolSlot (T 0) q.2.1 (F 0) R.id = mkRecord bd φ lam (F 0) := by
    rw [hq2, hRP_T.slot_eq (F 0) R.id (InAct.id bd)
      (by rw [R.act_id _ (by zomega)]; exact hT0_le_F0) hF0_s, actSource_id hlam]
  have hx_F_eq : x_F = poolSlot (U_col 0) x_U (F 0) R.id := by
    dsimp [x_F]; rw [hq3, hx_U.slot_comp (InAct.id bd) (InAct.id bd)
      (by rw [R.act_id _ (by zomega)]; zomega) (by rw [R.act_id _ (by zomega)]; exact hT0_le_F0) hF0_s,
      R.comp_id]
  have hy_F_eq : y_F = poolSlot (U_col 0) y_U (F 0) R.id := by
    dsimp [y_F]; rw [hq5, hy_U.slot_comp (InAct.id bd) (InAct.id bd)
      (by rw [R.act_id _ (by zomega)]; zomega) (by rw [R.act_id _ (by zomega)]; exact hT0_le_F0) hF0_s,
      R.comp_id]
  have hx_F_leg : IsLegalLabel bd (F 0) x_F := (hq.2.2.1.slot_legal (InAct.id bd)
    (by rw [R.act_id _ (by zomega)]; exact hT0_le_F0) hF0_s).1
  have hy_F_leg : IsLegalLabel bd (F 0) y_F := (hq.2.2.2.2.slot_legal (InAct.id bd)
    (by rw [R.act_id _ (by zomega)]; exact hT0_le_F0) hF0_s).1
  have hrange_F : InReadRange lam x_F y_F := by
    refine ⟨?_, ?_⟩
    · rw [hx_F_eq, (hx_U.slot_legal (InAct.id bd) (by rw [R.act_id _ (by zomega)]; zomega) hF0_s).2,
        actCell_id hx_U.cell_valid]
      exact hrange.1
    · rw [hy_F_eq, (hy_U.slot_legal (InAct.id bd) (by rw [R.act_id _ (by zomega)]; zomega) hF0_s).2,
        actCell_id hy_U.cell_valid]
      exact hrange.2
  -- Show `R_sign` holds at `F` via witness `W`, contradicting `hKR_at_F`:
  obtain ⟨pc, Ac, hc_eq, hc_val_pos⟩ := hlam.c_pos
  have hO0_cl : lam.O 0 = O_col 0 := by dsimp [lam, mkSource]; simp [clampPrefix]
  rw [hO0_cl] at hc_val_pos
  have hfixW_Ac : R.Fix W Ac.a0 :=
    R.fix_mono (by dsimp [CellValid] at hc_val_pos; zomega) hfixW_O0
  have hR_at_F : R_sign.holds (mkRecord bd φ lam (F 0), (x_F, y_F)) F := by
    rw [readSign_iff_witness bd φ isPos hlam (hav_F.isCol.take (by zomega : 2 ≤ bd.H))
      hr_lt_F0 hx_F_leg hy_F_leg hrange_F]
    refine ⟨W, hWin, ?_, hWO0, hWO1, hWPOb_lt_F2, ?_⟩
    · rw [hc_eq]; exact hfixW_Ac
    · -- Suppose command `(7.1)` fails at `F` with action `J` (`J F_2 < s`) and `u1 .. u6` at `J W PO`:
      intro J hJ hJF2 ⟨u1, u2, u3, u4, u5, u6, hv1, hv2, hv3, hv4, hv5, hv6,
        hchain, hH1, hH2, hH3, hH4, hH5, hH6, hKB6⟩
      let C := actSeq R W lam.PO
      have hC0_eq : C 0 = R.act W (PO_col 0) := by
        dsimp [C, actSeq, lam, mkSource, PO_col, clampPrefix]
      have hWT0_s : R.act W (T 0) < s := by
        have hm := R.act_mono W hT0_le_TNH (by have := hav_TN.isCol.2; zomega); zomega
      have hWU0_s : R.act W (U_col 0) < s := by
        have hm := R.act_mono W (Nat.le_of_lt hU0_lt_T0) (by zomega); zomega
      have hC0_lt_WU0 : C 0 < R.act W (U_col 0) := by
        rw [hC0_eq]
        exact R.act_strict_of_target_lt_sat W (by zomega : PO_col 0 < U_col 0) (by zomega) hWU0_s
      have hWU0_lt_WT0 : R.act W (U_col 0) < R.act W (T 0) :=
        R.act_strict_of_target_lt_sat W hU0_lt_T0 (by zomega) hWT0_s
      have hF0_lt_C0 : F 0 < C 0 := by
        rw [← hWO0, hO0_cl, hC0_eq]
        exact R.act_strict_of_target_lt_sat W hO0_lt_PO0 (by zomega) (by zomega)
      -- Compare `(W x', W y_T) ≼ u|_{W T_0}` at `W T_0` (`reading.tex` lines 253–265):
      let D := R.bat W P_row
      have hDin : InAct bd D := hWin.bat hP
      have hD_F0 : R.act D (F 0) = C 0 := by
        rw [← hWO0, hO0_cl, hC0_eq]
        dsimp [D, PO_col, actSeq]
        exact R.act_bat_act W P_row (by zomega)
      have hD_WU0 : R.act D (R.act W (U_col 0)) = R.act W (T 0) := by
        dsimp [D]; rw [R.act_bat_act W P_row (by zomega), hPU0]
      have hcx_U_lt : CellLt (poolCell x_U) (.pos pc Ac) := by
        have := (hrange.both_lt_c hlam (by
          dsimp [RecordSource.r, lam, mkSource]; simp only [clampPrefix, Nat.le_refl, ↓reduceIte]; zomega)
          hU0_s hx_U).1
        rwa [hc_eq] at this
      have hcy_T_lt : CellLt (poolCell q.2.2.2.2) (.pos pc Ac) := by
        rw [hq5, (hy_U.slot_legal (InAct.id bd) (by rw [R.act_id _ (by zomega)]; zomega) hT0_s).2,
          actCell_id hy_U.cell_valid]
        have := hrange.2; rwa [hc_eq] at this
      have hfixCell_xU : actCell R W (poolCell x_U) = poolCell x_U :=
        actCell_fix_of_lt_pos hx_U.cell_valid
          (hc_val_pos.mono_time (by zomega) hU0_s) hcx_U_lt hfixW_Ac
      have hfixCell_yT : actCell R W (poolCell q.2.2.2.2) = poolCell q.2.2.2.2 :=
        actCell_fix_of_lt_pos hq.2.2.2.2.cell_valid
          (hc_val_pos.mono_time (by zomega) hT0_s) hcy_T_lt hfixW_Ac
      -- Top comparison at `W T_0`: `W x' ≼ (D x_F)|_{W T_0}`
      have hWxU_le : LabelLe bd (R.act W (U_col 0))
          (poolSlot (U_col 0) x_U (R.act W (U_col 0)) W)
          (poolSlot (U_col 0) x_U (R.act W (U_col 0)) R.id) :=
        lemma61_back_order hx_U hWin hfixCell_xU hWU0_s
      have hDWxU_le := LabelLe.slot
        (hx_U.slot_legal hWin (Nat.le_refl _) hWU0_s).1
        (hx_U.slot_legal (InAct.id bd) (by rw [R.act_id _ (by zomega)]; exact R.act_infl W _ (by zomega)) hWU0_s).1
        hWxU_le hDin (by rw [hD_WU0]; exact Nat.le_refl _) hWT0_s
      have hWx'_eq : poolSlot (T 0) q.2.2.2.1 (R.act W (T 0)) W =
          poolSlot (R.act W (U_col 0)) (poolSlot (U_col 0) x_U (R.act W (U_col 0)) W) (R.act W (T 0)) D := by
        rw [hq4, hx_U.slot_comp hP hWin (by rw [hPU0]; exact Nat.le_refl _) (Nat.le_refl _) hWT0_s,
          hx_U.slot_comp hWin hDin (Nat.le_refl _) (by rw [hD_WU0]; exact Nat.le_refl _) hWT0_s,
          R.bat_comp_self W P_row]
      have hDxF_eq : poolSlot (C 0) (poolSlot (F 0) x_F (C 0) D) (R.act W (T 0)) R.id =
          poolSlot (R.act W (U_col 0)) (poolSlot (U_col 0) x_U (R.act W (U_col 0)) R.id) (R.act W (T 0)) D := by
        rw [hx_F_leg.slot_comp hDin (InAct.id bd) (by rw [hD_F0]; exact Nat.le_refl _)
          (by rw [R.act_id _ (by zomega)]; zomega) hWT0_s, R.id_comp]
        rw [hx_F_eq, hx_U.slot_comp (InAct.id bd) hDin
          (by rw [R.act_id _ (by zomega)]; zomega)
          (by rw [hD_F0]; zomega) hWT0_s,
          hx_U.slot_comp (InAct.id bd) hDin
          (by rw [R.act_id _ (by zomega)]; exact R.act_infl W _ (by zomega))
          (by rw [hD_WU0]; exact Nat.le_refl _) hWT0_s]
      rw [← hWx'_eq, ← hDxF_eq] at hDWxU_le
      -- Bottom comparison at `W T_0`: `W y_T ≼ (y_F|_{C_0})|_{W T_0}`
      have hWyT_le : LabelLe bd (R.act W (T 0))
          (poolSlot (T 0) q.2.2.2.2 (R.act W (T 0)) W)
          (poolSlot (T 0) q.2.2.2.2 (R.act W (T 0)) R.id) :=
        lemma61_back_order hq.2.2.2.2 hWin hfixCell_yT hWT0_s
      have hyF_ext_eq : poolSlot (C 0) (poolSlot (F 0) y_F (C 0) R.id) (R.act W (T 0)) R.id =
          poolSlot (T 0) q.2.2.2.2 (R.act W (T 0)) R.id := by
        rw [hy_F_leg.slot_comp (InAct.id bd) (InAct.id bd)
          (by rw [R.act_id _ (by zomega)]; zomega)
          (by rw [R.act_id _ (by zomega)]; zomega) hWT0_s, R.comp_id]
        dsimp [y_F]
        rw [hq.2.2.2.2.slot_comp (InAct.id bd) (InAct.id bd)
          (by rw [R.act_id _ (by zomega)]; exact hT0_le_F0)
          (by rw [R.act_id _ (by zomega)]; zomega) hWT0_s, R.comp_id]
      rw [← hyF_ext_eq] at hWyT_le
      -- Transport `T = T^0 → ... → T^N` by `J · W` (`reading.tex` line 268):
      let JW := R.comp J W
      have hJWin : InAct bd JW := hJ.comp hWin
      have hJWTNH_s : R.act JW (ch.col N bd.H) < s := by
        dsimp [JW]
        rw [R.act_comp J W _ (Nat.le_of_lt hav_TN.isCol.2)]
        exact Nat.lt_of_le_of_lt (R.act_mono J (Nat.le_of_lt hWTNH_lt_F2) (by zomega)) hJF2
      let ch_JW : AvailChain bd N := (ch.take (Nat.le_succ N)).act hJWin hJWTNH_s
      have hJWT0_eq : ch_JW.col 0 = actSeq R J (actSeq R W T) := by
        funext i
        change R.act (R.comp J W) (T i) = R.act J (R.act W (T i))
        by_cases hle : T i ≤ s
        · exact R.act_comp J W (T i) hle
        · have h1 := R.act_ge_sat W (T i) (Nat.le_of_lt (Nat.lt_of_not_ge hle))
          have h2 := R.act_ge_sat (R.comp J W) (T i) (Nat.le_of_lt (Nat.lt_of_not_ge hle))
          rw [h1, h2, R.act_sat]
      have hJWTb_s : R.act JW (T b) < s := by
        have h1 := hav_T.isCol.entry_le_entry hbH (Nat.le_refl bd.H)
        have h2 : T bd.H ≤ ch.col N bd.H := by
          rcases Nat.eq_zero_or_pos N with hN0 | hpos
          · dsimp [T]; rw [hN0]; exact Nat.le_refl _
          · have he := ch.edge_between hpos (Nat.le_succ N)
            have := he.2.2.1; have := he.2.1.entry_le_entry (Nat.zero_le bd.H) (Nat.le_refl bd.H); zomega
        exact Nat.lt_of_le_of_lt (R.act_mono JW (by zomega) (by have := hav_TN.isCol.2; zomega)) hJWTNH_s
      -- Edge `JW PO → JW T` of height `b` (`reading.tex` lines 269–270):
      have hJWPO_JWT : Edge R b (actSeq R J C) (ch_JW.col 0) := by
        have he := Edge.act JW hPO_T_b hJWTb_s
        have h1 : actSeq R JW lam.PO = actSeq R J C := by
          funext i
          dsimp [JW, C, actSeq]
          by_cases hib : i ≤ b
          · exact R.act_comp J W (lam.PO i) (Nat.le_of_lt (hlam.edge_b.2.1.entry_lt_sat hib))
          · rw [hlam.clamp_PO i (by zomega), R.act_sat, R.act_sat, R.act_sat]
        have h2 : actSeq R JW T = ch_JW.col 0 := rfl
        rwa [h1, h2] at he
      let t_JC0 := R.act J (C 0)
      let t_JWT0 := ch_JW.col 0 0
      have ht_JWT0_eq : t_JWT0 = R.act J (R.act W (T 0)) := by
        change ch_JW.col 0 0 = _; rw [hJWT0_eq]; rfl
      have ht_JWT0_s : t_JWT0 < s := ch_JW.avail_zero.isCol.entry_lt_sat (Nat.zero_le bd.H)
      have ht_JC0_lt : t_JC0 < t_JWT0 := by
        rw [ht_JWT0_eq]
        exact R.act_strict_of_target_lt_sat J (Nat.lt_trans hC0_lt_WU0 hWU0_lt_WT0)
          (by zomega) (by rw [← ht_JWT0_eq]; exact ht_JWT0_s)
      have hB_JC0 : bd.B bd.H < t_JC0 := by
        have hPO0_gt : bd.B bd.H < C 0 := by
          have := R.act_infl W (PO_col 0) (by zomega); rw [hC0_eq]; zomega
        have := R.act_infl J (C 0) (by zomega); zomega
      -- Extend `u1 .. u6` from `t_JC0` to `t_JWT0` and pass their low qualifications & `K B_sign(u6)`:
      let v1 := (LabelPairSys bd).extParam t_JC0 u1 t_JWT0
      let v2 := (LabelPairSys bd).extParam t_JC0 u2 t_JWT0
      let v3 := (LabelPairSys bd).extParam t_JC0 u3 t_JWT0
      let v4 := (LabelPairSys bd).extParam t_JC0 u4 t_JWT0
      let v5 := (LabelPairSys bd).extParam t_JC0 u5 t_JWT0
      let v6 := (LabelPairSys bd).extParam t_JC0 u6 t_JWT0
      have hv1_t := (LabelPairSys bd).extParam_valid hv1 (Nat.le_of_lt ht_JC0_lt) ht_JWT0_s
      have hv2_t := (LabelPairSys bd).extParam_valid hv2 (Nat.le_of_lt ht_JC0_lt) ht_JWT0_s
      have hv3_t := (LabelPairSys bd).extParam_valid hv3 (Nat.le_of_lt ht_JC0_lt) ht_JWT0_s
      have hv4_t := (LabelPairSys bd).extParam_valid hv4 (Nat.le_of_lt ht_JC0_lt) ht_JWT0_s
      have hv5_t := (LabelPairSys bd).extParam_valid hv5 (Nat.le_of_lt ht_JC0_lt) ht_JWT0_s
      have hv6_t := (LabelPairSys bd).extParam_valid hv6 (Nat.le_of_lt ht_JC0_lt) ht_JWT0_s
      have hH_rk_b : ∀ H ∈ pairLowQualTests bd, H.rk ≤ b := by
        intro H hH
        rcases List.mem_append.mp hH with h1 | h2 <;>
        · rcases List.mem_map.mp ‹_› with ⟨A, hA, rfl⟩
          have := PrefixTest.mem_rk_le_maxRank hA
          rw [maxRank_lowQual] at this
          change A.rk ≤ b; zomega
      have hHv1 : ∀ H ∈ pairLowQualTests bd, H.holds v1 (ch_JW.col 0) :=
        fun H hH => pass_prefix_edge H hB_JC0 hJWPO_JWT (hH_rk_b H hH) hv1 (hH1 H hH)
      have hHv2 : ∀ H ∈ pairLowQualTests bd, H.holds v2 (ch_JW.col 0) :=
        fun H hH => pass_prefix_edge H hB_JC0 hJWPO_JWT (hH_rk_b H hH) hv2 (hH2 H hH)
      have hHv3 : ∀ H ∈ pairLowQualTests bd, H.holds v3 (ch_JW.col 0) :=
        fun H hH => pass_prefix_edge H hB_JC0 hJWPO_JWT (hH_rk_b H hH) hv3 (hH3 H hH)
      have hHv4 : ∀ H ∈ pairLowQualTests bd, H.holds v4 (ch_JW.col 0) :=
        fun H hH => pass_prefix_edge H hB_JC0 hJWPO_JWT (hH_rk_b H hH) hv4 (hH4 H hH)
      have hHv5 : ∀ H ∈ pairLowQualTests bd, H.holds v5 (ch_JW.col 0) :=
        fun H hH => pass_prefix_edge H hB_JC0 hJWPO_JWT (hH_rk_b H hH) hv5 (hH5 H hH)
      have hHv6 : ∀ H ∈ pairLowQualTests bd, H.holds v6 (ch_JW.col 0) :=
        fun H hH => pass_prefix_edge H hB_JC0 hJWPO_JWT (hH_rk_b H hH) hv6 (hH6 H hH)
      -- Parameter `p_JWT := P.sys.actParam (T 0) q.1 JW` agrees with passed parameter of `hKB6`:
      let p_JC0 := P.sys.actParam (C 0) (P.sys.slot (lam.O 0) lam.p_param (C 0) W) J
      have hp_JC0_val : P.sys.ValidAt t_JC0 p_JC0 :=
        P.sys.actParam_valid
          (P.sys.slot_valid hlam.param_valid hWin
            (by rw [hWO0]; exact Nat.le_of_lt hF0_lt_C0)
            (by zomega))
          hJ (by zomega)
      have hKB_v6 := pass_prefix_edge (PrefixTest.reject B_sign) hB_JC0 hJWPO_JWT
        (by show 1 + B_sign.rk ≤ b; zomega)
        (p := (p_JC0, u6)) ⟨hp_JC0_val, hv6⟩ hKB6
      let p_JWT := P.sys.actParam (T 0) q.1 JW
      have hp_JWT_eq : P.sys.extParam t_JC0 p_JC0 t_JWT0 = p_JWT := by
        dsimp [p_JC0, p_JWT, lam, mkSource, T, t_JWT0]
        have hcl0 : clampPrefix s b O_col 0 = O_col 0 := by simp [clampPrefix]
        rw [hcl0, hq1]
        unfold SlotSystem.extParam SlotSystem.actParam
        have hW_O0_le_C0 : R.act W (O_col 0) ≤ C 0 := by
          rw [hC0_eq]; exact R.act_mono W (Nat.le_of_lt hO0_lt_PO0) (by zomega)
        rw [P.sys.slot_comp (P.sys.slot_valid hp_val hWin hW_O0_le_C0 (by zomega))
          hJ (InAct.id bd) (Nat.le_refl _) (by rw [R.act_id _ (by zomega)]; exact Nat.le_of_lt ht_JC0_lt) ht_JWT0_s,
          P.sys.slot_comp hp_val hWin
            (InAct.id bd |>.comp hJ) hW_O0_le_C0
            (by rw [R.act_comp R.id J _ (by zomega), R.act_id _ (by zomega)]; exact Nat.le_of_lt ht_JC0_lt) ht_JWT0_s]
        have ht_JWT0_s' : R.act JW (ch.col 0 0) < s := ht_JWT0_s
        change P.sys.slot (O_col 0) p_param (R.act JW (ch.col 0 0)) (R.comp (R.comp R.id J) W) =
          P.sys.slot (ch.col 0 0) (P.sys.slot (O_col 0) p_param (ch.col 0 0) R.id) (R.act JW (ch.col 0 0)) JW
        rw [P.sys.slot_comp hp_val (InAct.id bd) hJWin
          (by rw [R.act_id _ (by zomega)]; zomega)
          (Nat.le_refl _) ht_JWT0_s']
        rw [R.id_comp, R.comp_id]
      -- Transported starting pair `v0 := (JW x', JW y_T)` at `JW T`:
      let v0 : Label s R × Label s R :=
        (LabelPairSys bd).actParam (T 0) (q.2.2.2.1, q.2.2.2.2) JW
      have hv0_t : (LabelPairSys bd).ValidAt t_JWT0 v0 :=
        (LabelPairSys bd).actParam_valid ⟨hq.2.2.2.1, hq.2.2.2.2⟩ hJWin ht_JWT0_s
      have hBv0 : B_sign.holds (p_JWT, v0) (ch_JW.col 0) :=
        B_sign.cov hav_T.above_base (hav_T.isCol.take (by zomega))
          ⟨hq.1, hq.2.2.2.1, hq.2.2.2.2⟩ hJWin
          (by
            have hle := hav_T.isCol.entry_le_entry (i := B_sign.rk) (j := b) (by zomega) hbH
            exact Nat.lt_of_le_of_lt (R.act_mono JW hle (by have := hav_T.isCol.entry_lt_sat hbH; zomega)) hJWTb_s)
          hB_at_T
      -- Verify composite comparison `v0 ≼ (J u)|_{t_JWT0} ≼ v1` (`reading.tex` line 274):
      let u_F : Label s R × Label s R :=
        (poolSlot (F 0) x_F (C 0) D, poolSlot (F 0) y_F (C 0) R.id)
      have hu_F_val : (LabelPairSys bd).ValidAt (C 0) u_F :=
        ⟨(hx_F_leg.slot_legal hDin (by rw [hD_F0]; exact Nat.le_refl _) (by zomega)).1,
         (hy_F_leg.slot_legal (InAct.id bd) (by rw [R.act_id _ (by zomega)]; exact Nat.le_of_lt hF0_lt_C0) (by zomega)).1⟩
      have hJu_val : (LabelPairSys bd).ValidAt t_JC0 ((LabelPairSys bd).actParam (C 0) u_F J) :=
        (LabelPairSys bd).actParam_valid hu_F_val hJ (by zomega)
      have hJu_le_v1 : PairLe bd t_JWT0
          ((LabelPairSys bd).extParam t_JC0 ((LabelPairSys bd).actParam (C 0) u_F J) t_JWT0) v1 :=
        PairLe.slot hJu_val hv1 hchain.1 (InAct.id bd)
          (by rw [R.act_id _ (by zomega)]; exact Nat.le_of_lt ht_JC0_lt) ht_JWT0_s
      have hv0_le_Ju : PairLe bd t_JWT0 v0
          ((LabelPairSys bd).extParam t_JC0 ((LabelPairSys bd).actParam (C 0) u_F J) t_JWT0) := by
        have hWpair_val : (LabelPairSys bd).ValidAt (R.act W (T 0))
            ((LabelPairSys bd).actParam (T 0) (q.2.2.2.1, q.2.2.2.2) W) :=
          (LabelPairSys bd).actParam_valid ⟨hq.2.2.2.1, hq.2.2.2.2⟩ hWin hWT0_s
        have huF_WT0_val : (LabelPairSys bd).ValidAt (R.act W (T 0))
            ((LabelPairSys bd).extParam (C 0) u_F (R.act W (T 0))) :=
          (LabelPairSys bd).extParam_valid hu_F_val
            (Nat.le_of_lt (Nat.lt_trans hC0_lt_WU0 hWU0_lt_WT0)) hWT0_s
        have hstep := PairLe.slot hWpair_val huF_WT0_val ⟨hDWxU_le, hWyT_le⟩ hJ
          (by rw [ht_JWT0_eq]; exact Nat.le_refl _) ht_JWT0_s
        have hlhs : (LabelPairSys bd).slot (R.act W (T 0))
            ((LabelPairSys bd).actParam (T 0) (q.2.2.2.1, q.2.2.2.2) W) t_JWT0 J = v0 := by
          dsimp [v0]; unfold SlotSystem.actParam
          exact (LabelPairSys bd).slot_comp ⟨hq.2.2.2.1, hq.2.2.2.2⟩ hWin hJ
            (Nat.le_refl _) (by rw [ht_JWT0_eq]; exact Nat.le_refl _) ht_JWT0_s
        have hrhs : (LabelPairSys bd).slot (R.act W (T 0))
            ((LabelPairSys bd).extParam (C 0) u_F (R.act W (T 0))) t_JWT0 J =
            (LabelPairSys bd).extParam t_JC0 ((LabelPairSys bd).actParam (C 0) u_F J) t_JWT0 := by
          unfold SlotSystem.extParam SlotSystem.actParam
          rw [(LabelPairSys bd).slot_comp hu_F_val (InAct.id bd) hJ
            (by rw [R.act_id _ (by zomega)]; zomega)
            (by rw [ht_JWT0_eq]; exact Nat.le_refl _) ht_JWT0_s,
            (LabelPairSys bd).slot_comp hu_F_val hJ (InAct.id bd)
            (Nat.le_refl _) (by rw [R.act_id _ (by zomega)]; exact Nat.le_of_lt ht_JC0_lt) ht_JWT0_s,
            R.comp_id, R.id_comp]
        rwa [hlhs, hrhs] at hstep
      have hchain_JWT : CostChain6 bd t_JWT0 v0 v1 v2 v3 v4 v5 v6 :=
        ⟨PairLe.trans hv0_le_Ju hJu_le_v1,
         PairLe.slot hv2 hv1 hchain.2.1 (InAct.id bd) (by rw [R.act_id _ (by zomega)]; zomega) ht_JWT0_s,
         PairLe.slot hv2 hv3 hchain.2.2.1 (InAct.id bd) (by rw [R.act_id _ (by zomega)]; zomega) ht_JWT0_s,
         PairLe.slot hv4 hv3 hchain.2.2.2.1 (InAct.id bd) (by rw [R.act_id _ (by zomega)]; zomega) ht_JWT0_s,
         PairLe.slot hv4 hv5 hchain.2.2.2.2.1 (InAct.id bd) (by rw [R.act_id _ (by zomega)]; zomega) ht_JWT0_s,
         PairLe.slot hv6 hv5 hchain.2.2.2.2.2 (InAct.id bd) (by rw [R.act_id _ (by zomega)]; zomega) ht_JWT0_s⟩
      have hqualP_JWT : ∀ Qp ∈ P.qual, Qp.holds p_JWT (ch_JW.col 0) := by
        intro Qp hQp
        have hQpT : Qp.holds q.1 T :=
          hall (liftTrialParam Qp) (List.Mem.tail _ (List.Mem.tail _
            (List.mem_append_left _ (List.mem_map_of_mem hQp))))
        have hrkQ : Qp.rk ≤ b := by have := P.qual_rk Qp hQp; zomega
        exact Qp.cov hav_T.above_base (hav_T.isCol.take (Nat.le_trans hrkQ hbH))
          hq.1 hJWin
          (Nat.lt_of_le_of_lt (R.act_mono JW (hav_T.isCol.entry_le_entry hrkQ hbH)
            (Nat.le_of_lt (hav_T.isCol.entry_lt_sat hbH))) hJWTb_s)
          hQpT
      change (PrefixTest.reject B_sign).holds
        (P.sys.extParam t_JC0 p_JC0 t_JWT0, v6) (ch_JW.col 0) at hKB_v6
      rw [hp_JWT_eq] at hKB_v6
      exact costChain6_closes B_sign B_opp g
        (guardedSign_mono φ isPos) (guardedSign_mono φ (!isPos))
        hH_KB hH_KB_opp (guardedSign_complementary φ hbH isPos)
        ch_JW p_JWT v0 v1 v2 v3 v4 v5 v6
        (P.sys.actParam_valid hq.1 hJWin ht_JWT0_s)
        hv0_t hv1_t hv2_t hv3_t hv4_t hv5_t hv6_t
        hchain_JWT hqualP_JWT hHv1 hHv2 hHv3 hHv4 hHv5 hHv6 hBv0 hKB_v6
  -- Now `hR_at_F` and `hKR_at_F` close immediately at `F`:
  change (PrefixTest.reject R_sign).holds
    (poolSlot (T 0) q.2.1 (F 0) R.id, (x_F, y_F)) F at hKR_at_F
  rw [hZ_F_eq] at hKR_at_F
  exact PrefixTest.reject_close_immediate R_sign
    (hav_F.isCol.take hH_KR)
    (p := (mkRecord bd φ lam (F 0), (x_F, y_F)))
    ⟨(prop73_record_legal bd φ hlam hr_lt_F0 hF0_s).legal, hx_F_leg, hy_F_leg⟩
    hKR_at_F hR_at_F

/-- **Closure 2 of `(7.4)` (`reading.tex` lines 230, 283–350)**:
    *From a reading to a guarded sign*: `R^ε(Z_T, x_T, y_T), K B^ε(p_T, x', y_T)` closes in
    **`0` edges** at `T` via `Q` (position `b + 1` witness of `O → T`), `I = Q ⊳ W`,
    `J = Q ⊳ P`, `M = I ⊳ J = Q ⊳ (W ⊳ P)`, `QA → QC`, and the **7-column 2-row zigzag `(7.5)`**! -/
theorem closure2_reading_to_guarded {s : Nat} {R : RowSystem s} (bd : BaseData R)
    {P : PreorderedParams bd} (φ : Formula (P.prod (LabelPairParams bd)))
    (hb1H : readPrefixLen φ + 1 ≤ bd.H) (isPos : Bool) :
    PrefixTest.FinCloses (pastTrialContext bd φ)
      (liftTrialRead (readSignTest bd isPos) ::
       liftTrialGuarded (PrefixTest.reject (guardedSign φ isPos)) ::
       trialLowPremises bd P)
      0 := by
  let b := readPrefixLen φ
  have hbH : b ≤ bd.H := Nat.le_of_lt hb1H
  have hb_bounds := readPrefixLen_bounds φ
  let B_sign := guardedSign φ isPos
  let R_sign := readSignTest bd isPos
  have hKB_rk_b : 1 + B_sign.rk ≤ b := by have := guardedSign_rk_le φ isPos; zomega
  intro ch q hq ⟨⟨O_col, U_col, P_row, p_param, d, c, x_U, y_U,
      _hbH, hBO, hP, hO_PO, hPO_U, hU_T, hPU0, hp_val, hd_val, hc_val, hdc, hPdc,
      hx_U, hy_U, hrange, hq1, hq2, hq3, hq4, hq5⟩⟩ hall
  let PO_col := actSeq R P_row O_col
  let lam := mkSource P b O_col P_row p_param d c
  let T := ch.col 0
  have hav_T : Avail bd T := ch.avail_zero
  have hlam : SourceValid bd P b lam :=
    pastWitness_sourceValid hbH hBO hP hO_PO hp_val hd_val hc_val hdc hPdc
  have hO_T : Edge R bd.H O_col T := Edge.trans (Edge.trans hO_PO hPO_U) hU_T
  have hPO_T : Edge R bd.H PO_col T := Edge.trans hPO_U hU_T
  -- Extract reading witness `W` at `T` (`reading.tex` line 284):
  have hT0_s : T 0 < s := hav_T.isCol.entry_lt_sat (Nat.zero_le bd.H)
  have hU0_lt_T0 : U_col 0 < T 0 := by
    have := hPO_U.2.1.entry_le_entry (Nat.zero_le bd.H) (Nat.le_refl bd.H)
    have := hU_T.2.2.1; zomega
  have hPOb_lt_U0 : PO_col b < U_col 0 := by
    have := hO_PO.2.1.entry_le_entry hbH (Nat.le_refl bd.H)
    have := hPO_U.2.2.1; zomega
  have hO0_lt_PO0 : O_col 0 < PO_col 0 := by
    have := hO_PO.1.entry_le_entry (Nat.zero_le bd.H) (Nat.le_refl bd.H)
    have := hO_PO.2.2.1; zomega
  have hPO0_le_POb : PO_col 0 ≤ PO_col b := hO_PO.2.1.entry_le_entry (Nat.zero_le b) hbH
  have hr_lt_T0 : lam.r b < T 0 := by
    dsimp [RecordSource.r, lam, mkSource]; simp only [clampPrefix, Nat.le_refl, ↓reduceIte]; zomega
  have hrange_T : InReadRange lam q.2.2.1 q.2.2.2.2 := by
    refine ⟨?_, ?_⟩
    · rw [hq3, (hx_U.slot_legal (InAct.id bd) (by rw [R.act_id _ (by zomega)]; zomega) hT0_s).2,
        actCell_id hx_U.cell_valid]
      exact hrange.1
    · rw [hq5, (hy_U.slot_legal (InAct.id bd) (by rw [R.act_id _ (by zomega)]; zomega) hT0_s).2,
        actCell_id hy_U.cell_valid]
      exact hrange.2
  have hR_at_T : R_sign.holds (mkRecord bd φ lam (T 0), (q.2.2.1, q.2.2.2.2)) T := by
    have hr := hall (liftTrialRead R_sign) (List.Mem.head _)
    change R_sign.holds (q.2.1, (q.2.2.1, q.2.2.2.2)) T at hr
    rwa [hq2] at hr
  have hKB_at_T : (PrefixTest.reject B_sign).holds (q.1, (q.2.2.2.1, q.2.2.2.2)) T :=
    hall (liftTrialGuarded (PrefixTest.reject B_sign)) (List.Mem.tail _ (List.Mem.head _))
  obtain ⟨W, hWin, hfixW_c, hWO0, hWO1, hWCb, hcmd⟩ :=
    (readSign_iff_witness bd φ isPos hlam (hav_T.isCol.take (by zomega : 2 ≤ bd.H))
      hr_lt_T0 hq.2.2.1 hq.2.2.2.2 hrange_T).mp hR_at_T
  -- Choose position `b + 1` witness `Q` of `O_col → T` (`reading.tex` lines 286–292):
  obtain ⟨Q, hfixQ_O0, hmatchQ, hcapQ⟩ := hO_T.2.2.2 (b + 1) (by zomega) hb1H
  have hQin : InAct bd Q := R.fix_mono (by zomega) hfixQ_O0
  have hQO : ∀ i, i ≤ b → R.act Q (lam.O i) = T i := by
    intro i hi
    dsimp [lam, mkSource]; simp [clampPrefix, hi, hmatchQ i (by zomega)]
  have hTb1_s : T (b + 1) < s := hav_T.isCol.entry_lt_sat hb1H
  have hQTb_s : R.act Q (T b) < s := by
    have hcapQ' : R.act Q (T b) ≤ T (b + 1) := by simpa using hcapQ
    zomega
  have hQT2_s : R.act Q (T 2) < s :=
    Nat.lt_of_le_of_lt (R.act_mono Q (hav_T.isCol.entry_le_entry (by zomega : 2 ≤ b) hbH)
      (Nat.le_of_lt (hav_T.isCol.entry_lt_sat hbH))) hQTb_s
  let A := actSeq R W lam.O
  let C := actSeq R W lam.PO
  let QA := actSeq R Q A
  let QC := actSeq R Q C
  let I := R.bat Q W
  let J := R.bat Q P_row
  let M := R.bat I J
  have hIin : InAct bd I := hQin.bat hWin
  have hJin : InAct bd J := hQin.bat hP
  have hMin : InAct bd M := hIin.bat hJin
  have hM_eq : M = R.bat Q (R.bat W P_row) := R.zigzag_M_eq Q W P_row
  have hQCb_lt_QT2 : QC b < R.act Q (T 2) :=
    R.act_strict_of_target_lt_sat Q hWCb (Nat.le_of_lt (hav_T.isCol.entry_lt_sat (by zomega : 2 ≤ bd.H))) hQT2_s
  have hQCb_s : QC b < s := Nat.lt_trans hQCb_lt_QT2 hQT2_s
  -- Prefix-level equations `I T_i = QA_i`, `J T_i = Q PO_i`, `M (QA_i) = QC_i` (`reading.tex` line 299):
  have hIT_eq : ∀ i, i ≤ b → R.act I (T i) = QA i := by
    intro i hi
    rw [← hQO i hi]
    exact R.act_bat_act Q W (Nat.le_of_lt (hlam.edge_b.1.entry_lt_sat hi))
  have hJT_eq : ∀ i, i ≤ b → R.act J (T i) = R.act Q (PO_col i) := by
    intro i hi
    have hOi_eq : lam.O i = O_col i := by dsimp [lam, mkSource]; simp [clampPrefix, hi]
    rw [← hQO i hi, hOi_eq]
    exact R.act_bat_act Q P_row (Nat.le_of_lt (hO_PO.1.entry_lt_sat (Nat.le_trans hi hbH)))
  have hMQA_eq : ∀ i, i ≤ b → R.act M (QA i) = QC i := by
    intro i hi
    have hOi_eq : lam.O i = O_col i := by dsimp [lam, mkSource]; simp [clampPrefix, hi]
    have hPOi_eq : lam.PO i = PO_col i := by dsimp [lam, mkSource, PO_col]; simp [clampPrefix, hi]
    dsimp [QA, QC, A, C, actSeq]
    rw [hOi_eq, hPOi_eq]
    exact R.zigzag_M_act Q W P_row (Nat.le_of_lt (hO_PO.1.entry_lt_sat (Nat.le_trans hi hbH)))
  have hQA0_eq : QA 0 = R.act Q (T 0) := by dsimp [QA, A, actSeq]; rw [hWO0]
  have hQA1_eq : QA 1 = R.act Q (T 1) := by dsimp [QA, A, actSeq]; rw [hWO1]
  -- Prefix edge `QA → QC` of height `b` via `Edge.act (R.comp Q W)` (`reading.tex` lines 306–311):
  have hQA_QC : Edge R b QA QC := by
    have hQW_POb_s : R.act (R.comp Q W) (lam.PO b) < s := by
      rw [R.act_comp Q W _ (Nat.le_of_lt hlam.r_lt_sat)]; exact hQCb_s
    have he := Edge.act (R.comp Q W) hlam.edge_b hQW_POb_s
    have h1 : actSeq R (R.comp Q W) lam.O = QA := by
      funext i; dsimp [QA, A, actSeq]
      by_cases hi : i ≤ b
      · exact R.act_comp Q W _ (Nat.le_of_lt (hlam.edge_b.1.entry_lt_sat hi))
      · rw [hlam.clamp_O i (by zomega), R.act_sat, R.act_sat, R.act_sat]
    have h2 : actSeq R (R.comp Q W) lam.PO = QC := by
      funext i; dsimp [QC, C, actSeq]
      by_cases hi : i ≤ b
      · exact R.act_comp Q W _ (Nat.le_of_lt (hlam.edge_b.2.1.entry_lt_sat hi))
      · rw [hlam.clamp_PO i (by zomega), R.act_sat, R.act_sat, R.act_sat]
    rwa [h1, h2] at he
  have hQA0_s : QA 0 < s := hQA_QC.1.entry_lt_sat (Nat.zero_le b)
  have hQA1_s : QA 1 < s := hQA_QC.1.entry_lt_sat (by zomega : 1 ≤ b)
  have hQC0_s : QC 0 < s := hQA_QC.2.1.entry_lt_sat (Nat.zero_le b)
  have hQA0_lt_QC0 : QA 0 < QC 0 := by
    have := hQA_QC.1.entry_le_entry (Nat.zero_le b) (Nat.le_refl b)
    have := hQA_QC.2.2.1; zomega
  have hB_QA0 : bd.B bd.H < QA 0 := by
    rw [hQA0_eq]; have := R.act_infl Q (T 0) (by zomega); have := hav_T.above_base; zomega
  -- Pass `I`-image of `K B_sign` from `QA` to `QC` (`reading.tex` lines 302–311):
  have hITb_s : R.act I (T b) < s := by
    rw [hIT_eq b (Nat.le_refl b)]; exact hQA_QC.1.2
  have hIKB_IT := (PrefixTest.reject B_sign).cov hav_T.above_base
    (hav_T.isCol.take (Nat.le_trans hKB_rk_b hbH))
    ⟨hq.1, hq.2.2.2.1, hq.2.2.2.2⟩ hIin
    (Nat.lt_of_le_of_lt (R.act_mono I (hav_T.isCol.entry_le_entry hKB_rk_b hbH)
      (Nat.le_of_lt (hav_T.isCol.entry_lt_sat hbH))) hITb_s)
    hKB_at_T
  have hIKB_QA : (PrefixTest.reject B_sign).holds
      (P.sys.slot (T 0) q.1 (QA 0) I,
       (poolSlot (T 0) q.2.2.2.1 (QA 0) I, poolSlot (T 0) q.2.2.2.2 (QA 0) I)) QA := by
    have ht0 : R.act I (T 0) = QA 0 := hIT_eq 0 (Nat.zero_le b)
    change (PrefixTest.reject B_sign).holds
      (P.sys.slot (T 0) q.1 (R.act I (T 0)) I,
       (poolSlot (T 0) q.2.2.2.1 (R.act I (T 0)) I, poolSlot (T 0) q.2.2.2.2 (R.act I (T 0)) I))
      (actSeq R I T) at hIKB_IT
    rw [ht0] at hIKB_IT
    exact (PrefixTest.reject B_sign).ext_eq
      (fun i hi => hIT_eq i (Nat.le_trans hi hKB_rk_b)) hIKB_IT
  have hIp_val : P.sys.ValidAt (QA 0) (P.sys.slot (T 0) q.1 (QA 0) I) :=
    P.sys.slot_valid hq.1 hIin (by rw [hIT_eq 0 (Nat.zero_le b)]; exact Nat.le_refl _) hQA0_s
  have hIx'_QA_leg : IsLegalLabel bd (QA 0) (poolSlot (T 0) q.2.2.2.1 (QA 0) I) :=
    (hq.2.2.2.1.slot_legal hIin (by rw [hIT_eq 0 (Nat.zero_le b)]; exact Nat.le_refl _) hQA0_s).1
  have hIy_QA_leg : IsLegalLabel bd (QA 0) (poolSlot (T 0) q.2.2.2.2 (QA 0) I) :=
    (hq.2.2.2.2.slot_legal hIin (by rw [hIT_eq 0 (Nat.zero_le b)]; exact Nat.le_refl _) hQA0_s).1
  have hKB_QC := pass_prefix_edge (PrefixTest.reject B_sign) hB_QA0 hQA_QC hKB_rk_b
    (p := (P.sys.slot (T 0) q.1 (QA 0) I,
      (poolSlot (T 0) q.2.2.2.1 (QA 0) I, poolSlot (T 0) q.2.2.2.2 (QA 0) I)))
    ⟨hIp_val, hIx'_QA_leg, hIy_QA_leg⟩ hIKB_QA
  -- Extract low qualifications of `x_T`, `x'`, `y_T` at `T`:
  have hlow_xT : ∀ H ∈ lowQualTests bd, H.holds q.2.2.1 T :=
    fun H hH => hall (liftTrialXT H) (List.Mem.tail _ (List.Mem.tail _
      (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hH))))))
  have hlow_x' : ∀ H ∈ lowQualTests bd, H.holds q.2.2.2.1 T :=
    fun H hH => hall (liftTrialXPrime H) (List.Mem.tail _ (List.Mem.tail _
      (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hH))))))
  have hlow_yT : ∀ H ∈ lowQualTests bd, H.holds q.2.2.2.2 T :=
    fun H hH => hall (liftTrialYT H) (List.Mem.tail _ (List.Mem.tail _
      (List.mem_append_right _ (List.mem_append_right _ (List.mem_map_of_mem hH)))))
  -- Define all intermediate labels at `QA 0` (and `Q PO_0` for `J x_T`):
  let Qx_QA  := poolSlot (T 0) q.2.2.1 (QA 0) Q
  let x_QA   := poolSlot (T 0) q.2.2.1 (QA 0) R.id
  let Ix_QA  := poolSlot (T 0) q.2.2.1 (QA 0) I
  let Jx_QPO := poolSlot (T 0) q.2.2.1 (R.act Q (PO_col 0)) J
  let Jx_QA  := poolSlot (R.act Q (PO_col 0)) Jx_QPO (QA 0) R.id
  let Qx'_QA := poolSlot (T 0) q.2.2.2.1 (QA 0) Q
  let x'_QA  := poolSlot (T 0) q.2.2.2.1 (QA 0) R.id
  let Ix'_QA := poolSlot (T 0) q.2.2.2.1 (QA 0) I
  let Qy_QA  := poolSlot (T 0) q.2.2.2.2 (QA 0) Q
  let y_QA   := poolSlot (T 0) q.2.2.2.2 (QA 0) R.id
  let Iy_QA  := poolSlot (T 0) q.2.2.2.2 (QA 0) I
  have hT0_le_QA0 : T 0 ≤ QA 0 := by rw [hQA0_eq]; exact R.act_infl Q (T 0) (by zomega)
  have hQPO0_lt_QA0 : R.act Q (PO_col 0) < QA 0 := by
    rw [hQA0_eq]
    exact R.act_strict_of_target_lt_sat Q (by zomega : PO_col 0 < T 0) (by zomega)
      (by rw [← hQA0_eq]; exact hQA0_s)
  have hQPO1_lt_QA0 : R.act Q (PO_col 1) < QA 0 := by
    have hPO1_lt_T0 : PO_col 1 < T 0 := by
      have := hO_PO.2.1.entry_le_entry (by zomega : 1 ≤ bd.H) (Nat.le_refl bd.H)
      have := hPO_T.2.2.1; zomega
    rw [hQA0_eq]
    exact R.act_strict_of_target_lt_sat Q hPO1_lt_T0 (by zomega) (by rw [← hQA0_eq]; exact hQA0_s)
  have hQx_QA_leg : IsLegalLabel bd (QA 0) Qx_QA :=
    (hq.2.2.1.slot_legal hQin (by rw [hQA0_eq]; exact Nat.le_refl _) hQA0_s).1
  have hx_QA_leg : IsLegalLabel bd (QA 0) x_QA :=
    (hq.2.2.1.slot_legal (InAct.id bd) (by rw [R.act_id _ (by zomega)]; exact hT0_le_QA0) hQA0_s).1
  have hIx_QA_leg : IsLegalLabel bd (QA 0) Ix_QA :=
    (hq.2.2.1.slot_legal hIin (by rw [hIT_eq 0 (Nat.zero_le b)]; exact Nat.le_refl _) hQA0_s).1
  have hJx_QPO_leg : IsLegalLabel bd (R.act Q (PO_col 0)) Jx_QPO :=
    (hq.2.2.1.slot_legal hJin (by rw [hJT_eq 0 (Nat.zero_le b)]; exact Nat.le_refl _)
      (Nat.lt_trans hQPO0_lt_QA0 hQA0_s)).1
  have hJx_QA_leg : IsLegalLabel bd (QA 0) Jx_QA :=
    (hJx_QPO_leg.slot_legal (InAct.id bd)
      (by rw [R.act_id _ (by zomega)]; exact Nat.le_of_lt hQPO0_lt_QA0) hQA0_s).1
  have hQx'_QA_leg : IsLegalLabel bd (QA 0) Qx'_QA :=
    (hq.2.2.2.1.slot_legal hQin (by rw [hQA0_eq]; exact Nat.le_refl _) hQA0_s).1
  have hx'_QA_leg : IsLegalLabel bd (QA 0) x'_QA :=
    (hq.2.2.2.1.slot_legal (InAct.id bd) (by rw [R.act_id _ (by zomega)]; exact hT0_le_QA0) hQA0_s).1
  have hQy_QA_leg : IsLegalLabel bd (QA 0) Qy_QA :=
    (hq.2.2.2.2.slot_legal hQin (by rw [hQA0_eq]; exact Nat.le_refl _) hQA0_s).1
  have hy_QA_leg : IsLegalLabel bd (QA 0) y_QA :=
    (hq.2.2.2.2.slot_legal (InAct.id bd) (by rw [R.act_id _ (by zomega)]; exact hT0_le_QA0) hQA0_s).1
  -- Transport low qualifications from `T` to `QA` via `Q`, `I`, `Q ⊳ Q`, and `Q ⊳ D_1` (`reading.tex` lines 336–348):
  have hT_pre1 : IsPrefix s 1 T := hav_T.isCol.take (by zomega : 1 ≤ bd.H)
  have hQA_pre1 : IsPrefix s 1 QA := hQA_QC.1.take (by zomega : 1 ≤ b)
  have hcov_low_Q : ∀ {X : Label s R}, IsLegalLabel bd (T 0) X →
      (∀ H ∈ lowQualTests bd, H.holds X T) →
      ∀ H ∈ lowQualTests bd, H.holds (poolSlot (T 0) X (QA 0) Q) QA := by
    intro X hX hl H hH
    have hrk : H.rk ≤ 1 := by have := PrefixTest.mem_rk_le_maxRank hH; rw [maxRank_lowQual] at this; exact this
    have hc := H.cov hav_T.above_base (hT_pre1.take hrk) hX hQin
      (Nat.lt_of_le_of_lt (R.act_mono Q (hT_pre1.entry_le_entry hrk (Nat.le_refl 1)) (Nat.le_of_lt hT_pre1.2))
        (by rw [← hQA1_eq]; exact hQA1_s)) (hl H hH)
    change H.holds (poolSlot (T 0) X (R.act Q (T 0)) Q) (actSeq R Q T) at hc
    rw [← hQA0_eq] at hc
    refine H.ext_eq (fun i hi => ?_) hc
    have hi1 : i ≤ 1 := Nat.le_trans hi hrk
    match i, hi1 with
    | 0, _ => exact hQA0_eq.symm
    | 1, _ => exact hQA1_eq.symm
  have hcov_low_I : ∀ {X : Label s R}, IsLegalLabel bd (T 0) X →
      (∀ H ∈ lowQualTests bd, H.holds X T) →
      ∀ H ∈ lowQualTests bd, H.holds (poolSlot (T 0) X (QA 0) I) QA := by
    intro X hX hl H hH
    have hrk : H.rk ≤ 1 := by have := PrefixTest.mem_rk_le_maxRank hH; rw [maxRank_lowQual] at this; exact this
    have hc := H.cov hav_T.above_base (hT_pre1.take hrk) hX hIin
      (Nat.lt_of_le_of_lt (R.act_mono I (hT_pre1.entry_le_entry hrk (Nat.le_refl 1)) (Nat.le_of_lt hT_pre1.2))
        (by rw [hIT_eq 1 (by zomega)]; exact hQA1_s)) (hl H hH)
    change H.holds (poolSlot (T 0) X (R.act I (T 0)) I) (actSeq R I T) at hc
    rw [hIT_eq 0 (Nat.zero_le b)] at hc
    exact H.ext_eq (fun i hi => hIT_eq i (Nat.le_trans hi (by zomega))) hc
  -- `Q ⊳ Q` fixes `T 0` and maps `(T 0, T 1)` to `(QA 0, QA 1)` (`reading.tex` line 301 & 337):
  have hfix_QQ : R.Fix (R.bat Q Q) (T 0) := by
    have hQO0 : R.act Q (O_col 0) = T 0 := hmatchQ 0 (by zomega)
    rw [← hQO0]
    exact R.fix_bat Q Q (Nat.le_of_lt (hO_T.1.entry_lt_sat (Nat.zero_le bd.H))) hfixQ_O0
  have hQQ0 : R.act (R.bat Q Q) (T 0) = QA 0 := by
    rw [← hmatchQ 0 (by zomega), R.act_self_bat Q
      (Nat.le_of_lt (hO_T.1.entry_lt_sat (Nat.zero_le bd.H))), hmatchQ 0 (by zomega), hQA0_eq]
  have hQQ1 : R.act (R.bat Q Q) (T 1) ≤ QA 1 := by
    rw [← hmatchQ 1 (by zomega), R.act_self_bat Q
      (Nat.le_of_lt (hO_T.1.entry_lt_sat (by zomega : 1 ≤ bd.H))), hmatchQ 1 (by zomega), hQA1_eq]
    exact Nat.le_refl _
  have hlow_x_QA  := pass_lowQual_via_row hav_T.above_base hT_pre1 hQA_pre1 hq.2.2.1 (hQin.bat hQin) hfix_QQ hQQ0 hQQ1 hlow_xT
  have hlow_x'_QA := pass_lowQual_via_row hav_T.above_base hT_pre1 hQA_pre1 hq.2.2.2.1 (hQin.bat hQin) hfix_QQ hQQ0 hQQ1 hlow_x'
  have hlow_y_QA  := pass_lowQual_via_row hav_T.above_base hT_pre1 hQA_pre1 hq.2.2.2.2 (hQin.bat hQin) hfix_QQ hQQ0 hQQ1 hlow_yT
  have hlow_Qx_QA  := hcov_low_Q hq.2.2.1 hlow_xT
  have hlow_Qx'_QA := hcov_low_Q hq.2.2.2.1 hlow_x'
  have hlow_Qy_QA  := hcov_low_Q hq.2.2.2.2 hlow_yT
  have hlow_Ix_QA  := hcov_low_I hq.2.2.1 hlow_xT
  have hlow_Ix'_QA := hcov_low_I hq.2.2.2.1 hlow_x'
  have hlow_Iy_QA  := hcov_low_I hq.2.2.2.2 hlow_yT
  -- Low qualification of `Jx_QA` via `J` to `QPO`, then `Q ⊳ D_1` to `QA` (`reading.tex` lines 341–348):
  have hQPO_pre1 : IsPrefix s 1 (actSeq R Q PO_col) :=
    (hPO_T.1.take (by zomega : 1 ≤ bd.H)).act R Q (Nat.lt_trans hQPO1_lt_QA0 hQA0_s)
  have hlow_Jx_QPO : ∀ H ∈ lowQualTests bd, H.holds Jx_QPO (actSeq R Q PO_col) := by
    intro H hH
    have hrk : H.rk ≤ 1 := by have := PrefixTest.mem_rk_le_maxRank hH; rw [maxRank_lowQual] at this; exact this
    have hc := H.cov hav_T.above_base (hT_pre1.take hrk) hq.2.2.1 hJin
      (Nat.lt_of_le_of_lt (R.act_mono J (hT_pre1.entry_le_entry hrk (Nat.le_refl 1)) (Nat.le_of_lt hT_pre1.2))
        (by rw [hJT_eq 1 (by zomega)]; exact Nat.lt_trans hQPO1_lt_QA0 hQA0_s)) (hlow_xT H hH)
    change H.holds (poolSlot (T 0) q.2.2.1 (R.act J (T 0)) J) (actSeq R J T) at hc
    rw [hJT_eq 0 (Nat.zero_le b)] at hc
    exact H.ext_eq (fun i hi => hJT_eq i (Nat.le_trans hi (by zomega))) hc
  obtain ⟨D1, hfixD1, hmatchD1, hcapD1⟩ := hPO_T.2.2.2 1 (by decide) (by zomega)
  have hD1in : InAct bd D1 := R.fix_mono (by zomega) hfixD1
  have hfix_QD1 : R.Fix (R.bat Q D1) (actSeq R Q PO_col 0) :=
    R.fix_bat Q D1 (Nat.le_of_lt (hPO_T.1.entry_lt_sat (Nat.zero_le bd.H))) hfixD1
  have hQD1_0 : R.act (R.bat Q D1) (actSeq R Q PO_col 0) = QA 0 := by
    dsimp [actSeq]
    rw [R.act_bat_act Q D1 (Nat.le_of_lt (hPO_T.1.entry_lt_sat (Nat.zero_le bd.H))),
      hmatchD1 0 (by decide), hQA0_eq]
  have hQD1_1 : R.act (R.bat Q D1) (actSeq R Q PO_col 1) ≤ QA 1 := by
    dsimp [actSeq]
    rw [R.act_bat_act Q D1 (Nat.le_of_lt (hPO_T.1.entry_lt_sat (by zomega : 1 ≤ bd.H))), hQA1_eq]
    have hPO1_le_T0 : PO_col 1 ≤ T 0 := by
      have := hPO_T.1.entry_le_entry (by zomega : 1 ≤ bd.H) (Nat.le_refl bd.H)
      have := hPO_T.2.2.1; zomega
    have hD1_PO1 : R.act D1 (PO_col 1) ≤ T 1 :=
      Nat.le_trans (R.act_mono D1 hPO1_le_T0 (by zomega)) hcapD1
    exact R.act_mono Q hD1_PO1 (Nat.le_of_lt (hav_T.isCol.entry_lt_sat (by zomega : 1 ≤ bd.H)))
  have hB_QPO0 : bd.B bd.H < actSeq R Q PO_col 0 := by
    dsimp [actSeq]; have := R.act_infl Q (PO_col 0) (by zomega); zomega
  have hlow_Jx_QA := pass_lowQual_via_row hB_QPO0 hQPO_pre1 hQA_pre1 hJx_QPO_leg
    (hQin.bat hD1in) hfix_QD1 hQD1_0 hQD1_1 hlow_Jx_QPO
  -- Define the 7 columns `u_0, u_1, u_2, u_3, u_4, u_5, u_6` of `(7.5)` (`\eqref{six}`) at `QC 0`:
  let top0 := poolSlot (QA 0) Qx_QA (QC 0) M
  let top1 := poolSlot (QA 0) x_QA  (QC 0) M
  let top2 := poolSlot (QA 0) Ix_QA (QC 0) M
  let top3 := poolSlot (QA 0) Jx_QA (QC 0) R.id
  let top4 := poolSlot (QA 0) Qx'_QA (QC 0) R.id
  let top5 := poolSlot (QA 0) x'_QA  (QC 0) R.id
  let top6 := poolSlot (QA 0) Ix'_QA (QC 0) R.id
  let bot0 := poolSlot (QA 0) Qy_QA (QC 0) R.id
  let bot1 := poolSlot (QA 0) y_QA  (QC 0) R.id
  let bot2 := poolSlot (QA 0) Iy_QA (QC 0) R.id
  let u1 : Label s R × Label s R := (top1, bot1)
  let u2 : Label s R × Label s R := (top2, bot2)
  let u3 : Label s R × Label s R := (top3, bot2)
  let u4 : Label s R × Label s R := (top4, bot2)
  let u5 : Label s R × Label s R := (top5, bot2)
  let u6 : Label s R × Label s R := (top6, bot2)
  have hMQA0 : R.act M (QA 0) = QC 0 := hMQA_eq 0 (Nat.zero_le b)
  have htop1_leg : IsLegalLabel bd (QC 0) top1 :=
    (hx_QA_leg.slot_legal hMin (by rw [hMQA0]; exact Nat.le_refl _) hQC0_s).1
  have htop2_leg : IsLegalLabel bd (QC 0) top2 :=
    (hIx_QA_leg.slot_legal hMin (by rw [hMQA0]; exact Nat.le_refl _) hQC0_s).1
  have htop3_leg : IsLegalLabel bd (QC 0) top3 :=
    (hJx_QA_leg.slot_legal (InAct.id bd) (by rw [R.act_id _ (by zomega)]; exact Nat.le_of_lt hQA0_lt_QC0) hQC0_s).1
  have htop4_leg : IsLegalLabel bd (QC 0) top4 :=
    (hQx'_QA_leg.slot_legal (InAct.id bd) (by rw [R.act_id _ (by zomega)]; exact Nat.le_of_lt hQA0_lt_QC0) hQC0_s).1
  have htop5_leg : IsLegalLabel bd (QC 0) top5 :=
    (hx'_QA_leg.slot_legal (InAct.id bd) (by rw [R.act_id _ (by zomega)]; exact Nat.le_of_lt hQA0_lt_QC0) hQC0_s).1
  have htop6_leg : IsLegalLabel bd (QC 0) top6 :=
    (hIx'_QA_leg.slot_legal (InAct.id bd) (by rw [R.act_id _ (by zomega)]; exact Nat.le_of_lt hQA0_lt_QC0) hQC0_s).1
  have hbot1_leg : IsLegalLabel bd (QC 0) bot1 :=
    (hy_QA_leg.slot_legal (InAct.id bd) (by rw [R.act_id _ (by zomega)]; exact Nat.le_of_lt hQA0_lt_QC0) hQC0_s).1
  have hbot2_leg : IsLegalLabel bd (QC 0) bot2 :=
    (hIy_QA_leg.slot_legal (InAct.id bd) (by rw [R.act_id _ (by zomega)]; exact Nat.le_of_lt hQA0_lt_QC0) hQC0_s).1
  -- Low qualifications of `top1..top6` and `bot1..bot2` at `QC`:
  have hcov_low_M : ∀ {X : Label s R}, IsLegalLabel bd (QA 0) X →
      (∀ H ∈ lowQualTests bd, H.holds X QA) →
      ∀ H ∈ lowQualTests bd, H.holds (poolSlot (QA 0) X (QC 0) M) QC := by
    intro X hX hl H hH
    have hrk : H.rk ≤ 1 := by have := PrefixTest.mem_rk_le_maxRank hH; rw [maxRank_lowQual] at this; exact this
    have hQC1_s : QC 1 < s := hQA_QC.2.1.entry_lt_sat (by zomega : 1 ≤ b)
    have hc := H.cov hB_QA0 (hQA_pre1.take hrk) hX hMin
      (Nat.lt_of_le_of_lt (R.act_mono M (hQA_pre1.entry_le_entry hrk (Nat.le_refl 1)) (by zomega))
        (by rw [hMQA_eq 1 (by zomega)]; exact hQC1_s)) (hl H hH)
    change H.holds (poolSlot (QA 0) X (R.act M (QA 0)) M) (actSeq R M QA) at hc
    rw [hMQA0] at hc
    exact H.ext_eq (fun i hi => hMQA_eq i (Nat.le_trans hi (by zomega))) hc
  have hpass_low_QC : ∀ {X : Label s R}, IsLegalLabel bd (QA 0) X →
      (∀ H ∈ lowQualTests bd, H.holds X QA) →
      ∀ H ∈ lowQualTests bd, H.holds (poolSlot (QA 0) X (QC 0) R.id) QC := by
    intro X hX hl H hH
    have hrk : H.rk ≤ b := by have := PrefixTest.mem_rk_le_maxRank hH; rw [maxRank_lowQual] at this; zomega
    exact pass_prefix_edge H hB_QA0 hQA_QC hrk hX (hl H hH)
  have hlow_top1 := hcov_low_M hx_QA_leg hlow_x_QA
  have hlow_top2 := hcov_low_M hIx_QA_leg hlow_Ix_QA
  have hlow_top3 := hpass_low_QC hJx_QA_leg hlow_Jx_QA
  have hlow_top4 := hpass_low_QC hQx'_QA_leg hlow_Qx'_QA
  have hlow_top5 := hpass_low_QC hx'_QA_leg hlow_x'_QA
  have hlow_top6 := hpass_low_QC hIx'_QA_leg hlow_Ix'_QA
  have hlow_bot1 := hpass_low_QC hy_QA_leg hlow_y_QA
  have hlow_bot2 := hpass_low_QC hIy_QA_leg hlow_Iy_QA
  have mkPairLow : ∀ {a b_l : Label s R},
      (∀ H ∈ lowQualTests bd, H.holds a QC) →
      (∀ H ∈ lowQualTests bd, H.holds b_l QC) →
      ∀ H ∈ pairLowQualTests bd, H.holds (a, b_l) QC := by
    intro a b_l ha hb_l H hH
    rcases List.mem_append.mp hH with h1 | h2
    · rcases List.mem_map.mp h1 with ⟨A, hA, rfl⟩; exact ha A hA
    · rcases List.mem_map.mp h2 with ⟨A, hA, rfl⟩; exact hb_l A hA
  -- Cell fixation by `Q` and `I = Q ⊳ W` (`reading.tex` lines 326–329):
  obtain ⟨pc, Ac, hc_eq, hc_val_pos⟩ := hlam.c_pos
  have hO0_cl : lam.O 0 = O_col 0 := by dsimp [lam, mkSource]; simp [clampPrefix]
  rw [hO0_cl] at hc_val_pos
  rw [hc_eq] at hfixW_c
  have hfixQ_Ac : R.Fix Q Ac.a0 :=
    R.fix_mono (by dsimp [CellValid] at hc_val_pos; zomega) hfixQ_O0
  have hQAc0 : R.act Q Ac.a0 = Ac.a0 :=
    hfixQ_O0 Ac.a0 (by dsimp [CellValid] at hc_val_pos; zomega)
  have hfixI_Ac : R.Fix I Ac.a0 := by
    have hf := R.fix_bat Q W (by dsimp [CellValid] at hc_val_pos; zomega) hfixW_c
    rwa [hQAc0] at hf
  have hU0_s : U_col 0 < s := by zomega
  have hcx_U_lt : CellLt (poolCell x_U) (.pos pc Ac) := by
    have := (hrange.both_lt_c hlam (by
      dsimp [RecordSource.r, lam, mkSource]; simp only [clampPrefix, Nat.le_refl, ↓reduceIte]; zomega)
      hU0_s hx_U).1
    rwa [hc_eq] at this
  have hcx_T_eq : poolCell q.2.2.1 = poolCell x_U := by
    rw [hq3, (hx_U.slot_legal (InAct.id bd) (by rw [R.act_id _ (by zomega)]; zomega) hT0_s).2,
      actCell_id hx_U.cell_valid]
  have hcy_T_lt : CellLt (poolCell q.2.2.2.2) (.pos pc Ac) := by
    rw [hq5, (hy_U.slot_legal (InAct.id bd) (by rw [R.act_id _ (by zomega)]; zomega) hT0_s).2,
      actCell_id hy_U.cell_valid]
    have := hrange.2; rwa [hc_eq] at this
  have hcx'_lt : CellLt (poolCell q.2.2.2.1) (.pos pc Ac) := by
    rw [hq4, (hx_U.slot_legal hP (by rw [hPU0]; exact Nat.le_refl _) hT0_s).2]
    have hPd_val : CellValid bd (T 0) (actCell R P_row d) :=
      (hd_val.act hP (Nat.le_refl _) (hO_PO.2.1.entry_lt_sat (Nat.zero_le bd.H))).mono_time
        (by zomega) hT0_s
    have hPx_le_Pd : CellLe (actCell R P_row (poolCell x_U)) (actCell R P_row d) :=
      (cellLe_act_iff hx_U.cell_valid (hd_val.mono_time (by zomega) hU0_s)
        (by rw [hPU0]; exact hT0_s)).mpr hrange.1
    have hPdc' : CellLt (actCell R P_row d) (.pos pc Ac) := by
      have : lam.c = c := rfl; rw [this] at hc_eq; rwa [hc_eq] at hPdc
    exact CellValid.le_lt_trans
      (hx_U.cell_valid.act hP (by rw [hPU0]; exact Nat.le_refl _) hT0_s)
      hPd_val (hc_val_pos.mono_time (by zomega) hT0_s) hPx_le_Pd hPdc'
  have hcx_T_lt : CellLt (poolCell q.2.2.1) (.pos pc Ac) := by rw [hcx_T_eq]; exact hcx_U_lt
  have hJx_cell_lt : CellLt (poolCell Jx_QPO) (.pos pc Ac) := by
    dsimp [Jx_QPO]
    rw [(hq.2.2.1.slot_legal hJin (by rw [hJT_eq 0 (Nat.zero_le b)]; exact Nat.le_refl _)
      (Nat.lt_trans hQPO0_lt_QA0 hQA0_s)).2]
    -- Since `Q` fixes `poolCell q.2.2.1` and `actCell R P_row (poolCell q.2.2.1)`, `J = Q ⊳ P_row` agrees with `P_row`!
    have hQfix1 : actCell R Q (poolCell q.2.2.1) = poolCell q.2.2.1 :=
      actCell_fix_of_lt_pos hq.2.2.1.cell_valid (hc_val_pos.mono_time (by zomega) hT0_s) hcx_T_lt hfixQ_Ac
    have hPx_T_lt : CellLt (actCell R P_row (poolCell q.2.2.1)) (.pos pc Ac) := by
      rw [hcx_T_eq]
      have h1 : poolCell q.2.2.2.1 = actCell R P_row (poolCell x_U) := by
        rw [hq4, (hx_U.slot_legal hP (by rw [hPU0]; exact Nat.le_refl _) hT0_s).2]
      rwa [← h1]

    have hcell_O0 : CellValid bd (O_col 0) (poolCell q.2.2.1) := by
      cases hc0 : poolCell q.2.2.1 with
      | bot => exact ⟨hBO, by zomega⟩
      | pos px Ax =>
        rw [hc0] at hcx_T_lt; dsimp [CellLt] at hcx_T_lt
        have hv := hq.2.2.1.cell_valid; rw [hc0] at hv
        dsimp [CellValid] at hv hc_val_pos ⊢; zomega
    have hPcell_PO0 : CellValid bd (PO_col 0) (actCell R P_row (poolCell q.2.2.1)) :=
      hcell_O0.act hP (Nat.le_refl _) (hO_PO.2.1.entry_lt_sat (Nat.zero_le bd.H))
    have hQfix2' : actCell R Q (actCell R P_row (poolCell q.2.2.1)) =
        actCell R P_row (poolCell q.2.2.1) :=
      actCell_fix_of_lt_pos hPcell_PO0
        (hc_val_pos.mono_time (by zomega) (hO_PO.2.1.entry_lt_sat (Nat.zero_le bd.H)))
        hPx_T_lt hfixQ_Ac
    rw [← hQfix1, ← actCell_comp hcell_O0 J Q, R.bat_comp_self Q P_row,
      actCell_comp hcell_O0 Q P_row, hQfix2']
    exact hPx_T_lt
  -- Prove all 6 `LabelLe` / `PairLe` comparisons of `(7.5)` (`\eqref{six}`, `reading.tex` lines 317–334):
  have hc_T : CellValid bd (T 0) (.pos pc Ac) := hc_val_pos.mono_time (by zomega) hT0_s
  -- 1. `Qx_QA ≼ x_QA` and `Qy_QA ≼ y_QA` -> `u_0 ≼ u_1`:
  have hle_Qx_x : LabelLe bd (QA 0) Qx_QA x_QA := by
    have hb0 := lemma61_back_order hq.2.2.1 hQin
      (actCell_fix_of_lt_pos hq.2.2.1.cell_valid hc_T hcx_T_lt hfixQ_Ac)
      (by rw [← hQA0_eq]; exact hQA0_s)
    simpa [Qx_QA, x_QA, hQA0_eq] using hb0
  have hle_Qy_y : LabelLe bd (QA 0) Qy_QA y_QA := by
    have hb0 := lemma61_back_order hq.2.2.2.2 hQin
      (actCell_fix_of_lt_pos hq.2.2.2.2.cell_valid hc_T hcy_T_lt hfixQ_Ac)
      (by rw [← hQA0_eq]; exact hQA0_s)
    simpa [Qy_QA, y_QA, hQA0_eq] using hb0
  have htop_0_1 : LabelLe bd (QC 0) top0 top1 :=
    LabelLe.slot hQx_QA_leg hx_QA_leg hle_Qx_x hMin (by rw [hMQA0]; exact Nat.le_refl _) hQC0_s
  have hbot_0_1 : LabelLe bd (QC 0) bot0 bot1 :=
    LabelLe.slot hQy_QA_leg hy_QA_leg hle_Qy_y (InAct.id bd)
      (by rw [R.act_id _ (by zomega)]; exact Nat.le_of_lt hQA0_lt_QC0) hQC0_s
  -- 2. `Ix_QA ≼ x_QA` and `Iy_QA ≼ y_QA` -> `u_2 ≼ u_1`:
  have hIT0 : R.act I (T 0) = QA 0 := hIT_eq 0 (Nat.zero_le b)
  have hle_Ix_x : LabelLe bd (QA 0) Ix_QA x_QA := by
    have hb0 := lemma61_back_order hq.2.2.1 hIin
      (actCell_fix_of_lt_pos hq.2.2.1.cell_valid hc_T hcx_T_lt hfixI_Ac)
      (by rw [hIT0]; exact hQA0_s)
    dsimp [T] at hIT0 Ix_QA x_QA ⊢; simpa [Ix_QA, x_QA, hIT0] using hb0
  have hle_Iy_y : LabelLe bd (QA 0) Iy_QA y_QA := by
    have hb0 := lemma61_back_order hq.2.2.2.2 hIin
      (actCell_fix_of_lt_pos hq.2.2.2.2.cell_valid hc_T hcy_T_lt hfixI_Ac)
      (by rw [hIT0]; exact hQA0_s)
    dsimp [T] at hIT0 Iy_QA y_QA ⊢; simpa [Iy_QA, y_QA, hIT0] using hb0
  have htop_2_1 : LabelLe bd (QC 0) top2 top1 :=
    LabelLe.slot hIx_QA_leg hx_QA_leg hle_Ix_x hMin (by rw [hMQA0]; exact Nat.le_refl _) hQC0_s
  have hbot_2_1 : LabelLe bd (QC 0) bot2 bot1 :=
    LabelLe.slot hIy_QA_leg hy_QA_leg hle_Iy_y (InAct.id bd)
      (by rw [R.act_id _ (by zomega)]; exact Nat.le_of_lt hQA0_lt_QC0) hQC0_s
  -- 3. `top2 = M(I x_T) = I(J x_T) ≼ ((J x_T)|_{QA_0})|_{QC_0} = top3` (`reading.tex` lines 314, 329):
  have hI_QPO0 : R.act I (R.act Q (PO_col 0)) = QC 0 := by
    have hPO0_cl : lam.PO 0 = PO_col 0 := by dsimp [lam, mkSource, PO_col]; simp [clampPrefix]
    dsimp [I, QC, C, actSeq]
    rw [hPO0_cl]
    exact R.act_bat_act Q W (Nat.le_of_lt (hO_PO.2.1.entry_lt_sat (Nat.zero_le bd.H)))
  have htop_2_3 : LabelLe bd (QC 0) top2 top3 := by
    have hb_Jx := lemma61_back_order hJx_QPO_leg hIin
      (actCell_fix_of_lt_pos hJx_QPO_leg.cell_valid
        (hc_val_pos.mono_time (by have := R.act_infl Q (PO_col 0) (Nat.le_of_lt (hO_PO.2.1.entry_lt_sat (Nat.zero_le bd.H))); zomega)
          (Nat.lt_trans hQPO0_lt_QA0 hQA0_s))
        hJx_cell_lt hfixI_Ac)
      (by rw [hI_QPO0]; exact hQC0_s)
    rw [hI_QPO0] at hb_Jx
    have hlhs : poolSlot (R.act Q (PO_col 0)) Jx_QPO (QC 0) I = top2 := by
      dsimp [Jx_QPO, top2, Ix_QA]
      rw [hq.2.2.1.slot_comp hJin hIin (by rw [hJT_eq 0 (Nat.zero_le b)]; exact Nat.le_refl _)
          (by rw [hI_QPO0]; exact Nat.le_refl _) hQC0_s,
        hq.2.2.1.slot_comp hIin hMin (by rw [hIT0]; exact Nat.le_refl _)
          (by rw [hMQA0]; exact Nat.le_refl _) hQC0_s,
        R.bat_comp_self I J]
    have hrhs : poolSlot (R.act Q (PO_col 0)) Jx_QPO (QC 0) R.id = top3 := by
      dsimp [top3, Jx_QA]
      rw [hJx_QPO_leg.slot_comp (InAct.id bd) (InAct.id bd)
        (by rw [R.act_id _ (by zomega)]; exact Nat.le_of_lt hQPO0_lt_QA0)
        (by rw [R.act_id _ (by zomega)]; exact Nat.le_of_lt hQA0_lt_QC0) hQC0_s,
        R.comp_id]
    rwa [hlhs, hrhs] at hb_Jx
  -- 4. `top4 = (Q x')|_{QC_0} ≼ ((J x_T)|_{QA_0})|_{QC_0} = top3` (`reading.tex` lines 330–333):
  have hQU0_lt_QA0 : R.act Q (U_col 0) < QA 0 := by
    rw [hQA0_eq]; exact R.act_strict_of_target_lt_sat Q hU0_lt_T0 (by zomega) (by rw [← hQA0_eq]; exact hQA0_s)
  have hJ_QU0 : R.act J (R.act Q (U_col 0)) = QA 0 := by
    dsimp [J]; rw [R.act_bat_act Q P_row (by zomega), hPU0, hQA0_eq]
  have htop_4_3 : LabelLe bd (QC 0) top4 top3 := by
    have hb_xU := lemma61_back_order hx_U hQin
      (actCell_fix_of_lt_pos hx_U.cell_valid (hc_val_pos.mono_time (by zomega) hU0_s) hcx_U_lt hfixQ_Ac)
      (Nat.lt_trans hQU0_lt_QA0 hQA0_s)
    have hJ_step := LabelLe.slot
      (hx_U.slot_legal hQin (Nat.le_refl _) (Nat.lt_trans hQU0_lt_QA0 hQA0_s)).1
      (hx_U.slot_legal (InAct.id bd) (by rw [R.act_id _ (by zomega)]; exact R.act_infl Q _ (by zomega))
        (Nat.lt_trans hQU0_lt_QA0 hQA0_s)).1
      hb_xU hJin (by rw [hJ_QU0]; exact Nat.le_refl _) hQA0_s
    have hlhs : poolSlot (R.act Q (U_col 0)) (poolSlot (U_col 0) x_U (R.act Q (U_col 0)) Q) (QA 0) J = Qx'_QA := by
      dsimp [Qx'_QA]; rw [hq4,
        hx_U.slot_comp hQin hJin (Nat.le_refl _) (by rw [hJ_QU0]; exact Nat.le_refl _) hQA0_s,
        hx_U.slot_comp hP hQin (by rw [hPU0]; exact Nat.le_refl _)
          (by rw [hQA0_eq]; exact Nat.le_refl _) hQA0_s,
        R.bat_comp_self Q P_row]
    have hrhs : poolSlot (R.act Q (U_col 0)) (poolSlot (U_col 0) x_U (R.act Q (U_col 0)) R.id) (QA 0) J = Jx_QA := by
      dsimp [Jx_QA, Jx_QPO]; rw [hq3,
        hx_U.slot_comp (InAct.id bd) hJin (by rw [R.act_id _ (by zomega)]; exact R.act_infl Q _ (by zomega))
          (by rw [hJ_QU0]; exact Nat.le_refl _) hQA0_s,
        (hx_U.slot_legal (InAct.id bd) (by rw [R.act_id _ (by zomega)]; exact Nat.le_of_lt hU0_lt_T0) hT0_s).1.slot_comp
          hJin (InAct.id bd) (by rw [hJT_eq 0 (Nat.zero_le b)]; exact Nat.le_refl _)
          (by rw [R.act_id _ (by zomega)]; exact Nat.le_of_lt hQPO0_lt_QA0) hQA0_s,
        hx_U.slot_comp (InAct.id bd) (InAct.id bd |>.comp hJin)
          (by rw [R.act_id _ (by zomega)]; exact Nat.le_of_lt hU0_lt_T0)
          (by rw [R.act_comp R.id J _ (Nat.le_of_lt hT0_s), R.act_id _ (by rw [hJT_eq 0 (Nat.zero_le b)]; exact Nat.le_of_lt (Nat.lt_trans hQPO0_lt_QA0 hQA0_s)), hJT_eq 0 (Nat.zero_le b)]; exact Nat.le_of_lt hQPO0_lt_QA0)
          hQA0_s,
        R.id_comp, R.comp_id]
    rw [hlhs, hrhs] at hJ_step
    exact LabelLe.slot hQx'_QA_leg hJx_QA_leg hJ_step (InAct.id bd)
      (by rw [R.act_id _ (by zomega)]; exact Nat.le_of_lt hQA0_lt_QC0) hQC0_s
  -- 5. `Qx'_QA ≼ x'_QA` -> `u_4 ≼ u_5`:
  have hle_Qx'_x' : LabelLe bd (QA 0) Qx'_QA x'_QA := by
    have hb0 := lemma61_back_order hq.2.2.2.1 hQin
      (actCell_fix_of_lt_pos hq.2.2.2.1.cell_valid hc_T hcx'_lt hfixQ_Ac)
      (by rw [← hQA0_eq]; exact hQA0_s)
    simpa [Qx'_QA, x'_QA, hQA0_eq] using hb0
  have htop_4_5 : LabelLe bd (QC 0) top4 top5 :=
    LabelLe.slot hQx'_QA_leg hx'_QA_leg hle_Qx'_x' (InAct.id bd)
      (by rw [R.act_id _ (by zomega)]; exact Nat.le_of_lt hQA0_lt_QC0) hQC0_s
  -- 6. `Ix'_QA ≼ x'_QA` -> `u_6 ≼ u_5`:
  have hle_Ix'_x' : LabelLe bd (QA 0) Ix'_QA x'_QA := by
    have hb0 := lemma61_back_order hq.2.2.2.1 hIin
      (actCell_fix_of_lt_pos hq.2.2.2.1.cell_valid hc_T hcx'_lt hfixI_Ac)
      (by rw [hIT0]; exact hQA0_s)
    dsimp [T] at hIT0 Ix'_QA x'_QA ⊢; simpa [Ix'_QA, x'_QA, hIT0] using hb0
  have htop_6_5 : LabelLe bd (QC 0) top6 top5 :=
    LabelLe.slot hIx'_QA_leg hx'_QA_leg hle_Ix'_x' (InAct.id bd)
      (by rw [R.act_id _ (by zomega)]; exact Nat.le_of_lt hQA0_lt_QC0) hQC0_s
  -- Match `(top0, bot0)` and the `QC` parameter of `hKB_QC` with `hcmd Q hQin hQT2_s` (`reading.tex` lines 293–295):
  have hWP_T0 : R.act (R.bat W P_row) (T 0) = C 0 := by
    rw [← hWO0, hO0_cl]; dsimp [C, actSeq, lam, mkSource, clampPrefix]
    exact R.act_bat_act W P_row (by zomega)
  have hT0_le_C0 : T 0 ≤ C 0 := by rw [← hWP_T0]; exact R.act_infl (R.bat W P_row) (T 0) (by zomega)
  have hC0_s : C 0 < s := by
    have hle : C 0 ≤ C b := by
      dsimp [C, actSeq]
      exact R.act_mono W (hlam.edge_b.2.1.entry_le_entry (Nat.zero_le b) (Nat.le_refl b))
        (Nat.le_of_lt hlam.r_lt_sat)
    have hT2_s : T 2 < s := hav_T.isCol.entry_lt_sat (by zomega : 2 ≤ bd.H)
    have hCb : C b < T 2 := hWCb
    zomega
  have hu0_eq : (LabelPairSys bd).actParam (C 0)
      (poolSlot (T 0) q.2.2.1 (C 0) (R.bat W P_row),
       poolSlot (T 0) q.2.2.2.2 (C 0) R.id) Q = (top0, bot0) := by
    apply Prod.ext
    · change poolSlot (C 0) (poolSlot (ch.col 0 0) q.2.2.1 (C 0) (R.bat W P_row)) (R.act Q (C 0)) Q =
        poolSlot (QA 0) (poolSlot (ch.col 0 0) q.2.2.1 (QA 0) Q) (R.act Q (C 0)) M
      have hQC0_s' : R.act Q (C 0) < s := hQC0_s
      rw [hq.2.2.1.slot_comp (hWin.bat hP) hQin (by rw [hWP_T0]; exact Nat.le_refl _)
          (Nat.le_refl _) hQC0_s',
        hq.2.2.1.slot_comp hQin hMin (by rw [hQA0_eq]; exact Nat.le_refl _)
          (by change R.act M (QA 0) ≤ QC 0; rw [hMQA0]; exact Nat.le_refl _) hQC0_s',
        hM_eq, R.bat_comp_self Q (R.bat W P_row)]
    · change poolSlot (C 0) (poolSlot (ch.col 0 0) q.2.2.2.2 (C 0) R.id) (R.act Q (C 0)) Q =
        poolSlot (QA 0) (poolSlot (ch.col 0 0) q.2.2.2.2 (QA 0) Q) (R.act Q (C 0)) R.id
      have hQC0_s' : R.act Q (C 0) < s := hQC0_s
      rw [hq.2.2.2.2.slot_comp (InAct.id bd) hQin
          (by rw [R.act_id _ (by zomega)]; exact hT0_le_C0) (Nat.le_refl _) hQC0_s',
        hq.2.2.2.2.slot_comp hQin (InAct.id bd)
          (by rw [hQA0_eq]; exact Nat.le_refl _)
          (by rw [R.act_id _ (by zomega)]; exact Nat.le_of_lt hQA0_lt_QC0) hQC0_s',
        R.comp_id, R.id_comp]
  have hp_QC_eq : P.sys.extParam (QA 0) (P.sys.slot (T 0) q.1 (QA 0) I) (QC 0) =
      P.sys.actParam (C 0) (P.sys.slot (lam.O 0) lam.p_param (C 0) W) Q := by
    dsimp [lam, mkSource]
    have hcl0 : clampPrefix s b O_col 0 = O_col 0 := by simp [clampPrefix]
    rw [hcl0, hq1]
    unfold SlotSystem.extParam SlotSystem.actParam
    have hQO0_T0 : R.act Q (O_col 0) = T 0 := hmatchQ 0 (by zomega)
    have hp_Q_eq : P.sys.slot (O_col 0) p_param (T 0) R.id =
        P.sys.slot (O_col 0) p_param (T 0) Q :=
      (P.sys.slot_fix hp_val hQin hfixQ_O0 (by rw [hQO0_T0]; exact Nat.le_refl _) hT0_s).symm
    rw [hp_Q_eq,
      P.sys.slot_comp (P.sys.slot_valid hp_val hQin (by rw [hQO0_T0]; exact Nat.le_refl _) hT0_s)
        hIin (InAct.id bd) (by rw [hIT0]; exact Nat.le_refl _)
        (by rw [R.act_id _ (by zomega)]; exact Nat.le_of_lt hQA0_lt_QC0) hQC0_s,
      R.id_comp,
      P.sys.slot_comp hp_val hQin hIin (by rw [hQO0_T0]; exact Nat.le_refl _)
        (by rw [hIT0]; exact Nat.le_of_lt hQA0_lt_QC0) hQC0_s,
      P.sys.slot_comp hp_val hWin hQin (by rw [← hO0_cl, hWO0]; exact hT0_le_C0)
        (Nat.le_refl _) hQC0_s,
      R.bat_comp_self Q W]
    rfl
  apply hcmd Q hQin hQT2_s
  refine ⟨u1, u2, u3, u4, u5, u6,
    ⟨htop1_leg, hbot1_leg⟩, ⟨htop2_leg, hbot2_leg⟩, ⟨htop3_leg, hbot2_leg⟩,
    ⟨htop4_leg, hbot2_leg⟩, ⟨htop5_leg, hbot2_leg⟩, ⟨htop6_leg, hbot2_leg⟩,
    ?_,
    mkPairLow hlow_top1 hlow_bot1,
    mkPairLow hlow_top2 hlow_bot2,
    mkPairLow hlow_top3 hlow_bot2,
    mkPairLow hlow_top4 hlow_bot2,
    mkPairLow hlow_top5 hlow_bot2,
    mkPairLow hlow_top6 hlow_bot2,
    ?_⟩
  · change CostChain6 bd (QC 0) ((LabelPairSys bd).actParam (C 0) (poolSlot (T 0) q.2.2.1 (C 0) (R.bat W P_row), poolSlot (T 0) q.2.2.2.2 (C 0) R.id) Q) u1 u2 u3 u4 u5 u6
    rw [hu0_eq]
    exact ⟨⟨htop_0_1, hbot_0_1⟩, ⟨htop_2_1, hbot_2_1⟩,
           ⟨htop_2_3, LabelLe.refl hbot2_leg⟩, ⟨htop_4_3, LabelLe.refl hbot2_leg⟩,
           ⟨htop_4_5, LabelLe.refl hbot2_leg⟩, ⟨htop_6_5, LabelLe.refl hbot2_leg⟩⟩
  · change (PrefixTest.reject B_sign).holds
      (P.sys.extParam (QA 0) (P.sys.slot (T 0) q.1 (QA 0) I) (QC 0), (top6, bot2)) QC at hKB_QC
    rwa [hp_QC_eq] at hKB_QC

/-! ### `Proposition 7.4` (`qualification`, `reading.tex` lines 210–221 & 352–381) -/

/-- Parallel compression of Closure 1 (`reading.tex` lines 353–355, 368–370):
    At `T` (under `pastTrialContext bd φ`), two rejections `K R^+, K R^-` close in
    **`N + 2 + g` edges** (`= N + g + 2`, where `g = guardBound φ`, `N = zigzagBound g`). -/
theorem dual_rejections_clash_at_T {s : Nat} {R : RowSystem s} (bd : BaseData R)
    {P : PreorderedParams bd} (φ : Formula (P.prod (LabelPairParams bd)))
    (hbH : readPrefixLen φ ≤ bd.H) :
    PrefixTest.FinCloses (pastTrialContext bd φ)
      (liftTrialRead (PrefixTest.reject (readPosTest bd)) ::
       liftTrialRead (PrefixTest.reject (readNegTest bd)) ::
       trialLowPremises bd P)
      (zigzagBound (guardBound φ) + guardBound φ + 2) := by
  let g := guardBound φ
  let N := zigzagBound g
  have hb_bounds := readPrefixLen_bounds φ
  have hH_KRp : (liftTrialRead (P := P.sys) (PrefixTest.reject (readPosTest bd))).rk ≤ bd.H := by
    show 1 + 2 ≤ bd.H; zomega
  have hH_KRn : (liftTrialRead (P := P.sys) (PrefixTest.reject (readNegTest bd))).rk ≤ bd.H := by
    show 1 + 2 ≤ bd.H; zomega
  have hH_KBp : 1 + (guardedPos φ).rk ≤ bd.H := by zomega
  have hH_KBn : 1 + (guardedNeg φ).rk ≤ bd.H := by zomega
  have hKB_pos : PrefixTest.FinConseq (pastTrialContext bd φ)
      (liftTrialRead (PrefixTest.reject (readPosTest bd)) :: trialLowPremises bd P)
      (PrefixTest.reject (liftTrialGuarded (guardedPos φ))) ((N + 1) + 1) := by
    apply PrefixTest.lemma53_compression_reject (pastTrialContext bd φ)
      (liftTrialRead (PrefixTest.reject (readPosTest bd)) :: trialLowPremises bd P)
      (liftTrialGuarded (guardedPos φ)) (N + 1)
    · intro G hG
      rcases List.mem_cons.mp hG with rfl | hr
      · exact hH_KRp
      · exact trialLowPremises_rk bd P G hr
    · exact hH_KBp
    · intro ch0 q0 hq0 hctx0 hΓ0 hB0
      exact closure1_guarded_to_reading bd φ hbH true ch0 q0 hq0 hctx0 (fun G hG => by
        rcases List.mem_cons.mp hG with rfl | h1
        · exact hB0
        · exact hΓ0 G h1)
  have hKB_neg : PrefixTest.FinConseq (pastTrialContext bd φ)
      (liftTrialRead (PrefixTest.reject (readNegTest bd)) :: trialLowPremises bd P)
      (PrefixTest.reject (liftTrialGuarded (guardedNeg φ))) ((N + 1) + 1) := by
    apply PrefixTest.lemma53_compression_reject (pastTrialContext bd φ)
      (liftTrialRead (PrefixTest.reject (readNegTest bd)) :: trialLowPremises bd P)
      (liftTrialGuarded (guardedNeg φ)) (N + 1)
    · intro G hG
      rcases List.mem_cons.mp hG with rfl | hr
      · exact hH_KRn
      · exact trialLowPremises_rk bd P G hr
    · exact hH_KBn
    · intro ch0 q0 hq0 hctx0 hΓ0 hB0
      exact closure1_guarded_to_reading bd φ hbH false ch0 q0 hq0 hctx0 (fun G hG => by
        rcases List.mem_cons.mp hG with rfl | h1
        · exact hB0
        · exact hΓ0 G h1)
  intro ch q hq hctx hall
  let ch1 := ch.take (m' := (N + 1) + 1) (by zomega)
  let ch2 := ch.drop ((N + 1) + 1) g (by zomega)
  have hctx1 := (pastTrialContext bd φ).take ch (by zomega : (N + 1) + 1 ≤ N + g + 2) hctx
  have hKBp_1 := hKB_pos ch1 q hq hctx1 (fun G hG => by
    rcases List.mem_cons.mp hG with rfl | hr
    · exact hall _ (List.Mem.head _)
    · exact hall G (List.Mem.tail _ (List.Mem.tail _ hr)))
  have hKBn_1 := hKB_neg ch1 q hq hctx1 (fun G hG => by
    rcases List.mem_cons.mp hG with rfl | hr
    · exact hall _ (List.Mem.tail _ (List.Mem.head _))
    · exact hall G (List.Mem.tail _ (List.Mem.tail _ hr)))
  let t0 := ch.col 0 0
  let t1 := ch.col ((N + 1) + 1) 0
  have hav1 := ch.avail_at (by zomega : (N + 1) + 1 ≤ N + g + 2)
  have h01 := ch.time_le (Nat.zero_le _) (by zomega : (N + 1) + 1 ≤ N + g + 2)
  have hs1 := hav1.isCol.entry_lt_sat (Nat.zero_le bd.H)
  let p1 := P.sys.extParam t0 q.1 t1
  let x'1 := poolSlot t0 q.2.2.2.1 t1 R.id
  let y1 := poolSlot t0 q.2.2.2.2 t1 R.id
  apply (guarded_complementary φ hH_KBp hH_KBn).2 ch2 (p1, (x'1, y1))
    ⟨P.sys.extParam_valid hq.1 h01 hs1,
     (LabelSlotSystem bd).extParam_valid hq.2.2.2.1 h01 hs1,
     (LabelSlotSystem bd).extParam_valid hq.2.2.2.2 h01 hs1⟩
    trivial
  intro G hG
  rcases List.mem_cons.mp hG with rfl | h1
  · exact hKBp_1
  · rcases List.mem_cons.mp h1 with rfl | h2
    · exact hKBn_1
    · rcases List.mem_append.mp h2 with hQ | hlow
      · rcases List.mem_map.mp hQ with ⟨Qp, hQp, rfl⟩
        exact PrefixTest.pass_chain Qp ch1 (Nat.le_trans (P.qual_rk Qp hQp) bd.hH) hq.1
          (hall (liftTrialParam Qp) (List.Mem.tail _ (List.Mem.tail _
            (List.mem_append_left _ (List.mem_map_of_mem hQp)))))
      · rcases List.mem_map.mp hlow with ⟨B, hB, rfl⟩
        rcases List.mem_append.mp hB with h3 | h4
        · rcases List.mem_map.mp h3 with ⟨H, hH, rfl⟩
          have hrk : H.rk ≤ bd.H := by have := PrefixTest.mem_rk_le_maxRank hH; rw [maxRank_lowQual] at this; zomega
          exact PrefixTest.pass_chain H ch1 hrk hq.2.2.2.1
            (hall (liftTrialXPrime H) (List.Mem.tail _ (List.Mem.tail _
              (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hH)))))))
        · rcases List.mem_map.mp h4 with ⟨H, hH, rfl⟩
          have hrk : H.rk ≤ bd.H := by have := PrefixTest.mem_rk_le_maxRank hH; rw [maxRank_lowQual] at this; zomega
          exact PrefixTest.pass_chain H ch1 hrk hq.2.2.2.2
            (hall (liftTrialYT H) (List.Mem.tail _ (List.Mem.tail _
              (List.mem_append_right _ (List.mem_append_right _ (List.mem_map_of_mem hH))))))

/-- Parallel compression of Closure 2 + branching on `(B^+, B^-)` (`reading.tex` lines 353–358, 370–374):
    At `T` (under `pastTrialContext bd φ`), two readings `R^+, R^-` close in **`2 * g + 3` edges**
    (which is `≤ N + g + 2`). -/
theorem dual_readings_clash_at_T {s : Nat} {R : RowSystem s} (bd : BaseData R)
    {P : PreorderedParams bd} (φ : Formula (P.prod (LabelPairParams bd)))
    (hb1H : readPrefixLen φ + 1 ≤ bd.H) :
    PrefixTest.FinCloses (pastTrialContext bd φ)
      (liftTrialRead (readPosTest bd) ::
       liftTrialRead (readNegTest bd) ::
       trialLowPremises bd P)
      (2 * guardBound φ + 3) := by
  let g := guardBound φ
  have hb_bounds := readPrefixLen_bounds φ
  have hH_Rp : (liftTrialRead (P := P.sys) (readPosTest bd)).rk ≤ bd.H := by show 2 ≤ bd.H; zomega
  have hH_Rn : (liftTrialRead (P := P.sys) (readNegTest bd)).rk ≤ bd.H := by show 2 ≤ bd.H; zomega
  have hH_KBp : 1 + (guardedPos φ).rk ≤ bd.H := by zomega
  have hH_KBn : 1 + (guardedNeg φ).rk ≤ bd.H := by zomega
  have hH_KKBp : 1 + (1 + (guardedPos φ).rk) ≤ bd.H := by zomega
  have hH_KKBn : 1 + (1 + (guardedNeg φ).rk) ≤ bd.H := by zomega
  have hKKB_pos : PrefixTest.FinConseq (pastTrialContext bd φ)
      (liftTrialRead (readPosTest bd) :: trialLowPremises bd P)
      (PrefixTest.reject (liftTrialGuarded (PrefixTest.reject (guardedPos φ)))) 1 := by
    apply PrefixTest.lemma53_compression_reject (pastTrialContext bd φ)
      (liftTrialRead (readPosTest bd) :: trialLowPremises bd P)
      (liftTrialGuarded (PrefixTest.reject (guardedPos φ))) 0
    · intro G hG
      rcases List.mem_cons.mp hG with rfl | hr
      · exact hH_Rp
      · exact trialLowPremises_rk bd P G hr
    · exact hH_KKBp
    · intro ch0 q0 hq0 hctx0 hΓ0 hKB0
      exact closure2_reading_to_guarded bd φ hb1H true ch0 q0 hq0 hctx0 (fun G hG => by
        rcases List.mem_cons.mp hG with rfl | h1
        · exact hΓ0 _ (List.Mem.head _)
        · rcases List.mem_cons.mp h1 with rfl | h2
          · exact hKB0
          · exact hΓ0 G (List.Mem.tail _ h2))
  have hKKB_neg : PrefixTest.FinConseq (pastTrialContext bd φ)
      (liftTrialRead (readNegTest bd) :: trialLowPremises bd P)
      (PrefixTest.reject (liftTrialGuarded (PrefixTest.reject (guardedNeg φ)))) 1 := by
    apply PrefixTest.lemma53_compression_reject (pastTrialContext bd φ)
      (liftTrialRead (readNegTest bd) :: trialLowPremises bd P)
      (liftTrialGuarded (PrefixTest.reject (guardedNeg φ))) 0
    · intro G hG
      rcases List.mem_cons.mp hG with rfl | hr
      · exact hH_Rn
      · exact trialLowPremises_rk bd P G hr
    · exact hH_KKBn
    · intro ch0 q0 hq0 hctx0 hΓ0 hKB0
      exact closure2_reading_to_guarded bd φ hb1H false ch0 q0 hq0 hctx0 (fun G hG => by
        rcases List.mem_cons.mp hG with rfl | h1
        · exact hΓ0 _ (List.Mem.head _)
        · rcases List.mem_cons.mp h1 with rfl | h2
          · exact hKB0
          · exact hΓ0 G (List.Mem.tail _ h2))
  -- Branching closure on `(B^+, B^-)` against `K K B^+, K K B^-` in `(g + 1) + 1 + g = 2g + 2` edges:
  let PU_sys := P.sys.prod (LabelPairSys bd)
  let Γ_kk : List (PrefixTest PU_sys) :=
    PrefixTest.reject (PrefixTest.reject (guardedPos φ)) ::
    PrefixTest.reject (PrefixTest.reject (guardedNeg φ)) ::
    guardedLowPremises P
  have hH_low : ∀ G ∈ guardedLowPremises P, G.rk ≤ bd.H := by
    intro G hG
    rcases List.mem_append.mp hG with h1 | h2
    · rcases List.mem_map.mp h1 with ⟨A, hA, rfl⟩
      exact Nat.le_trans (P.qual_rk A hA) bd.hH
    · rcases List.mem_map.mp h2 with ⟨B, hB, rfl⟩
      rcases List.mem_append.mp hB with h3 | h4 <;>
      · rcases List.mem_map.mp ‹_› with ⟨C, hC, rfl⟩
        have := PrefixTest.mem_rk_le_maxRank hC; rw [maxRank_lowQual] at this
        change C.rk ≤ bd.H; zomega
  have hH_Γkk : ∀ G ∈ Γ_kk, G.rk ≤ bd.H := by
    intro G hG
    rcases List.mem_cons.mp hG with rfl | h1
    · exact hH_KKBp
    · rcases List.mem_cons.mp h1 with rfl | h2
      · exact hH_KKBn
      · exact hH_low G h2
  have hcomp := guarded_complementary φ hH_KBp hH_KBn
  have hbranch_p : PrefixTest.FinCloses (PrefixTest.ChainContext.trivial PU_sys)
      (guardedPos φ :: Γ_kk) (g + 1) := by
    have hKBn_gen : PrefixTest.FinConseq (PrefixTest.ChainContext.trivial PU_sys)
        (guardedPos φ :: guardedLowPremises P) (PrefixTest.reject (guardedNeg φ)) (g + 1) := by
      apply PrefixTest.lemma53_compression_reject (PrefixTest.ChainContext.trivial PU_sys)
        (guardedPos φ :: guardedLowPremises P) (guardedNeg φ) g
      · intro G hG
        rcases List.mem_cons.mp hG with rfl | hr
        · zomega
        · exact hH_low G hr
      · exact hH_KBn
      · intro ch0 q0 hq0 _ h0 hBn0
        exact hcomp.1 ch0 q0 hq0 trivial (fun G hG => by
          rcases List.mem_cons.mp hG with rfl | h1
          · exact h0 _ (List.Mem.head _)
          · rcases List.mem_cons.mp h1 with rfl | h2
            · exact hBn0
            · exact h0 G (List.Mem.tail _ h2))
    intro chB qB hqB _ hallB
    have hKBn_end := hKBn_gen chB qB hqB trivial (fun G hG => by
      rcases List.mem_cons.mp hG with rfl | hr
      · exact hallB _ (List.Mem.head _)
      · exact hallB G (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ hr))))
    have hKKBn_end := PrefixTest.pass_chain (PrefixTest.reject (PrefixTest.reject (guardedNeg φ)))
      chB hH_KKBn hqB (hallB _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
    have hav_end := chB.avail_at (Nat.le_refl (g + 1))
    exact PrefixTest.reject_close_immediate (PrefixTest.reject (guardedNeg φ))
      (hav_end.isCol.take hH_KKBn)
      (PU_sys.extParam_valid hqB (chB.time_le (Nat.zero_le _) (Nat.le_refl _))
        (hav_end.isCol.entry_lt_sat (Nat.zero_le bd.H)))
      hKKBn_end hKBn_end
  have hbranch_n : PrefixTest.FinCloses (PrefixTest.ChainContext.trivial PU_sys)
      (guardedNeg φ :: Γ_kk) (g + 1) := by
    have hKBp_gen : PrefixTest.FinConseq (PrefixTest.ChainContext.trivial PU_sys)
        (guardedNeg φ :: guardedLowPremises P) (PrefixTest.reject (guardedPos φ)) (g + 1) := by
      apply PrefixTest.lemma53_compression_reject (PrefixTest.ChainContext.trivial PU_sys)
        (guardedNeg φ :: guardedLowPremises P) (guardedPos φ) g
      · intro G hG
        rcases List.mem_cons.mp hG with rfl | hr
        · zomega
        · exact hH_low G hr
      · exact hH_KBp
      · intro ch0 q0 hq0 _ h0 hBp0
        exact hcomp.1 ch0 q0 hq0 trivial (fun G hG => by
          rcases List.mem_cons.mp hG with rfl | h1
          · exact hBp0
          · rcases List.mem_cons.mp h1 with rfl | h2
            · exact h0 _ (List.Mem.head _)
            · exact h0 G (List.Mem.tail _ h2))
    intro chB qB hqB _ hallB
    have hKBp_end := hKBp_gen chB qB hqB trivial (fun G hG => by
      rcases List.mem_cons.mp hG with rfl | hr
      · exact hallB _ (List.Mem.head _)
      · exact hallB G (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ hr))))
    have hKKBp_end := PrefixTest.pass_chain (PrefixTest.reject (PrefixTest.reject (guardedPos φ)))
      chB hH_KKBp hqB (hallB _ (List.Mem.tail _ (List.Mem.head _)))
    have hav_end := chB.avail_at (Nat.le_refl (g + 1))
    exact PrefixTest.reject_close_immediate (PrefixTest.reject (guardedPos φ))
      (hav_end.isCol.take hH_KKBp)
      (PU_sys.extParam_valid hqB (chB.time_le (Nat.zero_le _) (Nat.le_refl _))
        (hav_end.isCol.entry_lt_sat (Nat.zero_le bd.H)))
      hKKBp_end hKBp_end
  have hbranch_dual : PrefixTest.FinCloses (PrefixTest.ChainContext.trivial PU_sys)
      (PrefixTest.reject (guardedPos φ) :: PrefixTest.reject (guardedNeg φ) :: Γ_kk) g := by
    intro chB qB hqB _ hallB
    exact hcomp.2 chB qB hqB trivial (fun G hG => by
      rcases List.mem_cons.mp hG with rfl | h1
      · exact hallB _ (List.Mem.head _)
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact hallB _ (List.Mem.tail _ (List.Mem.head _))
        · exact hallB G (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ h2)))))
  have hkk_closes := PrefixTest.branch_closes Γ_kk (guardedPos φ) (guardedNeg φ)
    hH_Γkk hH_KBp hH_KBn hbranch_p hbranch_n hbranch_dual
  intro ch q hq hctx hall
  let ch1 := ch.take (m' := 1) (by zomega)
  let ch2 := ch.drop 1 (Nat.max (g + 1) (g + 1) + 1 + g) (by simp; zomega)
  have hctx1 := (pastTrialContext bd φ).take ch (by zomega : 1 ≤ 2 * g + 3) hctx
  have hKKBp_1 := hKKB_pos ch1 q hq hctx1 (fun G hG => by
    rcases List.mem_cons.mp hG with rfl | hr
    · exact hall _ (List.Mem.head _)
    · exact hall G (List.Mem.tail _ (List.Mem.tail _ hr)))
  have hKKBn_1 := hKKB_neg ch1 q hq hctx1 (fun G hG => by
    rcases List.mem_cons.mp hG with rfl | hr
    · exact hall _ (List.Mem.tail _ (List.Mem.head _))
    · exact hall G (List.Mem.tail _ (List.Mem.tail _ hr)))
  let t0 := ch.col 0 0
  let t1 := ch.col 1 0
  have hav1 := ch.avail_at (by zomega : 1 ≤ 2 * g + 3)
  have h01 := ch.time_le (Nat.zero_le _) (by zomega : 1 ≤ 2 * g + 3)
  have hs1 := hav1.isCol.entry_lt_sat (Nat.zero_le bd.H)
  let p1 := P.sys.extParam t0 q.1 t1
  let x'1 := poolSlot t0 q.2.2.2.1 t1 R.id
  let y1 := poolSlot t0 q.2.2.2.2 t1 R.id
  apply hkk_closes ch2 (p1, (x'1, y1))
    ⟨P.sys.extParam_valid hq.1 h01 hs1,
     (LabelSlotSystem bd).extParam_valid hq.2.2.2.1 h01 hs1,
     (LabelSlotSystem bd).extParam_valid hq.2.2.2.2 h01 hs1⟩
    trivial
  intro G hG
  rcases List.mem_cons.mp hG with rfl | h1
  · exact hKKBp_1
  · rcases List.mem_cons.mp h1 with rfl | h2
    · exact hKKBn_1
    · rcases List.mem_append.mp h2 with hQ | hlow
      · rcases List.mem_map.mp hQ with ⟨Qp, hQp, rfl⟩
        exact PrefixTest.pass_chain Qp ch1 (Nat.le_trans (P.qual_rk Qp hQp) bd.hH) hq.1
          (hall (liftTrialParam Qp) (List.Mem.tail _ (List.Mem.tail _
            (List.mem_append_left _ (List.mem_map_of_mem hQp)))))
      · rcases List.mem_map.mp hlow with ⟨B, hB, rfl⟩
        rcases List.mem_append.mp hB with h3 | h4
        · rcases List.mem_map.mp h3 with ⟨H, hH, rfl⟩
          have hrk : H.rk ≤ bd.H := by have := PrefixTest.mem_rk_le_maxRank hH; rw [maxRank_lowQual] at this; zomega
          exact PrefixTest.pass_chain H ch1 hrk hq.2.2.2.1
            (hall (liftTrialXPrime H) (List.Mem.tail _ (List.Mem.tail _
              (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hH)))))))
        · rcases List.mem_map.mp h4 with ⟨H, hH, rfl⟩
          have hrk : H.rk ≤ bd.H := by have := PrefixTest.mem_rk_le_maxRank hH; rw [maxRank_lowQual] at this; zomega
          exact PrefixTest.pass_chain H ch1 hrk hq.2.2.2.2
            (hall (liftTrialYT H) (List.Mem.tail _ (List.Mem.tail _
              (List.mem_append_right _ (List.mem_append_right _ (List.mem_map_of_mem hH))))))

/-- Synchronized-tail `ChainContext` on `LabelSlotSystem bd` at `U = ch.col 0`
    for abstracting `(x, y)` to obtain `L_0` and `D_2` (`reading.tex` lines 363–364). -/
structure SyncRecordWitness {s : Nat} {R : RowSystem s} (bd : BaseData R)
    {P : PreorderedParams bd} (φ : Formula (P.prod (LabelPairParams bd)))
    {m : Nat} (ch : AvailChain bd m) (Z_U : Label s R) : Prop where
  exists_sync :
    ∃ (O_col : Nat → Nat) (P_row : R.M) (p_param : P.sys.Carrier) (d c : RawCell),
      readPrefixLen φ + 1 ≤ bd.H ∧
      bd.B bd.H < O_col 0 ∧
      InAct bd P_row ∧
      Edge R bd.H O_col (actSeq R P_row O_col) ∧
      Edge R bd.H (actSeq R P_row O_col) (ch.col 0) ∧
      IsSyncChain P_row ch ∧
      P.sys.ValidAt (O_col 0) p_param ∧
      (∀ Qp ∈ P.qual, Qp.holds p_param O_col) ∧
      CellValid bd (O_col 0) d ∧
      CellValid bd (O_col 0) c ∧
      CellLt d c ∧
      CellLt (actCell R P_row d) c ∧
      Z_U = mkRecord bd φ (mkSource P (readPrefixLen φ) O_col P_row p_param d c) (ch.col 0 0)

@[reducible] def syncRecordContext {s : Nat} {R : RowSystem s} (bd : BaseData R)
    {P : PreorderedParams bd} (φ : Formula (P.prod (LabelPairParams bd))) :
    PrefixTest.ChainContext (LabelSlotSystem bd) where
  Ok ch Z_U := SyncRecordWitness bd φ ch Z_U
  take := fun ch hm _ ⟨⟨O_col, P_row, p_param, d, c, hb1H, hBO, hP, hO_PO, hPO_U,
      hsync, hp_val, hqualP, hd_val, hc_val, hdc, hPdc, hZ_eq⟩⟩ =>
    ⟨⟨O_col, P_row, p_param, d, c, hb1H, hBO, hP, hO_PO, hPO_U,
      hsync.take hm, hp_val, hqualP, hd_val, hc_val, hdc, hPdc, hZ_eq⟩⟩
  act := fun {m} ch {Z_U L} hL hnsat _hZ ⟨⟨O_col, P_row, p_param, d, c, hb1H, hBO, hP,
      hO_PO, hPO_U, hsync, hp_val, hqualP, hd_val, hc_val, hdc, hPdc, hZ_eq⟩⟩ => by
    let b := readPrefixLen φ
    have hbH : b ≤ bd.H := Nat.le_of_lt hb1H
    let PO_col := actSeq R P_row O_col
    let lam := mkSource P b O_col P_row p_param d c
    have hU0H_le : ch.col 0 bd.H ≤ ch.col m bd.H := by
      rcases Nat.eq_zero_or_pos m with rfl | hpos
      · exact Nat.le_refl _
      · have he := ch.edge_between hpos (Nat.le_refl m)
        have := he.2.2.1; have := he.2.1.entry_le_entry (Nat.zero_le bd.H) (Nat.le_refl bd.H); zomega
    have hTm_s : ch.col m bd.H < s := (ch.avail_at (Nat.le_refl m)).isCol.2
    have hLU_H : R.act L (ch.col 0 bd.H) < s :=
      Nat.lt_of_le_of_lt (R.act_mono L hU0H_le (by zomega)) hnsat
    have hPOH_lt : PO_col bd.H < ch.col 0 bd.H :=
      Nat.lt_of_lt_of_le hPO_U.2.2.1 (hPO_U.2.1.entry_le_entry (Nat.zero_le bd.H) (Nat.le_refl bd.H))
    have hLPO_H : R.act L (PO_col bd.H) < s :=
      Nat.lt_of_le_of_lt (R.act_mono L (Nat.le_of_lt hPOH_lt) (by zomega)) hLU_H
    have hOH_lt : O_col bd.H < PO_col bd.H :=
      Nat.lt_of_lt_of_le hO_PO.2.2.1 (hO_PO.2.1.entry_le_entry (Nat.zero_le bd.H) (Nat.le_refl bd.H))
    have hLO_H : R.act L (O_col bd.H) < s :=
      Nat.lt_of_le_of_lt (R.act_mono L (Nat.le_of_lt hOH_lt) (by zomega)) hLPO_H
    have hLO0_s : R.act L (O_col 0) < s :=
      Nat.lt_of_le_of_lt (R.act_mono L (hO_PO.1.entry_le_entry (Nat.zero_le bd.H) (Nat.le_refl bd.H)) (by zomega)) hLO_H
    have hLPO0_s : R.act L (PO_col 0) < s :=
      Nat.lt_of_le_of_lt (R.act_mono L (hO_PO.2.1.entry_le_entry (Nat.zero_le bd.H) (Nat.le_refl bd.H)) (by zomega)) hLPO_H
    have hLU0_s : R.act L (ch.col 0 0) < s :=
      Nat.lt_of_le_of_lt (R.act_mono L (hPO_U.2.1.entry_le_entry (Nat.zero_le bd.H) (Nat.le_refl bd.H)) (by zomega)) hLU_H
    have hPO_eq_bat : actSeq R (R.bat L P_row) (actSeq R L O_col) = actSeq R L PO_col := by
      funext i; dsimp [PO_col, actSeq]
      by_cases hle : O_col i ≤ s
      · exact R.act_bat_act L P_row hle
      · have h1 := R.act_ge_sat P_row (O_col i) (Nat.le_of_lt (Nat.lt_of_not_ge hle))
        have h2 := R.act_ge_sat L (O_col i) (Nat.le_of_lt (Nat.lt_of_not_ge hle))
        rw [h1, h2, R.act_sat, R.act_sat]
    have hlam : SourceValid bd P b lam :=
      pastWitness_sourceValid hbH hBO hP hO_PO hp_val hd_val hc_val hdc hPdc
    have hr_lt_U0 : lam.r b < ch.col 0 0 := by
      dsimp [RecordSource.r, lam, mkSource]; simp only [clampPrefix, Nat.le_refl, ↓reduceIte]
      have := hO_PO.2.1.entry_le_entry hbH (Nat.le_refl bd.H)
      have := hPO_U.2.2.1; zomega
    have hRP_U := prop73_record_legal bd φ hlam hr_lt_U0 (hPO_U.2.1.entry_lt_sat (Nat.zero_le bd.H))
    refine ⟨⟨actSeq R L O_col, R.bat L P_row, P.sys.actParam (O_col 0) p_param L,
      actCell R L d, actCell R L c, hb1H, ?_, hL.bat hP, ?_, ?_, hsync.act hL hnsat,
      P.sys.actParam_valid hp_val hL hLO0_s, ?_,
      hd_val.act hL (Nat.le_refl _) hLO0_s, hc_val.act hL (Nat.le_refl _) hLO0_s,
      (cellLt_act_iff hd_val hc_val hLO0_s).mpr hdc, ?_, ?_⟩⟩
    · dsimp [actSeq]; have := R.act_infl L (O_col 0) (Nat.le_of_lt (hO_PO.1.entry_lt_sat (Nat.zero_le bd.H))); zomega
    · rw [hPO_eq_bat]; exact hO_PO.act L hLPO_H
    · rw [hPO_eq_bat]; exact hPO_U.act L hLU_H
    · intro Qp hQp
      have hrkQ : Qp.rk ≤ bd.H := Nat.le_trans (P.qual_rk Qp hQp) bd.hH
      exact Qp.cov hBO (hO_PO.1.take hrkQ) hp_val hL
        (Nat.lt_of_le_of_lt (R.act_mono L (hO_PO.1.entry_le_entry hrkQ (Nat.le_refl bd.H))
          (Nat.le_of_lt hO_PO.1.2)) hLO_H)
        (hqualP Qp hQp)
    · have hbat_d : actCell R (R.bat L P_row) (actCell R L d) = actCell R L (actCell R P_row d) := by
        rw [← actCell_comp hd_val (R.bat L P_row) L, R.bat_comp_self L P_row, actCell_comp hd_val L P_row]
      rw [hbat_d]
      have hPd_val : CellValid bd (PO_col 0) (actCell R P_row d) :=
        hd_val.act hP (Nat.le_refl _) (hO_PO.2.1.entry_lt_sat (Nat.zero_le bd.H))
      have hc_PO0 : CellValid bd (PO_col 0) c :=
        hc_val.mono_time (by have := hO_PO.1.entry_le_entry (Nat.zero_le bd.H) (Nat.le_refl bd.H); have := hO_PO.2.2.1; zomega)
          (hO_PO.2.1.entry_lt_sat (Nat.zero_le bd.H))
      exact (cellLt_act_iff hPd_val hc_PO0 hLPO0_s).mpr hPdc
    · change poolSlot (ch.col 0 0) Z_U (R.act L (ch.col 0 0)) L =
        mkRecord bd φ (mkSource P b (actSeq R L O_col) (R.bat L P_row)
          (P.sys.actParam (O_col 0) p_param L) (actCell R L d) (actCell R L c)) (R.act L (ch.col 0 0))
      rw [hZ_eq, hRP_U.slot_eq (R.act L (ch.col 0 0)) L hL (Nat.le_refl _) hLU0_s]
      dsimp [b]; rw [actSource_mkSource]

/-- **`Proposition 7.4` Part 1 (`qualification`, `reading.tex` lines 211–213, 363–376)**:
    Given qualified `p_param, d, c` at `O = ch.col 0` with `d, P d < c` and `readPrefixLen φ + 1 ≤ bd.H`,
    along any synchronized chain of length **`N + g + 8` edges** starting at `O`
    (`g = guardBound φ`, `N = zigzagBound g`), the record `Z(λ, S^{N + g + 8}_0)` is a legal
    enumerated label in cell `c` and achieves **full qualification `G_Z`** (`fullQualTests bd`)! -/
theorem prop74_qualification {s : Nat} {R : RowSystem s} (bd : BaseData R)
    {P : PreorderedParams bd} (φ : Formula (P.prod (LabelPairParams bd)))
    (hb1H : readPrefixLen φ + 1 ≤ bd.H)
    (P_row : R.M) (hP : InAct bd P_row)
    (ch : AvailChain bd (zigzagBound (guardBound φ) + guardBound φ + 8))
    (hsync : IsSyncChain P_row ch)
    (p_param : P.sys.Carrier) (hp_val : P.sys.ValidAt (ch.col 0 0) p_param)
    (hqualP : ∀ Qp ∈ P.qual, Qp.holds p_param (ch.col 0))
    (d c : RawCell) (hd_val : CellValid bd (ch.col 0 0) d) (hc_val : CellValid bd (ch.col 0 0) c)
    (hdc : CellLt d c) (hPdc : CellLt (actCell R P_row d) c)
    (helig_c : CellElig bd c (ch.col 0)) :
    let b := readPrefixLen φ
    let g := guardBound φ
    let N := zigzagBound g
    let M_tot := N + g + 8
    let lam := mkSource P b (ch.col 0) P_row p_param d c
    let Z_end := mkRecord bd φ lam (ch.col M_tot 0)
    IsLegalLabel bd (ch.col M_tot 0) Z_end ∧
    poolCell Z_end = c ∧
    (∀ G ∈ fullQualTests bd, G.holds Z_end (ch.col M_tot)) := by
  intro b g N M_tot lam Z_end
  have hbH : b ≤ bd.H := Nat.le_of_lt hb1H
  have hb_bounds := readPrefixLen_bounds φ
  have hlam : SourceValid bd P b lam :=
    mkSource_valid P b hbH ch.avail_zero hP
      (by have h01 := ch.step 0 (by zomega); rwa [hsync 0 (by zomega)] at h01)
      hp_val hd_val hc_val hdc hPdc
  -- Helper: from `U` (`syncRecordContext`), abstracting `(x, y)` over `(1 + (N + g + 2)) + 1 = N + g + 4` edges yields `L_0` and `D_2`!
  let m_inner := 1 + (N + g + 2)
  have hL0_conseq : PrefixTest.FinConseq (syncRecordContext bd φ) [] (testL0 bd) (m_inner + 1) := by
    apply PrefixTest.lemma53_compression (syncRecordContext bd φ) []
      (tripleCellLtFirst bd :: tripleCellLtSecond bd ::
        ((pairLowQualTests bd).map (PrefixTest.snd (P := LabelSlotSystem bd)) ++
         [readPosTest bd, readNegTest bd]))
      m_inner (fun _ h => by cases h) (by have hr := testL0_rk bd; change (testL0 bd).rk ≤ bd.H; zomega)
    intro chU Z_U xy _hZU ⟨hx_U, hy_U⟩ ⟨⟨O_c, P_r, p_p, d_c, c_c, _hb1, hBO, hPr, hO_PO, hPO_U,
      hsyncU, hp_v, hqP, hd_v, hc_v, hdc_c, hPdc_c, hZU_eq⟩⟩ _ hΔ
    let lamU := mkSource P b O_c P_r p_p d_c c_c
    have hlamU : SourceValid bd P b lamU :=
      pastWitness_sourceValid hbH hBO hPr hO_PO hp_v hd_v hc_v hdc_c hPdc_c
    have hU0_s : chU.col 0 0 < s := chU.avail_zero.isCol.entry_lt_sat (Nat.zero_le bd.H)
    have hr_U0 : lamU.r b < chU.col 0 0 := by
      dsimp [RecordSource.r, lamU, mkSource]; simp only [clampPrefix, Nat.le_refl, ↓reduceIte]
      have := hO_PO.2.1.entry_le_entry hbH (Nat.le_refl bd.H); have := hPO_U.2.2.1; zomega
    have hRPU := prop73_record_legal bd φ hlamU hr_U0 hU0_s
    have hcx_lt : CellLt (poolCell xy.1) lamU.c := by
      have h1 := hΔ (tripleCellLtFirst bd) (List.Mem.head _)
      change CellLt (poolCell xy.1) (poolCell Z_U) at h1; rwa [hZU_eq, hRPU.cell_eq] at h1
    have hcy_lt : CellLt (poolCell xy.2) lamU.c := by
      have h1 := hΔ (tripleCellLtSecond bd) (List.Mem.tail _ (List.Mem.head _))
      change CellLt (poolCell xy.2) (poolCell Z_U) at h1; rwa [hZU_eq, hRPU.cell_eq] at h1
    have hp_U := hΔ (readPosTest bd)
      (List.Mem.tail _ (List.Mem.tail _ (List.mem_append_right _ (List.Mem.head _))))
    have hn_U := hΔ (readNegTest bd)
      (List.Mem.tail _ (List.Mem.tail _ (List.mem_append_right _ (List.Mem.tail _ (List.Mem.head _)))))
    by_cases hrange : InReadRange lamU xy.1 xy.2
    · -- Inside `InReadRange`: step 1 edge `U → T = chU.col 1 = P_r U` and apply `dual_readings_clash_at_T`!
      let T_col := chU.col 1
      have hUT : Edge R bd.H (chU.col 0) T_col := chU.step 0 (by zomega)
      have hsync0 : T_col = actSeq R P_r (chU.col 0) := hsyncU 0 (by zomega)
      have hPU0 : R.act P_r (chU.col 0 0) = T_col 0 := by rw [hsync0]; rfl
      have h01 : chU.col 0 0 ≤ T_col 0 := chU.time_le (Nat.zero_le 1) (by zomega)
      have havT : Avail bd T_col := chU.avail_at (by zomega : 1 ≤ m_inner)
      have hT0_s : T_col 0 < s := havT.isCol.entry_lt_sat (Nat.zero_le bd.H)
      have hO0_T0 : O_c 0 ≤ T_col 0 := by
        have := hO_PO.1.entry_le_entry (Nat.zero_le bd.H) (Nat.le_refl bd.H); have := hO_PO.2.2.1
        have := hO_PO.2.1.entry_le_entry (Nat.zero_le bd.H) (Nat.le_refl bd.H); have := hPO_U.2.2.1; zomega
      let qT : (TrialTupleSys bd P.sys).Carrier :=
        (P.sys.extParam (O_c 0) p_p (T_col 0),
         (mkRecord bd φ lamU (T_col 0),
          (poolSlot (chU.col 0 0) xy.1 (T_col 0) R.id,
           (poolSlot (chU.col 0 0) xy.1 (T_col 0) P_r,
            poolSlot (chU.col 0 0) xy.2 (T_col 0) R.id))))
      have hqT_val : (TrialTupleSys bd P.sys).ValidAt (T_col 0) qT :=
        ⟨P.sys.extParam_valid hp_v hO0_T0 hT0_s,
         (prop73_record_legal bd φ hlamU (Nat.lt_of_lt_of_le hr_U0 h01) hT0_s).legal,
         (hx_U.slot_legal (InAct.id bd) (by rw [R.act_id _ (by zomega)]; exact h01) hT0_s).1,
         (hx_U.slot_legal hPr (by rw [hPU0]; exact Nat.le_refl _) hT0_s).1,
         (hy_U.slot_legal (InAct.id bd) (by rw [R.act_id _ (by zomega)]; exact h01) hT0_s).1⟩
      let chT : AvailChain bd (N + g + 2) := chU.drop 1 (N + g + 2) (Nat.le_refl _)
      have hctxT : (pastTrialContext bd φ).Ok chT qT :=
        ⟨⟨O_c, chU.col 0, P_r, p_p, d_c, c_c, xy.1, xy.2,
          hbH, hBO, hPr, hO_PO, hPO_U, hUT, hPU0, hp_v, hd_v, hc_v, hdc_c, hPdc_c,
          hx_U, hy_U, hrange, rfl, rfl, rfl, rfl, rfl⟩⟩
      have hZT_ext : poolSlot (chU.col 0 0) Z_U (T_col 0) R.id = mkRecord bd φ lamU (T_col 0) := by
        rw [hZU_eq, hRPU.slot_eq (T_col 0) R.id (InAct.id bd)
          (by rw [R.act_id _ (by zomega)]; exact h01) hT0_s, actSource_id hlamU]
      have hp_T := PrefixTest.pass_edge (readPosTest bd) chU.avail_zero hUT (by show 2 ≤ bd.H; zomega)
        ⟨_hZU, hx_U, hy_U⟩ hp_U
      have hn_T := PrefixTest.pass_edge (readNegTest bd) chU.avail_zero hUT (by show 2 ≤ bd.H; zomega)
        ⟨_hZU, hx_U, hy_U⟩ hn_U
      change (readPosTest bd).holds (poolSlot (chU.col 0 0) Z_U (T_col 0) R.id, _) T_col at hp_T
      change (readNegTest bd).holds (poolSlot (chU.col 0 0) Z_U (T_col 0) R.id, _) T_col at hn_T
      rw [hZT_ext] at hp_T hn_T
      have hHx_U : ∀ H ∈ lowQualTests bd, H.holds xy.1 (chU.col 0) := fun H hH =>
        hΔ ((H.wk (Z := LabelSlotSystem bd)).snd (P := LabelSlotSystem bd))
          (List.Mem.tail _ (List.Mem.tail _ (List.mem_append_left _
            (List.mem_map_of_mem (List.mem_append_left _ (List.mem_map_of_mem hH))))))
      have hHy_U : ∀ H ∈ lowQualTests bd, H.holds xy.2 (chU.col 0) := fun H hH =>
        hΔ ((H.snd (P := LabelSlotSystem bd)).snd (P := LabelSlotSystem bd))
          (List.Mem.tail _ (List.Mem.tail _ (List.mem_append_left _
            (List.mem_map_of_mem (List.mem_append_right _ (List.mem_map_of_mem hH))))))
      have hclose_T := (dual_readings_clash_at_T bd φ hb1H).mono_edges
        (by dsimp [N, zigzagBound]; zomega : 2 * g + 3 ≤ N + g + 2)
      apply hclose_T chT qT hqT_val hctxT
      intro G hG
      rcases List.mem_cons.mp hG with rfl | h1
      · exact hp_T
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact hn_T
        · rcases List.mem_append.mp h2 with hQ | hrest
          · rcases List.mem_map.mp hQ with ⟨Qp, hQp, rfl⟩
            have hrkQ : Qp.rk ≤ bd.H := Nat.le_trans (P.qual_rk Qp hQp) bd.hH
            -- Pass `Qp` from `O_c` -> `PO_c` -> `U` -> `T_col`:
            have h1_PO := pass_prefix_edge Qp hBO hO_PO hrkQ hp_v (hqP Qp hQp)
            have hO0_PO0 : O_c 0 ≤ actSeq R P_r O_c 0 := by
              have := hO_PO.1.entry_le_entry (Nat.zero_le bd.H) (Nat.le_refl bd.H); have := hO_PO.2.2.1; zomega
            have hPO0_U0 : actSeq R P_r O_c 0 ≤ chU.col 0 0 := by
              have := hO_PO.2.1.entry_le_entry (Nat.zero_le bd.H) (Nat.le_refl bd.H); have := hPO_U.2.2.1; zomega
            have h2_U := pass_prefix_edge Qp (by zomega) hPO_U hrkQ
              (P.sys.extParam_valid hp_v hO0_PO0 (hO_PO.2.1.entry_lt_sat (Nat.zero_le bd.H))) h1_PO
            rw [P.sys.extParam_trans hp_v hO0_PO0 hPO0_U0 hU0_s] at h2_U
            have h3_T := PrefixTest.pass_edge Qp chU.avail_zero hUT hrkQ
              (P.sys.extParam_valid hp_v (Nat.le_trans hO0_PO0 hPO0_U0) hU0_s) h2_U
            rwa [P.sys.extParam_trans hp_v (Nat.le_trans hO0_PO0 hPO0_U0) h01 hT0_s] at h3_T
          · rcases List.mem_append.mp hrest with h12 | h3
            · rcases List.mem_append.mp h12 with hx1 | hx2
              · rcases List.mem_map.mp hx1 with ⟨H, hH, rfl⟩
                have hrk : H.rk ≤ bd.H := by have := PrefixTest.mem_rk_le_maxRank hH; rw [maxRank_lowQual] at this; zomega
                exact PrefixTest.pass_edge H chU.avail_zero hUT hrk hx_U (hHx_U H hH)
              · rcases List.mem_map.mp hx2 with ⟨H, hH, rfl⟩
                have hrk : H.rk ≤ bd.H := by have := PrefixTest.mem_rk_le_maxRank hH; rw [maxRank_lowQual] at this; zomega
                have hcov := H.cov chU.avail_zero.above_base (chU.avail_zero.isCol.take hrk) hx_U hPr
                  (by
                    have : R.act P_r (chU.col 0 H.rk) = T_col H.rk := by rw [hsync0]; rfl
                    rw [this]; exact havT.isCol.entry_lt_sat hrk)
                  (hHx_U H hH)
                change H.holds (poolSlot (chU.col 0 0) xy.1 (R.act P_r (chU.col 0 0)) P_r) (actSeq R P_r (chU.col 0)) at hcov
                rwa [← hsync0, hPU0] at hcov
            · rcases List.mem_map.mp h3 with ⟨H, hH, rfl⟩
              have hrk : H.rk ≤ bd.H := by have := PrefixTest.mem_rk_le_maxRank hH; rw [maxRank_lowQual] at this; zomega
              exact PrefixTest.pass_edge H chU.avail_zero hUT hrk hy_U (hHy_U H hH)
    · -- Outside `InReadRange`: `R^+(Z_U, x_U, y_U)` is false immediately at `U` (`0` edges)!
      change poolReadPos Z_U xy.1 xy.2 (chU.col 0) at hp_U
      rw [hZU_eq] at hp_U
      have hraw := (hRPU.read_iff xy.1 xy.2 (chU.col 0) rfl
        (chU.avail_zero.isCol.take (by zomega : 2 ≤ bd.H)) hx_U hy_U hcx_lt hcy_lt).1.mp hp_U
      exact hrange hraw.1
  have hD2_conseq : PrefixTest.FinConseq (syncRecordContext bd φ) [] (testD2 bd) (m_inner + 1) := by
    apply PrefixTest.lemma53_compression (syncRecordContext bd φ) []
      (tripleCellLtFirst bd :: tripleCellLtSecond bd ::
        ((pairLowQualTests bd).map (PrefixTest.snd (P := LabelSlotSystem bd)) ++
         [PrefixTest.reject (readPosTest bd), PrefixTest.reject (readNegTest bd)]))
      m_inner (fun _ h => by cases h) (by have hr := testD2_rk bd; change (testD2 bd).rk ≤ bd.H; zomega)
    intro chU Z_U xy _hZU ⟨hx_U, hy_U⟩ ⟨⟨O_c, P_r, p_p, d_c, c_c, _hb1, hBO, hPr, hO_PO, hPO_U,
      hsyncU, hp_v, hqP, hd_v, hc_v, hdc_c, hPdc_c, hZU_eq⟩⟩ _ hΔ
    let lamU := mkSource P b O_c P_r p_p d_c c_c
    have hlamU : SourceValid bd P b lamU :=
      pastWitness_sourceValid hbH hBO hPr hO_PO hp_v hd_v hc_v hdc_c hPdc_c
    have hU0_s : chU.col 0 0 < s := chU.avail_zero.isCol.entry_lt_sat (Nat.zero_le bd.H)
    have hr_U0 : lamU.r b < chU.col 0 0 := by
      dsimp [RecordSource.r, lamU, mkSource]; simp only [clampPrefix, Nat.le_refl, ↓reduceIte]
      have := hO_PO.2.1.entry_le_entry hbH (Nat.le_refl bd.H); have := hPO_U.2.2.1; zomega
    have hRPU := prop73_record_legal bd φ hlamU hr_U0 hU0_s
    have hcx_lt : CellLt (poolCell xy.1) lamU.c := by
      have h1 := hΔ (tripleCellLtFirst bd) (List.Mem.head _)
      change CellLt (poolCell xy.1) (poolCell Z_U) at h1; rwa [hZU_eq, hRPU.cell_eq] at h1
    have hcy_lt : CellLt (poolCell xy.2) lamU.c := by
      have h1 := hΔ (tripleCellLtSecond bd) (List.Mem.tail _ (List.Mem.head _))
      change CellLt (poolCell xy.2) (poolCell Z_U) at h1; rwa [hZU_eq, hRPU.cell_eq] at h1
    have hKp_U := hΔ (PrefixTest.reject (readPosTest bd))
      (List.Mem.tail _ (List.Mem.tail _ (List.mem_append_right _ (List.Mem.head _))))
    have hKn_U := hΔ (PrefixTest.reject (readNegTest bd))
      (List.Mem.tail _ (List.Mem.tail _ (List.mem_append_right _ (List.Mem.tail _ (List.Mem.head _)))))
    by_cases hrange : InReadRange lamU xy.1 xy.2
    · -- Inside `InReadRange`: step 1 edge `U → T = chU.col 1 = P_r U` and apply `dual_rejections_clash_at_T`!
      let T_col := chU.col 1
      have hUT : Edge R bd.H (chU.col 0) T_col := chU.step 0 (by zomega)
      have hsync0 : T_col = actSeq R P_r (chU.col 0) := hsyncU 0 (by zomega)
      have hPU0 : R.act P_r (chU.col 0 0) = T_col 0 := by rw [hsync0]; rfl
      have h01 : chU.col 0 0 ≤ T_col 0 := chU.time_le (Nat.zero_le 1) (by zomega)
      have havT : Avail bd T_col := chU.avail_at (by zomega : 1 ≤ m_inner)
      have hT0_s : T_col 0 < s := havT.isCol.entry_lt_sat (Nat.zero_le bd.H)
      have hO0_T0 : O_c 0 ≤ T_col 0 := by
        have := hO_PO.1.entry_le_entry (Nat.zero_le bd.H) (Nat.le_refl bd.H); have := hO_PO.2.2.1
        have := hO_PO.2.1.entry_le_entry (Nat.zero_le bd.H) (Nat.le_refl bd.H); have := hPO_U.2.2.1; zomega
      let qT : (TrialTupleSys bd P.sys).Carrier :=
        (P.sys.extParam (O_c 0) p_p (T_col 0),
         (mkRecord bd φ lamU (T_col 0),
          (poolSlot (chU.col 0 0) xy.1 (T_col 0) R.id,
           (poolSlot (chU.col 0 0) xy.1 (T_col 0) P_r,
            poolSlot (chU.col 0 0) xy.2 (T_col 0) R.id))))
      have hqT_val : (TrialTupleSys bd P.sys).ValidAt (T_col 0) qT :=
        ⟨P.sys.extParam_valid hp_v hO0_T0 hT0_s,
         (prop73_record_legal bd φ hlamU (Nat.lt_of_lt_of_le hr_U0 h01) hT0_s).legal,
         (hx_U.slot_legal (InAct.id bd) (by rw [R.act_id _ (by zomega)]; exact h01) hT0_s).1,
         (hx_U.slot_legal hPr (by rw [hPU0]; exact Nat.le_refl _) hT0_s).1,
         (hy_U.slot_legal (InAct.id bd) (by rw [R.act_id _ (by zomega)]; exact h01) hT0_s).1⟩
      let chT : AvailChain bd (N + g + 2) := chU.drop 1 (N + g + 2) (Nat.le_refl _)
      have hctxT : (pastTrialContext bd φ).Ok chT qT :=
        ⟨⟨O_c, chU.col 0, P_r, p_p, d_c, c_c, xy.1, xy.2,
          hbH, hBO, hPr, hO_PO, hPO_U, hUT, hPU0, hp_v, hd_v, hc_v, hdc_c, hPdc_c,
          hx_U, hy_U, hrange, rfl, rfl, rfl, rfl, rfl⟩⟩
      have hZT_ext : poolSlot (chU.col 0 0) Z_U (T_col 0) R.id = mkRecord bd φ lamU (T_col 0) := by
        rw [hZU_eq, hRPU.slot_eq (T_col 0) R.id (InAct.id bd)
          (by rw [R.act_id _ (by zomega)]; exact h01) hT0_s, actSource_id hlamU]
      have hKp_T := PrefixTest.pass_edge (PrefixTest.reject (readPosTest bd)) chU.avail_zero hUT
        (by show 3 ≤ bd.H; zomega) ⟨_hZU, hx_U, hy_U⟩ hKp_U
      have hKn_T := PrefixTest.pass_edge (PrefixTest.reject (readNegTest bd)) chU.avail_zero hUT
        (by show 3 ≤ bd.H; zomega) ⟨_hZU, hx_U, hy_U⟩ hKn_U
      change (PrefixTest.reject (readPosTest bd)).holds (poolSlot (chU.col 0 0) Z_U (T_col 0) R.id, _) T_col at hKp_T
      change (PrefixTest.reject (readNegTest bd)).holds (poolSlot (chU.col 0 0) Z_U (T_col 0) R.id, _) T_col at hKn_T
      rw [hZT_ext] at hKp_T hKn_T
      have hHx_U : ∀ H ∈ lowQualTests bd, H.holds xy.1 (chU.col 0) := fun H hH =>
        hΔ ((H.wk (Z := LabelSlotSystem bd)).snd (P := LabelSlotSystem bd))
          (List.Mem.tail _ (List.Mem.tail _ (List.mem_append_left _
            (List.mem_map_of_mem (List.mem_append_left _ (List.mem_map_of_mem hH))))))
      have hHy_U : ∀ H ∈ lowQualTests bd, H.holds xy.2 (chU.col 0) := fun H hH =>
        hΔ ((H.snd (P := LabelSlotSystem bd)).snd (P := LabelSlotSystem bd))
          (List.Mem.tail _ (List.Mem.tail _ (List.mem_append_left _
            (List.mem_map_of_mem (List.mem_append_right _ (List.mem_map_of_mem hH))))))
      apply dual_rejections_clash_at_T bd φ hbH chT qT hqT_val hctxT
      intro G hG
      rcases List.mem_cons.mp hG with rfl | h1
      · exact hKp_T
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact hKn_T
        · rcases List.mem_append.mp h2 with hQ | hrest
          · rcases List.mem_map.mp hQ with ⟨Qp, hQp, rfl⟩
            have hrkQ : Qp.rk ≤ bd.H := Nat.le_trans (P.qual_rk Qp hQp) bd.hH
            have h1_PO := pass_prefix_edge Qp hBO hO_PO hrkQ hp_v (hqP Qp hQp)
            have hO0_PO0 : O_c 0 ≤ actSeq R P_r O_c 0 := by
              have := hO_PO.1.entry_le_entry (Nat.zero_le bd.H) (Nat.le_refl bd.H); have := hO_PO.2.2.1; zomega
            have hPO0_U0 : actSeq R P_r O_c 0 ≤ chU.col 0 0 := by
              have := hO_PO.2.1.entry_le_entry (Nat.zero_le bd.H) (Nat.le_refl bd.H); have := hPO_U.2.2.1; zomega
            have h2_U := pass_prefix_edge Qp (by zomega) hPO_U hrkQ
              (P.sys.extParam_valid hp_v hO0_PO0 (hO_PO.2.1.entry_lt_sat (Nat.zero_le bd.H))) h1_PO
            rw [P.sys.extParam_trans hp_v hO0_PO0 hPO0_U0 hU0_s] at h2_U
            have h3_T := PrefixTest.pass_edge Qp chU.avail_zero hUT hrkQ
              (P.sys.extParam_valid hp_v (Nat.le_trans hO0_PO0 hPO0_U0) hU0_s) h2_U
            rwa [P.sys.extParam_trans hp_v (Nat.le_trans hO0_PO0 hPO0_U0) h01 hT0_s] at h3_T
          · rcases List.mem_append.mp hrest with h12 | h3
            · rcases List.mem_append.mp h12 with hx1 | hx2
              · rcases List.mem_map.mp hx1 with ⟨H, hH, rfl⟩
                have hrk : H.rk ≤ bd.H := by have := PrefixTest.mem_rk_le_maxRank hH; rw [maxRank_lowQual] at this; zomega
                exact PrefixTest.pass_edge H chU.avail_zero hUT hrk hx_U (hHx_U H hH)
              · rcases List.mem_map.mp hx2 with ⟨H, hH, rfl⟩
                have hrk : H.rk ≤ bd.H := by have := PrefixTest.mem_rk_le_maxRank hH; rw [maxRank_lowQual] at this; zomega
                have hcov := H.cov chU.avail_zero.above_base (chU.avail_zero.isCol.take hrk) hx_U hPr
                  (by
                    have : R.act P_r (chU.col 0 H.rk) = T_col H.rk := by rw [hsync0]; rfl
                    rw [this]; exact havT.isCol.entry_lt_sat hrk)
                  (hHx_U H hH)
                change H.holds (poolSlot (chU.col 0 0) xy.1 (R.act P_r (chU.col 0 0)) P_r) (actSeq R P_r (chU.col 0)) at hcov
                rwa [← hsync0, hPU0] at hcov
            · rcases List.mem_map.mp h3 with ⟨H, hH, rfl⟩
              have hrk : H.rk ≤ bd.H := by have := PrefixTest.mem_rk_le_maxRank hH; rw [maxRank_lowQual] at this; zomega
              exact PrefixTest.pass_edge H chU.avail_zero hUT hrk hy_U (hHy_U H hH)
    · -- Outside `InReadRange`: `R^-(Z_U, x_U, y_U)` is vacuously true at `U`, contradicting `K R^-` (`0` edges)!
      have hn_true : (readNegTest bd).holds (Z_U, xy) (chU.col 0) := by
        change poolReadNeg Z_U xy.1 xy.2 (chU.col 0)
        rw [hZU_eq]
        exact (hRPU.read_iff xy.1 xy.2 (chU.col 0) rfl
          (chU.avail_zero.isCol.take (by zomega : 2 ≤ bd.H)) hx_U hy_U hcx_lt hcy_lt).2.mpr
          (fun hr_in => False.elim (hrange hr_in))
      exact PrefixTest.reject_close_immediate (readNegTest bd)
        (chU.avail_zero.isCol.take (by show 3 ≤ bd.H; zomega))
        ⟨_hZU, hx_U, hy_U⟩ hKn_U hn_true
  -- Instantiate `hL0_conseq` and `hD2_conseq` on `chU := ch.drop 2 (m_inner + 1)` (`U = ch.col 2` -> `ch.col (N + g + 6)`):
  let chU := ch.drop 2 (m_inner + 1) (by zomega)
  let Z_2 := mkRecord bd φ lam (ch.col 2 0)
  have hO_PO : Edge R bd.H (ch.col 0) (actSeq R P_row (ch.col 0)) := by
    have h := ch.step 0 (by zomega); rwa [hsync 0 (by zomega)] at h
  have hPO_U : Edge R bd.H (actSeq R P_row (ch.col 0)) (ch.col 2) := by
    have h := ch.step 1 (by zomega); rwa [hsync 0 (by zomega)] at h
  have hr_2 : lam.r b < ch.col 2 0 := by
    dsimp [RecordSource.r, lam, mkSource]; simp only [clampPrefix, Nat.le_refl, ↓reduceIte]
    have := hO_PO.2.1.entry_le_entry hbH (Nat.le_refl bd.H); have := hPO_U.2.2.1; zomega
  have hav2 := ch.avail_at (by zomega : 2 ≤ M_tot)
  have hRP_2 := prop73_record_legal bd φ hlam hr_2 (hav2.isCol.entry_lt_sat (Nat.zero_le bd.H))
  have hsync_ctx_2 : (syncRecordContext bd φ).Ok chU Z_2 :=
    ⟨⟨ch.col 0, P_row, p_param, d, c, hb1H, ch.avail_zero.above_base, hP, hO_PO, hPO_U,
      hsync.drop 2 (m_inner + 1) (by zomega),
      hp_val, hqualP, hd_val, hc_val, hdc, hPdc, rfl⟩⟩
  have hL0_raw := hL0_conseq chU Z_2 hRP_2.legal hsync_ctx_2 (fun _ h => by cases h)
  have hD2_raw := hD2_conseq chU Z_2 hRP_2.legal hsync_ctx_2 (fun _ h => by cases h)
  let idx6 := N + g + 6
  have hcol_idx6 : chU.col (m_inner + 1) = ch.col idx6 := by
    show ch.col (2 + (m_inner + 1)) = ch.col idx6
    exact congrArg ch.col (by zomega)
  have hav6 := ch.avail_at (by zomega : idx6 ≤ M_tot)
  have h2_6 : ch.col 2 0 ≤ ch.col idx6 0 :=
    ch.time_le (by zomega) (by zomega)
  have hs6 := hav6.isCol.entry_lt_sat (Nat.zero_le bd.H)
  have hZ6_ext : (LabelSlotSystem bd).extParam (chU.col 0 0) Z_2 (chU.col (m_inner + 1) 0) =
      mkRecord bd φ lam (ch.col idx6 0) := by
    change poolSlot (ch.col 2 0) Z_2 (chU.col (m_inner + 1) 0) R.id = _
    rw [hcol_idx6, hRP_2.slot_eq (ch.col idx6 0) R.id (InAct.id bd)
      (by rw [R.act_id _ (by zomega)]; exact h2_6) hs6, actSource_id hlam]
  change (testL0 bd).holds ((LabelSlotSystem bd).extParam (chU.col 0 0) Z_2 (chU.col (m_inner + 1) 0))
    (chU.col (m_inner + 1)) at hL0_raw
  change (testD2 bd).holds ((LabelSlotSystem bd).extParam (chU.col 0 0) Z_2 (chU.col (m_inner + 1) 0))
    (chU.col (m_inner + 1)) at hD2_raw
  rw [hZ6_ext, hcol_idx6] at hL0_raw hD2_raw
  -- Pass `CellElig bd c` from `ch.col 0` to `ch.col idx6`:
  let ch06 := ch.take (m' := idx6) (by zomega)
  have helig_6 : CellElig bd c (ch.col idx6) := by
    have hp := PrefixTest.pass_chain (PrefixTest.cellEligTest bd) ch06
      (by show 6 ≤ bd.H; zomega) hc_val helig_c
    change CellElig bd (actCell R R.id c) (ch.col idx6) at hp
    rwa [actCell_id hc_val] at hp
  have hr_6 : lam.r b < ch.col idx6 0 := Nat.lt_of_lt_of_le hr_2 h2_6
  have hRP_6 := prop73_record_legal bd φ hlam hr_6 hs6
  have hE_Z6 : (labelCellEligTest bd).holds (mkRecord bd φ lam (ch.col idx6 0)) (ch.col idx6) := by
    change CellElig bd (poolCell (mkRecord bd φ lam (ch.col idx6 0))) (ch.col idx6)
    rw [hRP_6.cell_eq]; exact helig_6
  -- Final 2 edges `ch.col idx6 → ch.col (idx6 + 1) → ch.col M_tot` via `prop73_qualify_in_two_edges`:
  let ch_last2 := ch.drop idx6 2 (by zomega)
  have hlast_end : ch_last2.col 2 = ch.col M_tot := rfl
  have hav_end := ch.avail_at (Nat.le_refl M_tot)
  have hs_end := hav_end.isCol.entry_lt_sat (Nat.zero_le bd.H)
  have h6_end : ch.col idx6 0 ≤ ch.col M_tot 0 :=
    ch.time_le (by zomega) (Nat.le_refl M_tot)
  have hr_end : lam.r b < ch.col M_tot 0 := Nat.lt_of_lt_of_le hr_6 h6_end
  have hRP_end := prop73_record_legal bd φ hlam hr_end hs_end
  have hZ_end_ext : (LabelSlotSystem bd).extParam (ch_last2.col 0 0)
      (mkRecord bd φ lam (ch.col idx6 0)) (ch_last2.col 2 0) = Z_end := by
    change poolSlot (ch.col idx6 0) (mkRecord bd φ lam (ch.col idx6 0)) (ch_last2.col 2 0) R.id = Z_end
    rw [hlast_end, hRP_6.slot_eq (ch.col M_tot 0) R.id (InAct.id bd)
      (by rw [R.act_id _ (by zomega)]; exact h6_end) hs_end, actSource_id hlam]
  refine ⟨hRP_end.legal, hRP_end.cell_eq, ?_⟩
  intro G hG
  have hG_raw := prop73_qualify_in_two_edges bd φ G hG ch_last2
    (mkRecord bd φ lam (ch.col idx6 0)) hRP_6.legal
    ⟨lam, hlam, hr_6, rfl⟩
    (fun A hA => by
      rcases List.mem_cons.mp hA with rfl | h1
      · exact hE_Z6
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact hL0_raw
        · simp only [List.mem_singleton] at h2; subst h2; exact hD2_raw)
  rwa [hZ_end_ext, hlast_end] at hG_raw

/-- **`Proposition 7.4` Part 2 (`qualification` reading assertion, `reading.tex` lines 213–220 & 378–381)**:
    Retaining only `O → PO → U` and a synchronized tail of **`1 + (g + 1)` edges** starting at `U`
    (`U = tail.col 0 → PU = tail.col 1 → ... → tail.col (g + 2)`, i.e. **`g + 1` further synchronized
    edges after `PU`** where `g = guardBound φ`), for any fully qualified inputs `x_U, y_U` at `U`
    with `Cell(x_U) ≤ d` and `Cell(y_U) < c`, the reading `R^ε(Z_U, x_U, y_U)` at `U` and the
    opposite formula sign `D_φ^{-ε}(p_{PU}, P x_U, y_{PU})` at `PU` close! -/
theorem prop74_reading_clash {s : Nat} {R : RowSystem s} (bd : BaseData R)
    {P : PreorderedParams bd} (φ : Formula (P.prod (LabelPairParams bd)))
    (hb1H : readPrefixLen φ + 1 ≤ bd.H) (isPos : Bool)
    (O_col : Nat → Nat) (hO : Avail bd O_col)
    (P_row : R.M) (hP : InAct bd P_row)
    (hO_PO : Edge R bd.H O_col (actSeq R P_row O_col))
    (p_param : P.sys.Carrier) (hp_val : P.sys.ValidAt (O_col 0) p_param)
    (hqualP : ∀ Qp ∈ P.qual, Qp.holds p_param O_col)
    (d c : RawCell) (hd_val : CellValid bd (O_col 0) d) (hc_val : CellValid bd (O_col 0) c)
    (hdc : CellLt d c) (hPdc : CellLt (actCell R P_row d) c)
    (tail : AvailChain bd (1 + (guardBound φ + 1)))
    (hPO_U : Edge R bd.H (actSeq R P_row O_col) (tail.col 0))
    (hsync : IsSyncChain P_row tail)
    (x_U y_U : Label s R)
    (hx_U : IsLegalLabel bd (tail.col 0 0) x_U)
    (hy_U : IsLegalLabel bd (tail.col 0 0) y_U)
    (hGx : ∀ G ∈ fullQualTests bd, G.holds x_U (tail.col 0))
    (hGy : ∀ G ∈ fullQualTests bd, G.holds y_U (tail.col 0))
    (hrange : InReadRange (mkSource P (readPrefixLen φ) O_col P_row p_param d c) x_U y_U)
    (hread_U : (readSignTest bd isPos).holds
      (mkRecord bd φ (mkSource P (readPrefixLen φ) O_col P_row p_param d c) (tail.col 0 0),
       (x_U, y_U)) (tail.col 0))
    (hsign_PU : (if isPos then φ.D_neg else φ.D_pos).holds
      (P.sys.extParam (O_col 0) p_param (tail.col 1 0),
       (poolSlot (tail.col 0 0) x_U (tail.col 1 0) P_row,
        poolSlot (tail.col 0 0) y_U (tail.col 1 0) R.id)) (tail.col 1)) :
    False := by
  let b := readPrefixLen φ
  let g := guardBound φ
  have hbH : b ≤ bd.H := Nat.le_of_lt hb1H
  have hb_bounds := readPrefixLen_bounds φ
  have hH_KBp : 1 + (guardedPos φ).rk ≤ bd.H := by zomega
  have hH_KBn : 1 + (guardedNeg φ).rk ≤ bd.H := by zomega
  let lam := mkSource P b O_col P_row p_param d c
  have hlam : SourceValid bd P b lam :=
    mkSource_valid P b hbH hO hP hO_PO hp_val hd_val hc_val hdc hPdc
  let U_col := tail.col 0
  let PU_col := tail.col 1
  have havU : Avail bd U_col := tail.avail_zero
  have havPU : Avail bd PU_col := tail.avail_at (by zomega : 1 ≤ 1 + (g + 1))
  have hU_PU : Edge R bd.H U_col PU_col := tail.step 0 (by zomega)
  have hsync0 : PU_col = actSeq R P_row U_col := hsync 0 (by zomega)
  have hPU0_act : R.act P_row (U_col 0) = PU_col 0 := by rw [hsync0]; rfl
  have h01 : U_col 0 ≤ PU_col 0 := tail.time_le (Nat.zero_le 1) (by zomega)
  have hU0_s : U_col 0 < s := havU.isCol.entry_lt_sat (Nat.zero_le bd.H)
  have hPU0_s : PU_col 0 < s := havPU.isCol.entry_lt_sat (Nat.zero_le bd.H)
  -- Full qualification of `P_row x_U` (by covariance) and `y_{PU}` (by edge passage) at `PU_col`:
  let Px_PU := poolSlot (U_col 0) x_U (PU_col 0) P_row
  let y_PU := poolSlot (U_col 0) y_U (PU_col 0) R.id
  have hPx_PU_leg : IsLegalLabel bd (PU_col 0) Px_PU :=
    (hx_U.slot_legal hP (by rw [hPU0_act]; exact Nat.le_refl _) hPU0_s).1
  have hy_PU_leg : IsLegalLabel bd (PU_col 0) y_PU :=
    (hy_U.slot_legal (InAct.id bd) (by rw [R.act_id _ (by zomega)]; exact h01) hPU0_s).1
  have hG_Px : ∀ G ∈ fullQualTests bd, G.holds Px_PU PU_col := by
    intro G hG
    have hrk : G.rk ≤ bd.H := by
      have := PrefixTest.mem_rk_le_maxRank hG; rw [maxRank_fullQual] at this; zomega
    have hc := G.cov havU.above_base (havU.isCol.take hrk) hx_U hP
      (by have : R.act P_row (U_col G.rk) = PU_col G.rk := by rw [hsync0]; rfl
          rw [this]; exact havPU.isCol.entry_lt_sat hrk)
      (hGx G hG)
    change G.holds (poolSlot (U_col 0) x_U (R.act P_row (U_col 0)) P_row) (actSeq R P_row U_col) at hc
    rwa [← hsync0, hPU0_act] at hc
  have hG_yPU : ∀ G ∈ fullQualTests bd, G.holds y_PU PU_col := by
    intro G hG
    have hrk : G.rk ≤ bd.H := by
      have := PrefixTest.mem_rk_le_maxRank hG; rw [maxRank_fullQual] at this; zomega
    exact PrefixTest.pass_edge G havU hU_PU hrk hy_U (hGy G hG)
  -- Pass `P.qual` from `O_col → PO_col → U_col → PU_col`:
  have hO0_PO0 : O_col 0 ≤ actSeq R P_row O_col 0 := by
    have := hO_PO.1.entry_le_entry (Nat.zero_le bd.H) (Nat.le_refl bd.H); have := hO_PO.2.2.1; zomega
  have hPO0_U0 : actSeq R P_row O_col 0 ≤ U_col 0 := by
    have := hO_PO.2.1.entry_le_entry (Nat.zero_le bd.H) (Nat.le_refl bd.H); have := hPO_U.2.2.1; zomega
  let p_PU := P.sys.extParam (O_col 0) p_param (PU_col 0)
  have hp_PU_val : P.sys.ValidAt (PU_col 0) p_PU :=
    P.sys.extParam_valid hp_val (by zomega) hPU0_s
  have hqualP_PU : ∀ Qp ∈ P.qual, Qp.holds p_PU PU_col := by
    intro Qp hQp
    have hrkQ : Qp.rk ≤ bd.H := Nat.le_trans (P.qual_rk Qp hQp) bd.hH
    have h1 := PrefixTest.pass_edge Qp hO hO_PO hrkQ hp_val (hqualP Qp hQp)
    have h2 := PrefixTest.pass_edge Qp (Edge.trans hO hO_PO) hPO_U hrkQ
      (P.sys.extParam_valid hp_val hO0_PO0 (hO_PO.2.1.entry_lt_sat (Nat.zero_le bd.H))) h1
    rw [P.sys.extParam_trans hp_val hO0_PO0 hPO0_U0 hU0_s] at h2
    have h3 := PrefixTest.pass_edge Qp havU hU_PU hrkQ
      (P.sys.extParam_valid hp_val (Nat.le_trans hO0_PO0 hPO0_U0) hU0_s) h2
    rwa [P.sys.extParam_trans hp_val (Nat.le_trans hO0_PO0 hPO0_U0) h01 hPU0_s] at h3
  -- Assemble `pairCellEligTests ++ guardedLowPremises` at `PU_col`:
  have helig_low_PU : ∀ G ∈ pairCellEligTests bd P.sys ++ guardedLowPremises P,
      G.holds (p_PU, (Px_PU, y_PU)) PU_col := by
    intro G hG
    rcases List.mem_append.mp hG with hE | hL
    · simp only [pairCellEligTests, List.mem_cons, List.not_mem_nil, or_false] at hE
      rcases hE with rfl | rfl
      · exact hG_Px (labelCellEligTest bd) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
      · exact hG_yPU (labelCellEligTest bd) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
    · rcases List.mem_append.mp hL with hQ | hpair
      · rcases List.mem_map.mp hQ with ⟨Qp, hQp, rfl⟩; exact hqualP_PU Qp hQp
      · rcases List.mem_map.mp hpair with ⟨B, hB, rfl⟩
        rcases List.mem_append.mp hB with h1 | h2
        · rcases List.mem_map.mp h1 with ⟨H, hH, rfl⟩
          rcases List.mem_cons.mp hH with rfl | hh
          · exact hG_Px _ (List.Mem.head _)
          · simp only [List.mem_singleton] at hh; subst hh
            exact hG_Px _ (List.Mem.tail _ (List.Mem.head _))
        · rcases List.mem_map.mp h2 with ⟨H, hH, rfl⟩
          rcases List.mem_cons.mp hH with rfl | hh
          · exact hG_yPU _ (List.Mem.head _)
          · simp only [List.mem_singleton] at hh; subst hh
            exact hG_yPU _ (List.Mem.tail _ (List.Mem.head _))
  -- Compress `B^ε, D_φ^{-ε}` along the `g + 1` edges `chPU := tail.drop 1 (g + 1)` to get `K B^ε` at `T_end := tail.col (g + 2)`:
  let PU_sys := P.sys.prod (LabelPairSys bd)
  let D_opp : PrefixTest PU_sys := if isPos then φ.D_neg else φ.D_pos
  let B_sign : PrefixTest PU_sys := guardedSign φ isPos
  have hH_Dopp : D_opp.rk ≤ bd.H := by
    cases isPos
    · dsimp [D_opp]
      have := PrefixTest.mem_rk_le_maxRank (A := φ.D_pos)
        (Δ := pairCellEligTests bd P.sys ++ [φ.D_pos]) (by simp)
      dsimp [guardedPos, PrefixTest.reject] at hH_KBp; rw [mkUnboundCmd_rk] at hH_KBp; zomega
    · dsimp [D_opp]
      have := PrefixTest.mem_rk_le_maxRank (A := PrefixTest.reject φ.D_neg)
        (Δ := pairCellEligTests bd P.sys ++ [PrefixTest.reject φ.D_neg]) (by simp)
      have h1 : (guardedNeg φ).rk = 1 + PrefixTest.maxRank (pairCellEligTests bd P.sys ++ [PrefixTest.reject φ.D_neg]) :=
        mkUnboundCmd_rk _
      have h2 : (PrefixTest.reject φ.D_neg).rk = 1 + φ.D_neg.rk := rfl
      zomega
  have hH_el_low : ∀ G ∈ pairCellEligTests bd P.sys ++ guardedLowPremises P, G.rk ≤ bd.H := by
    intro G hG
    rcases List.mem_append.mp hG with hE | hL
    · simp only [pairCellEligTests, List.mem_cons, List.not_mem_nil, or_false] at hE
      rcases hE with rfl | rfl <;> exact bd.hH
    · rcases List.mem_append.mp hL with h1 | h2
      · rcases List.mem_map.mp h1 with ⟨A, hA, rfl⟩
        exact Nat.le_trans (P.qual_rk A hA) bd.hH
      · rcases List.mem_map.mp h2 with ⟨B, hB, rfl⟩
        rcases List.mem_append.mp hB with h3 | h4 <;>
        · rcases List.mem_map.mp ‹_› with ⟨C, hC, rfl⟩
          have := PrefixTest.mem_rk_le_maxRank hC; rw [maxRank_lowQual] at this
          change C.rk ≤ bd.H; zomega
  have hKB_conseq : PrefixTest.FinConseq (PrefixTest.ChainContext.trivial PU_sys)
      (D_opp :: (pairCellEligTests bd P.sys ++ guardedLowPremises P))
      (PrefixTest.reject B_sign) (g + 1) := by
    apply PrefixTest.lemma53_compression_reject (PrefixTest.ChainContext.trivial PU_sys)
      (D_opp :: (pairCellEligTests bd P.sys ++ guardedLowPremises P)) B_sign g
    · intro G hG
      rcases List.mem_cons.mp hG with rfl | hr
      · exact hH_Dopp
      · exact hH_el_low G hr
    · have := guardedSign_rk_le φ isPos; zomega
    · intro ch0 q0 hq0 _ h0 hB0
      have hclash := guarded_clash_opposite_sign φ hH_KBp hH_KBn
      cases isPos
      · exact hclash.2 ch0 q0 hq0 trivial (fun G hG => by
          rcases List.mem_cons.mp hG with rfl | h1
          · exact hB0
          · exact h0 G h1)
      · exact hclash.1 ch0 q0 hq0 trivial (fun G hG => by
          rcases List.mem_cons.mp hG with rfl | h1
          · exact hB0
          · exact h0 G h1)
  let chPU := tail.drop 1 (g + 1) (Nat.le_refl _)
  have hKB_raw := hKB_conseq chPU (p_PU, (Px_PU, y_PU))
    ⟨hp_PU_val, hPx_PU_leg, hy_PU_leg⟩ trivial
    (fun G hG => by
      rcases List.mem_cons.mp hG with rfl | hr
      · exact hsign_PU
      · exact helig_low_PU G hr)
  -- Close at `T_end := tail.col (1 + (g + 1))` with predecessor `U_prev := tail.col (g + 1)` via Closure 2!
  let idx_prev := g + 1
  let idx_end := 1 + (g + 1)
  let U_prev := tail.col idx_prev
  let T_end := tail.col idx_end
  have hchPU_end : chPU.col (g + 1) = T_end := rfl
  have hav_prev := tail.avail_at (by zomega : idx_prev ≤ idx_end)
  have hav_end := tail.avail_at (Nat.le_refl idx_end)
  have hs_prev := hav_prev.isCol.entry_lt_sat (Nat.zero_le bd.H)
  have hs_end := hav_end.isCol.entry_lt_sat (Nat.zero_le bd.H)
  have h0_prev : U_col 0 ≤ U_prev 0 :=
    tail.time_le (Nat.zero_le _) (by zomega)
  have h1_end : PU_col 0 ≤ T_end 0 :=
    tail.time_le (by zomega : 1 ≤ idx_end) (Nat.le_refl idx_end)
  have hprev_end : U_prev 0 ≤ T_end 0 :=
    tail.time_le (by zomega) (Nat.le_refl idx_end)
  have h0_end : U_col 0 ≤ T_end 0 := Nat.le_trans h0_prev hprev_end
  have hPO_Uprev : Edge R bd.H (actSeq R P_row O_col) U_prev :=
    Edge.trans hPO_U (tail.edge_between (by dsimp [idx_prev, g, guardBound]; zomega : 0 < idx_prev)
      (by zomega))
  have hUprev_Tend : Edge R bd.H U_prev T_end := by
    have he := tail.step idx_prev (by zomega)
    have hidx : idx_prev + 1 = idx_end := by zomega
    rwa [hidx] at he
  have hsync_prev : T_end = actSeq R P_row U_prev := by
    have hs := hsync idx_prev (by zomega)
    have hidx : idx_prev + 1 = idx_end := by zomega
    rwa [hidx] at hs
  have hPUprev0 : R.act P_row (U_prev 0) = T_end 0 := by rw [hsync_prev]; rfl
  let x_prev := poolSlot (U_col 0) x_U (U_prev 0) R.id
  let y_prev := poolSlot (U_col 0) y_U (U_prev 0) R.id
  have hx_prev_leg : IsLegalLabel bd (U_prev 0) x_prev :=
    (hx_U.slot_legal (InAct.id bd) (by rw [R.act_id _ (by zomega)]; exact h0_prev) hs_prev).1
  have hy_prev_leg : IsLegalLabel bd (U_prev 0) y_prev :=
    (hy_U.slot_legal (InAct.id bd) (by rw [R.act_id _ (by zomega)]; exact h0_prev) hs_prev).1
  have hrange_prev : InReadRange lam x_prev y_prev := by
    refine ⟨?_, ?_⟩
    · rw [(hx_U.slot_legal (InAct.id bd) (by rw [R.act_id _ (by zomega)]; exact h0_prev) hs_prev).2,
        actCell_id hx_U.cell_valid]
      exact hrange.1
    · rw [(hy_U.slot_legal (InAct.id bd) (by rw [R.act_id _ (by zomega)]; exact h0_prev) hs_prev).2,
        actCell_id hy_U.cell_valid]
      exact hrange.2
  -- Key synchronized identity `(P_row x_U)|_{T_end 0} = P_row (x_U|_{U_prev 0})` (`reading.tex` lines 236–237)!
  have hPx_comm : poolSlot (PU_col 0) Px_PU (T_end 0) R.id =
      poolSlot (U_prev 0) x_prev (T_end 0) P_row := by
    dsimp [Px_PU, x_prev]
    rw [hx_U.slot_comp hP (InAct.id bd) (by rw [hPU0_act]; exact Nat.le_refl _)
        (by rw [R.act_id _ (by zomega)]; exact h1_end) hs_end,
      hx_U.slot_comp (InAct.id bd) hP (by rw [R.act_id _ (by zomega)]; exact h0_prev)
        (by rw [hPUprev0]; exact Nat.le_refl _) hs_end,
      R.id_comp, R.comp_id]
  have hy_comm : poolSlot (PU_col 0) y_PU (T_end 0) R.id =
      poolSlot (U_prev 0) y_prev (T_end 0) R.id := by
    dsimp [y_PU, y_prev]
    rw [hy_U.slot_comp (InAct.id bd) (InAct.id bd) (by rw [R.act_id _ (by zomega)]; exact h01)
        (by rw [R.act_id _ (by zomega)]; exact h1_end) hs_end,
      hy_U.slot_comp (InAct.id bd) (InAct.id bd) (by rw [R.act_id _ (by zomega)]; exact h0_prev)
        (by rw [R.act_id _ (by zomega)]; exact hprev_end) hs_end]
  have hx_comm : poolSlot (U_col 0) x_U (T_end 0) R.id =
      poolSlot (U_prev 0) x_prev (T_end 0) R.id := by
    dsimp [x_prev]
    rw [hx_U.slot_comp (InAct.id bd) (InAct.id bd) (by rw [R.act_id _ (by zomega)]; exact h0_prev)
      (by rw [R.act_id _ (by zomega)]; exact hprev_end) hs_end, R.comp_id]
  have hy_comm0 : poolSlot (U_col 0) y_U (T_end 0) R.id =
      poolSlot (U_prev 0) y_prev (T_end 0) R.id := by
    dsimp [y_prev]
    rw [hy_U.slot_comp (InAct.id bd) (InAct.id bd) (by rw [R.act_id _ (by zomega)]; exact h0_prev)
      (by rw [R.act_id _ (by zomega)]; exact hprev_end) hs_end, R.comp_id]
  have hp_comm : P.sys.extParam (PU_col 0) p_PU (T_end 0) =
      P.sys.extParam (O_col 0) p_param (T_end 0) :=
    P.sys.extParam_trans hp_val (by zomega) h1_end hs_end
  -- Pass `R^ε` along `tail` (`U_col → ... → T_end`):
  have hr_U0 : lam.r b < U_col 0 := by
    dsimp [RecordSource.r, lam, mkSource]; simp only [clampPrefix, Nat.le_refl, ↓reduceIte]
    have := hO_PO.2.1.entry_le_entry hbH (Nat.le_refl bd.H); have := hPO_U.2.2.1; zomega
  have hRP_U := prop73_record_legal bd φ hlam hr_U0 hU0_s
  have hRP_end := prop73_record_legal bd φ hlam (Nat.lt_of_lt_of_le hr_U0 h0_end) hs_end
  have hread_end_raw := PrefixTest.pass_chain (readSignTest bd isPos) tail
    (by rw [readSignTest_rk]; zomega)
    (p := (mkRecord bd φ lam (U_col 0), (x_U, y_U))) ⟨hRP_U.legal, hx_U, hy_U⟩ hread_U
  have hZ_end_ext : poolSlot (U_col 0) (mkRecord bd φ lam (U_col 0)) (T_end 0) R.id =
      mkRecord bd φ lam (T_end 0) := by
    rw [hRP_U.slot_eq (T_end 0) R.id (InAct.id bd)
      (by rw [R.act_id _ (by zomega)]; exact h0_end) hs_end, actSource_id hlam]
  change (readSignTest bd isPos).holds
    (poolSlot (U_col 0) (mkRecord bd φ lam (U_col 0)) (T_end 0) R.id,
     (poolSlot (U_col 0) x_U (T_end 0) R.id, poolSlot (U_col 0) y_U (T_end 0) R.id)) T_end at hread_end_raw
  rw [hZ_end_ext, hx_comm, hy_comm0] at hread_end_raw
  change (PrefixTest.reject B_sign).holds
    (P.sys.extParam (PU_col 0) p_PU (T_end 0),
     (poolSlot (PU_col 0) Px_PU (T_end 0) R.id, poolSlot (PU_col 0) y_PU (T_end 0) R.id)) T_end at hKB_raw
  rw [hp_comm, hPx_comm, hy_comm] at hKB_raw
  -- Construct the 0-edge chain `ch0` at `T_end` and close by `closure2_reading_to_guarded`!
  let ch0 : AvailChain bd 0 := tail.drop idx_end 0 (Nat.le_refl idx_end)
  let q_end : (TrialTupleSys bd P.sys).Carrier :=
    (P.sys.extParam (O_col 0) p_param (T_end 0),
     (mkRecord bd φ lam (T_end 0),
      (poolSlot (U_prev 0) x_prev (T_end 0) R.id,
       (poolSlot (U_prev 0) x_prev (T_end 0) P_row,
        poolSlot (U_prev 0) y_prev (T_end 0) R.id))))
  have hq_end_val : (TrialTupleSys bd P.sys).ValidAt (T_end 0) q_end :=
    ⟨P.sys.extParam_valid hp_val (by zomega) hs_end,
     hRP_end.legal,
     (hx_prev_leg.slot_legal (InAct.id bd) (by rw [R.act_id _ (by zomega)]; exact hprev_end) hs_end).1,
     (hx_prev_leg.slot_legal hP (by rw [hPUprev0]; exact Nat.le_refl _) hs_end).1,
     (hy_prev_leg.slot_legal (InAct.id bd) (by rw [R.act_id _ (by zomega)]; exact hprev_end) hs_end).1⟩
  have hctx0 : (pastTrialContext bd φ).Ok ch0 q_end :=
    ⟨⟨O_col, U_prev, P_row, p_param, d, c, x_prev, y_prev,
      hbH, hO.above_base, hP, hO_PO, hPO_Uprev, hUprev_Tend, hPUprev0,
      hp_val, hd_val, hc_val, hdc, hPdc, hx_prev_leg, hy_prev_leg, hrange_prev,
      rfl, rfl, rfl, rfl, rfl⟩⟩
  apply closure2_reading_to_guarded bd φ hb1H isPos ch0 q_end hq_end_val hctx0
  intro G hG
  rcases List.mem_cons.mp hG with rfl | h1
  · exact hread_end_raw
  · rcases List.mem_cons.mp h1 with rfl | h2
    · exact hKB_raw
    · rcases List.mem_append.mp h2 with hQ | hrest
      · rcases List.mem_map.mp hQ with ⟨Qp, hQp, rfl⟩
        have hrkQ : Qp.rk ≤ bd.H := Nat.le_trans (P.qual_rk Qp hQp) bd.hH
        have hp_end := PrefixTest.pass_chain Qp chPU hrkQ hp_PU_val (hqualP_PU Qp hQp)
        change Qp.holds (P.sys.extParam (PU_col 0) p_PU (T_end 0)) T_end at hp_end
        rwa [hp_comm] at hp_end
      · rcases List.mem_append.mp hrest with h12 | h3
        · rcases List.mem_append.mp h12 with hx1 | hx2
          · rcases List.mem_map.mp hx1 with ⟨H, hH, rfl⟩
            have hrk : H.rk ≤ bd.H := by have := PrefixTest.mem_rk_le_maxRank hH; rw [maxRank_lowQual] at this; zomega
            have hH_U : H.holds x_U U_col := by
              rcases List.mem_cons.mp hH with rfl | hh
              · exact hGx _ (List.Mem.head _)
              · simp only [List.mem_singleton] at hh; subst hh; exact hGx _ (List.Mem.tail _ (List.Mem.head _))
            have hp_H := PrefixTest.pass_chain H tail hrk hx_U hH_U
            change H.holds (poolSlot (U_col 0) x_U (T_end 0) R.id) T_end at hp_H
            rwa [hx_comm] at hp_H
          · rcases List.mem_map.mp hx2 with ⟨H, hH, rfl⟩
            have hrk : H.rk ≤ bd.H := by have := PrefixTest.mem_rk_le_maxRank hH; rw [maxRank_lowQual] at this; zomega
            have hH_PU : H.holds Px_PU PU_col := by
              rcases List.mem_cons.mp hH with rfl | hh
              · exact hG_Px _ (List.Mem.head _)
              · simp only [List.mem_singleton] at hh; subst hh; exact hG_Px _ (List.Mem.tail _ (List.Mem.head _))
            have hp_H := PrefixTest.pass_chain H chPU hrk hPx_PU_leg hH_PU
            change H.holds (poolSlot (PU_col 0) Px_PU (T_end 0) R.id) T_end at hp_H
            rwa [hPx_comm] at hp_H
        · rcases List.mem_map.mp h3 with ⟨H, hH, rfl⟩
          have hrk : H.rk ≤ bd.H := by have := PrefixTest.mem_rk_le_maxRank hH; rw [maxRank_lowQual] at this; zomega
          have hH_U : H.holds y_U U_col := by
            rcases List.mem_cons.mp hH with rfl | hh
            · exact hGy _ (List.Mem.head _)
            · simp only [List.mem_singleton] at hh; subst hh; exact hGy _ (List.Mem.tail _ (List.Mem.head _))
          have hp_H := PrefixTest.pass_chain H tail hrk hy_U hH_U
          change H.holds (poolSlot (U_col 0) y_U (T_end 0) R.id) T_end at hp_H
          rwa [hy_comm0] at hp_H

end LaverPrefixReading
