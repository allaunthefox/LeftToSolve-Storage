/-
  LaverPrefixReading/RowSystem.lean

  Zero-Mathlib (`Init`-only) formalization of:
    - §3.1 Saturated row-action algebra axiomatics & derived identities
      ((3.2)–(3.4), saturation collapse, `Jt = t ↔ Fix(J, t + 1)` for `t < s`,
      Lemma 7.1 covariance identity, and (7.5) composite row identities)
    - §5.1 Columns, edges, active submonoid `M`, edge transport & composition
    - §5.2 Cells, strict order, eligibility test (5.2), Lemma 5.1 (`short:edge`),
      and 2-edge common strict upper cell
    - §5.3 Slot parameters (5.4), prefix tests, commands `[z; Δ]` (5.5),
      finite consequence `Γ ⇒_fin A` (plain and with chain-carried context),
      and Lemma 5.3 (`Compression`)
-/

namespace LaverPrefixReading

/-- Saturated row-action algebra on `{0, ..., s}` (`tables.tex` §3.1). -/
structure RowSystem (s : Nat) where
  M : Type
  id : M
  comp : M → M → M
  bat : M → M → M
  act : M → Nat → Nat
  crit : M → Nat
  comp_assoc : ∀ J K L, comp (comp J K) L = comp J (comp K L)
  id_comp : ∀ J, comp id J = J
  comp_id : ∀ J, comp J id = J
  act_id : ∀ t, t ≤ s → act id t = t
  act_comp : ∀ J K t, t ≤ s → act (comp J K) t = act J (act K t)
  act_le_sat : ∀ J t, t ≤ s → act J t ≤ s
  act_sat : ∀ J, act J s = s
  act_ge_sat : ∀ J t, s ≤ t → act J t = s
  act_infl : ∀ J t, t ≤ s → t ≤ act J t
  act_mono_step : ∀ J t, t < s → act J t ≤ act J (t + 1)
  act_strict_step : ∀ J t, t < s → act J t < s → act J t < act J (t + 1)
  crit_le_sat : ∀ J, crit J ≤ s
  crit_id : crit id = s
  eq_id_of_crit_eq_sat : ∀ J, crit J = s → J = id
  fix_iff_le_crit : ∀ J u, u ≤ s → ((∀ t, t < u → act J t = t) ↔ u ≤ crit J)
  bat_comp_self : ∀ J K, comp (bat J K) J = comp J K
  crit_bat : ∀ J K, crit (bat J K) = act J (crit K)
  comp_bat : ∀ J K P, bat (comp J K) P = bat J (bat K P)
  bat_distrib : ∀ J K P, bat J (bat K P) = bat (bat J K) (bat J P)

namespace RowSystem

variable {s : Nat} (R : RowSystem s)

/-- `Fix R J u` means `J` fixes every `t < u` (`tables.tex` line 92). -/
def Fix (J : R.M) (u : Nat) : Prop :=
  ∀ t, t < u → R.act J t = t

theorem lt_sat_of_act_lt_sat (J : R.M) {t : Nat} (h : R.act J t < s) : t < s := by
  by_cases hts : t < s
  · exact hts
  · exfalso; rw [R.act_ge_sat J t (by omega)] at h; omega

theorem fix_zero (J : R.M) : R.Fix J 0 := by
  intro t ht
  omega

theorem fix_id (u : Nat) (hu : u ≤ s) : R.Fix R.id u := by
  intro t ht
  exact R.act_id t (by omega)

theorem fix_mono {J : R.M} {u v : Nat} (huv : u ≤ v) (h : R.Fix J v) : R.Fix J u := by
  intro t ht
  exact h t (by omega)

theorem fix_comp {J K : R.M} {u : Nat} (hu : u ≤ s) (hJ : R.Fix J u) (hK : R.Fix K u) :
    R.Fix (R.comp J K) u := by
  intro t ht
  rw [R.act_comp J K t (by omega), hK t ht, hJ t ht]

theorem act_mono (J : R.M) {t₁ t₂ : Nat} (h12 : t₁ ≤ t₂) (h2s : t₂ ≤ s) :
    R.act J t₁ ≤ R.act J t₂ := by
  induction t₂ with
  | zero =>
    have : t₁ = 0 := by omega
    subst this
    exact Nat.le_refl _
  | succ k ih =>
    by_cases hk : t₁ ≤ k
    · exact Nat.le_trans (ih hk (by omega)) (R.act_mono_step J k (by omega))
    · have : t₁ = k + 1 := by omega
      subst this
      exact Nat.le_refl _

theorem act_strict_lt (J : R.M) {t₁ t₂ : Nat} (hlt : t₁ < t₂) (h2s : t₂ ≤ s)
    (hnsat : R.act J t₁ < s) : R.act J t₁ < R.act J t₂ := by
  have hstep : R.act J t₁ < R.act J (t₁ + 1) :=
    R.act_strict_step J t₁ (by omega) hnsat
  have hrest : R.act J (t₁ + 1) ≤ R.act J t₂ :=
    R.act_mono J (by omega) h2s
  omega

theorem act_strict_of_target_lt_sat (J : R.M) {t₁ t₂ : Nat} (hlt : t₁ < t₂) (h2s : t₂ ≤ s)
    (htgt : R.act J t₂ < s) : R.act J t₁ < R.act J t₂ := by
  have hm : R.act J t₁ ≤ R.act J t₂ := R.act_mono J (by omega) h2s
  exact R.act_strict_lt J hlt h2s (by omega)

/-- `labels.tex` line 59 (`lt-n-huge-en.tex` line 985):
    For `t < s`, `J t = t` iff `J` fixes `[0, t]`, i.e. `Fix J (t + 1)`. -/
theorem act_eq_iff_fix_succ (J : R.M) {t : Nat} (ht : t < s) :
    R.act J t = t ↔ R.Fix J (t + 1) := by
  constructor
  · intro heq u hu
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hu) with rfl | hlt
    · exact heq
    · have hinfl : u ≤ R.act J u := R.act_infl J u (by omega)
      by_cases hgt : u < R.act J u
      · have hgap : ∀ d, u + d ≤ t → u + d + 1 ≤ R.act J (u + d) := by
          intro d
          induction d with
          | zero =>
            intro _
            simp only [Nat.add_zero]; omega
          | succ d ih =>
            intro hd
            have prev := ih (by omega)
            have hprev_lt_s : R.act J (u + d) < s := by
              have hm := R.act_mono J (t₁ := u + d) (t₂ := t) (by omega) (by omega)
              omega
            have hst := R.act_strict_step J (u + d) (by omega) hprev_lt_s
            have hadd : u + (d + 1) = (u + d) + 1 := by omega
            rw [hadd]
            omega
        have hbad := hgap (t - u) (by omega)
        have hsub : u + (t - u) = t := by omega
        rw [hsub] at hbad
        omega
      · omega
  · intro hfix
    exact hfix t (by omega)

/-- `(3.3)` (`tables.tex` line 112): `Fix(K, u) → Fix(J ⊳ K, J u)` for `u ≤ s`. -/
theorem fix_bat (J K : R.M) {u : Nat} (hu : u ≤ s) (hK : R.Fix K u) :
    R.Fix (R.bat J K) (R.act J u) := by
  have hcritK : u ≤ R.crit K := (R.fix_iff_le_crit K u hu).mp hK
  have hju_le : R.act J u ≤ s := R.act_le_sat J u hu
  have hbat_crit : R.act J u ≤ R.crit (R.bat J K) := by
    rw [R.crit_bat J K]
    exact R.act_mono J hcritK (R.crit_le_sat K)
  exact (R.fix_iff_le_crit (R.bat J K) (R.act J u) hju_le).mpr hbat_crit

/-- `reading.tex` line 101: If `Fix(L, v)` (`v ≤ s`) and `J v = s` saturates, then `J ⊳ L = id`. -/
theorem bat_eq_id_of_sat (J L : R.M) {v : Nat} (hv : v ≤ s) (hL : R.Fix L v)
    (hsat : R.act J v = s) : R.bat J L = R.id := by
  have hcritL : v ≤ R.crit L := (R.fix_iff_le_crit L v hv).mp hL
  have hm : R.act J v ≤ R.act J (R.crit L) := R.act_mono J hcritL (R.crit_le_sat L)
  have hcb : R.crit (R.bat J L) = R.act J (R.crit L) := R.crit_bat J L
  have hge : R.crit (R.bat J L) ≤ s := R.crit_le_sat (R.bat J L)
  exact R.eq_id_of_crit_eq_sat (R.bat J L) (by omega)

/-- Action-level form of `(3.2a)`: `(J ⊳ K)(J t) = J(K t)` for `t ≤ s`. -/
theorem act_bat_act (J K : R.M) {t : Nat} (ht : t ≤ s) :
    R.act (R.bat J K) (R.act J t) = R.act J (R.act K t) := by
  rw [← R.act_comp (R.bat J K) J t ht, R.bat_comp_self J K, R.act_comp J K t ht]

/-- `reading.tex` line 74 (`Lemma 7.1` covariance identity):
    `((L ⊳ W) ⊳ (L ⊳ P)) L = L (W ⊳ P)`. -/
theorem lemma71_cov_id (L W P : R.M) :
    R.comp (R.bat (R.bat L W) (R.bat L P)) L = R.comp L (R.bat W P) := by
  rw [← R.bat_distrib L W P, R.bat_comp_self L (R.bat W P)]

/-- `reading.tex` line 301 & 337: `(Q ⊳ Q)(Q t) = Q(Q t)` for `t ≤ s`. -/
theorem act_self_bat (Q : R.M) {t : Nat} (ht : t ≤ s) :
    R.act (R.bat Q Q) (R.act Q t) = R.act Q (R.act Q t) :=
  R.act_bat_act Q Q ht

/-- `reading.tex` line 290: For `I = Q ⊳ W` and `J = Q ⊳ P`, `I ⊳ J = Q ⊳ (W ⊳ P)`. -/
theorem zigzag_M_eq (Q W P : R.M) :
    R.bat (R.bat Q W) (R.bat Q P) = R.bat Q (R.bat W P) :=
  (R.bat_distrib Q W P).symm

/-- `reading.tex` line 300: `M (Q (W t)) = Q (W (P t))` for `M = (Q ⊳ W) ⊳ (Q ⊳ P)` and `t ≤ s`. -/
theorem zigzag_M_act (Q W P : R.M) {t : Nat} (ht : t ≤ s) :
    R.act (R.bat (R.bat Q W) (R.bat Q P)) (R.act Q (R.act W t)) =
      R.act Q (R.act W (R.act P t)) := by
  rw [R.zigzag_M_eq Q W P]
  have hwt : R.act W t ≤ s := R.act_le_sat W t ht
  rw [R.act_bat_act Q (R.bat W P) hwt, R.act_bat_act W P ht]

end RowSystem

/-! ### §5.1 Columns, Prefixes, Edges, Active Submonoid, and Chains -/

/-- Apply row `J` pointwise to a coordinate sequence `T : Nat → Nat`. -/
def actSeq {s : Nat} (R : RowSystem s) (J : R.M) (T : Nat → Nat) : Nat → Nat :=
  fun i => R.act J (T i)

/-- Replace coordinate `r` of sequence `T` by `w`. -/
def setAt (T : Nat → Nat) (r w : Nat) : Nat → Nat :=
  fun i => if i = r then w else T i

/-- Strictly increasing prefix `(T_0, ..., T_r)` in `[0, s)`. -/
def IsPrefix (s r : Nat) (T : Nat → Nat) : Prop :=
  (∀ i, i < r → T i < T (i + 1)) ∧ T r < s

/-- Column of height `H` in `[0, s)` (`trials.tex` line 31). -/
abbrev IsCol (s H : Nat) (T : Nat → Nat) : Prop :=
  IsPrefix s H T

theorem IsPrefix.entry_lt_entry {s r : Nat} {T : Nat → Nat} (h : IsPrefix s r T)
    {i j : Nat} (hij : i < j) (hjr : j ≤ r) : T i < T j := by
  induction j with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hij) with heq | hlt
    · rw [heq]
      exact h.1 k (by omega)
    · exact Nat.lt_trans (ih hlt (by omega)) (h.1 k (by omega))

theorem IsPrefix.entry_le_entry {s r : Nat} {T : Nat → Nat} (h : IsPrefix s r T)
    {i j : Nat} (hij : i ≤ j) (hjr : j ≤ r) : T i ≤ T j := by
  rcases Nat.eq_or_lt_of_le hij with rfl | hlt
  · exact Nat.le_refl _
  · exact Nat.le_of_lt (h.entry_lt_entry hlt hjr)

theorem IsPrefix.entry_lt_sat {s r : Nat} {T : Nat → Nat} (h : IsPrefix s r T)
    {i : Nat} (hir : i ≤ r) : T i < s := by
  have hle := h.entry_le_entry hir (Nat.le_refl r)
  have h2 := h.2
  omega

theorem IsPrefix.take {s r r' : Nat} {T : Nat → Nat} (h : IsPrefix s r T) (hr : r' ≤ r) :
    IsPrefix s r' T := by
  refine ⟨fun i hi => h.1 i (by omega), h.entry_lt_sat hr⟩

theorem IsPrefix.act {s r : Nat} (R : RowSystem s) (J : R.M) {T : Nat → Nat}
    (h : IsPrefix s r T) (hnsat : R.act J (T r) < s) :
    IsPrefix s r (actSeq R J T) := by
  refine ⟨?_, hnsat⟩
  intro i hi
  have hstep : T i < T (i + 1) := h.1 i hi
  have h1le : T (i + 1) ≤ T r := h.entry_le_entry (by omega) (Nat.le_refl r)
  have h1sat : R.act J (T (i + 1)) < s := by
    have hm := R.act_mono J h1le (by have := h.2; omega)
    omega
  exact R.act_strict_of_target_lt_sat J hstep
    (by have := h.entry_lt_sat (i := i + 1) (by omega); omega) h1sat

theorem IsPrefix.setAt_last {s r w : Nat} {T : Nat → Nat} (h : IsPrefix s r T)
    (_hr : 0 < r) (hw1 : T r ≤ w) (hw2 : w < s) :
    IsPrefix s r (setAt T r w) := by
  refine ⟨?_, by simp [setAt, hw2]⟩
  intro i hi
  by_cases hir : i + 1 = r
  · have hne : i ≠ r := by omega
    have hlt : T i < T r := by rw [← hir]; exact h.1 i hi
    simp only [setAt, hne, hir, ↓reduceIte]
    omega
  · have hne1 : i ≠ r := by omega
    have hne2 : i + 1 ≠ r := hir
    simp only [setAt, hne1, hne2, ↓reduceIte]
    exact h.1 i hi

/-- Edge `S → T` of height `H` (`trials.tex` eq. (5.1) `\eqref{edge}`). -/
def Edge {s : Nat} (R : RowSystem s) (H : Nat) (S T : Nat → Nat) : Prop :=
  IsCol s H S ∧ IsCol s H T ∧ S H < T 0 ∧
  ∀ r, 1 ≤ r → r ≤ H →
    ∃ Q : R.M, R.Fix Q (S 0) ∧
      (∀ i, i < r → R.act Q (S i) = T i) ∧
      R.act Q (T (r - 1)) ≤ T r

theorem Edge.truncate {s H H' : Nat} {R : RowSystem s} {S T : Nat → Nat}
    (h : Edge R H S T) (hH : H' ≤ H) : Edge R H' S T := by
  rcases h with ⟨hS, hT, hgap, hwit⟩
  refine ⟨hS.take hH, hT.take hH, ?_, ?_⟩
  · have hle : S H' ≤ S H := hS.entry_le_entry hH (Nat.le_refl H)
    omega
  · intro r hr1 hr2
    exact hwit r hr1 (by omega)

/-- Edge transport under `J` when `J T_H < s` (`trials.tex` lines 44–46). -/
theorem Edge.act {s H : Nat} {R : RowSystem s} (J : R.M) {S T : Nat → Nat}
    (h : Edge R H S T) (hnsat : R.act J (T H) < s) :
    Edge R H (actSeq R J S) (actSeq R J T) := by
  rcases h with ⟨hS, hT, hgap, hwit⟩
  have hSH_lt_TH : S H < T H :=
    Nat.lt_of_lt_of_le hgap (hT.entry_le_entry (Nat.zero_le H) (Nat.le_refl H))
  have hJS_sat : R.act J (S H) < s := by
    have := R.act_strict_of_target_lt_sat J hSH_lt_TH (by have := hT.2; omega) hnsat
    omega
  refine ⟨hS.act R J hJS_sat, hT.act R J hnsat, ?_, ?_⟩
  · have hT0_sat : R.act J (T 0) < s := by
      have hm := R.act_mono J (hT.entry_le_entry (Nat.zero_le H) (Nat.le_refl H))
        (by have := hT.2; omega)
      omega
    exact R.act_strict_of_target_lt_sat J hgap
      (by have := hT.entry_lt_sat (Nat.zero_le H); omega) hT0_sat
  · intro r hr1 hr2
    obtain ⟨Q, hfix, hmatch, hcap⟩ := hwit r hr1 hr2
    refine ⟨R.bat J Q, ?_, ?_, ?_⟩
    · exact R.fix_bat J Q (by have := hS.entry_lt_sat (Nat.zero_le H); omega) hfix
    · intro i hi
      dsimp [actSeq]
      rw [R.act_bat_act J Q (by have := hS.entry_lt_sat (i := i) (by omega); omega), hmatch i hi]
    · dsimp [actSeq]
      have hTr1 : T (r - 1) ≤ s := by have := hT.entry_lt_sat (i := r - 1) (by omega); omega
      rw [R.act_bat_act J Q hTr1]
      exact R.act_mono J hcap (by have := hT.entry_lt_sat hr2; omega)

/-- Edge composition `S → T → V ⟹ S → V` (`trials.tex` lines 46–54). -/
theorem Edge.trans {s H : Nat} {R : RowSystem s} {S T V : Nat → Nat}
    (hST : Edge R H S T) (hTV : Edge R H T V) : Edge R H S V := by
  rcases hST with ⟨hS, hT, hgap1, hwit1⟩
  rcases hTV with ⟨_, hV, hgap2, hwit2⟩
  have hSH_lt_V0 : S H < V 0 := by
    have hT0_le_TH : T 0 ≤ T H := hT.entry_le_entry (Nat.zero_le H) (Nat.le_refl H)
    omega
  refine ⟨hS, hV, hSH_lt_V0, ?_⟩
  intro r hr1 hr2
  obtain ⟨Q, hfixQ, hmatchQ, hcapQ⟩ := hwit1 r hr1 hr2
  obtain ⟨D, hfixD, hmatchD, hcapD⟩ := hwit2 r hr1 hr2
  refine ⟨R.bat D Q, ?_, ?_, ?_⟩
  · have hS0_lt_T0 : S 0 < T 0 := by
      have := hS.entry_le_entry (Nat.zero_le H) (Nat.le_refl H)
      omega
    have hDS0 : R.act D (S 0) = S 0 := hfixD (S 0) hS0_lt_T0
    rw [← hDS0]
    exact R.fix_bat D Q (by have := hS.entry_lt_sat (Nat.zero_le H); omega) hfixQ
  · intro i hi
    have hSi_lt_T0 : S i < T 0 := by
      have := hS.entry_le_entry (i := i) (j := H) (by omega) (Nat.le_refl H)
      omega
    have hDSi : R.act D (S i) = S i := hfixD (S i) hSi_lt_T0
    rw [← hDSi, R.act_bat_act D Q (by have := hS.entry_lt_sat (i := i) (by omega); omega)]
    rw [hmatchQ i hi, hmatchD i hi]
  · have hDTr1 : R.act D (T (r - 1)) = V (r - 1) := hmatchD (r - 1) (by omega)
    rw [← hDTr1]
    rw [R.act_bat_act D Q (by have := hT.entry_lt_sat (i := r - 1) (by omega); omega)]
    have h1 : R.act D (R.act Q (T (r - 1))) ≤ R.act D (T r) :=
      R.act_mono D hcapQ (by have := hT.entry_lt_sat hr2; omega)
    have hTr_lt_Vr1 : T r < V (r - 1) := by
      have hTr_le_TH : T r ≤ T H := hT.entry_le_entry hr2 (Nat.le_refl H)
      have hV0_le_Vr1 : V 0 ≤ V (r - 1) := hV.entry_le_entry (Nat.zero_le _) (by omega)
      omega
    have hDVr1_lt_s : R.act D (V (r - 1)) < s := by
      have hVr_lt_s : V r < s := hV.entry_lt_sat hr2
      omega
    have h2 : R.act D (T r) < R.act D (V (r - 1)) :=
      R.act_strict_of_target_lt_sat D hTr_lt_Vr1
        (by have := hV.entry_lt_sat (i := r - 1) (by omega); omega) hDVr1_lt_s
    omega

/-- Base column data `(s, H, B)` with `H ≥ 6` (`trials.tex` lines 32–34). -/
structure BaseData {s : Nat} (R : RowSystem s) where
  H : Nat
  hH : 6 ≤ H
  B : Nat → Nat
  isCol : IsCol s H B

/-- Active submonoid `M = { J : Fix(J, B_H + 1) }` (`trials.tex` line 59). -/
def InAct {s : Nat} {R : RowSystem s} (bd : BaseData R) (J : R.M) : Prop :=
  R.Fix J (bd.B bd.H + 1)

theorem InAct.id {s : Nat} {R : RowSystem s} (bd : BaseData R) : InAct bd R.id :=
  R.fix_id (bd.B bd.H + 1) (by have := bd.isCol.2; omega)

theorem InAct.comp {s : Nat} {R : RowSystem s} {bd : BaseData R} {J K : R.M}
    (hJ : InAct bd J) (hK : InAct bd K) : InAct bd (R.comp J K) :=
  R.fix_comp (by have := bd.isCol.2; omega) hJ hK

theorem InAct.bat {s : Nat} {R : RowSystem s} {bd : BaseData R} {J K : R.M}
    (_hJ : InAct bd J) (hK : InAct bd K) : InAct bd (R.bat J K) := by
  have h1 := R.fix_bat J K (by have := bd.isCol.2; omega) hK
  exact R.fix_mono
    (by have := R.act_infl J (bd.B bd.H + 1) (by have := bd.isCol.2; omega); omega) h1

theorem InAct.fixes_base {s : Nat} {R : RowSystem s} {bd : BaseData R} {J : R.M}
    (hJ : InAct bd J) {i : Nat} (hi : i ≤ bd.H) : R.act J (bd.B i) = bd.B i := by
  have hle : bd.B i ≤ bd.B bd.H := bd.isCol.entry_le_entry hi (Nat.le_refl bd.H)
  exact hJ (bd.B i) (by omega)

/-- Available column: `B → T` (`trials.tex` line 56). -/
def Avail {s : Nat} {R : RowSystem s} (bd : BaseData R) (T : Nat → Nat) : Prop :=
  Edge R bd.H bd.B T

theorem Avail.isCol {s : Nat} {R : RowSystem s} {bd : BaseData R} {T : Nat → Nat}
    (h : Avail bd T) : IsCol s bd.H T :=
  h.2.1

theorem Avail.above_base {s : Nat} {R : RowSystem s} {bd : BaseData R} {T : Nat → Nat}
    (h : Avail bd T) : bd.B bd.H < T 0 :=
  h.2.2.1

theorem Avail.witness_inAct {s : Nat} {R : RowSystem s} {bd : BaseData R} {S : Nat → Nat}
    (hS : Avail bd S) {Q : R.M} (hfix : R.Fix Q (S 0)) : InAct bd Q :=
  R.fix_mono (by have := hS.above_base; omega) hfix

theorem Avail.actCol {s : Nat} {R : RowSystem s} {bd : BaseData R} {J : R.M} {T : Nat → Nat}
    (hJ : InAct bd J) (hT : Avail bd T) (hnsat : R.act J (T bd.H) < s) :
    Avail bd (actSeq R J T) := by
  have htr : Edge R bd.H (actSeq R J bd.B) (actSeq R J T) := Edge.act J hT hnsat
  rcases htr with ⟨_, hJT, hgap, hwit⟩
  refine ⟨bd.isCol, hJT, ?_, ?_⟩
  · dsimp [actSeq] at hgap
    rw [hJ.fixes_base (Nat.le_refl bd.H)] at hgap
    exact hgap
  · intro r hr1 hr2
    obtain ⟨Q, hfix, hmatch, hcap⟩ := hwit r hr1 hr2
    dsimp [actSeq] at hfix
    rw [hJ.fixes_base (Nat.zero_le bd.H)] at hfix
    refine ⟨Q, hfix, ?_, hcap⟩
    intro i hi
    have hm := hmatch i hi
    dsimp [actSeq] at hm
    rw [hJ.fixes_base (by omega)] at hm
    exact hm

/-- Available chain `T^0 → ... → T^m` of length `m` and height `bd.H`. -/
structure AvailChain {s : Nat} {R : RowSystem s} (bd : BaseData R) (m : Nat) where
  col : Nat → (Nat → Nat)
  avail_zero : Avail bd (col 0)
  step : ∀ k, k < m → Edge R bd.H (col k) (col (k + 1))

theorem AvailChain.avail_at {s : Nat} {R : RowSystem s} {bd : BaseData R} {m : Nat}
    (ch : AvailChain bd m) {k : Nat} (hk : k ≤ m) : Avail bd (ch.col k) := by
  induction k with
  | zero => exact ch.avail_zero
  | succ j ih =>
    exact Edge.trans (ih (by omega)) (ch.step j (by omega))

theorem AvailChain.edge_between {s : Nat} {R : RowSystem s} {bd : BaseData R} {m : Nat}
    (ch : AvailChain bd m) {i j : Nat} (hij : i < j) (hjm : j ≤ m) :
    Edge R bd.H (ch.col i) (ch.col j) := by
  induction j with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hij) with heq | hlt
    · rw [heq]
      exact ch.step k (by omega)
    · exact Edge.trans (ih hlt (by omega)) (ch.step k (by omega))

theorem AvailChain.time_le {s : Nat} {R : RowSystem s} {bd : BaseData R} {m : Nat}
    (ch : AvailChain bd m) {i j : Nat} (hij : i ≤ j) (hjm : j ≤ m) :
    ch.col i 0 ≤ ch.col j 0 := by
  rcases Nat.eq_or_lt_of_le hij with rfl | hlt
  · exact Nat.le_refl _
  · have he := ch.edge_between hlt hjm
    have h0H := he.1.entry_le_entry (Nat.zero_le bd.H) (Nat.le_refl bd.H)
    have hgap := he.2.2.1
    omega

/-- Transport an `AvailChain` by `J ∈ Act`. -/
def AvailChain.act {s : Nat} {R : RowSystem s} {bd : BaseData R} {m : Nat}
    (ch : AvailChain bd m) {J : R.M} (hJ : InAct bd J)
    (hnsat : R.act J (ch.col m bd.H) < s) : AvailChain bd m where
  col k := actSeq R J (ch.col k)
  avail_zero := by
    have h0_le : ch.col 0 bd.H ≤ ch.col m bd.H := by
      rcases Nat.eq_zero_or_pos m with rfl | hpos
      · exact Nat.le_refl _
      · have he := ch.edge_between hpos (Nat.le_refl m)
        have h1 := he.2.2.1
        have h2 := he.2.1.entry_le_entry (Nat.zero_le bd.H) (Nat.le_refl bd.H)
        omega
    have h0_sat : R.act J (ch.col 0 bd.H) < s := by
      have hm := R.act_mono J h0_le (by have := (ch.avail_at (Nat.le_refl m)).isCol.2; omega)
      omega
    exact ch.avail_zero.actCol hJ h0_sat
  step k hk := by
    have hk1_le : ch.col (k + 1) bd.H ≤ ch.col m bd.H := by
      rcases Nat.eq_or_lt_of_le (by omega : k + 1 ≤ m) with heq | hlt
      · rw [heq]
        exact Nat.le_refl _
      · have he := ch.edge_between hlt (Nat.le_refl m)
        have h1 := he.2.2.1
        have h2 := he.2.1.entry_le_entry (Nat.zero_le bd.H) (Nat.le_refl bd.H)
        omega
    have hk1_sat : R.act J (ch.col (k + 1) bd.H) < s := by
      have hm := R.act_mono J hk1_le (by have := (ch.avail_at (Nat.le_refl m)).isCol.2; omega)
      omega
    exact (ch.step k hk).act J hk1_sat

/-- Truncate an `AvailChain` of length `m` to an initial segment `m' ≤ m`. -/
def AvailChain.take {s : Nat} {R : RowSystem s} {bd : BaseData R} {m : Nat}
    (ch : AvailChain bd m) {m' : Nat} (hm : m' ≤ m) : AvailChain bd m' where
  col := ch.col
  avail_zero := ch.avail_zero
  step k hk := ch.step k (by omega)

/-- Drop the first `d` edges of an `AvailChain` of length `d + m'`. -/
def AvailChain.drop {s : Nat} {R : RowSystem s} {bd : BaseData R} {m : Nat}
    (ch : AvailChain bd m) (d m' : Nat) (hdm : d + m' ≤ m) : AvailChain bd m' where
  col k := ch.col (d + k)
  avail_zero := ch.avail_at (by omega)
  step k hk := by
    have heq : d + (k + 1) = (d + k) + 1 := by omega
    rw [heq]
    exact ch.step (d + k) (by omega)

/-! ### §5.2 Short Chains (`Lemma 5.1`), Cells, Order, and Eligibility -/

/-- Chain of `n` edges of height `H - 1` starting at `S` (`trials.tex` line 95). -/
structure ShortChain {s : Nat} (R : RowSystem s) (H : Nat) (S : Nat → Nat) (n : Nat) where
  col : Nat → (Nat → Nat)
  start_eq : ∀ i, i ≤ H - 1 → col 0 i = S i
  zero_isCol : IsCol s (H - 1) (col 0)
  step : ∀ k, k < n → Edge R (H - 1) (col k) (col (k + 1))

theorem ShortChain.mono_end {s H n : Nat} {R : RowSystem s} {S : Nat → Nat}
    (sc : ShortChain R H S n) {a b : Nat} (hab : a ≤ b) (hbn : b ≤ n) :
    sc.col a (H - 1) ≤ sc.col b (H - 1) := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst this
    exact Nat.le_refl _
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hab with rfl | hlt
    · exact Nat.le_refl _
    · have hprev := ih (by omega) (by omega)
      have he := sc.step k (by omega)
      have h1 := he.2.2.1
      have h2 := he.2.1.entry_le_entry (Nat.zero_le (H - 1)) (Nat.le_refl _)
      omega

/-- `NumPresent bd n t` corresponds to `e(n) < t` (`trials.tex` lines 94–98). -/
def NumPresent {s : Nat} {R : RowSystem s} (bd : BaseData R) (n t : Nat) : Prop :=
  ∃ sc : ShortChain R bd.H bd.B n, sc.col n (bd.H - 1) < t

theorem numPresent_zero {s : Nat} {R : RowSystem s} (bd : BaseData R) {t : Nat}
    (ht : bd.B bd.H < t) : NumPresent bd 0 t := by
  let sc0 : ShortChain R bd.H bd.B 0 :=
    ⟨fun _ => bd.B, fun _ _ => rfl, bd.isCol.take (by omega), fun _ hk => by omega⟩
  refine ⟨sc0, ?_⟩
  have hle := bd.isCol.entry_le_entry (i := bd.H - 1) (j := bd.H) (by omega) (Nat.le_refl bd.H)
  change bd.B (bd.H - 1) < t
  omega

/-- `Lemma 5.1` (`short:edge`, `trials.tex` lines 104–117). -/
theorem lemma51_short_edge {s : Nat} {R : RowSystem s} (bd : BaseData R)
    {T : Nat → Nat} (hT : Avail bd T) {n : Nat} (hn : NumPresent bd n (T 0)) :
    (∃ scT : ShortChain R bd.H T n, scT.col n (bd.H - 1) < T bd.H) ∧
    NumPresent bd (n + 1) (T bd.H) := by
  obtain ⟨sc, hlt⟩ := hn
  have hHpos : 1 ≤ bd.H := by have := bd.hH; omega
  obtain ⟨Q, _, hmatchQ, hcapQ⟩ := hT.2.2.2 bd.H hHpos (Nat.le_refl bd.H)
  have hEndCol : IsCol s (bd.H - 1) (sc.col n) := by
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · exact sc.zero_isCol
    · have he := sc.step (n - 1) (by omega)
      have hn1 : n - 1 + 1 = n := by omega
      rw [hn1] at he
      exact he.2.1
  have hQend_lt : R.act Q (sc.col n (bd.H - 1)) < T bd.H := by
    have hT0_le : T 0 ≤ T (bd.H - 1) := hT.isCol.entry_le_entry (Nat.zero_le _) (by omega)
    have hQT0_le : R.act Q (T 0) ≤ T bd.H := by
      have hm := R.act_mono Q hT0_le
        (by have := hT.isCol.entry_lt_sat (i := bd.H - 1) (by omega); omega)
      omega
    have hQT0_lt_s : R.act Q (T 0) < s := by have := hT.isCol.2; omega
    have hst := R.act_strict_of_target_lt_sat Q hlt
      (by have := hT.isCol.entry_lt_sat (Nat.zero_le bd.H); omega) hQT0_lt_s
    omega
  let scT : ShortChain R bd.H T n := {
    col := fun k => actSeq R Q (sc.col k)
    start_eq := by
      intro i hi
      dsimp [actSeq]
      rw [sc.start_eq i hi]
      exact hmatchQ i (by omega)
    zero_isCol := by
      have h0_le : sc.col 0 (bd.H - 1) ≤ sc.col n (bd.H - 1) :=
        sc.mono_end (Nat.zero_le n) (Nat.le_refl n)
      exact sc.zero_isCol.act R Q (by
        have hm := R.act_mono Q h0_le (by have := hEndCol.2; omega)
        have := hT.isCol.2
        omega)
    step := by
      intro k hk
      have hk1_le : sc.col (k + 1) (bd.H - 1) ≤ sc.col n (bd.H - 1) :=
        sc.mono_end (by omega) (Nat.le_refl n)
      have hk1_sat : R.act Q (sc.col (k + 1) (bd.H - 1)) < s := by
        have hm := R.act_mono Q hk1_le (by have := hEndCol.2; omega)
        have := hT.isCol.2
        omega
      exact (sc.step k hk).act Q hk1_sat
  }
  refine ⟨⟨scT, hQend_lt⟩, ?_⟩
  let nextCol : Nat → (Nat → Nat) := fun k => if k = 0 then bd.B else scT.col (k - 1)
  let scNext : ShortChain R bd.H bd.B (n + 1) := {
    col := nextCol
    start_eq := fun _ _ => rfl
    zero_isCol := bd.isCol.take (by omega)
    step := by
      intro k hk
      rcases Nat.eq_zero_or_pos k with rfl | hpos
      · change Edge R (bd.H - 1) bd.B (scT.col 0)
        have hBT : Edge R (bd.H - 1) bd.B T := Edge.truncate hT (by omega)
        rcases hBT with ⟨hB1, _, hgap1, hwit1⟩
        refine ⟨hB1, scT.zero_isCol, ?_, ?_⟩
        · rw [scT.start_eq 0 (Nat.zero_le _)]
          exact hgap1
        · intro r hr1 hr2
          obtain ⟨Qr, hfixQr, hmatchQr, hcapQr⟩ := hwit1 r hr1 hr2
          refine ⟨Qr, hfixQr, ?_, ?_⟩
          · intro i hi
            rw [scT.start_eq i (by omega)]
            exact hmatchQr i hi
          · rw [scT.start_eq (r - 1) (by omega), scT.start_eq r hr2]
            exact hcapQr
      · have hk0 : k ≠ 0 := by omega
        dsimp [nextCol]
        simp only [hk0, ↓reduceIte]
        have hsub : k - 1 + 1 = k := by omega
        have hst := scT.step (k - 1) (by omega)
        rwa [hsub] at hst
  }
  refine ⟨scNext, ?_⟩
  change scT.col n (bd.H - 1) < T bd.H
  exact hQend_lt

/-- 6-coordinate marker `(A_0, A_1, A_2, A_3, A_4, A_5)` for positive cells (`trials.tex` line 72). -/
structure Marker6 where
  a0 : Nat
  a1 : Nat
  a2 : Nat
  a3 : Nat
  a4 : Nat
  a5 : Nat
  deriving DecidableEq

def Marker6.get (A : Marker6) : Nat → Nat
  | 0 => A.a0
  | 1 => A.a1
  | 2 => A.a2
  | 3 => A.a3
  | 4 => A.a4
  | _ => A.a5

def Marker6.ofSeq (T : Nat → Nat) : Marker6 :=
  ⟨T 0, T 1, T 2, T 3, T 4, T 5⟩

def Marker6.act {s : Nat} (R : RowSystem s) (J : R.M) (A : Marker6) : Marker6 :=
  ⟨R.act J A.a0, R.act J A.a1, R.act J A.a2, R.act J A.a3, R.act J A.a4, R.act J A.a5⟩

/-- Non-dependent cell representation (`trials.tex` lines 70–74). -/
inductive RawCell where
  | bot : RawCell
  | pos (p : Nat) (A : Marker6) : RawCell
  deriving DecidableEq

/-- Cell validity at time `t`: `⊥` valid for `B_H < t < s`;
    positive cell `(p, A)` requires `B_H < p < A_0 < ... < A_5 < t < s`. -/
def CellValid {s : Nat} {R : RowSystem s} (bd : BaseData R) (t : Nat) : RawCell → Prop
  | .bot => bd.B bd.H < t ∧ t < s
  | .pos p A =>
      bd.B bd.H < p ∧ p < A.a0 ∧
      A.a0 < A.a1 ∧ A.a1 < A.a2 ∧ A.a2 < A.a3 ∧ A.a3 < A.a4 ∧ A.a4 < A.a5 ∧
      A.a5 < t ∧ t < s

theorem CellValid.time_bounds {s : Nat} {R : RowSystem s} {bd : BaseData R} {t : Nat} {c : RawCell}
    (hc : CellValid bd t c) : bd.B bd.H < t ∧ t < s := by
  cases c with
  | bot => exact hc
  | pos p A =>
    dsimp [CellValid] at hc
    omega

theorem CellValid.get_bounds {s : Nat} {R : RowSystem s} {bd : BaseData R} {t p : Nat}
    {A : Marker6} (hc : CellValid bd t (.pos p A)) (i : Nat) :
    p < A.get i ∧ A.get i ≤ A.a5 ∧ A.get i < t := by
  dsimp [CellValid] at hc
  match i with
  | 0 => simp only [Marker6.get]; omega
  | 1 => simp only [Marker6.get]; omega
  | 2 => simp only [Marker6.get]; omega
  | 3 => simp only [Marker6.get]; omega
  | 4 => simp only [Marker6.get]; omega
  | _ + 5 => simp only [Marker6.get]; omega

/-- Row action on `RawCell`. -/
def actCell {s : Nat} (R : RowSystem s) (J : R.M) : RawCell → RawCell
  | .bot => .bot
  | .pos p A => .pos (R.act J p) (A.act R J)

@[simp] theorem actCell_bot {s : Nat} (R : RowSystem s) (J : R.M) :
    actCell R J .bot = .bot := rfl

theorem actCell_get {s : Nat} (R : RowSystem s) (J : R.M) (A : Marker6) (i : Nat) :
    (A.act R J).get i = R.act J (A.get i) := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | _ + 5 => rfl

theorem actCell_id {s : Nat} {R : RowSystem s} {bd : BaseData R} {t : Nat} {c : RawCell}
    (hc : CellValid bd t c) : actCell R R.id c = c := by
  cases c with
  | bot => rfl
  | pos p A =>
    dsimp [CellValid] at hc
    dsimp [actCell, Marker6.act]
    rw [R.act_id p (by omega), R.act_id A.a0 (by omega), R.act_id A.a1 (by omega),
      R.act_id A.a2 (by omega), R.act_id A.a3 (by omega), R.act_id A.a4 (by omega),
      R.act_id A.a5 (by omega)]

theorem actCell_comp {s : Nat} {R : RowSystem s} {bd : BaseData R} {t : Nat} {c : RawCell}
    (hc : CellValid bd t c) (K J : R.M) :
    actCell R (R.comp K J) c = actCell R K (actCell R J c) := by
  cases c with
  | bot => rfl
  | pos p A =>
    dsimp [CellValid] at hc
    dsimp [actCell, Marker6.act]
    rw [R.act_comp K J p (by omega), R.act_comp K J A.a0 (by omega),
      R.act_comp K J A.a1 (by omega), R.act_comp K J A.a2 (by omega),
      R.act_comp K J A.a3 (by omega), R.act_comp K J A.a4 (by omega),
      R.act_comp K J A.a5 (by omega)]

theorem CellValid.mono_time {s : Nat} {R : RowSystem s} {bd : BaseData R} {t v : Nat} {c : RawCell}
    (hc : CellValid bd t c) (htv : t ≤ v) (hvs : v < s) : CellValid bd v c := by
  cases c with
  | bot =>
    dsimp [CellValid] at hc ⊢
    omega
  | pos p A =>
    dsimp [CellValid] at hc ⊢
    omega

theorem CellValid.act {s : Nat} {R : RowSystem s} {bd : BaseData R} {t v : Nat} {c : RawCell}
    (hc : CellValid bd t c) {J : R.M} (_hJ : InAct bd J) (hJt : R.act J t ≤ v) (hvs : v < s) :
    CellValid bd v (actCell R J c) := by
  have hJts : R.act J t < s := by omega
  cases c with
  | bot =>
    dsimp [CellValid] at hc ⊢
    have := R.act_infl J t (by omega)
    omega
  | pos p A =>
    dsimp [CellValid] at hc
    dsimp [actCell, Marker6.act, CellValid]
    have h5s : R.act J A.a5 < R.act J t := R.act_strict_of_target_lt_sat J hc.2.2.2.2.2.2.2.1 (by omega) hJts
    have h4s : R.act J A.a4 < R.act J A.a5 := R.act_strict_of_target_lt_sat J hc.2.2.2.2.2.2.1 (by omega) (by omega)
    have h3s : R.act J A.a3 < R.act J A.a4 := R.act_strict_of_target_lt_sat J hc.2.2.2.2.2.1 (by omega) (by omega)
    have h2s : R.act J A.a2 < R.act J A.a3 := R.act_strict_of_target_lt_sat J hc.2.2.2.2.1 (by omega) (by omega)
    have h1s : R.act J A.a1 < R.act J A.a2 := R.act_strict_of_target_lt_sat J hc.2.2.2.1 (by omega) (by omega)
    have h0s : R.act J A.a0 < R.act J A.a1 := R.act_strict_of_target_lt_sat J hc.2.2.1 (by omega) (by omega)
    have hps : R.act J p < R.act J A.a0 := R.act_strict_of_target_lt_sat J hc.2.1 (by omega) (by omega)
    have hBp : p ≤ R.act J p := R.act_infl J p (by omega)
    omega

theorem actCell_fix {s : Nat} {R : RowSystem s} {bd : BaseData R} {t : Nat} {c : RawCell}
    (hc : CellValid bd t c) {J : R.M} (hfix : R.Fix J t) : actCell R J c = c := by
  cases c with
  | bot => rfl
  | pos p A =>
    dsimp [CellValid] at hc
    dsimp [actCell, Marker6.act]
    rw [hfix p (by omega), hfix A.a0 (by omega), hfix A.a1 (by omega),
      hfix A.a2 (by omega), hfix A.a3 (by omega), hfix A.a4 (by omega), hfix A.a5 (by omega)]

/-- Strict partial order `b < c` on cells (`trials.tex` lines 74–75). -/
def CellLt : RawCell → RawCell → Prop
  | _, .bot => False
  | .bot, .pos _ _ => True
  | .pos _ Ab, .pos pc _ => Ab.a5 < pc

/-- Non-strict partial order `b ≤ c` (`trials.tex` line 75). -/
def CellLe (b c : RawCell) : Prop :=
  b = c ∨ CellLt b c

theorem CellValid.lt_irrefl {s : Nat} {R : RowSystem s} {bd : BaseData R} {t : Nat} {c : RawCell}
    (hc : CellValid bd t c) : ¬ CellLt c c := by
  cases c with
  | bot => intro h; exact h
  | pos p A =>
    dsimp [CellValid] at hc
    dsimp [CellLt]
    omega

theorem CellValid.lt_trans {s : Nat} {R : RowSystem s} {bd : BaseData R} {t : Nat}
    {a b c : RawCell} (_ha : CellValid bd t a) (hb : CellValid bd t b) (_hc : CellValid bd t c)
    (hab : CellLt a b) (hbc : CellLt b c) : CellLt a c := by
  cases a with
  | bot =>
    cases c with
    | bot => cases b <;> exact hbc
    | pos _ _ => trivial
  | pos pa Aa =>
    cases b with
    | bot => exact False.elim hab
    | pos pb Ab =>
      cases c with
      | bot => exact False.elim hbc
      | pos pc Ac =>
        dsimp [CellValid] at hb
        dsimp [CellLt] at hab hbc ⊢
        omega

theorem CellValid.le_lt_trans {s : Nat} {R : RowSystem s} {bd : BaseData R} {t : Nat}
    {a b c : RawCell} (ha : CellValid bd t a) (hb : CellValid bd t b) (hc : CellValid bd t c)
    (hab : CellLe a b) (hbc : CellLt b c) : CellLt a c := by
  rcases hab with rfl | hlt
  · exact hbc
  · exact CellValid.lt_trans ha hb hc hlt hbc

/-- Unsaturated row actions preserve and reflect `CellLt`. -/
theorem cellLt_act_iff {s : Nat} {R : RowSystem s} {bd : BaseData R} {t : Nat}
    {b c : RawCell} (hb : CellValid bd t b) (hc : CellValid bd t c)
    {J : R.M} (hnsat : R.act J t < s) :
    CellLt (actCell R J b) (actCell R J c) ↔ CellLt b c := by
  cases b with
  | bot =>
    cases c with
    | bot => simp [actCell, CellLt]
    | pos _ _ => simp [actCell, CellLt]
  | pos pb Ab =>
    cases c with
    | bot => simp [actCell, CellLt]
    | pos pc Ac =>
      dsimp [CellValid] at hb hc
      dsimp [actCell, Marker6.act, CellLt]
      constructor
      · intro hJlt
        by_cases hlt : Ab.a5 < pc
        · exact hlt
        · have hm := R.act_mono J (t₁ := pc) (t₂ := Ab.a5) (by omega) (by omega)
          omega
      · intro hlt
        have hJpc_sat : R.act J pc < s := by
          have hm := R.act_mono J (t₁ := pc) (t₂ := t) (by omega) (by omega)
          omega
        exact R.act_strict_of_target_lt_sat J hlt (by omega) hJpc_sat

private theorem act_inj_below {s : Nat} {R : RowSystem s} {t x y : Nat} {J : R.M}
    (hx : x < t) (hy : y < t) (hts : t ≤ s) (hJt : R.act J t < s)
    (heq : R.act J x = R.act J y) : x = y := by
  rcases Nat.lt_trichotomy x y with h1 | h1 | h1
  · have hy_sat : R.act J y < s := by
      have hm := R.act_mono J (Nat.le_of_lt hy) hts; omega
    have := R.act_strict_of_target_lt_sat J h1 (by omega) hy_sat; omega
  · exact h1
  · have hx_sat : R.act J x < s := by
      have hm := R.act_mono J (Nat.le_of_lt hx) hts; omega
    have := R.act_strict_of_target_lt_sat J h1 (by omega) hx_sat; omega

theorem cellLe_act_iff {s : Nat} {R : RowSystem s} {bd : BaseData R} {t : Nat}
    {b c : RawCell} (hb : CellValid bd t b) (hc : CellValid bd t c)
    {J : R.M} (hnsat : R.act J t < s) :
    CellLe (actCell R J b) (actCell R J c) ↔ CellLe b c := by
  constructor
  · intro hle
    rcases hle with heq | hlt
    · left
      cases b with
      | bot =>
        cases c with
        | bot => rfl
        | pos _ _ => injection heq
      | pos pb Ab =>
        cases c with
        | bot => injection heq
        | pos pc Ac =>
          have hbf := hb; have hcf := hc
          dsimp [CellValid] at hbf hcf
          injection heq with hp hA
          injection hA with h0 h1 h2 h3 h4 h5
          have hts : t ≤ s := by omega
          rw [act_inj_below (by omega) (by omega) hts hnsat hp]
          rcases Ab with ⟨b0, b1, b2, b3, b4, b5⟩
          rcases Ac with ⟨c0, c1, c2, c3, c4, c5⟩
          dsimp at hbf hcf h0 h1 h2 h3 h4 h5
          rw [act_inj_below (by omega) (by omega) hts hnsat h0,
            act_inj_below (by omega) (by omega) hts hnsat h1,
            act_inj_below (by omega) (by omega) hts hnsat h2,
            act_inj_below (by omega) (by omega) hts hnsat h3,
            act_inj_below (by omega) (by omega) hts hnsat h4,
            act_inj_below (by omega) (by omega) hts hnsat h5]
    · exact Or.inr ((cellLt_act_iff hb hc hnsat).mp hlt)
  · intro hle
    rcases hle with rfl | hlt
    · exact Or.inl rfl
    · exact Or.inr ((cellLt_act_iff hb hc hnsat).mpr hlt)

/-- `labels.tex` line 75: If `Fix(L, a_c)` for a positive cell `c = (p_c, A^c)`,
    then `L p_c = p_c`, so `b < L c ↔ b < c`. -/
theorem cellLt_fix_ac_iff {s : Nat} {R : RowSystem s} {bd : BaseData R} {t p : Nat}
    {A : Marker6} (hc : CellValid bd t (.pos p A))
    {L : R.M} (hfix : R.Fix L A.a0) (b : RawCell) :
    CellLt b (actCell R L (.pos p A)) ↔ CellLt b (.pos p A) := by
  have hpA0 : p < A.a0 := hc.2.1
  have hLp : R.act L p = p := hfix p hpA0
  cases b with
  | bot => simp [actCell, CellLt]
  | pos pb Ab =>
    dsimp [actCell, CellLt]
    rw [hLp]

/-- If `b < c = (p_c, A^c)` is valid and `Fix(L, a_c)`, `L` fixes `b`. -/
theorem actCell_fix_of_lt_pos {s : Nat} {R : RowSystem s} {bd : BaseData R} {t : Nat}
    {b : RawCell} {p : Nat} {A : Marker6}
    (hb : CellValid bd t b) (hc : CellValid bd t (.pos p A))
    (hlt : CellLt b (.pos p A)) {L : R.M} (hfix : R.Fix L A.a0) :
    actCell R L b = b := by
  cases b with
  | bot => rfl
  | pos pb Ab =>
    dsimp [CellLt] at hlt
    dsimp [CellValid] at hb hc
    dsimp [actCell, Marker6.act]
    rw [hfix pb (by omega), hfix Ab.a0 (by omega), hfix Ab.a1 (by omega),
      hfix Ab.a2 (by omega), hfix Ab.a3 (by omega), hfix Ab.a4 (by omega), hfix Ab.a5 (by omega)]

/-- If `L` fixes a valid positive cell `c = (p_c, A^c)` at `t < s`,
    then `L a_c = a_c` implies `Fix(L, a_c + 1)` (`labels.tex` line 94). -/
theorem fix_ac_of_actCell_eq {s : Nat} {R : RowSystem s} {bd : BaseData R} {t p : Nat}
    {A : Marker6} (hc : CellValid bd t (.pos p A)) {L : R.M}
    (heq : actCell R L (.pos p A) = .pos p A) :
    R.Fix L (A.a0 + 1) := by
  injection heq with _ hA
  have hLA0 : R.act L A.a0 = A.a0 := congrArg Marker6.a0 hA
  dsimp [CellValid] at hc
  exact (R.act_eq_iff_fix_succ L (by omega)).mp hLA0

/-- Cell eligibility test `E_c(T)` of rank `6` (`trials.tex` eq. (5.2) `\eqref{elig}`). -/
def CellElig {s : Nat} {R : RowSystem s} (bd : BaseData R) (c : RawCell) (T : Nat → Nat) : Prop :=
  match c with
  | .bot => True
  | .pos _ A =>
      ∃ Q : R.M, InAct bd Q ∧ R.Fix Q A.a0 ∧
        (∀ i, i < 6 → R.act Q (A.get i) = T i) ∧
        R.act Q (T 5) ≤ T 6

theorem CellElig.ext_eq {s : Nat} {R : RowSystem s} {bd : BaseData R} {c : RawCell}
    {T₁ T₂ : Nat → Nat} (heq : ∀ i, i ≤ 6 → T₁ i = T₂ i) (h : CellElig bd c T₁) :
    CellElig bd c T₂ := by
  cases c with
  | bot => trivial
  | pos p A =>
    obtain ⟨Q, hQin, hfixQ, hmatchQ, hcapQ⟩ := h
    refine ⟨Q, hQin, hfixQ, ?_, ?_⟩
    · intro i hi
      rw [← heq i (by omega)]
      exact hmatchQ i hi
    · rw [← heq 5 (by decide), ← heq 6 (by decide)]
      exact hcapQ

theorem CellElig.up_last {s : Nat} {R : RowSystem s} {bd : BaseData R} {c : RawCell}
    {T : Nat → Nat} {w : Nat} (hw : T 6 ≤ w) (h : CellElig bd c T) :
    CellElig bd c (setAt T 6 w) := by
  cases c with
  | bot => trivial
  | pos p A =>
    obtain ⟨Q, hQin, hfixQ, hmatchQ, hcapQ⟩ := h
    refine ⟨Q, hQin, hfixQ, ?_, ?_⟩
    · intro i hi
      have hne : i ≠ 6 := by omega
      simp only [setAt, hne, ↓reduceIte]
      exact hmatchQ i hi
    · simp only [setAt, show (5 : Nat) ≠ 6 by decide, ↓reduceIte]
      omega

theorem CellElig.cov {s : Nat} {R : RowSystem s} {bd : BaseData R} {c : RawCell} {T : Nat → Nat}
    (hc : CellValid bd (T 0) c) (hpre : IsPrefix s 6 T) (helig : CellElig bd c T)
    {J : R.M} (hJ : InAct bd J) :
    CellElig bd (actCell R J c) (actSeq R J T) := by
  cases c with
  | bot => trivial
  | pos p A =>
    obtain ⟨Q, hQin, hfixQ, hmatchQ, hcapQ⟩ := helig
    have hc' := hc
    dsimp [CellValid] at hc'
    refine ⟨R.bat J Q, hJ.bat hQin, ?_, ?_, ?_⟩
    · exact R.fix_bat J Q (by omega) hfixQ
    · intro i hi
      dsimp [actSeq]
      rw [actCell_get]
      have hbi := hc.get_bounds i
      rw [R.act_bat_act J Q (by omega), hmatchQ i hi]
    · dsimp [actSeq]
      have hT5_s := hpre.entry_lt_sat (i := 5) (by decide)
      have hT6_s := hpre.entry_lt_sat (i := 6) (by decide)
      rw [R.act_bat_act J Q (by omega)]
      exact R.act_mono J hcapQ (by omega)

/-- `trials.tex` lines 89–92: After two edges `O → U → T` between available columns,
    any two valid cells `b₁, b₂` at `O_0` have a common strict upper cell `c` eligible at `T`. -/
theorem two_edges_common_upper_cell {s : Nat} {R : RowSystem s} {bd : BaseData R}
    {O U T : Nat → Nat} (hO : Avail bd O) (hOU : Edge R bd.H O U) (hUT : Edge R bd.H U T)
    {b₁ b₂ : RawCell} (hb₁ : CellValid bd (O 0) b₁) (hb₂ : CellValid bd (O 0) b₂) :
    ∃ c : RawCell, CellValid bd (T 0) c ∧ CellLt b₁ c ∧ CellLt b₂ c ∧ CellElig bd c T := by
  let c : RawCell := .pos (O 0) (Marker6.ofSeq U)
  have hUavail : Avail bd U := Edge.trans hO hOU
  have hO0_lt_U0 : O 0 < U 0 := by
    have := hO.isCol.entry_le_entry (Nat.zero_le bd.H) (Nat.le_refl bd.H)
    have := hOU.2.2.1
    omega
  have hcValid : CellValid bd (T 0) c := by
    have hH6 := bd.hH
    have hUcol := hOU.2.1
    have h01 := hUcol.1 0 (by omega)
    have h12 := hUcol.1 1 (by omega)
    have h23 := hUcol.1 2 (by omega)
    have h34 := hUcol.1 3 (by omega)
    have h45 := hUcol.1 4 (by omega)
    have hU5_UH := hUcol.entry_le_entry (i := 5) (j := bd.H) (by omega) (Nat.le_refl bd.H)
    have hgap := hUT.2.2.1
    have hT0s := hUT.2.1.entry_lt_sat (Nat.zero_le bd.H)
    dsimp [c, Marker6.ofSeq, CellValid]
    exact ⟨hO.above_base, hO0_lt_U0, h01, h12, h23, h34, h45, by omega, hT0s⟩
  have hlt1 : CellLt b₁ c := by
    cases b₁ with
    | bot => trivial
    | pos _ _ =>
      dsimp [CellValid] at hb₁
      dsimp [c, CellLt]
      omega
  have hlt2 : CellLt b₂ c := by
    cases b₂ with
    | bot => trivial
    | pos _ _ =>
      dsimp [CellValid] at hb₂
      dsimp [c, CellLt]
      omega
  obtain ⟨Q, hfixQ, hmatchQ, hcapQ⟩ := hUT.2.2.2 6 (by decide) bd.hH
  have helig : CellElig bd c T := by
    refine ⟨Q, hUavail.witness_inAct hfixQ, hfixQ, ?_, hcapQ⟩
    intro i hi
    have hget : (Marker6.ofSeq U).get i = U i := by
      match i, hi with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => rfl
    rw [hget]
    exact hmatchQ i hi
  exact ⟨c, hcValid, hlt1, hlt2, helig⟩

/-! ### §5.3 Slot Parameters `(5.4)`, Prefix Tests, Commands `[z; Δ]`, and `Lemma 5.3` (`Compression`) -/

/-- Non-dependent slot-parameter system obeying `(5.4)` (`\eqref{slots}`, `trials.tex` lines 135–143). -/
structure SlotSystem {s : Nat} {R : RowSystem s} (bd : BaseData R) where
  Carrier : Type
  ValidAt : Nat → Carrier → Prop
  valid_time_bounds : ∀ {t X}, ValidAt t X → bd.B bd.H < t ∧ t < s
  slot : Nat → Carrier → Nat → R.M → Carrier
  slot_valid : ∀ {t X v J}, ValidAt t X → InAct bd J → R.act J t ≤ v → v < s →
    ValidAt v (slot t X v J)
  slot_id : ∀ {t X}, ValidAt t X → slot t X t R.id = X
  slot_comp : ∀ {t X v w J K}, ValidAt t X → InAct bd J → InAct bd K →
    R.act J t ≤ v → R.act K v ≤ w → w < s →
    slot v (slot t X v J) w K = slot t X w (R.comp K J)
  slot_fix : ∀ {t X v J}, ValidAt t X → InAct bd J → R.Fix J t →
    R.act J t ≤ v → v < s →
    slot t X v J = slot t X v R.id

namespace SlotSystem

variable {s : Nat} {R : RowSystem s} {bd : BaseData R} (P : SlotSystem bd)

/-- `J X = X_{J t, J}` (`trials.tex` line 137). -/
def actParam (t : Nat) (X : P.Carrier) (J : R.M) : P.Carrier :=
  P.slot t X (R.act J t) J

/-- `X|_v = X_{v, id}` (`trials.tex` line 137). -/
def extParam (t : Nat) (X : P.Carrier) (v : Nat) : P.Carrier :=
  P.slot t X v R.id

theorem actParam_valid {t : Nat} {X : P.Carrier} {J : R.M}
    (hX : P.ValidAt t X) (hJ : InAct bd J) (hJt : R.act J t < s) :
    P.ValidAt (R.act J t) (P.actParam t X J) :=
  P.slot_valid hX hJ (Nat.le_refl _) hJt

theorem extParam_valid {t v : Nat} {X : P.Carrier}
    (hX : P.ValidAt t X) (htv : t ≤ v) (hvs : v < s) :
    P.ValidAt v (P.extParam t X v) := by
  have hts : t < s := (P.valid_time_bounds hX).2
  exact P.slot_valid hX (InAct.id bd) (by rw [R.act_id t (by omega)]; exact htv) hvs

@[simp] theorem extParam_self {t : Nat} {X : P.Carrier} (hX : P.ValidAt t X) :
    P.extParam t X t = X :=
  P.slot_id hX

theorem actParam_id {t : Nat} {X : P.Carrier} (hX : P.ValidAt t X) :
    P.actParam t X R.id = X := by
  have hts : t < s := (P.valid_time_bounds hX).2
  unfold actParam
  rw [R.act_id t (by omega)]
  exact P.slot_id hX

theorem extParam_trans {t v w : Nat} {X : P.Carrier}
    (hX : P.ValidAt t X) (htv : t ≤ v) (hvw : v ≤ w) (hws : w < s) :
    P.extParam v (P.extParam t X v) w = P.extParam t X w := by
  have hts : t < s := (P.valid_time_bounds hX).2
  unfold extParam
  rw [P.slot_comp hX (InAct.id bd) (InAct.id bd)
    (by rw [R.act_id t (by omega)]; exact htv)
    (by rw [R.act_id v (by omega)]; exact hvw) hws]
  rw [R.id_comp]

theorem actParam_comp {t : Nat} {X : P.Carrier} {J K : R.M}
    (hX : P.ValidAt t X) (hJ : InAct bd J) (hK : InAct bd K)
    (hKJt : R.act (R.comp K J) t < s) :
    P.actParam (R.act J t) (P.actParam t X J) K = P.actParam t X (R.comp K J) := by
  have hts : t < s := (P.valid_time_bounds hX).2
  unfold actParam
  rw [R.act_comp K J t (by omega)] at hKJt ⊢
  exact P.slot_comp hX hJ hK (Nat.le_refl _) (Nat.le_refl _) hKJt

theorem actParam_extParam {t v : Nat} {X : P.Carrier} {J : R.M}
    (hX : P.ValidAt t X) (hJ : InAct bd J) (htv : t ≤ v) (hJv : R.act J v < s) :
    P.actParam v (P.extParam t X v) J = P.slot t X (R.act J v) J := by
  have hts : t < s := (P.valid_time_bounds hX).2
  unfold actParam extParam
  rw [P.slot_comp hX (InAct.id bd) hJ
    (by rw [R.act_id t (by omega)]; exact htv) (Nat.le_refl _) hJv]
  rw [R.comp_id]

theorem extParam_actParam {t w : Nat} {X : P.Carrier} {J : R.M}
    (hX : P.ValidAt t X) (hJ : InAct bd J) (hJtw : R.act J t ≤ w) (hws : w < s) :
    P.extParam (R.act J t) (P.actParam t X J) w = P.slot t X w J := by
  unfold actParam extParam
  rw [P.slot_comp hX hJ (InAct.id bd) (Nat.le_refl _)
    (by rw [R.act_id (R.act J t) (by omega)]; exact hJtw) hws]
  rw [R.id_comp]

theorem actParam_fix_eq_ext {t : Nat} {X : P.Carrier} {Q : R.M}
    (hX : P.ValidAt t X) (hQ : InAct bd Q) (hfix : R.Fix Q t) (hQt : R.act Q t < s) :
    P.actParam t X Q = P.extParam t X (R.act Q t) := by
  unfold actParam extParam
  exact P.slot_fix hX hQ hfix (Nat.le_refl _) hQt

/-- Empty / unit slot system (for unbound commands `[Δ]`). -/
def unit (bd : BaseData R) : SlotSystem bd where
  Carrier := Unit
  ValidAt t _ := bd.B bd.H < t ∧ t < s
  valid_time_bounds h := h
  slot _ _ _ _ := ()
  slot_valid {t _ v J} h _ hJt hvs := ⟨by
    have hinfl := R.act_infl J t (by omega)
    omega, hvs⟩
  slot_id _ := rfl
  slot_comp _ _ _ _ _ _ := rfl
  slot_fix _ _ _ _ _ := rfl

/-- Product of two slot systems (for parameter tuples `(p, z)`). -/
def prod (P₁ P₂ : SlotSystem bd) : SlotSystem bd where
  Carrier := P₁.Carrier × P₂.Carrier
  ValidAt t x := P₁.ValidAt t x.1 ∧ P₂.ValidAt t x.2
  valid_time_bounds h := P₁.valid_time_bounds h.1
  slot t x v J := (P₁.slot t x.1 v J, P₂.slot t x.2 v J)
  slot_valid h hJ hJt hvs := ⟨P₁.slot_valid h.1 hJ hJt hvs, P₂.slot_valid h.2 hJ hJt hvs⟩
  slot_id h := Prod.ext (P₁.slot_id h.1) (P₂.slot_id h.2)
  slot_comp h hJ hK h1 h2 hws :=
    Prod.ext (P₁.slot_comp h.1 hJ hK h1 h2 hws) (P₂.slot_comp h.2 hJ hK h1 h2 hws)
  slot_fix h hJ hfix hJt hvs :=
    Prod.ext (P₁.slot_fix h.1 hJ hfix hJt hvs) (P₂.slot_fix h.2 hJ hfix hJt hvs)

/-- Cells form a `SlotSystem` (`trials.tex` line 143). -/
def cells (bd : BaseData R) : SlotSystem bd where
  Carrier := RawCell
  ValidAt := CellValid bd
  valid_time_bounds h := h.time_bounds
  slot _ c _ J := actCell R J c
  slot_valid hc hJ hJt hvs := hc.act hJ hJt hvs
  slot_id hc := actCell_id hc
  slot_comp hc _ _ _ _ _ := (actCell_comp hc _ _).symm
  slot_fix hc _ hfix _ _ := (actCell_fix hc hfix).trans (actCell_id hc).symm

/-- Numbers present (`e(n) < t`) form a `SlotSystem` (`trials.tex` line 143). -/
def numbers (bd : BaseData R) : SlotSystem bd where
  Carrier := Nat
  ValidAt t n := bd.B bd.H < t ∧ t < s ∧ NumPresent bd n t
  valid_time_bounds h := ⟨h.1, h.2.1⟩
  slot _ n _ _ := n
  slot_valid {t _ v J} h _ hJt hvs := by
    rcases h with ⟨hBt, hts, sc, hsc⟩
    have hinfl := R.act_infl J t (by omega)
    exact ⟨by omega, hvs, sc, by omega⟩
  slot_id _ := rfl
  slot_comp _ _ _ _ _ _ := rfl
  slot_fix _ _ _ _ _ := rfl

end SlotSystem

/-- Prefix test of rank `rk` on parameter system `P` (`trials.tex` lines 147–154). -/
structure PrefixTest {s : Nat} {R : RowSystem s} {bd : BaseData R} (P : SlotSystem bd) where
  rk : Nat
  holds : P.Carrier → (Nat → Nat) → Prop
  ext_eq : ∀ {p : P.Carrier} {T₁ T₂ : Nat → Nat},
    (∀ i, i ≤ rk → T₁ i = T₂ i) → holds p T₁ → holds p T₂
  cov : ∀ {p : P.Carrier} {T : Nat → Nat} {J : R.M},
    bd.B bd.H < T 0 → IsPrefix s rk T → P.ValidAt (T 0) p →
    InAct bd J → R.act J (T rk) < s →
    holds p T → holds (P.actParam (T 0) p J) (actSeq R J T)
  up_zero : rk = 0 → ∀ {p : P.Carrier} {T : Nat → Nat} {w : Nat},
    bd.B bd.H < T 0 → T 0 ≤ w → w < s → P.ValidAt (T 0) p →
    holds p T → holds (P.extParam (T 0) p w) (setAt T 0 w)
  up_pos : 0 < rk → ∀ {p : P.Carrier} {T : Nat → Nat} {w : Nat},
    bd.B bd.H < T 0 → IsPrefix s rk T → T rk ≤ w → w < s → P.ValidAt (T 0) p →
    holds p T → holds p (setAt T rk w)

namespace PrefixTest

variable {s : Nat} {R : RowSystem s} {bd : BaseData R}

/-- Pull back a `PrefixTest` along a slot-preserving projection `f : P₁ → P₂`. -/
def contramap {P₁ P₂ : SlotSystem bd} (A : PrefixTest P₂)
    (f : P₁.Carrier → P₂.Carrier)
    (hf_valid : ∀ {t p}, P₁.ValidAt t p → P₂.ValidAt t (f p))
    (hf_slot : ∀ {t p v J}, P₁.ValidAt t p → InAct bd J → R.act J t ≤ v → v < s →
      f (P₁.slot t p v J) = P₂.slot t (f p) v J) : PrefixTest P₁ where
  rk := A.rk
  holds p T := A.holds (f p) T
  ext_eq heq h := A.ext_eq heq h
  cov {p T J} hB hpre hp hJ hnsat h := by
    have hT0_le : T 0 ≤ T A.rk := hpre.entry_le_entry (Nat.zero_le _) (Nat.le_refl _)
    have hJT0_s : R.act J (T 0) < s := by
      have hm := R.act_mono J hT0_le (by have := hpre.2; omega)
      omega
    unfold SlotSystem.actParam
    rw [hf_slot hp hJ (Nat.le_refl _) hJT0_s]
    exact A.cov hB hpre (hf_valid hp) hJ hnsat h
  up_zero hrk {p T w} hB htw hws hp h := by
    have hts : T 0 < s := (P₁.valid_time_bounds hp).2
    unfold SlotSystem.extParam
    rw [hf_slot hp (InAct.id bd) (by rw [R.act_id (T 0) (by omega)]; exact htw) hws]
    exact A.up_zero hrk hB htw hws (hf_valid hp) h
  up_pos hrk {_ T _} hB hpre htw hws hp h :=
    A.up_pos hrk hB hpre htw hws (hf_valid hp) h

def wk {P Z : SlotSystem bd} (A : PrefixTest P) : PrefixTest (P.prod Z) :=
  A.contramap Prod.fst (fun h => h.1) (fun _ _ _ _ => rfl)

def snd {P Z : SlotSystem bd} (A : PrefixTest Z) : PrefixTest (P.prod Z) :=
  A.contramap Prod.snd (fun h => h.2) (fun _ _ _ _ => rfl)

def wkUnit {P : SlotSystem bd} (A : PrefixTest P) : PrefixTest (P.prod (SlotSystem.unit bd)) :=
  A.wk

/-- Cell eligibility `E_c` as a `PrefixTest` of rank `6` (`trials.tex` line 153). -/
def cellEligTest (bd : BaseData R) : PrefixTest (SlotSystem.cells bd) where
  rk := 6
  holds c T := CellElig bd c T
  ext_eq heq h := CellElig.ext_eq heq h
  cov _ hpre hc hJ _ h := CellElig.cov hc hpre h hJ
  up_zero hrk := by omega
  up_pos _ {_ _ _} _ _ htw _ _ h := CellElig.up_last htw h

/-- Maximum rank of a finite list of prefix tests (0 for empty list, `trials.tex` line 157). -/
def maxRank {P : SlotSystem bd} : List (PrefixTest P) → Nat
  | [] => 0
  | A :: rest => Nat.max A.rk (maxRank rest)

theorem mem_rk_le_maxRank {P : SlotSystem bd} {A : PrefixTest P} {Δ : List (PrefixTest P)}
    (hmem : A ∈ Δ) : A.rk ≤ maxRank Δ := by
  induction Δ with
  | nil => cases hmem
  | cons B rest ih =>
    simp only [List.mem_cons] at hmem
    rcases hmem with rfl | hrest
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih hrest) (Nat.le_max_right _ _)

/-- Command `[z; Δ](p; T)` (`trials.tex` eq. (5.5) `\eqref{cmd}`), rank `1 + maxRank Δ`. -/
def mkCommand (P Z : SlotSystem bd) (Δ : List (PrefixTest (P.prod Z))) : PrefixTest P where
  rk := 1 + maxRank Δ
  holds p T :=
    ∀ J : R.M, InAct bd J → R.act J (T (1 + maxRank Δ)) < s →
      ¬ ∃ z : Z.Carrier, Z.ValidAt (R.act J (T 0)) z ∧
        ∀ A ∈ Δ, A.holds (P.actParam (T 0) p J, z) (actSeq R J T)
  ext_eq {p T₁ T₂} heq h := by
    intro J hJ hnsat ⟨z, hz, hall⟩
    rw [← heq (1 + maxRank Δ) (Nat.le_refl _)] at hnsat
    apply h J hJ hnsat
    refine ⟨z, ?_, ?_⟩
    · rwa [heq 0 (Nat.zero_le _)]
    · intro A hA
      have hArk : A.rk ≤ maxRank Δ := mem_rk_le_maxRank hA
      have hpre_eq : ∀ i, i ≤ A.rk → actSeq R J T₂ i = actSeq R J T₁ i := by
        intro i hi
        dsimp [actSeq]
        rw [heq i (by omega)]
      have hp_eq : P.actParam (T₁ 0) p J = P.actParam (T₂ 0) p J := by
        rw [heq 0 (Nat.zero_le _)]
      rw [hp_eq]
      exact A.ext_eq hpre_eq (hall A hA)
  cov {p T L} _ hpre hp hL _ h := by
    intro J hJ hJLnsat ⟨z, hz, hall⟩
    dsimp [actSeq] at hJLnsat hz
    have hTrk_s : T (1 + maxRank Δ) ≤ s := by have := hpre.2; omega
    have hT0_s : T 0 ≤ s := by have := hpre.entry_lt_sat (Nat.zero_le _); omega
    have hcomp_sat : R.act (R.comp J L) (T (1 + maxRank Δ)) < s := by
      rw [R.act_comp J L _ hTrk_s]
      exact hJLnsat
    have hcomp_T0_sat : R.act (R.comp J L) (T 0) < s := by
      have hm := R.act_mono (R.comp J L)
        (hpre.entry_le_entry (Nat.zero_le _) (Nat.le_refl _)) hTrk_s
      omega
    apply h (R.comp J L) (hJ.comp hL) hcomp_sat
    refine ⟨z, ?_, ?_⟩
    · rwa [R.act_comp J L (T 0) hT0_s]
    · intro A hA
      have hArk : A.rk ≤ maxRank Δ := mem_rk_le_maxRank hA
      have hseq_eq : ∀ i, i ≤ A.rk →
          actSeq R J (actSeq R L T) i = actSeq R (R.comp J L) T i := by
        intro i hi
        dsimp [actSeq]
        have hTi_s : T i ≤ s := by have := hpre.entry_lt_sat (i := i) (by omega); omega
        rw [R.act_comp J L (T i) hTi_s]
      have hp_eq : P.actParam (R.act L (T 0)) (P.actParam (T 0) p L) J =
          P.actParam (T 0) p (R.comp J L) :=
        P.actParam_comp hp hL hJ hcomp_T0_sat
      have hAholds := hall A hA
      dsimp [actSeq] at hAholds
      rw [hp_eq] at hAholds
      exact A.ext_eq hseq_eq hAholds
  up_zero hrk := by omega
  up_pos _ {p T w} _ _ htw _ _ h := by
    intro J hJ hJw_sat ⟨z, hz, hall⟩
    simp only [setAt, ↓reduceIte] at hJw_sat
    have hJTrk_sat : R.act J (T (1 + maxRank Δ)) < s := by
      have hm := R.act_mono J htw (by omega)
      omega
    have h0ne : (0 : Nat) ≠ 1 + maxRank Δ := by omega
    simp only [setAt, h0ne, ↓reduceIte] at hz
    apply h J hJ hJTrk_sat
    refine ⟨z, hz, ?_⟩
    intro A hA
    have hArk : A.rk ≤ maxRank Δ := mem_rk_le_maxRank hA
    have hseq_eq : ∀ i, i ≤ A.rk →
        actSeq R J (setAt T (1 + maxRank Δ) w) i = actSeq R J T i := by
      intro i hi
      have hine : i ≠ 1 + maxRank Δ := by omega
      simp [actSeq, setAt, hine]
    have hAholds := hall A hA
    simp only [setAt, h0ne, ↓reduceIte] at hAholds
    exact A.ext_eq hseq_eq hAholds

/-- Unbound rejection `K A = [A]` (`trials.tex` line 166), rank `1 + A.rk`. -/
def reject {P : SlotSystem bd} (A : PrefixTest P) : PrefixTest P where
  rk := 1 + A.rk
  holds p T :=
    ∀ J : R.M, InAct bd J → R.act J (T (1 + A.rk)) < s →
      ¬ A.holds (P.actParam (T 0) p J) (actSeq R J T)
  ext_eq {p T₁ T₂} heq h J hJ hnsat ha := by
    rw [← heq (1 + A.rk) (Nat.le_refl _)] at hnsat
    apply h J hJ hnsat
    have hp_eq : P.actParam (T₁ 0) p J = P.actParam (T₂ 0) p J := by
      rw [heq 0 (Nat.zero_le _)]
    rw [hp_eq]
    exact A.ext_eq (fun i hi => by dsimp [actSeq]; rw [heq i (by omega)]) ha
  cov {p T L} _ hpre hp hL _ h J hJ hJLnsat ha := by
    dsimp [actSeq] at hJLnsat
    have hTrk_s : T (1 + A.rk) ≤ s := by have := hpre.2; omega
    have hT0_s : T 0 ≤ s := by have := hpre.entry_lt_sat (Nat.zero_le _); omega
    have hcomp_sat : R.act (R.comp J L) (T (1 + A.rk)) < s := by
      rw [R.act_comp J L _ hTrk_s]; exact hJLnsat
    have hcomp_T0_sat : R.act (R.comp J L) (T 0) < s := by
      have hm := R.act_mono (R.comp J L)
        (hpre.entry_le_entry (Nat.zero_le _) (Nat.le_refl _)) hTrk_s
      omega
    apply h (R.comp J L) (hJ.comp hL) hcomp_sat
    have hp_eq := P.actParam_comp hp hL hJ hcomp_T0_sat
    have ha' : A.holds (P.actParam (R.act L (T 0)) (P.actParam (T 0) p L) J)
        (actSeq R J (actSeq R L T)) := ha
    rw [hp_eq] at ha'
    exact A.ext_eq (fun i hi => by
      dsimp [actSeq]
      rw [R.act_comp J L (T i) (by have := hpre.entry_lt_sat (i := i) (by omega); omega)]) ha'
  up_zero hrk := by omega
  up_pos _ {p T w} _ _ htw _ _ h J hJ hJw_sat ha := by
    simp only [setAt, ↓reduceIte] at hJw_sat
    have hJTrk_sat : R.act J (T (1 + A.rk)) < s := by
      have hm := R.act_mono J htw (by omega); omega
    have h0ne : (0 : Nat) ≠ 1 + A.rk := by omega
    apply h J hJ hJTrk_sat
    have ha' := ha
    simp only [setAt, h0ne, ↓reduceIte] at ha'
    exact A.ext_eq (fun i hi => by
      have hine : i ≠ 1 + A.rk := by omega
      simp [actSeq, setAt, hine]) ha'

/-! ### `Lemma 5.3` (`Compression`, `trials.tex` lines 180–219) -/

/-- `Lemma 5.3` Part 1a (`trials.tex` lines 187–192):
    A test `A` of rank `r ≤ bd.H` on an available column `S` passes along `S → T`
    even when `S_r` has first been enlarged to `w` with `S_r ≤ w < T_0` (for `r > 0`). -/
theorem pass_edge_enlarged {P : SlotSystem bd} (A : PrefixTest P)
    {S T : Nat → Nat} (hS : Avail bd S) (hST : Edge R bd.H S T)
    (hrk : A.rk ≤ bd.H) {p : P.Carrier} (hp : P.ValidAt (S 0) p)
    {w : Nat} (hw1 : S A.rk ≤ w) (hw2 : w < T 0)
    (hholds : if A.rk = 0 then A.holds p S else A.holds p (setAt S A.rk w)) :
    A.holds (P.extParam (S 0) p (T 0)) T := by
  have hTavail : Avail bd T := Edge.trans hS hST
  by_cases hr0 : A.rk = 0
  · simp only [hr0, ↓reduceIte] at hholds
    have hS0_le_T0 : S 0 ≤ T 0 := by
      have := hS.isCol.entry_le_entry (Nat.zero_le bd.H) (Nat.le_refl bd.H)
      have := hST.2.2.1
      omega
    have hT0_s : T 0 < s := hTavail.isCol.entry_lt_sat (Nat.zero_le bd.H)
    have hup := A.up_zero hr0 hS.above_base hS0_le_T0 hT0_s hp hholds
    refine A.ext_eq ?_ hup
    intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    simp [setAt]
  · simp only [hr0, ↓reduceIte] at hholds
    have hrpos : 0 < A.rk := by omega
    obtain ⟨Q, hfixQ, hmatchQ, hcapQ⟩ := hST.2.2.2 A.rk (by omega) hrk
    have hQin : InAct bd Q := hS.witness_inAct hfixQ
    have hT0_s : T 0 < s := hTavail.isCol.entry_lt_sat (Nat.zero_le bd.H)
    have hws : w < s := by omega
    have hSw_pre : IsPrefix s A.rk (setAt S A.rk w) :=
      (hS.isCol.take hrk).setAt_last hrpos hw1 hws
    have hQw_lt_Tr : R.act Q w < T A.rk := by
      have hT0_le_Tr1 : T 0 ≤ T (A.rk - 1) :=
        hTavail.isCol.entry_le_entry (Nat.zero_le _) (by omega)
      have hQTr1_le : R.act Q (T (A.rk - 1)) ≤ T A.rk := hcapQ
      have hTr_s : T A.rk < s := hTavail.isCol.entry_lt_sat hrk
      have hQT0_le : R.act Q (T 0) ≤ T A.rk := by
        have hm := R.act_mono Q hT0_le_Tr1
          (by have := hTavail.isCol.entry_lt_sat (i := A.rk - 1) (by omega); omega)
        omega
      have hst := R.act_strict_of_target_lt_sat Q hw2 (by omega) (by omega)
      omega
    have hTr_s : T A.rk < s := hTavail.isCol.entry_lt_sat hrk
    have h0ne : (0 : Nat) ≠ A.rk := by omega
    have hSw0 : setAt S A.rk w 0 = S 0 := by simp [setAt, h0ne]
    have hSwrk : setAt S A.rk w A.rk = w := by simp [setAt]
    have hcov := A.cov
      (by rw [hSw0]; exact hS.above_base)
      hSw_pre
      (by rw [hSw0]; exact hp)
      hQin
      (by rw [hSwrk]; omega)
      hholds
    rw [hSw0] at hcov
    have hQS0 : R.act Q (S 0) = T 0 := hmatchQ 0 hrpos
    have hp_ext : P.actParam (S 0) p Q = P.extParam (S 0) p (T 0) := by
      rw [P.actParam_fix_eq_ext hp hQin hfixQ (by rw [hQS0]; exact hT0_s)]
      rw [hQS0]
    rw [hp_ext] at hcov
    have hcov' : A.holds (P.extParam (S 0) p (T 0)) (setAt T A.rk (R.act Q w)) := by
      refine A.ext_eq ?_ hcov
      intro i hi
      rcases Nat.eq_or_lt_of_le hi with rfl | hlt
      · simp [actSeq, setAt]
      · have hine : i ≠ A.rk := by omega
        simp [actSeq, setAt, hine, hmatchQ i hlt]
    have hTQw_pre : IsPrefix s A.rk (setAt T A.rk (R.act Q w)) := by
      refine ⟨?_, by simp [setAt]; omega⟩
      intro i hi
      by_cases hi1 : i + 1 = A.rk
      · have hine : i ≠ A.rk := by omega
        simp only [setAt, hine, hi1, ↓reduceIte]
        have hSi_lt_Sr : S i < S A.rk := hS.isCol.entry_lt_entry (by omega) hrk
        have hSi_lt_w : S i < w := by omega
        have hQSi : R.act Q (S i) = T i := hmatchQ i (by omega)
        rw [← hQSi]
        exact R.act_strict_of_target_lt_sat Q hSi_lt_w (by omega) (by omega)
      · have hine1 : i ≠ A.rk := by omega
        simp only [setAt, hine1, hi1, ↓reduceIte]
        exact hTavail.isCol.1 i (by omega)
    have hTQw0 : setAt T A.rk (R.act Q w) 0 = T 0 := by simp [setAt, h0ne]
    have hp_T0 : P.ValidAt (T 0) (P.extParam (S 0) p (T 0)) := by
      have hS0_le_T0 : S 0 ≤ T 0 := by
        have := hS.isCol.entry_le_entry (Nat.zero_le bd.H) (Nat.le_refl bd.H)
        have := hST.2.2.1; omega
      exact P.extParam_valid hp hS0_le_T0 hT0_s
    have hup := A.up_pos hrpos
      (by rw [hTQw0]; exact hTavail.above_base)
      hTQw_pre
      (by simp [setAt]; omega)
      hTr_s
      (by rw [hTQw0]; exact hp_T0)
      hcov'
    refine A.ext_eq ?_ hup
    intro i hi
    rcases Nat.eq_or_lt_of_le hi with rfl | hlt
    · simp [setAt]
    · have hine : i ≠ A.rk := by omega
      simp [setAt, hine]

/-- `Lemma 5.3` Part 1 (`trials.tex` line 181): Tests pass along available edges. -/
theorem pass_edge {P : SlotSystem bd} (A : PrefixTest P)
    {S T : Nat → Nat} (hS : Avail bd S) (hST : Edge R bd.H S T)
    (hrk : A.rk ≤ bd.H) {p : P.Carrier} (hp : P.ValidAt (S 0) p)
    (hholds : A.holds p S) :
    A.holds (P.extParam (S 0) p (T 0)) T := by
  have hSr_lt_T0 : S A.rk < T 0 := by
    have := hS.isCol.entry_le_entry hrk (Nat.le_refl bd.H)
    have := hST.2.2.1
    omega
  apply pass_edge_enlarged A hS hST hrk hp (Nat.le_refl (S A.rk)) hSr_lt_T0
  split
  · exact hholds
  · refine A.ext_eq ?_ hholds
    intro i _
    by_cases hi : i = A.rk
    · subst hi; simp [setAt]
    · simp [setAt, hi]

/-- Tests pass along an `AvailChain` of arbitrary length `m`. -/
theorem pass_chain {P : SlotSystem bd} (A : PrefixTest P) {m : Nat}
    (ch : AvailChain bd m) (hrk : A.rk ≤ bd.H) {p : P.Carrier}
    (hp : P.ValidAt (ch.col 0 0) p) (hholds : A.holds p (ch.col 0)) :
    A.holds (P.extParam (ch.col 0 0) p (ch.col m 0)) (ch.col m) := by
  induction m with
  | zero =>
    rw [P.extParam_self hp]
    exact hholds
  | succ k ih =>
    let ch_k := ch.take (Nat.le_succ k)
    have hprev : A.holds (P.extParam (ch.col 0 0) p (ch.col k 0)) (ch.col k) :=
      ih ch_k hp hholds
    have hk_avail : Avail bd (ch.col k) := ch.avail_at (Nat.le_succ k)
    have hk1_avail : Avail bd (ch.col (k + 1)) := ch.avail_at (Nat.le_refl _)
    have h0k : ch.col 0 0 ≤ ch.col k 0 := ch.time_le (Nat.zero_le k) (Nat.le_succ k)
    have hkk1 : ch.col k 0 ≤ ch.col (k + 1) 0 := ch.time_le (Nat.le_succ k) (Nat.le_refl _)
    have hpk : P.ValidAt (ch.col k 0) (P.extParam (ch.col 0 0) p (ch.col k 0)) :=
      P.extParam_valid hp h0k (hk_avail.isCol.entry_lt_sat (Nat.zero_le bd.H))
    have hstep := pass_edge A hk_avail (ch.step k (Nat.lt_succ_self k)) hrk hpk hprev
    rwa [P.extParam_trans hp h0k hkk1 (hk1_avail.isCol.entry_lt_sat (Nat.zero_le bd.H))] at hstep

/-- `Lemma 5.3` Part 2 (`trials.tex` lines 181–182):
    A command `[z; Δ]` and an instance of all its premises close immediately (at `J = id`). -/
theorem cmd_close_immediate {P Z : SlotSystem bd} (Δ : List (PrefixTest (P.prod Z)))
    {T : Nat → Nat} (hT : IsPrefix s (1 + maxRank Δ) T)
    {p : P.Carrier} (hp : P.ValidAt (T 0) p)
    {z : Z.Carrier} (hz : Z.ValidAt (T 0) z)
    (hcmd : (mkCommand P Z Δ).holds p T)
    (hinst : ∀ A ∈ Δ, A.holds (p, z) T) : False := by
  have hts : T 0 < s := (P.valid_time_bounds hp).2
  have hTrk_s : T (1 + maxRank Δ) < s := hT.2
  apply hcmd R.id (InAct.id bd) (by rw [R.act_id _ (by omega)]; exact hTrk_s)
  refine ⟨z, by rw [R.act_id _ (by omega)]; exact hz, ?_⟩
  intro A hA
  have hArk : A.rk ≤ maxRank Δ := mem_rk_le_maxRank hA
  rw [P.actParam_id hp]
  refine A.ext_eq ?_ (hinst A hA)
  intro i hi
  dsimp [actSeq]
  exact (R.act_id (T i) (by have := hT.entry_lt_sat (i := i) (by omega); omega)).symm

/-- Immediate closure for unbound rejection `K A` and `A`. -/
theorem reject_close_immediate {P : SlotSystem bd} (A : PrefixTest P)
    {T : Nat → Nat} (hT : IsPrefix s (1 + A.rk) T)
    {p : P.Carrier} (hp : P.ValidAt (T 0) p)
    (hrej : (reject A).holds p T) (ha : A.holds p T) : False := by
  have hTrk_s : T (1 + A.rk) < s := hT.2
  apply hrej R.id (InAct.id bd) (by rw [R.act_id _ (by omega)]; exact hTrk_s)
  rw [P.actParam_id hp]
  refine A.ext_eq ?_ ha
  intro i hi
  dsimp [actSeq]
  exact (R.act_id (T i) (by have := hT.entry_lt_sat (i := i) (by omega); omega)).symm

/-- Covariant chain-carried extra context (`trials.tex` lines 209–215). -/
structure ChainContext {s : Nat} {R : RowSystem s} {bd : BaseData R} (P : SlotSystem bd) where
  Ok : ∀ {m : Nat}, AvailChain bd m → P.Carrier → Prop
  take : ∀ {m m' : Nat} (ch : AvailChain bd m) (hm : m' ≤ m) {p : P.Carrier},
    Ok ch p → Ok (ch.take hm) p
  act : ∀ {m : Nat} (ch : AvailChain bd m) {p : P.Carrier} {L : R.M}
    (hL : InAct bd L) (hnsat : R.act L (ch.col m bd.H) < s),
    P.ValidAt (ch.col 0 0) p → Ok ch p →
    Ok (ch.act hL hnsat) (P.actParam (ch.col 0 0) p L)

/-- Trivial (empty) chain context. -/
def ChainContext.trivial {s : Nat} {R : RowSystem s} {bd : BaseData R}
    (P : SlotSystem bd) : ChainContext P where
  Ok _ _ := True
  take := by intros; exact True.intro
  act := by intros; exact True.intro

/-- `Lemma 5.3` Part 3 (`Compression`, `trials.tex` lines 182–207 & 209–213):
    If `Γ, Δ(z)` closes in `m` edges under chain-carried context `ctx` (independent of `z`),
    then `Γ ⇒_fin [z; Δ]` costs at most `m + 1` edges. -/
theorem lemma53_compression {s : Nat} {R : RowSystem s} {bd : BaseData R}
    {P Z : SlotSystem bd} (ctx : ChainContext P)
    (Γ : List (PrefixTest P)) (Δ : List (PrefixTest (P.prod Z)))
    (m : Nat) (hH_Γ : ∀ G ∈ Γ, G.rk ≤ bd.H) (hH_cmd : 1 + maxRank Δ ≤ bd.H)
    (hclose : ∀ (ch : AvailChain bd m) (p : P.Carrier) (z : Z.Carrier),
      P.ValidAt (ch.col 0 0) p → Z.ValidAt (ch.col 0 0) z →
      ctx.Ok ch p →
      (∀ G ∈ Γ, G.holds p (ch.col 0)) →
      (∀ A ∈ Δ, A.holds (p, z) (ch.col 0)) → False) :
    ∀ (ch : AvailChain bd (m + 1)) (p : P.Carrier),
      P.ValidAt (ch.col 0 0) p →
      ctx.Ok ch p →
      (∀ G ∈ Γ, G.holds p (ch.col 0)) →
      (mkCommand P Z Δ).holds (P.extParam (ch.col 0 0) p (ch.col (m + 1) 0)) (ch.col (m + 1)) := by
  intro ch p hp hctx hΓ J hJ hJnsat ⟨z, hz, hΔ⟩
  let r := 1 + maxRank Δ
  have hr1 : 1 ≤ r := by omega
  have hJnsat' : R.act J (ch.col (m + 1) r) < s := hJnsat
  have hEdge0m1 : Edge R bd.H (ch.col 0) (ch.col (m + 1)) :=
    ch.edge_between (Nat.zero_lt_succ m) (Nat.le_refl (m + 1))
  obtain ⟨Q, hfixQ, hmatchQ, hcapQ⟩ := hEdge0m1.2.2.2 r hr1 hH_cmd
  have hQin : InAct bd Q := ch.avail_zero.witness_inAct hfixQ
  let L := R.comp J Q
  have hLin : InAct bd L := hJ.comp hQin
  have hTm1_col : IsCol s bd.H (ch.col (m + 1)) := (ch.avail_at (Nat.le_refl _)).isCol
  have hTm_col : IsCol s bd.H (ch.col m) := (ch.avail_at (Nat.le_succ m)).isCol
  have hTmH_lt_Tm10 : ch.col m bd.H < ch.col (m + 1) 0 :=
    (ch.step m (Nat.lt_succ_self m)).2.2.1
  have hTm10_le_r1 : ch.col (m + 1) 0 ≤ ch.col (m + 1) (r - 1) :=
    hTm1_col.entry_le_entry (Nat.zero_le _) (by omega)
  have hTm1r_s : ch.col (m + 1) r < s := hTm1_col.entry_lt_sat hH_cmd
  have hL_TmH_lt_s : R.act L (ch.col m bd.H) < s := by
    have hQTmH_le : R.act Q (ch.col m bd.H) ≤ ch.col (m + 1) r := by
      have hm1 := R.act_mono Q (Nat.le_of_lt (Nat.lt_of_lt_of_le hTmH_lt_Tm10 hTm10_le_r1))
        (by have := hTm1_col.entry_lt_sat (i := r - 1) (by omega); omega)
      omega
    have hJL := R.act_comp J Q (ch.col m bd.H) (by have := hTm_col.2; omega)
    rw [hJL]
    have hm2 := R.act_mono J hQTmH_le (by omega)
    omega
  let ch_m := ch.take (Nat.le_succ m)
  let ch_tr := ch_m.act hLin hL_TmH_lt_s
  have hctx_m : ctx.Ok ch_m p := ctx.take ch (Nat.le_succ m) hctx
  have hctx_tr : ctx.Ok ch_tr (P.actParam (ch.col 0 0) p L) :=
    ctx.act ch_m hLin hL_TmH_lt_s hp hctx_m
  have hcol0_eq : ∀ i, i < r → ch_tr.col 0 i = R.act J (ch.col (m + 1) i) := by
    intro i hi
    change R.act L (ch.col 0 i) = R.act J (ch.col (m + 1) i)
    have h0i_s : ch.col 0 i ≤ s := by
      have := ch.avail_zero.isCol.entry_lt_sat (i := i) (by omega); omega
    rw [R.act_comp J Q (ch.col 0 i) h0i_s, hmatchQ i hi]
  have hcol00_eq : ch_tr.col 0 0 = R.act J (ch.col (m + 1) 0) := hcol0_eq 0 hr1
  have h0H_le_mH : ch.col 0 bd.H ≤ ch.col m bd.H := by
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · exact Nat.le_refl _
    · have he := ch.edge_between hpos (Nat.le_succ m)
      have h1 := he.2.2.1
      have h2 := hTm_col.entry_le_entry (Nat.zero_le bd.H) (Nat.le_refl bd.H)
      omega
  have hLT0H_lt_s : R.act L (ch.col 0 bd.H) < s := by
    have hm := R.act_mono L h0H_le_mH (by have := hTm_col.2; omega)
    omega
  have hLT00_lt_s : R.act L (ch.col 0 0) < s := by
    have h00_le := ch.avail_zero.isCol.entry_le_entry (Nat.zero_le bd.H) (Nat.le_refl bd.H)
    have hm := R.act_mono L h00_le (by have := ch.avail_zero.isCol.2; omega)
    omega
  have hp_tr : P.ValidAt (ch_tr.col 0 0) (P.actParam (ch.col 0 0) p L) :=
    P.actParam_valid hp hLin hLT00_lt_s
  have hz_tr : Z.ValidAt (ch_tr.col 0 0) z := by rwa [hcol00_eq]
  have hp_agree : P.actParam (ch.col 0 0) p L =
      P.actParam (ch.col (m + 1) 0) (P.extParam (ch.col 0 0) p (ch.col (m + 1) 0)) J := by
    have hQT00 : R.act Q (ch.col 0 0) = ch.col (m + 1) 0 := hmatchQ 0 hr1
    have hQT00_s : R.act Q (ch.col 0 0) < s := by
      rw [hQT00]; exact hTm1_col.entry_lt_sat (Nat.zero_le bd.H)
    have h1 : P.actParam (ch.col 0 0) p L =
        P.actParam (R.act Q (ch.col 0 0)) (P.actParam (ch.col 0 0) p Q) J :=
      (P.actParam_comp hp hQin hJ hLT00_lt_s).symm
    rw [h1, P.actParam_fix_eq_ext hp hQin hfixQ hQT00_s, hQT00]
  apply hclose ch_tr (P.actParam (ch.col 0 0) p L) z hp_tr hz_tr hctx_tr
  · intro G hG
    have hGrk : G.rk ≤ bd.H := hH_Γ G hG
    have hLG_sat : R.act L (ch.col 0 G.rk) < s := by
      have hle := ch.avail_zero.isCol.entry_le_entry hGrk (Nat.le_refl bd.H)
      have hm := R.act_mono L hle (by have := ch.avail_zero.isCol.2; omega)
      omega
    exact G.cov ch.avail_zero.above_base (ch.avail_zero.isCol.take hGrk) hp hLin hLG_sat (hΓ G hG)
  · intro A hA
    have hArk : A.rk < r := by
      have := mem_rk_le_maxRank hA
      omega
    have hAholds := hΔ A hA
    rw [← hp_agree] at hAholds
    refine A.ext_eq ?_ hAholds
    intro i hi
    exact (hcol0_eq i (by omega)).symm

/-- Unbound single-test specialization of `lemma53_compression`:
    If `Γ, A` closes in `m` edges under `ctx`, then `Γ ⇒_fin K A` costs `m + 1` edges. -/
theorem lemma53_compression_reject {s : Nat} {R : RowSystem s} {bd : BaseData R}
    {P : SlotSystem bd} (ctx : ChainContext P)
    (Γ : List (PrefixTest P)) (A : PrefixTest P)
    (m : Nat) (hH_Γ : ∀ G ∈ Γ, G.rk ≤ bd.H) (hH_A : 1 + A.rk ≤ bd.H)
    (hclose : ∀ (ch : AvailChain bd m) (p : P.Carrier),
      P.ValidAt (ch.col 0 0) p →
      ctx.Ok ch p →
      (∀ G ∈ Γ, G.holds p (ch.col 0)) →
      A.holds p (ch.col 0) → False) :
    ∀ (ch : AvailChain bd (m + 1)) (p : P.Carrier),
      P.ValidAt (ch.col 0 0) p →
      ctx.Ok ch p →
      (∀ G ∈ Γ, G.holds p (ch.col 0)) →
      (reject A).holds (P.extParam (ch.col 0 0) p (ch.col (m + 1) 0)) (ch.col (m + 1)) := by
  have hmax : maxRank [A.wkUnit] = A.rk := Nat.max_zero A.rk
  have hcmd := lemma53_compression ctx Γ [A.wkUnit] m hH_Γ (by rw [hmax]; exact hH_A)
    (fun ch p _ hp _ hctx hΓ hΔ =>
      hclose ch p hp hctx hΓ (hΔ A.wkUnit (List.Mem.head _)))
  intro ch p hp hctx hΓ J hJ hJnsat ha
  have hJT0_bounds : bd.B bd.H < R.act J (ch.col (m + 1) 0) ∧ R.act J (ch.col (m + 1) 0) < s := by
    have hTm1 := ch.avail_at (Nat.le_refl (m + 1))
    have h1 := hTm1.above_base
    have h0le := hTm1.isCol.entry_le_entry (i := 0) (j := 1 + A.rk) (Nat.zero_le _) hH_A
    have hinfl := R.act_infl J (ch.col (m + 1) 0)
      (by have := hTm1.isCol.entry_lt_sat (Nat.zero_le _); omega)
    have hm := R.act_mono J h0le (by have := hTm1.isCol.entry_lt_sat hH_A; omega)
    omega
  apply hcmd ch p hp hctx hΓ J hJ (by rw [hmax]; exact hJnsat)
  refine ⟨(), hJT0_bounds, ?_⟩
  intro B hB
  simp only [List.mem_singleton] at hB
  subst hB
  exact ha

/-- `FinCloses ctx Γ m`: `Γ ⇒_fin ⊥` in `m` edges under context `ctx` (`trials.tex` line 175). -/
def FinCloses {s : Nat} {R : RowSystem s} {bd : BaseData R}
    {P : SlotSystem bd} (ctx : ChainContext P) (Γ : List (PrefixTest P)) (m : Nat) : Prop :=
  ∀ (ch : AvailChain bd m) (p : P.Carrier),
    P.ValidAt (ch.col 0 0) p →
    ctx.Ok ch p →
    (∀ G ∈ Γ, G.holds p (ch.col 0)) → False

/-- `FinConseq ctx Γ A m`: `Γ ⇒_fin A` in `m` edges under context `ctx` (`trials.tex` line 172). -/
def FinConseq {s : Nat} {R : RowSystem s} {bd : BaseData R}
    {P : SlotSystem bd} (ctx : ChainContext P) (Γ : List (PrefixTest P))
    (A : PrefixTest P) (m : Nat) : Prop :=
  ∀ (ch : AvailChain bd m) (p : P.Carrier),
    P.ValidAt (ch.col 0 0) p →
    ctx.Ok ch p →
    (∀ G ∈ Γ, G.holds p (ch.col 0)) →
    A.holds (P.extParam (ch.col 0 0) p (ch.col m 0)) (ch.col m)

theorem FinCloses.mono_edges {s : Nat} {R : RowSystem s} {bd : BaseData R}
    {P : SlotSystem bd} {ctx : ChainContext P} {Γ : List (PrefixTest P)} {m m' : Nat}
    (h : FinCloses ctx Γ m) (hle : m ≤ m') : FinCloses ctx Γ m' := by
  intro ch p hp hctx hΓ
  exact h (ch.take hle) p hp (ctx.take ch hle hctx) hΓ

theorem FinConseq.mono_edges {s : Nat} {R : RowSystem s} {bd : BaseData R}
    {P : SlotSystem bd} {ctx : ChainContext P} {Γ : List (PrefixTest P)}
    {A : PrefixTest P} {m m' : Nat}
    (h : FinConseq ctx Γ A m) (hrk : A.rk ≤ bd.H) (hle : m ≤ m') :
    FinConseq ctx Γ A m' := by
  intro ch p hp hctx hΓ
  have hm_holds : A.holds (P.extParam (ch.col 0 0) p (ch.col m 0)) (ch.col m) :=
    h (ch.take hle) p hp (ctx.take ch hle hctx) hΓ
  let tail := ch.drop m (m' - m) (by omega)
  have h0m : ch.col 0 0 ≤ ch.col m 0 := ch.time_le (Nat.zero_le m) hle
  have hmm' : ch.col m 0 ≤ ch.col m' 0 := ch.time_le hle (Nat.le_refl m')
  have hm_avail : Avail bd (ch.col m) := ch.avail_at hle
  have hm'_avail : Avail bd (ch.col m') := ch.avail_at (Nat.le_refl m')
  have hpm : P.ValidAt (tail.col 0 0) (P.extParam (ch.col 0 0) p (ch.col m 0)) :=
    P.extParam_valid hp h0m (hm_avail.isCol.entry_lt_sat (Nat.zero_le bd.H))
  have hpass := pass_chain A tail hrk hpm hm_holds
  have hend : m + (m' - m) = m' := by omega
  have hcol_end : tail.col (m' - m) = ch.col m' := by
    show ch.col (m + (m' - m)) = ch.col m'
    rw [hend]
  have hcol_start : tail.col 0 = ch.col m := rfl
  rw [hcol_start, hcol_end] at hpass
  rwa [P.extParam_trans hp h0m hmm' (hm'_avail.isCol.entry_lt_sat (Nat.zero_le bd.H))] at hpass

/-- `trials.tex` lines 215–218: Branching rule on `A, B` when `K A, K B` close in `mDual` edges. -/
theorem branch_closes {s : Nat} {R : RowSystem s} {bd : BaseData R}
    {P : SlotSystem bd} (Γ : List (PrefixTest P)) (A B : PrefixTest P)
    {mA mB mDual : Nat}
    (hH_Γ : ∀ G ∈ Γ, G.rk ≤ bd.H)
    (hH_KA : 1 + A.rk ≤ bd.H) (hH_KB : 1 + B.rk ≤ bd.H)
    (hA : FinCloses (ChainContext.trivial P) (A :: Γ) mA)
    (hB : FinCloses (ChainContext.trivial P) (B :: Γ) mB)
    (hDual : FinCloses (ChainContext.trivial P) (reject A :: reject B :: Γ) mDual) :
    FinCloses (ChainContext.trivial P) Γ (Nat.max mA mB + 1 + mDual) := by
  let m0 := Nat.max mA mB
  have hmA_le : mA ≤ m0 := Nat.le_max_left mA mB
  have hmB_le : mB ≤ m0 := Nat.le_max_right mA mB
  have hKA : FinConseq (ChainContext.trivial P) Γ (reject A) (mA + 1) :=
    lemma53_compression_reject (ChainContext.trivial P) Γ A mA hH_Γ hH_KA
      (fun ch p hp hctx hΓ ha => hA ch p hp hctx (fun G hG => by
        rcases List.mem_cons.mp hG with rfl | hrest
        · exact ha
        · exact hΓ G hrest))
  have hKB : FinConseq (ChainContext.trivial P) Γ (reject B) (mB + 1) :=
    lemma53_compression_reject (ChainContext.trivial P) Γ B mB hH_Γ hH_KB
      (fun ch p hp hctx hΓ hb => hB ch p hp hctx (fun G hG => by
        rcases List.mem_cons.mp hG with rfl | hrest
        · exact hb
        · exact hΓ G hrest))
  have hKA' := hKA.mono_edges (A := reject A) hH_KA (m' := m0 + 1) (by omega)
  have hKB' := hKB.mono_edges (A := reject B) hH_KB (m' := m0 + 1) (by omega)
  intro ch p hp _ hΓ
  let ch1 := ch.take (m' := m0 + 1) (by omega)
  let ch2 := ch.drop (m0 + 1) mDual (by omega)
  let p1 := P.extParam (ch.col 0 0) p (ch.col (m0 + 1) 0)
  have hm1_avail : Avail bd (ch.col (m0 + 1)) := ch.avail_at (by omega)
  have hp1 : P.ValidAt (ch2.col 0 0) p1 :=
    P.extParam_valid hp (ch.time_le (Nat.zero_le _) (by omega))
      (hm1_avail.isCol.entry_lt_sat (Nat.zero_le bd.H))
  have hKA_at := hKA' ch1 p hp trivial hΓ
  have hKB_at := hKB' ch1 p hp trivial hΓ
  apply hDual ch2 p1 hp1 trivial
  intro G hG
  change G.holds p1 (ch.col (m0 + 1))
  rcases List.mem_cons.mp hG with rfl | hG1
  · exact hKA_at
  · rcases List.mem_cons.mp hG1 with rfl | hG2
    · exact hKB_at
    · exact pass_chain G ch1 (hH_Γ G hG2) hp (hΓ G hG2)

end PrefixTest
end LaverPrefixReading
