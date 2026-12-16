/-
  LaverMetatheoryCore/QuotientZF.lean
  Zero-Mathlib (`Init`-only) Lean 4 formalization of Section 9 (`quotient.tex`) of
  `Rogerhu12/math-preprints` (`laver-tables/lt-n-huge-en.tex`):
  - Coded label segments `B_i` satisfying Lemma 9.1 comprehension and square-relation coding;
  - Well-foundedness predicate `W`, bad-row characterization, and `ε`-minimality;
  - Coded bisimulation `x ~ y`, equivalence laws, Equation (9.1) extensional matching,
    and `W`-invariance under `~`;
  - Quotient set universe `N_i = W / ~` satisfying Extensionality, Empty Set, Pairing,
    Union, Separation, and Foundation;
  - Adjacent segments `B_0 ⊂ B_1` and the bounding transitive set `Y_0 ∈ N_1` yielding
    Inductiveness / Infinity, Functional Replacement, and Power Set (Lemma 9.2);
  - Concrete Ackermann `Nat` instance proving non-vacuity of `LabelSegment`.
-/

namespace LaverMetatheoryCore

universe u v

/-- A single label segment `B_i` equipped with row-membership `eps` (`u ∈ x°`),
    ternary coding relation `R`, and the definable closure properties proved in
    Lemma 9.1 (`two:levels`) and Section 9.1 (`quotient.tex`, lines 25–66). -/
structure LabelSegment (L : Type u) where
  eps : L → L → Prop
  R : L → L → L → Prop
  inhab : L
  /-- Unary row comprehension on any existing row `s°`, allowing arbitrary exterior parameters. -/
  row_comp : ∀ (s : L) (P : L → Prop), ∃ z : L, ∀ u : L, eps u z ↔ (eps u s ∧ P u)
  /-- Binary relation coding on any square `s° × s°`, allowing arbitrary exterior parameters. -/
  rel_code : ∀ (s : L) (Q : L → L → Prop),
    ∃ Z : L, ∀ u w : L, eps u s → eps w s → (R Z u w ↔ Q u w)
  /-- Exact two-point row `{a, b}` (`quotient.tex`, lines 57–60). -/
  pair_row : ∀ a b : L, ∃ p : L, ∀ u : L, eps u p ↔ (u = a ∨ u = b)
  /-- Exact row of members of members of `x` (`quotient.tex`, lines 60–61). -/
  union_row : ∀ x : L, ∃ u : L, ∀ z : L, eps z u ↔ ∃ y : L, eps y x ∧ eps z y
  /-- Every point lies in an `eps`-transitive row (`quotient.tex`, lines 58–60). -/
  trans_cover : ∀ x : L, ∃ t : L, eps x t ∧
    ∀ w : L, eps w t → ∀ u : L, eps u w → eps u t

namespace LabelSegment

variable {L : Type u} (S : LabelSegment L)

/-- `t°` is `eps`-transitive. -/
def IsTransRow (t : L) : Prop :=
  ∀ w : L, S.eps w t → ∀ u : L, S.eps u w → S.eps u t

/-- A "bad row" witnessing failure of well-foundedness (`quotient.tex`, lines 70–75):
    every member of `s°` has an `eps`-member also in `s°`. -/
def IsBadRow (s : L) : Prop :=
  ∀ w : L, S.eps w s → ∃ u : L, S.eps u s ∧ S.eps u w

/-- Well-foundedness predicate `W(x)` inside segment `B_i` (`quotient.tex`, lines 68–74). -/
def W (x : L) : Prop :=
  ¬ ∃ s : L, S.eps x s ∧ S.IsBadRow s

/-- Empty row derived from `row_comp` on `inhab`. -/
theorem empty_row : ∃ e : L, ∀ u : L, ¬ S.eps u e := by
  obtain ⟨e, he⟩ := S.row_comp S.inhab (fun _ => False)
  exact ⟨e, fun u hu => ((he u).mp hu).2⟩

/-- Binary union of two rows `a° ∪ b°`, derived from `pair_row` and `union_row`. -/
theorem binary_union_row (a b : L) :
    ∃ u : L, ∀ z : L, S.eps z u ↔ (S.eps z a ∨ S.eps z b) := by
  obtain ⟨p, hp⟩ := S.pair_row a b
  obtain ⟨u, hu⟩ := S.union_row p
  refine ⟨u, fun z => ?_⟩
  rw [hu]
  constructor
  · rintro ⟨y, hyp, hzy⟩
    rcases (hp y).mp hyp with rfl | rfl
    · exact Or.inl hzy
    · exact Or.inr hzy
  · rintro (hza | hzb)
    · exact ⟨a, (hp a).mpr (Or.inl rfl), hza⟩
    · exact ⟨b, (hp b).mpr (Or.inr rfl), hzb⟩

/-- Adjoining one element `x` to a row `s°`: `(s')° = s° ∪ {x}`. -/
theorem adjoin_row (s x : L) :
    ∃ s' : L, ∀ z : L, S.eps z s' ↔ (S.eps z s ∨ z = x) := by
  obtain ⟨px, hpx⟩ := S.pair_row x x
  obtain ⟨s', hs'⟩ := S.binary_union_row s px
  refine ⟨s', fun z => ?_⟩
  rw [hs', hpx]
  constructor
  · rintro (hzs | (rfl | rfl))
    · exact Or.inl hzs
    · exact Or.inr rfl
    · exact Or.inr rfl
  · rintro (hzs | rfl)
    · exact Or.inl hzs
    · exact Or.inr (Or.inl rfl)

/-- Any two points `a, b` lie in a common `eps`-transitive row `t°`. -/
theorem common_trans_cover (a b : L) :
    ∃ t : L, S.eps a t ∧ S.eps b t ∧ S.IsTransRow t := by
  obtain ⟨p, hp⟩ := S.pair_row a b
  obtain ⟨t, hpt, htrans⟩ := S.trans_cover p
  refine ⟨t, ?_, ?_, htrans⟩
  · exact htrans p hpt a ((hp a).mpr (Or.inl rfl))
  · exact htrans p hpt b ((hp b).mpr (Or.inr rfl))

/-- Unfolding characterization of `W` (`quotient.tex`, lines 75–79):
    `W(x)` holds iff every `eps`-member of `x` satisfies `W`. -/
theorem W_iff_forall_mem (x : L) :
    S.W x ↔ ∀ y : L, S.eps y x → S.W y := by
  constructor
  · intro hWx y hyx
    apply Classical.byContradiction
    intro hWy_neg
    have hbad_ex : ∃ s : L, S.eps y s ∧ S.IsBadRow s :=
      Classical.byContradiction (fun h => hWy_neg h)
    obtain ⟨s, hys, hbad⟩ := hbad_ex
    obtain ⟨s', hs'⟩ := S.adjoin_row s x
    apply hWx
    refine ⟨s', (hs' x).mpr (Or.inr rfl), ?_⟩
    intro w hws'
    rcases (hs' w).mp hws' with hws | rfl
    · obtain ⟨u, hus, huw⟩ := hbad w hws
      exact ⟨u, (hs' u).mpr (Or.inl hus), huw⟩
    · exact ⟨y, (hs' y).mpr (Or.inl hys), hyx⟩
  · intro hall ⟨s, hxs, hbad⟩
    obtain ⟨u, hus, hux⟩ := hbad x hxs
    exact hall u hux ⟨s, hus, hbad⟩

/-- Every nonempty class `C` containing a `W` point has an `eps`-minimal `W` point
    (`quotient.tex`, lines 79–82). -/
theorem W_minimal (C : L → Prop) (hne : ∃ x : L, C x ∧ S.W x) :
    ∃ m : L, C m ∧ S.W m ∧ ∀ u : L, S.eps u m → ¬ (C u ∧ S.W u) := by
  refine Classical.byContradiction (fun hno => ?_)
  obtain ⟨x, hCx, hWx⟩ := hne
  obtain ⟨t, hxt, htrans⟩ := S.trans_cover x
  obtain ⟨s, hs⟩ := S.row_comp t (fun u => C u ∧ S.W u)
  apply hWx
  refine ⟨s, (hs x).mpr ⟨hxt, hCx, hWx⟩, ?_⟩
  intro w hws
  obtain ⟨hwt, hCw, hWw⟩ := (hs w).mp hws
  have hex : ∃ u : L, S.eps u w ∧ (C u ∧ S.W u) := by
    refine Classical.byContradiction (fun hnu => ?_)
    apply hno
    exact ⟨w, hCw, hWw, fun u huw hCuWu => hnu ⟨u, huw, hCuWu⟩⟩
  obtain ⟨u, huw, hCu, hWu⟩ := hex
  exact ⟨u, (hs u).mpr ⟨htrans w hwt u huw, hCu, hWu⟩, huw⟩

/-- Corollary of `W_minimal` for subsets already contained in `W`:
    an `eps`-minimal element of `C` with respect to all of `C`. -/
theorem W_minimal_sub (C : L → Prop) (hsub : ∀ z : L, C z → S.W z)
    (hne : ∃ x : L, C x) :
    ∃ m : L, C m ∧ ∀ u : L, S.eps u m → ¬ C u := by
  obtain ⟨x, hCx⟩ := hne
  obtain ⟨m, hCm, _, hmin⟩ := S.W_minimal C ⟨x, hCx, hsub x hCx⟩
  exact ⟨m, hCm, fun u hum hCu => hmin u hum ⟨hCu, hsub u hCu⟩⟩

/-- Coded binary relation `(s, Z)` restricted to `s° × s°` (`quotient.tex`, lines 63–65). -/
def CodedRel (s Z u w : L) : Prop :=
  S.eps u s ∧ S.eps w s ∧ S.R Z u w

/-- Coded bisimulation property (`quotient.tex`, lines 84–86). -/
def IsCodedBisim (s Z : L) : Prop :=
  ∀ u w : L, S.CodedRel s Z u w →
    (∀ u' : L, S.eps u' u → ∃ w' : L, S.eps w' w ∧ S.CodedRel s Z u' w') ∧
    (∀ w' : L, S.eps w' w → ∃ u' : L, S.eps u' u ∧ S.CodedRel s Z u' w')

/-- Coded bisimulation equivalence `x ~ y` (`quotient.tex`, lines 86–87). -/
def Bisim (x y : L) : Prop :=
  ∃ s Z : L, S.IsCodedBisim s Z ∧ S.CodedRel s Z x y

/-- Reflexivity of `Bisim`: diagonal on a transitive row (`quotient.tex`, lines 87–88). -/
theorem bisim_refl (x : L) : S.Bisim x x := by
  obtain ⟨t, hxt, htrans⟩ := S.trans_cover x
  obtain ⟨Z, hZ⟩ := S.rel_code t (fun u w => u = w)
  refine ⟨t, Z, ?_, hxt, hxt, (hZ x x hxt hxt).mpr rfl⟩
  intro u w ⟨hut, hwt, hR⟩
  have heq : u = w := (hZ u w hut hwt).mp hR
  subst heq
  constructor
  · intro u' hu'
    have hmem : S.eps u' t := htrans u hut u' hu'
    exact ⟨u', hu', hmem, hmem, (hZ u' u' hmem hmem).mpr rfl⟩
  · intro w' hw'
    have hmem : S.eps w' t := htrans u hut w' hw'
    exact ⟨w', hw', hmem, hmem, (hZ w' w' hmem hmem).mpr rfl⟩

/-- Symmetry of `Bisim`: coded inverse relation (`quotient.tex`, line 88). -/
theorem bisim_symm {x y : L} (h : S.Bisim x y) : S.Bisim y x := by
  obtain ⟨s, Z, hbis, hxs, hys, hRxy⟩ := h
  obtain ⟨Z', hZ'⟩ := S.rel_code s (fun u w => S.R Z w u)
  refine ⟨s, Z', ?_, hys, hxs, (hZ' y x hys hxs).mpr hRxy⟩
  intro u w ⟨hus, hws, hR'⟩
  have hRwu : S.R Z w u := (hZ' u w hus hws).mp hR'
  obtain ⟨hfwd, hbwd⟩ := hbis w u ⟨hws, hus, hRwu⟩
  constructor
  · intro u' hu'
    obtain ⟨w', hw', hw's, hu's, hRw'u'⟩ := hbwd u' hu'
    exact ⟨w', hw', hu's, hw's, (hZ' u' w' hu's hw's).mpr hRw'u'⟩
  · intro w' hw'
    obtain ⟨u', hu', hw's, hu's, hRw'u'⟩ := hfwd w' hw'
    exact ⟨u', hu', hu's, hw's, (hZ' u' w' hu's hw's).mpr hRw'u'⟩

/-- Transitivity of `Bisim`: coded composition on a common transitive row containing
    both domain labels (`quotient.tex`, lines 88–92). -/
theorem bisim_trans {x y z : L} (hxy : S.Bisim x y) (hyz : S.Bisim y z) :
    S.Bisim x z := by
  obtain ⟨s₁, Z₁, hbis₁, hrel₁⟩ := hxy
  obtain ⟨s₂, Z₂, hbis₂, hrel₂⟩ := hyz
  obtain ⟨t, hs₁t, hs₂t, htrans⟩ := S.common_trans_cover s₁ s₂
  let compRel : L → L → Prop :=
    fun u w => ∃ m : L, S.CodedRel s₁ Z₁ u m ∧ S.CodedRel s₂ Z₂ m w
  obtain ⟨Z, hZ⟩ := S.rel_code t compRel
  have hxt : S.eps x t := htrans s₁ hs₁t x hrel₁.1
  have hzt : S.eps z t := htrans s₂ hs₂t z hrel₂.2.1
  refine ⟨t, Z, ?_, hxt, hzt, (hZ x z hxt hzt).mpr ⟨y, hrel₁, hrel₂⟩⟩
  intro u w ⟨hut, hwt, hRuw⟩
  obtain ⟨m, hm₁, hm₂⟩ := (hZ u w hut hwt).mp hRuw
  obtain ⟨hf₁, hb₁⟩ := hbis₁ u m hm₁
  obtain ⟨hf₂, hb₂⟩ := hbis₂ m w hm₂
  constructor
  · intro u' hu'
    obtain ⟨m', hm'm, hc₁⟩ := hf₁ u' hu'
    obtain ⟨w', hw'w, hc₂⟩ := hf₂ m' hm'm
    have hu't : S.eps u' t := htrans s₁ hs₁t u' hc₁.1
    have hw't : S.eps w' t := htrans s₂ hs₂t w' hc₂.2.1
    exact ⟨w', hw'w, hu't, hw't, (hZ u' w' hu't hw't).mpr ⟨m', hc₁, hc₂⟩⟩
  · intro w' hw'
    obtain ⟨m', hm'm, hc₂⟩ := hb₂ w' hw'
    obtain ⟨u', hu'u, hc₁⟩ := hb₁ m' hm'm
    have hu't : S.eps u' t := htrans s₁ hs₁t u' hc₁.1
    have hw't : S.eps w' t := htrans s₂ hs₂t w' hc₂.2.1
    exact ⟨u', hu'u, hu't, hw't, (hZ u' w' hu't hw't).mpr ⟨m', hc₁, hc₂⟩⟩

/-- Equation (9.1) (`bisim`, `quotient.tex`, lines 93–101):
    `x ~ y` iff every member of `x°` is `~`-equivalent to a member of `y°` and vice versa. -/
theorem bisim_iff_ext (x y : L) :
    S.Bisim x y ↔
      (∀ v : L, S.eps v x → ∃ w : L, S.eps w y ∧ S.Bisim v w) ∧
      (∀ w : L, S.eps w y → ∃ v : L, S.eps v x ∧ S.Bisim v w) := by
  constructor
  · rintro ⟨s, Z, hbis, hxy⟩
    obtain ⟨hf, hb⟩ := hbis x y hxy
    constructor
    · intro v hvx
      obtain ⟨w, hwy, hrel⟩ := hf v hvx
      exact ⟨w, hwy, s, Z, hbis, hrel⟩
    · intro w hwy
      obtain ⟨v, hvx, hrel⟩ := hb w hwy
      exact ⟨v, hvx, s, Z, hbis, hrel⟩
  · rintro ⟨hfwd, hbwd⟩
    obtain ⟨t, hxt, hyt, htrans⟩ := S.common_trans_cover x y
    let extRel : L → L → Prop :=
      fun u w => S.Bisim u w ∨ (u = x ∧ w = y)
    obtain ⟨Z, hZ⟩ := S.rel_code t extRel
    refine ⟨t, Z, ?_, hxt, hyt, (hZ x y hxt hyt).mpr (Or.inr ⟨rfl, rfl⟩)⟩
    intro u w ⟨hut, hwt, hRuw⟩
    rcases (hZ u w hut hwt).mp hRuw with hbuw | ⟨hu_eq, hw_eq⟩
    · obtain ⟨s₀, Z₀, hbis₀, hrel₀⟩ := hbuw
      obtain ⟨hf₀, hb₀⟩ := hbis₀ u w hrel₀
      constructor
      · intro u' hu'
        obtain ⟨w', hw'w, hc₀⟩ := hf₀ u' hu'
        have hu't : S.eps u' t := htrans u hut u' hu'
        have hw't : S.eps w' t := htrans w hwt w' hw'w
        exact ⟨w', hw'w, hu't, hw't,
          (hZ u' w' hu't hw't).mpr (Or.inl ⟨s₀, Z₀, hbis₀, hc₀⟩)⟩
      · intro w' hw'
        obtain ⟨u', hu'u, hc₀⟩ := hb₀ w' hw'
        have hu't : S.eps u' t := htrans u hut u' hu'u
        have hw't : S.eps w' t := htrans w hwt w' hw'
        exact ⟨u', hu'u, hu't, hw't,
          (hZ u' w' hu't hw't).mpr (Or.inl ⟨s₀, Z₀, hbis₀, hc₀⟩)⟩
    · subst hu_eq
      subst hw_eq
      constructor
      · intro v hvx
        obtain ⟨w', hw'y, hbvw'⟩ := hfwd v hvx
        have hvt : S.eps v t := htrans u hut v hvx
        have hw't : S.eps w' t := htrans w hwt w' hw'y
        exact ⟨w', hw'y, hvt, hw't, (hZ v w' hvt hw't).mpr (Or.inl hbvw')⟩
      · intro w' hw'y
        obtain ⟨v, hvx, hbvw'⟩ := hbwd w' hw'y
        have hvt : S.eps v t := htrans u hut v hvx
        have hw't : S.eps w' t := htrans w hwt w' hw'y
        exact ⟨v, hvx, hvt, hw't, (hZ v w' hvt hw't).mpr (Or.inl hbvw')⟩

/-- `W` is invariant under `Bisim` (`quotient.tex`, lines 103–106). -/
theorem W_of_bisim {x y : L} (hWx : S.W x) (hxy : S.Bisim x y) : S.W y := by
  refine Classical.byContradiction (fun hny => ?_)
  let Defect : L → Prop := fun a => S.W a ∧ ∃ b : L, S.Bisim a b ∧ ¬ S.W b
  obtain ⟨m, ⟨hWm, b, hmb, hnb⟩, hmin⟩ :=
    S.W_minimal_sub Defect (fun _ h => h.1) ⟨x, hWx, y, hxy, hny⟩
  have hex_bad_member : ∃ w : L, S.eps w b ∧ ¬ S.W w := by
    refine Classical.byContradiction (fun hno => ?_)
    apply hnb
    rw [S.W_iff_forall_mem]
    intro w hwb
    exact Classical.byContradiction (fun hnw => hno ⟨w, hwb, hnw⟩)
  obtain ⟨w, hwb, hnw⟩ := hex_bad_member
  obtain ⟨_, hbwd⟩ := (S.bisim_iff_ext m b).mp hmb
  obtain ⟨v, hvm, hvw⟩ := hbwd w hwb
  have hWv : S.W v := (S.W_iff_forall_mem m).mp hWm v hvm
  exact hmin v hvm ⟨hWv, w, hvw, hnw⟩

theorem W_invariant_of_bisim (x y : L) (hxy : S.Bisim x y) : S.W x ↔ S.W y :=
  ⟨fun h => S.W_of_bisim h hxy, fun h => S.W_of_bisim h (S.bisim_symm hxy)⟩

/-! ### The Set Quotient `N_i = W / ~` and Intra-Segment ZF Axioms -/

/-- Well-founded label representatives inside `B_i`. -/
abbrev WPoint : Type u := {x : L // S.W x}

/-- Bisimulation restricted to `W` representatives. -/
def WBisim (a b : S.WPoint) : Prop := S.Bisim a.1 b.1

/-- The interpreted set universe `N_i = W / ~` (`quotient.tex`, line 108). -/
abbrev NSet : Type u := Quot S.WBisim

/-- Quotient class `[a]` of a well-founded representative `a`. -/
abbrev mkN (a : S.WPoint) : S.NSet := Quot.mk S.WBisim a

/-- Exact quotient equality characterization `[a] = [b] ↔ a ~ b` in pure `Init`. -/
theorem mkN_eq_iff (a b : S.WPoint) : S.mkN a = S.mkN b ↔ S.Bisim a.1 b.1 := by
  constructor
  · intro heq
    let P : S.NSet → Prop :=
      Quot.lift (fun y : S.WPoint => S.Bisim a.1 y.1) (by
        intro y₁ y₂ hy
        exact propext ⟨fun h1 => S.bisim_trans h1 hy,
          fun h2 => S.bisim_trans h2 (S.bisim_symm hy)⟩)
    have ha : P (S.mkN a) := S.bisim_refl a.1
    rw [heq] at ha
    exact ha
  · intro h
    exact Quot.sound h

/-- Raw membership predicate on `W` representatives (`quotient.tex`, lines 108–109). -/
def memRaw (a X : S.WPoint) : Prop :=
  ∃ w : L, S.eps w X.1 ∧ S.Bisim a.1 w

theorem memRaw_congr_left {a₁ a₂ : S.WPoint} (ha : S.WBisim a₁ a₂) (X : S.WPoint) :
    S.memRaw a₁ X ↔ S.memRaw a₂ X := by
  constructor
  · rintro ⟨w, hwX, haw⟩
    exact ⟨w, hwX, S.bisim_trans (S.bisim_symm ha) haw⟩
  · rintro ⟨w, hwX, haw⟩
    exact ⟨w, hwX, S.bisim_trans ha haw⟩

theorem memRaw_congr_right (a : S.WPoint) {X₁ X₂ : S.WPoint} (hX : S.WBisim X₁ X₂) :
    S.memRaw a X₁ ↔ S.memRaw a X₂ := by
  obtain ⟨hf, hb⟩ := (S.bisim_iff_ext X₁.1 X₂.1).mp hX
  constructor
  · rintro ⟨v, hvX₁, hav⟩
    obtain ⟨w, hwX₂, hvw⟩ := hf v hvX₁
    exact ⟨w, hwX₂, S.bisim_trans hav hvw⟩
  · rintro ⟨w, hwX₂, haw⟩
    obtain ⟨v, hvX₁, hvw⟩ := hb w hwX₂
    exact ⟨v, hvX₁, S.bisim_trans haw (S.bisim_symm hvw)⟩

/-- Interpreted set-membership relation `∈` on `N_i = W / ~`. -/
def Mem : S.NSet → S.NSet → Prop :=
  Quot.lift
    (fun a : S.WPoint =>
      Quot.lift (fun X : S.WPoint => S.memRaw a X)
        (fun _ _ hX => propext (S.memRaw_congr_right a hX)))
    (fun _ _ ha => funext (fun qX =>
      Quot.inductionOn qX (fun X => propext (S.memRaw_congr_left ha X))))

theorem mem_mk_iff (a X : S.WPoint) :
    S.Mem (S.mkN a) (S.mkN X) ↔ ∃ w : L, S.eps w X.1 ∧ S.Bisim a.1 w :=
  Iff.rfl

/-- ZF Axiom 1: Extensionality (`quotient.tex`, lines 110–111). -/
theorem zf_extensionality (A B : S.NSet) :
    (∀ z : S.NSet, S.Mem z A ↔ S.Mem z B) ↔ A = B := by
  constructor
  · refine Quot.inductionOn A (fun a => Quot.inductionOn B (fun b hext => ?_))
    apply (S.mkN_eq_iff a b).mpr
    apply (S.bisim_iff_ext a.1 b.1).mpr
    constructor
    · intro v hva
      have hWv : S.W v := (S.W_iff_forall_mem a.1).mp a.2 v hva
      have hmem : S.Mem (S.mkN ⟨v, hWv⟩) (S.mkN a) := ⟨v, hva, S.bisim_refl v⟩
      obtain ⟨w, hwb, hvw⟩ := (hext (S.mkN ⟨v, hWv⟩)).mp hmem
      exact ⟨w, hwb, hvw⟩
    · intro w hwb
      have hWw : S.W w := (S.W_iff_forall_mem b.1).mp b.2 w hwb
      have hmem : S.Mem (S.mkN ⟨w, hWw⟩) (S.mkN b) := ⟨w, hwb, S.bisim_refl w⟩
      obtain ⟨v, hva, hwv⟩ := (hext (S.mkN ⟨w, hWw⟩)).mpr hmem
      exact ⟨v, hva, S.bisim_symm hwv⟩
  · intro heq z
    rw [heq]

/-- ZF Axiom 2: Empty Set (`quotient.tex`, lines 125–127). -/
theorem zf_emptyset : ∃ E : S.NSet, ∀ z : S.NSet, ¬ S.Mem z E := by
  obtain ⟨e, he⟩ := S.empty_row
  have hWe : S.W e := (S.W_iff_forall_mem e).mpr (fun y hy => False.elim (he y hy))
  refine ⟨S.mkN ⟨e, hWe⟩, fun z => Quot.inductionOn z (fun a hmem => ?_)⟩
  obtain ⟨w, hwe, _⟩ := hmem
  exact he w hwe

/-- ZF Axiom 3: Pairing (`quotient.tex`, lines 125–127). -/
theorem zf_pairing (A B : S.NSet) :
    ∃ P : S.NSet, ∀ z : S.NSet, S.Mem z P ↔ (z = A ∨ z = B) := by
  refine Quot.inductionOn A (fun a => Quot.inductionOn B (fun b => ?_))
  obtain ⟨p, hp⟩ := S.pair_row a.1 b.1
  have hWp : S.W p := by
    rw [S.W_iff_forall_mem]
    intro y hyp
    rcases (hp y).mp hyp with rfl | rfl
    · exact a.2
    · exact b.2
  refine ⟨S.mkN ⟨p, hWp⟩, fun z => Quot.inductionOn z (fun c => ?_)⟩
  rw [S.mem_mk_iff, S.mkN_eq_iff, S.mkN_eq_iff]
  constructor
  · rintro ⟨w, hwp, hcw⟩
    rcases (hp w).mp hwp with rfl | rfl
    · exact Or.inl hcw
    · exact Or.inr hcw
  · rintro (hca | hcb)
    · exact ⟨a.1, (hp a.1).mpr (Or.inl rfl), hca⟩
    · exact ⟨b.1, (hp b.1).mpr (Or.inr rfl), hcb⟩

/-- Set-theoretic successor `a ∪ {a}` exists in `N_i`. -/
theorem zf_succ (A : S.NSet) :
    ∃ SA : S.NSet, ∀ z : S.NSet, S.Mem z SA ↔ (S.Mem z A ∨ z = A) := by
  refine Quot.inductionOn A (fun a => ?_)
  obtain ⟨sa, hsa⟩ := S.adjoin_row a.1 a.1
  have hWsa : S.W sa := by
    rw [S.W_iff_forall_mem]
    intro y hy
    rcases (hsa y).mp hy with hya | rfl
    · exact (S.W_iff_forall_mem a.1).mp a.2 y hya
    · exact a.2
  refine ⟨S.mkN ⟨sa, hWsa⟩, fun z => Quot.inductionOn z (fun c => ?_)⟩
  rw [S.mem_mk_iff, S.mem_mk_iff, S.mkN_eq_iff]
  constructor
  · rintro ⟨w, hwsa, hcw⟩
    rcases (hsa w).mp hwsa with hwa | rfl
    · exact Or.inl ⟨w, hwa, hcw⟩
    · exact Or.inr hcw
  · rintro (⟨w, hwa, hcw⟩ | hca)
    · exact ⟨w, (hsa w).mpr (Or.inl hwa), hcw⟩
    · exact ⟨a.1, (hsa a.1).mpr (Or.inr rfl), hca⟩

/-- ZF Axiom 4: Union (`quotient.tex`, lines 125–127). -/
theorem zf_union (X : S.NSet) :
    ∃ U : S.NSet, ∀ z : S.NSet, S.Mem z U ↔ ∃ Y : S.NSet, S.Mem Y X ∧ S.Mem z Y := by
  refine Quot.inductionOn X (fun x => ?_)
  obtain ⟨u, hu⟩ := S.union_row x.1
  have hWu : S.W u := by
    rw [S.W_iff_forall_mem]
    intro z hzu
    obtain ⟨y, hyx, hzy⟩ := (hu z).mp hzu
    have hWy : S.W y := (S.W_iff_forall_mem x.1).mp x.2 y hyx
    exact (S.W_iff_forall_mem y).mp hWy z hzy
  refine ⟨S.mkN ⟨u, hWu⟩, fun z => Quot.inductionOn z (fun c => ?_)⟩
  rw [S.mem_mk_iff]
  constructor
  · rintro ⟨w, hwu, hcw⟩
    obtain ⟨y, hyx, hwy⟩ := (hu w).mp hwu
    have hWy : S.W y := (S.W_iff_forall_mem x.1).mp x.2 y hyx
    refine ⟨S.mkN ⟨y, hWy⟩, ?_, ?_⟩
    · exact ⟨y, hyx, S.bisim_refl y⟩
    · exact ⟨w, hwy, hcw⟩
  · rintro ⟨Y, hYX, hcY⟩
    refine Quot.inductionOn Y (fun y hYX hcY => ?_) hYX hcY
    obtain ⟨y', hy'x, hyy'⟩ := hYX
    obtain ⟨w', hw'y, hcw'⟩ := hcY
    obtain ⟨hf, _⟩ := (S.bisim_iff_ext y.1 y').mp hyy'
    obtain ⟨w, hwy', hw'w⟩ := hf w' hw'y
    exact ⟨w, (hu w).mpr ⟨y', hy'x, hwy'⟩, S.bisim_trans hcw' hw'w⟩

/-- ZF Axiom 5: Separation Scheme (`quotient.tex`, lines 127–128). -/
theorem zf_separation (A : S.NSet) (φ : S.NSet → Prop) :
    ∃ B : S.NSet, ∀ z : S.NSet, S.Mem z B ↔ (S.Mem z A ∧ φ z) := by
  refine Quot.inductionOn A (fun a => ?_)
  obtain ⟨b, hb⟩ := S.row_comp a.1
    (fun u => ∃ hWu : S.W u, φ (S.mkN ⟨u, hWu⟩))
  have hWb : S.W b := by
    rw [S.W_iff_forall_mem]
    intro u hub
    exact ((hb u).mp hub).2.1
  refine ⟨S.mkN ⟨b, hWb⟩, fun z => Quot.inductionOn z (fun c => ?_)⟩
  rw [S.mem_mk_iff, S.mem_mk_iff]
  constructor
  · rintro ⟨w, hwb, hcw⟩
    obtain ⟨hwa, hWw, hφw⟩ := (hb w).mp hwb
    have heq : Quot.mk S.WBisim c = S.mkN ⟨w, hWw⟩ := Quot.sound hcw
    rw [heq]
    exact ⟨⟨w, hwa, hcw⟩, hφw⟩
  · rintro ⟨⟨w, hwa, hcw⟩, hφc⟩
    have hWw : S.W w := (S.W_iff_forall_mem a.1).mp a.2 w hwa
    have heq : Quot.mk S.WBisim c = S.mkN ⟨w, hWw⟩ := Quot.sound hcw
    rw [heq] at hφc
    exact ⟨w, (hb w).mpr ⟨hwa, hWw, hφc⟩, hcw⟩

/-- ZF Axiom 6: Foundation / Regularity (`quotient.tex`, lines 128–132). -/
theorem zf_foundation (A : S.NSet) (hne : ∃ z : S.NSet, S.Mem z A) :
    ∃ m : S.NSet, S.Mem m A ∧ ∀ u : S.NSet, S.Mem u A → ¬ S.Mem u m := by
  let RepInA : L → Prop := fun w => ∃ hWw : S.W w, S.Mem (S.mkN ⟨w, hWw⟩) A
  have hrep_ne : ∃ w : L, RepInA w := by
    obtain ⟨z, hzA⟩ := hne
    exact Quot.inductionOn z (fun c hcA => ⟨c.1, c.2, hcA⟩) hzA
  obtain ⟨m, ⟨hWm, hmA⟩, hmin⟩ := S.W_minimal_sub RepInA (fun _ h => h.1) hrep_ne
  refine ⟨S.mkN ⟨m, hWm⟩, hmA, fun u huA hum => ?_⟩
  refine Quot.inductionOn u (fun c hcA hcm => ?_) huA hum
  obtain ⟨w, hwm, hcw⟩ := hcm
  have hWw : S.W w := (S.W_iff_forall_mem m).mp hWm w hwm
  have heq : Quot.mk S.WBisim c = S.mkN ⟨w, hWw⟩ := Quot.sound hcw
  rw [heq] at hcA
  exact hmin w hwm ⟨hWw, hcA⟩

/-- Predicate stating that `I` is an inductive set in segment `S` (`∅ ∈ I` and
    `∀ z ∈ I, z ∪ {z} ∈ I`). -/
def IsInductiveSet (I : S.NSet) : Prop :=
  (∃ E : S.NSet, (∀ u : S.NSet, ¬ S.Mem u E) ∧ S.Mem E I) ∧
  (∀ z : S.NSet, S.Mem z I →
    ∃ sz : S.NSet, (∀ u : S.NSet, S.Mem u sz ↔ (S.Mem u z ∨ u = z)) ∧ S.Mem sz I)

end LabelSegment

/-! ### Adjacent Segments `B_0 ⊂ B_1` and Next-Segment Bounding (`quotient.tex` §9.2) -/

/-- Two adjacent label segments `B_0 ⊂ B_1` linked by an `eps`-transitive inclusion `ι`,
    the universal lower-segment row `U_0 ∈ B_1` with `U_0° = B_0`, and elementary
    agreement of `W` and `Bisim` along `B_0 ≺ B_1` (`quotient.tex`, lines 19–24, 134–161). -/
structure AdjacentSegments {L0 : Type u} {L1 : Type v}
    (S0 : LabelSegment L0) (S1 : LabelSegment L1) where
  ι : L0 → L1
  eps_iff : ∀ x y : L0, S1.eps (ι x) (ι y) ↔ S0.eps x y
  seg_trans : ∀ (x : L0) (w : L1), S1.eps w (ι x) → ∃ u : L0, ι u = w
  U0 : L1
  eps_U0_iff : ∀ w : L1, S1.eps w U0 ↔ ∃ x : L0, ι x = w
  W_iff : ∀ x : L0, S1.W (ι x) ↔ S0.W x
  Bisim_iff : ∀ x y : L0, S1.Bisim (ι x) (ι y) ↔ S0.Bisim x y

namespace AdjacentSegments

variable {L0 : Type u} {L1 : Type v}
  {S0 : LabelSegment L0} {S1 : LabelSegment L1}
  (A : AdjacentSegments S0 S1)

/-- Map `W` points of `B_0` into `W` points of `B_1`. -/
def mapWPoint (a : S0.WPoint) : S1.WPoint :=
  ⟨A.ι a.1, (A.W_iff a.1).mpr a.2⟩

/-- The induced inclusion `N_0 → N_1` (`quotient.tex`, lines 112–115). -/
def embedN : S0.NSet → S1.NSet :=
  Quot.lift (fun a : S0.WPoint => S1.mkN (A.mapWPoint a)) (by
    intro a b hab
    exact (S1.mkN_eq_iff (A.mapWPoint a) (A.mapWPoint b)).mpr ((A.Bisim_iff a.1 b.1).mpr hab))

/-- `embedN : N_0 → N_1` is injective. -/
theorem embedN_inj {x y : S0.NSet} (h : A.embedN x = A.embedN y) : x = y := by
  refine Quot.inductionOn x (fun a => Quot.inductionOn y (fun b h => ?_)) h
  have h1 : S1.Bisim (A.ι a.1) (A.ι b.1) :=
    (S1.mkN_eq_iff (A.mapWPoint a) (A.mapWPoint b)).mp h
  exact (S0.mkN_eq_iff a b).mpr ((A.Bisim_iff a.1 b.1).mp h1)

/-- `embedN` preserves and reflects set membership `∈`. -/
theorem mem_embedN_iff (x y : S0.NSet) :
    S1.Mem (A.embedN x) (A.embedN y) ↔ S0.Mem x y := by
  refine Quot.inductionOn x (fun a => Quot.inductionOn y (fun b => ?_))
  change S1.Mem (S1.mkN (A.mapWPoint a)) (S1.mkN (A.mapWPoint b)) ↔ S0.Mem (S0.mkN a) (S0.mkN b)
  rw [S1.mem_mk_iff, S0.mem_mk_iff]
  constructor
  · rintro ⟨w, hwb, haw⟩
    obtain ⟨u, rfl⟩ := A.seg_trans b.1 w hwb
    exact ⟨u, (A.eps_iff u b.1).mp hwb, (A.Bisim_iff a.1 u).mp haw⟩
  · rintro ⟨u, hub, hau⟩
    exact ⟨A.ι u, (A.eps_iff u b.1).mpr hub, (A.Bisim_iff a.1 u).mpr hau⟩

/-- The image of `N_0` inside `N_1` is transitive (`quotient.tex`, lines 113–115). -/
theorem embedN_range_trans (x : S0.NSet) (z : S1.NSet)
    (hz : S1.Mem z (A.embedN x)) : ∃ u : S0.NSet, A.embedN u = z := by
  refine Quot.inductionOn x (fun a => Quot.inductionOn z (fun c hz => ?_)) hz
  obtain ⟨w, hwa, hcw⟩ := hz
  obtain ⟨u, rfl⟩ := A.seg_trans a.1 w hwa
  have hWu : S0.W u :=
    (S0.W_iff_forall_mem a.1).mp a.2 u ((A.eps_iff u a.1).mp hwa)
  refine ⟨S0.mkN ⟨u, hWu⟩, ?_⟩
  exact (S1.mkN_eq_iff (A.mapWPoint ⟨u, hWu⟩) c).mpr (S1.bisim_symm hcw)

/-- Construction of the transitive bounding set `Y_0 ∈ N_1` whose members in `N_1`
    are exactly the `embedN`-images of elements of `N_0` (`quotient.tex`, lines 134–138). -/
theorem exists_Y0 :
    ∃ Y0 : S1.NSet,
      (∀ z : S1.NSet, S1.Mem z Y0 ↔ ∃ x : S0.NSet, A.embedN x = z) ∧
      (∀ z w : S1.NSet, S1.Mem z Y0 → S1.Mem w z → S1.Mem w Y0) := by
  obtain ⟨y0, hy0⟩ := S1.row_comp A.U0 S1.W
  have hWy0 : S1.W y0 := by
    rw [S1.W_iff_forall_mem]
    intro w hwy0
    exact ((hy0 w).mp hwy0).2
  have hmem : ∀ z : S1.NSet, S1.Mem z (S1.mkN ⟨y0, hWy0⟩) ↔ ∃ x : S0.NSet, A.embedN x = z := by
    intro z
    refine Quot.inductionOn z (fun c => ?_)
    rw [S1.mem_mk_iff]
    constructor
    · rintro ⟨w, hwy0, hcw⟩
      obtain ⟨hwU0, hWw⟩ := (hy0 w).mp hwy0
      obtain ⟨u, rfl⟩ := (A.eps_U0_iff w).mp hwU0
      have hWu0 : S0.W u := (A.W_iff u).mp hWw
      refine ⟨S0.mkN ⟨u, hWu0⟩, ?_⟩
      exact (S1.mkN_eq_iff (A.mapWPoint ⟨u, hWu0⟩) c).mpr (S1.bisim_symm hcw)
    · rintro ⟨x, hxeq⟩
      refine Quot.inductionOn x (fun a haeq => ?_) hxeq
      have hbis : S1.Bisim c.1 (A.ι a.1) :=
        S1.bisim_symm ((S1.mkN_eq_iff (A.mapWPoint a) c).mp haeq)
      refine ⟨A.ι a.1, (hy0 (A.ι a.1)).mpr ⟨(A.eps_U0_iff (A.ι a.1)).mpr ⟨a.1, rfl⟩,
        (A.W_iff a.1).mpr a.2⟩, hbis⟩
  refine ⟨S1.mkN ⟨y0, hWy0⟩, hmem, ?_⟩
  intro z w hzY hwz
  obtain ⟨x, rfl⟩ := (hmem z).mp hzY
  exact (hmem w).mpr (A.embedN_range_trans x w hwz)

/-- `Y_0 ∈ N_1` is an inductive set in `N_1` (`quotient.tex`, lines 138–140). -/
theorem exists_inductive_in_S1 (A : AdjacentSegments S0 S1) : ∃ Y0 : S1.NSet, S1.IsInductiveSet Y0 := by
  obtain ⟨Y0, hY0_mem, _⟩ := exists_Y0 A
  refine ⟨Y0, ?_, ?_⟩
  · obtain ⟨E0, hE0⟩ := S0.zf_emptyset
    refine ⟨A.embedN E0, ?_, (hY0_mem (A.embedN E0)).mpr ⟨E0, rfl⟩⟩
    intro u hu
    obtain ⟨u0, rfl⟩ := A.embedN_range_trans E0 u hu
    exact hE0 u0 ((A.mem_embedN_iff u0 E0).mp hu)
  · intro z hzY0
    obtain ⟨x, rfl⟩ := (hY0_mem z).mp hzY0
    obtain ⟨sx, hsx⟩ := S0.zf_succ x
    refine ⟨A.embedN sx, ?_, (hY0_mem (A.embedN sx)).mpr ⟨sx, rfl⟩⟩
    intro u
    constructor
    · intro husx
      obtain ⟨u0, rfl⟩ := A.embedN_range_trans sx u husx
      rcases (hsx u0).mp ((A.mem_embedN_iff u0 sx).mp husx) with hux | rfl
      · exact Or.inl ((A.mem_embedN_iff u0 x).mpr hux)
      · exact Or.inr rfl
    · rintro (hux | rfl)
      · obtain ⟨u0, rfl⟩ := A.embedN_range_trans x u hux
        exact (A.mem_embedN_iff u0 sx).mpr ((hsx u0).mpr (Or.inl ((A.mem_embedN_iff u0 x).mp hux)))
      · exact (A.mem_embedN_iff x sx).mpr ((hsx x).mpr (Or.inr rfl))

/-- ZF Axiom 7: Infinity in `N_0` via reflection of the pure sentence `∃ I, IsInductiveSet I`
    from `N_1` to `N_0` (`quotient.tex`, line 140). -/
theorem zf_infinity_of_reflection (A : AdjacentSegments S0 S1)
    (hrefl : (∃ I1 : S1.NSet, S1.IsInductiveSet I1) → (∃ I0 : S0.NSet, S0.IsInductiveSet I0)) :
    ∃ I0 : S0.NSet, S0.IsInductiveSet I0 :=
  hrefl (exists_inductive_in_S1 A)

/-- Functional Replacement bounded inside `Y_0 ∈ N_1` (`quotient.tex`, lines 142–147):
    every output of a functional formula on `embedN a` already lies in `Y_0`, so Separation
    on `Y_0` constructs the exact range in `N_1`. -/
theorem replacement_bounded_in_S1
    (a : S0.NSet)
    (Φ0 : S0.NSet → S0.NSet → Prop)
    (Φ1 : S1.NSet → S1.NSet → Prop)
    (hagree : ∀ u v : S0.NSet, Φ1 (A.embedN u) (A.embedN v) ↔ Φ0 u v)
    (htotal0 : ∀ u : S0.NSet, S0.Mem u a → ∃ v : S0.NSet, Φ0 u v)
    (huniq1 : ∀ u' v₁ v₂ : S1.NSet, S1.Mem u' (A.embedN a) → Φ1 u' v₁ → Φ1 u' v₂ → v₁ = v₂) :
    ∃ B1 : S1.NSet, ∀ w : S1.NSet,
      S1.Mem w B1 ↔ ∃ u' : S1.NSet, S1.Mem u' (A.embedN a) ∧ Φ1 u' w := by
  obtain ⟨Y0, hY0_mem, _⟩ := exists_Y0 A
  obtain ⟨B1, hB1⟩ := S1.zf_separation Y0
    (fun w => ∃ u' : S1.NSet, S1.Mem u' (A.embedN a) ∧ Φ1 u' w)
  refine ⟨B1, fun w => ?_⟩
  rw [hB1]
  constructor
  · exact fun h => h.2
  · rintro ⟨u', hu'a, hΦ1⟩
    refine ⟨?_, u', hu'a, hΦ1⟩
    obtain ⟨u0, rfl⟩ := A.embedN_range_trans a u' hu'a
    have hu0a : S0.Mem u0 a := (A.mem_embedN_iff u0 a).mp hu'a
    obtain ⟨v0, hΦ0⟩ := htotal0 u0 hu0a
    have hΦ1_old : Φ1 (A.embedN u0) (A.embedN v0) := (hagree u0 v0).mpr hΦ0
    have heq : w = A.embedN v0 := huniq1 (A.embedN u0) w (A.embedN v0) hu'a hΦ1 hΦ1_old
    subst heq
    exact (hY0_mem (A.embedN v0)).mpr ⟨v0, rfl⟩

/-- ZF Axiom 8: Functional Replacement in `N_0` via elementary reflection of range-existence
    from `N_1` to `N_0` (`quotient.tex`, lines 146–147). -/
theorem zf_replacement_of_reflection
    (a : S0.NSet)
    (Φ0 : S0.NSet → S0.NSet → Prop)
    (Φ1 : S1.NSet → S1.NSet → Prop)
    (hagree : ∀ u v : S0.NSet, Φ1 (A.embedN u) (A.embedN v) ↔ Φ0 u v)
    (htotal0 : ∀ u : S0.NSet, S0.Mem u a → ∃ v : S0.NSet, Φ0 u v)
    (huniq1 : ∀ u' v₁ v₂ : S1.NSet, S1.Mem u' (A.embedN a) → Φ1 u' v₁ → Φ1 u' v₂ → v₁ = v₂)
    (hrefl :
      (∃ B1 : S1.NSet, ∀ w : S1.NSet,
        S1.Mem w B1 ↔ ∃ u' : S1.NSet, S1.Mem u' (A.embedN a) ∧ Φ1 u' w) →
      (∃ B0 : S0.NSet, ∀ v : S0.NSet,
        S0.Mem v B0 ↔ ∃ u : S0.NSet, S0.Mem u a ∧ Φ0 u v)) :
    ∃ B0 : S0.NSet, ∀ v : S0.NSet, S0.Mem v B0 ↔ ∃ u : S0.NSet, S0.Mem u a ∧ Φ0 u v :=
  hrefl (A.replacement_bounded_in_S1 a Φ0 Φ1 hagree htotal0 huniq1)

/-- Crucial Power-Set Lemma (`quotient.tex`, lines 149–159):
    Every subset `Z ⊆ embedN X` in `N_1` is already the `embedN`-image of a set `W0 ∈ N_0`,
    proved via `S0.row_comp` with exterior parameter `z ∈ B_1`! -/
theorem subset_captured_in_N0 (X : S0.NSet) (Z : S1.NSet)
    (hsub : ∀ w : S1.NSet, S1.Mem w Z → S1.Mem w (A.embedN X)) :
    ∃ W0 : S0.NSet, A.embedN W0 = Z := by
  refine Quot.inductionOn X (fun x => Quot.inductionOn Z (fun z hsub => ?_)) hsub
  obtain ⟨w0, hw0⟩ := S0.row_comp x.1
    (fun u : L0 => ∃ v : L1, S1.eps v z.1 ∧ S1.Bisim (A.ι u) v)
  have hWw0 : S0.W w0 := by
    rw [S0.W_iff_forall_mem]
    intro u huw0
    exact (S0.W_iff_forall_mem x.1).mp x.2 u ((hw0 u).mp huw0).1
  refine ⟨S0.mkN ⟨w0, hWw0⟩, ?_⟩
  apply (S1.mkN_eq_iff (A.mapWPoint ⟨w0, hWw0⟩) z).mpr
  apply (S1.bisim_iff_ext (A.ι w0) z.1).mpr
  constructor
  · intro p hp
    obtain ⟨u, rfl⟩ := A.seg_trans w0 p hp
    have huw0 : S0.eps u w0 := (A.eps_iff u w0).mp hp
    obtain ⟨_, v, hvz, hbis⟩ := (hw0 u).mp huw0
    exact ⟨v, hvz, hbis⟩
  · intro v hvz
    have hWv : S1.W v := (S1.W_iff_forall_mem z.1).mp z.2 v hvz
    have hvZ : S1.Mem (S1.mkN ⟨v, hWv⟩) (S1.mkN z) := ⟨v, hvz, S1.bisim_refl v⟩
    have hvX : S1.Mem (S1.mkN ⟨v, hWv⟩) (A.embedN (S0.mkN x)) := hsub (S1.mkN ⟨v, hWv⟩) hvZ
    obtain ⟨q, hqx, hvq⟩ := hvX
    obtain ⟨u, rfl⟩ := A.seg_trans x.1 q hqx
    have hux : S0.eps u x.1 := (A.eps_iff u x.1).mp hqx
    have huv : S1.Bisim (A.ι u) v := S1.bisim_symm hvq
    have huw0 : S0.eps u w0 := (hw0 u).mpr ⟨hux, v, hvz, huv⟩
    exact ⟨A.ι u, (A.eps_iff u w0).mpr huw0, huv⟩

/-- True Power Set of `embedN X` exists unconditionally in `N_1` by separating subsets
    of `embedN X` inside `Y_0` (`quotient.tex`, lines 158–160). -/
theorem powerset_bounded_in_S1 (X : S0.NSet) :
    ∃ P1 : S1.NSet, ∀ Z : S1.NSet,
      S1.Mem Z P1 ↔ (∀ w : S1.NSet, S1.Mem w Z → S1.Mem w (A.embedN X)) := by
  obtain ⟨Y0, hY0_mem, _⟩ := exists_Y0 A
  obtain ⟨P1, hP1⟩ := S1.zf_separation Y0
    (fun Z => ∀ w : S1.NSet, S1.Mem w Z → S1.Mem w (A.embedN X))
  refine ⟨P1, fun Z => ?_⟩
  rw [hP1]
  constructor
  · exact fun h => h.2
  · intro hsub
    exact ⟨(hY0_mem Z).mpr (A.subset_captured_in_N0 X Z hsub), hsub⟩

/-- ZF Axiom 9: Power Set in `N_0` via elementary reflection from `N_1` to `N_0`
    (`quotient.tex`, lines 159–160). -/
theorem zf_powerset_of_reflection (X : S0.NSet)
    (hrefl :
      (∃ P1 : S1.NSet, ∀ Z : S1.NSet,
        S1.Mem Z P1 ↔ (∀ w : S1.NSet, S1.Mem w Z → S1.Mem w (A.embedN X))) →
      (∃ P0 : S0.NSet, ∀ W0 : S0.NSet,
        S0.Mem W0 P0 ↔ (∀ u : S0.NSet, S0.Mem u W0 → S0.Mem u X))) :
    ∃ P0 : S0.NSet, ∀ W0 : S0.NSet,
      S0.Mem W0 P0 ↔ (∀ u : S0.NSet, S0.Mem u W0 → S0.Mem u X) :=
  hrefl (A.powerset_bounded_in_S1 X)

end AdjacentSegments

/-! ### Non-Vacuity Witness: Concrete Ackermann `Nat` LabelSegment -/

namespace AckermannSegment

/-- Bit membership `u ∈_Ack x` via `Nat.testBit`. -/
def ackEps (u x : Nat) : Prop :=
  Nat.testBit x u = true

/-- Injective pairing `2^u * (2*v + 1)` (`conventions.tex`, line 48). -/
def pairCode (u w : Nat) : Nat :=
  (2 ^ u) * (2 * w + 1)

theorem two_pow_pos (u : Nat) : 0 < 2 ^ u := by
  induction u with
  | zero => decide
  | succ u ih =>
    rw [Nat.pow_succ]
    omega

private theorem odd_ne_even (a b : Nat) : 2 * a + 1 ≠ 2 * b := by
  omega

theorem pairCode_inj {u₁ w₁ u₂ w₂ : Nat}
    (h : pairCode u₁ w₁ = pairCode u₂ w₂) : u₁ = u₂ ∧ w₁ = w₂ := by
  induction u₁ generalizing u₂ with
  | zero =>
    cases u₂ with
    | zero =>
      simp only [pairCode, Nat.pow_zero, Nat.one_mul] at h
      exact ⟨rfl, by omega⟩
    | succ u₂ =>
      simp only [pairCode, Nat.pow_zero, Nat.one_mul, Nat.pow_succ] at h
      have heq : 2 * w₁ + 1 = 2 * ((2 ^ u₂) * (2 * w₂ + 1)) := by
        calc 2 * w₁ + 1 = ((2 ^ u₂) * 2) * (2 * w₂ + 1) := h
        _ = (2 * (2 ^ u₂)) * (2 * w₂ + 1) := by rw [Nat.mul_comm (2 ^ u₂) 2]
        _ = 2 * ((2 ^ u₂) * (2 * w₂ + 1)) := by rw [Nat.mul_assoc]
      exact False.elim (odd_ne_even w₁ ((2 ^ u₂) * (2 * w₂ + 1)) heq)
  | succ u₁ ih =>
    cases u₂ with
    | zero =>
      simp only [pairCode, Nat.pow_zero, Nat.one_mul, Nat.pow_succ] at h
      have heq : 2 * w₂ + 1 = 2 * ((2 ^ u₁) * (2 * w₁ + 1)) := by
        calc 2 * w₂ + 1 = ((2 ^ u₁) * 2) * (2 * w₁ + 1) := h.symm
        _ = (2 * (2 ^ u₁)) * (2 * w₁ + 1) := by rw [Nat.mul_comm (2 ^ u₁) 2]
        _ = 2 * ((2 ^ u₁) * (2 * w₁ + 1)) := by rw [Nat.mul_assoc]
      exact False.elim (odd_ne_even w₂ ((2 ^ u₁) * (2 * w₁ + 1)) heq)
    | succ u₂ =>
      simp only [pairCode, Nat.pow_succ] at h
      have h' : (2 ^ u₁) * (2 * w₁ + 1) = (2 ^ u₂) * (2 * w₂ + 1) := by
        have h2 : 2 * ((2 ^ u₁) * (2 * w₁ + 1)) = 2 * ((2 ^ u₂) * (2 * w₂ + 1)) := by
          calc 2 * ((2 ^ u₁) * (2 * w₁ + 1))
              = (2 * (2 ^ u₁)) * (2 * w₁ + 1) := (Nat.mul_assoc 2 (2 ^ u₁) (2 * w₁ + 1)).symm
            _ = ((2 ^ u₁) * 2) * (2 * w₁ + 1) := by rw [Nat.mul_comm 2 (2 ^ u₁)]
            _ = ((2 ^ u₂) * 2) * (2 * w₂ + 1) := h
            _ = (2 * (2 ^ u₂)) * (2 * w₂ + 1) := by rw [Nat.mul_comm (2 ^ u₂) 2]
            _ = 2 * ((2 ^ u₂) * (2 * w₂ + 1)) := Nat.mul_assoc 2 (2 ^ u₂) (2 * w₂ + 1)
        omega
      obtain ⟨rfl, rfl⟩ := ih h'
      exact ⟨rfl, rfl⟩

theorem self_lt_two_pow (u : Nat) : u < 2 ^ u := by
  induction u with
  | zero => decide
  | succ u ih =>
    have hpos : 1 ≤ 2 ^ u := two_pow_pos u
    calc u + 1 < 2 ^ u + 1 := Nat.add_lt_add_right ih 1
      _ ≤ 2 ^ u + 2 ^ u := Nat.add_le_add_left hpos (2 ^ u)
      _ = (2 ^ u) * 2 := (Nat.mul_two (2 ^ u)).symm
      _ = 2 ^ (u + 1) := (Nat.pow_succ 2 u).symm

/-- If `ackEps u x`, then `u < x`. -/
theorem lt_of_ackEps {u x : Nat} (h : ackEps u x) : u < x :=
  Nat.lt_of_lt_of_le (self_lt_two_pow u) (Nat.ge_two_pow_of_testBit h)

/-- Classical packing of any predicate `P : Nat → Prop` on `[0, n)` into a single `Nat` bitmask. -/
noncomputable def packBits (n : Nat) (P : Nat → Prop) : Nat :=
  match n with
  | 0 => 0
  | k + 1 =>
    let prev := packBits k P
    have _ := Classical.propDecidable (P k)
    if P k then prev ||| (2 ^ k) else prev

theorem packBits_lt (n : Nat) (P : Nat → Prop) : packBits n P < 2 ^ n := by
  induction n with
  | zero =>
    dsimp [packBits]
    decide
  | succ k ih =>
    dsimp [packBits]
    split
    · apply Nat.or_lt_two_pow
      · rw [Nat.pow_succ]; have := two_pow_pos k; omega
      · rw [Nat.pow_succ]; have := two_pow_pos k; omega
    · rw [Nat.pow_succ]
      have := two_pow_pos k
      omega

theorem testBit_two_pow_self (k : Nat) : Nat.testBit (2 ^ k) k = true := by
  have h : 1 <<< k = 2 ^ k := by
    rw [Nat.shiftLeft_eq, Nat.one_mul]
  rw [← h]
  simp [Nat.testBit_shiftLeft]

theorem testBit_two_pow_of_ne (k m : Nat) (hne : k ≠ m) : Nat.testBit (2 ^ k) m = false := by
  have h : 1 <<< k = 2 ^ k := by
    rw [Nat.shiftLeft_eq, Nat.one_mul]
  rw [← h]
  by_cases hge : m ≥ k
  · simp [Nat.testBit_shiftLeft, hge]
    have hpos : m - k ≠ 0 := by omega
    cases hmk : m - k with
    | zero => exact False.elim (hpos hmk)
    | succ d =>
      change Nat.testBit 1 (d + 1) = false
      rw [Nat.testBit_succ]
      change Nat.testBit 0 d = false
      exact Nat.zero_testBit d
  · have hnot : ¬ (m ≥ k) := hge
    simp [Nat.testBit_shiftLeft, hnot]

theorem testBit_of_lt_two_pow {x k m : Nat} (hx : x < 2 ^ k) (hm : k ≤ m) :
    Nat.testBit x m = false := by
  apply Nat.testBit_lt_two_pow
  have hmono : 2 ^ k ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
  exact Nat.lt_of_lt_of_le hx hmono

theorem testBit_packBits (n : Nat) (P : Nat → Prop) (m : Nat) :
    (Nat.testBit (packBits n P) m = true) ↔ (m < n ∧ P m) := by
  induction n with
  | zero =>
    dsimp [packBits]
    simp
  | succ k ih =>
    dsimp [packBits]
    by_cases hmk : m = k
    · subst hmk
      have hprev_false : Nat.testBit (packBits m P) m = false :=
        testBit_of_lt_two_pow (packBits_lt m P) (Nat.le_refl m)
      split
      · next hPm =>
        rw [Nat.testBit_or, hprev_false, testBit_two_pow_self]
        exact ⟨fun _ => ⟨Nat.lt_succ_self m, hPm⟩, fun _ => rfl⟩
      · next hnPm =>
        rw [hprev_false]
        exact ⟨fun h => Bool.noConfusion h, fun ⟨_, hPm⟩ => False.elim (hnPm hPm)⟩
    · split
      · next _ =>
        rw [Nat.testBit_or, testBit_two_pow_of_ne k m (Ne.symm hmk), Bool.or_false, ih]
        exact ⟨fun ⟨hlt, hPm⟩ => ⟨Nat.lt_succ_of_lt hlt, hPm⟩,
          fun ⟨hltk, hPm⟩ => ⟨by omega, hPm⟩⟩
      · next _ =>
        rw [ih]
        exact ⟨fun ⟨hlt, hPm⟩ => ⟨Nat.lt_succ_of_lt hlt, hPm⟩,
          fun ⟨hltk, hPm⟩ => ⟨by omega, hPm⟩⟩

/-- Ternary relation `ackR Z u w` reading bit `pairCode u w` of `Z`. -/
def ackR (Z u w : Nat) : Prop :=
  Nat.testBit Z (pairCode u w) = true

theorem pairCode_lt_bound {u w s : Nat} (hu : u < s) (hw : w < s) :
    pairCode u w < (2 ^ s) * (2 * s + 1) := by
  dsimp [pairCode]
  have h1 : 2 ^ u ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) (Nat.le_of_lt hu)
  have h2 : 2 * w + 1 < 2 * s + 1 := by omega
  have hpos : 0 < 2 ^ u := two_pow_pos u
  have hmul1 : (2 ^ u) * (2 * w + 1) < (2 ^ u) * (2 * s + 1) :=
    Nat.mul_lt_mul_of_pos_left h2 hpos
  have hmul2 : (2 ^ u) * (2 * s + 1) ≤ (2 ^ s) * (2 * s + 1) :=
    Nat.mul_le_mul_right (2 * s + 1) h1
  exact Nat.lt_of_lt_of_le hmul1 hmul2

/-- Concrete non-vacuous `LabelSegment` on `Nat` (Ackermann hereditarily finite sets). -/
noncomputable def natAckSegment : LabelSegment Nat where
  eps := ackEps
  R := ackR
  inhab := 0
  row_comp := fun s P =>
    ⟨packBits s (fun u => ackEps u s ∧ P u), fun u => by
      dsimp [ackEps]
      rw [testBit_packBits]
      exact ⟨fun ⟨_, h1, h2⟩ => ⟨h1, h2⟩,
        fun ⟨h1, h2⟩ => ⟨lt_of_ackEps h1, h1, h2⟩⟩⟩
  rel_code := fun s Q =>
    let B := (2 ^ s) * (2 * s + 1)
    ⟨packBits B (fun code => ∃ u w : Nat, pairCode u w = code ∧ Q u w),
      fun u w hus hws => by
        dsimp [ackR]
        rw [testBit_packBits]
        have hlt : pairCode u w < B :=
          pairCode_lt_bound (lt_of_ackEps hus) (lt_of_ackEps hws)
        constructor
        · rintro ⟨_, u', w', heq, hQ⟩
          obtain ⟨rfl, rfl⟩ := pairCode_inj heq
          exact hQ
        · intro hQ
          exact ⟨hlt, u, w, rfl, hQ⟩⟩
  pair_row := fun a b =>
    let bound := a + b + 1
    ⟨packBits bound (fun u => u = a ∨ u = b), fun u => by
      dsimp [ackEps]
      rw [testBit_packBits]
      constructor
      · exact fun h => h.2
      · rintro (rfl | rfl)
        · exact ⟨by omega, Or.inl rfl⟩
        · exact ⟨by omega, Or.inr rfl⟩⟩
  union_row := fun x =>
    ⟨packBits x (fun z => ∃ y : Nat, ackEps y x ∧ ackEps z y), fun z => by
      dsimp [ackEps]
      rw [testBit_packBits]
      constructor
      · exact fun h => h.2
      · rintro ⟨y, hyx, hzy⟩
        have hy_lt : y < x := lt_of_ackEps hyx
        have hz_lt : z < y := lt_of_ackEps hzy
        exact ⟨Nat.lt_trans hz_lt hy_lt, y, hyx, hzy⟩⟩
  trans_cover := fun x =>
    ⟨packBits (x + 1) (fun _ => True), by
      constructor
      · dsimp [ackEps]
        rw [testBit_packBits]
        exact ⟨Nat.lt_succ_self x, trivial⟩
      · intro w hwt u huw
        dsimp [ackEps] at hwt ⊢
        rw [testBit_packBits] at hwt ⊢
        have hu_lt : u < w := lt_of_ackEps huw
        exact ⟨Nat.lt_trans hu_lt hwt.1, trivial⟩⟩

/-- Concrete verification that every `x : Nat` in `natAckSegment` is well-founded (`W x`),
    demonstrating non-vacuity of `W`, `NSet`, and the intra-segment ZF theorems. -/
theorem natAckSegment_all_W (x : Nat) : natAckSegment.W x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    rw [natAckSegment.W_iff_forall_mem]
    intro y hyx
    exact ih y (lt_of_ackEps hyx)

end AckermannSegment

end LaverMetatheoryCore
