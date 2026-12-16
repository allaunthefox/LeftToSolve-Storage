import WhiteheadSection56.FiniteGraph

/-!
# Section 5: Constructive Simultaneous `st`-Ordering (Lemmas 5.1 and 5.2)

Zero-Mathlib (`Init`-only) Lean 4 formalization of Section 5 of
Bartholdi–Ionin–Kuzminskiy–Mikhailov, *On the Whitehead asphericity conjecture*
(`arXiv:2612.22493v1`), proving Lemmas 5.1(a), 5.1(b), and Lemma 5.2 constructively.
-/

namespace WhiteheadSection56

/-- Vertices of `W \ U` having at least one `G`-neighbour in `U`. -/
def boundaryInW (N : Nat) (G : Nat → Nat → Bool) (W U : Nat → Bool) (y : Nat) : Bool :=
  W y && !(U y) && anyFin N (fun x => U x && G x y)

/-- Single-exit-vertex characterization of a pendant subset `U ⊆ W`. -/
def IsPendant (N : Nat) (G : Nat → Nat → Bool) (W U : Nat → Bool) : Prop :=
  Subset N U W ∧
  NonemptySet N U ∧
  ∃ b, ∀ x y, x < N → y < N →
    U x = true → W y = true → U y = false → G x y = true → y = b

/-- Cardinality definition of a pendant subset (`|boundary(U) ∩ (W \ U)| ≤ 1`, paper line 471). -/
def IsPendantCard (N : Nat) (G : Nat → Nat → Bool) (W U : Nat → Bool) : Prop :=
  Subset N U W ∧
  NonemptySet N U ∧
  card N (boundaryInW N G W U) ≤ 1

/-- Inclusion-minimal pendant subset of `W` (paper Lemma 5.1 hypothesis). -/
def IsMinimalPendant (N : Nat) (G : Nat → Nat → Bool) (W U : Nat → Bool) : Prop :=
  IsPendant N G W U ∧
  ∀ K : Nat → Bool, Subset N K U → IsPendant N G W K → Subset N U K

/-- Equivalence between `|boundaryInW| ≤ 1` and the single-witness `IsPendant` formulation. -/
theorem isPendantCard_iff_isPendant (N : Nat) (G : Nat → Nat → Bool) (W U : Nat → Bool) :
    IsPendantCard N G W U ↔ IsPendant N G W U := by
  constructor
  · rintro ⟨hsub, hne, hle⟩
    refine ⟨hsub, hne, ?_⟩
    cases hf : findFin N (boundaryInW N G W U) with
    | none =>
      have hnone := findFin_none hf
      refine ⟨0, ?_⟩
      intro x y hx hy hUx hWy hUy hGxy
      have hby : boundaryInW N G W U y = true := by
        unfold boundaryInW
        have hany : anyFin N (fun z => U z && G z y) = true :=
          (anyFin_iff N _).mpr ⟨x, hx, by simp [hUx, hGxy]⟩
        simp [hWy, hUy, hany]
      rw [hnone y hy] at hby
      cases hby
    | some b =>
      rcases findFin_some hf with ⟨hb, hbb⟩
      refine ⟨b, ?_⟩
      intro x y hx hy hUx hWy hUy hGxy
      have hby : boundaryInW N G W U y = true := by
        unfold boundaryInW
        have hany : anyFin N (fun z => U z && G z y) = true :=
          (anyFin_iff N _).mpr ⟨x, hx, by simp [hUx, hGxy]⟩
        simp [hWy, hUy, hany]
      by_cases hyb : y = b
      · exact hyb
      · have htwo := card_erase_two_add_two hb hy (Ne.symm hyb) hbb hby
        omega
  · rintro ⟨hsub, hne, ⟨b, hb⟩⟩
    refine ⟨hsub, hne, ?_⟩
    by_cases hbn : b < N
    · have hsubSing : Subset N (boundaryInW N G W U) (singletonSet b) := by
        intro y hy hby
        unfold boundaryInW at hby
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hby
        rcases hby with ⟨⟨hWy, hUy⟩, hany⟩
        rcases (anyFin_iff N _).mp hany with ⟨x, hx, hcond⟩
        simp only [Bool.and_eq_true] at hcond
        have hyb := hb x y hx hy hcond.1 hWy hUy hcond.2
        simp [singletonSet, hyb]
      have hle1 := card_le_of_subset hsubSing
      have hsing1 : card N (singletonSet b) = 1 := by
        have h0 := card_erase_add_one (S := singletonSet b) hbn (by simp [singletonSet])
        have he : card N (eraseSet b (singletonSet b)) = 0 := by
          rw [card_congr (B := fun _ => false)]
          · exact card_empty N
          · intro x _
            by_cases hxb : x = b <;> simp [eraseSet, singletonSet, hxb]
        omega
      omega
    · have hempty : SetEq N (boundaryInW N G W U) (fun _ => false) := by
        intro y hy
        by_cases hby : boundaryInW N G W U y = true
        · unfold boundaryInW at hby
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hby
          rcases hby with ⟨⟨hWy, hUy⟩, hany⟩
          rcases (anyFin_iff N _).mp hany with ⟨x, hx, hcond⟩
          simp only [Bool.and_eq_true] at hcond
          have hyb := hb x y hx hy hcond.1 hWy hUy hcond.2
          rw [hyb] at hy
          exact False.elim (hbn hy)
        · exact Bool.eq_false_iff.mpr hby
      rw [card_congr hempty, card_empty]
      omega

/-- Core shrinking step: if `U` is pendant in a connected set `W` and erasing `u ∈ U`
disconnects `W \ {u}`, then we constructively extract a strictly smaller pendant subset
`K ⊂ U` missing `u`. -/
theorem shrink_pendant_of_disconnect {N u : Nat} {G : Nat → Nat → Bool} {W U : Nat → Bool}
    (hsym : SymmGraph N G) (hconn : Connected N G W)
    (hp : IsPendant N G W U) (hu : u < N) (hUu : U u = true)
    (hbad : isConnectedBool N G (eraseSet u W) = false) :
    ∃ K : Nat → Bool, Subset N K U ∧ K u = false ∧ IsPendant N G W K := by
  rcases hp with ⟨hUW, _, ⟨b, hb⟩⟩
  rcases exists_clopen_avoiding_of_not_connected hsym hbad b with
    ⟨C, hCsub, hCne, hCb, hCclosed⟩
  have hCW : Subset N C W := by
    intro x hx hCx
    have her := hCsub x hx hCx
    exact ((eraseSet_apply u W x).mp her).2
  have hCu : C u = false := by
    by_cases hCu' : C u = true
    · have her := hCsub u hu hCu'
      exact False.elim (((eraseSet_apply u W u).mp her).1 rfl)
    · exact Bool.eq_false_iff.mpr hCu'
  let K := interSet C U
  have hKU : Subset N K U := by
    intro x _ hKx
    simp only [K, interSet, Bool.and_eq_true] at hKx
    exact hKx.2
  have hKu : K u = false := by
    simp [K, interSet, hCu]
  have hKne : NonemptySet N K := by
    by_cases hKneBool : anyFin N K = true
    · exact (anyFin_iff N K).mp hKneBool
    · have hKempty := (anyFin_eq_false_iff N K).mp (Bool.eq_false_iff.mpr hKneBool)
      rcases hCne with ⟨c0, hc0, hCc0⟩
      have hWCne : NonemptySet N (interSet W C) :=
        ⟨c0, hc0, by simp [interSet, hCW c0 hc0 hCc0, hCc0]⟩
      have hWsubC : Subset N W C := by
        apply hconn C hWCne
        intro x y hx hy _ hCx hWy hGxy
        by_cases hyu : y = u
        · rw [hyu] at hGxy
          have hUxFalse : U x = false := by
            by_cases hUx : U x = true
            · have hKx : K x = true := by simp [K, interSet, hCx, hUx]
              rw [hKempty x hx] at hKx
              cases hKx
            · exact Bool.eq_false_iff.mpr hUx
          have hGux : G u x = true := by
            rw [hsym u x hu hx]
            exact hGxy
          have hxb : x = b := hb u x hu hx hUu (hCW x hx hCx) hUxFalse hGux
          have hCbFalse : C b = false := hCb (hxb ▸ hx)
          rw [hxb] at hCx
          rw [hCbFalse] at hCx
          cases hCx
        · apply hCclosed x y hx hy hCx
          simp [eraseSet, hyu, hWy]
          exact hGxy
      have hWu : W u = true := hUW u hu hUu
      have hCuTrue := hWsubC u hu hWu
      rw [hCu] at hCuTrue
      cases hCuTrue
  have hKpend : IsPendant N G W K := by
    refine ⟨fun x hx hKx => hUW x hx (hKU x hx hKx), hKne, ⟨u, ?_⟩⟩
    intro x y hx hy hKx hWy hKy hGxy
    simp only [K, interSet, Bool.and_eq_true] at hKx
    by_cases hyu : y = u
    · exact hyu
    · have hCy : C y = true :=
        hCclosed x y hx hy hKx.1 (by simp [eraseSet, hyu, hWy]) hGxy
      by_cases hUy : U y = true
      · have hKyTrue : K y = true := by simp [K, interSet, hCy, hUy]
        rw [hKy] at hKyTrue
        cases hKyTrue
      · have hUyFalse := Bool.eq_false_iff.mpr hUy
        have hyb := hb x y hx hy hKx.2 hWy hUyFalse hGxy
        have hCbFalse := hCb (hyb ▸ hy)
        rw [hyb] at hCy
        rw [hCbFalse] at hCy
        cases hCy
  exact ⟨K, hKU, hKu, hKpend⟩

/-- **Lemma 5.1(a)** (`arXiv:2612.22493v1`, lines 475–476):
If `U` is an inclusion-minimal pendant subset of a connected set `W`, then for every `u ∈ U`,
the remaining vertices `W \ {u}` are connected. -/
theorem lemma_5_1_a {N : Nat} {G : Nat → Nat → Bool} {W U : Nat → Bool}
    (hsym : SymmGraph N G) (hconn : Connected N G W)
    (hmin : IsMinimalPendant N G W U) :
    ∀ u, u < N → U u = true → Connected N G (eraseSet u W) := by
  intro u hu hUu
  rw [← isConnectedBool_iff N G (eraseSet u W) hsym]
  by_cases hok : isConnectedBool N G (eraseSet u W) = true
  · exact hok
  · have hbad := Bool.eq_false_iff.mpr hok
    rcases shrink_pendant_of_disconnect hsym hconn hmin.1 hu hUu hbad with
      ⟨K, hKU, hKu, hKpend⟩
    have hUK := hmin.2 K hKU hKpend
    have hKuTrue := hUK u hu hUu
    rw [hKu] at hKuTrue
    cases hKuTrue

/-- Constructive descent producing a pendant subset `U ⊆ S` whose every vertex `u ∈ U`
leaves `W \ {u}` connected. -/
theorem exists_safe_pendant {N : Nat} {G : Nat → Nat → Bool} {W S : Nat → Bool}
    (hsym : SymmGraph N G) (hconn : Connected N G W)
    (hSW : Subset N S W) (hp : IsPendant N G W S) :
    ∃ U : Nat → Bool,
      Subset N U S ∧
      IsPendant N G W U ∧
      (∀ u, u < N → U u = true → Connected N G (eraseSet u W)) := by
  have hrec : ∀ budget (A : Nat → Bool),
      card N A ≤ budget → Subset N A S → IsPendant N G W A →
      ∃ U : Nat → Bool,
        Subset N U S ∧
        IsPendant N G W U ∧
        (∀ u, u < N → U u = true → Connected N G (eraseSet u W)) := by
    intro budget
    induction budget with
    | zero =>
      intro A hle _ hAp
      have hpos := card_pos_of_nonempty hAp.2.1
      omega
    | succ m ih =>
      intro A hle hAS hAp
      by_cases hallOk : allFin N (fun u => !(A u) || isConnectedBool N G (eraseSet u W)) = true
      · refine ⟨A, hAS, hAp, ?_⟩
        intro u hu hAu
        have huOk := (allFin_iff N _).mp hallOk u hu
        simp [hAu] at huOk
        exact (isConnectedBool_iff N G (eraseSet u W) hsym).mp huOk
      · have hexBad : ∃ u, u < N ∧ A u = true ∧ isConnectedBool N G (eraseSet u W) = false := by
          have hany : anyFin N (fun u => A u && !(isConnectedBool N G (eraseSet u W))) = true := by
            by_cases ha : anyFin N (fun u => A u && !(isConnectedBool N G (eraseSet u W))) = true
            · exact ha
            · have haf := (anyFin_eq_false_iff N _).mp (Bool.eq_false_iff.mpr ha)
              apply False.elim (hallOk ((allFin_iff N _).mpr _))
              intro u hu
              have hu0 := haf u hu
              cases hAu : A u <;> cases hCu : isConnectedBool N G (eraseSet u W) <;> simp_all
          rcases (anyFin_iff N _).mp hany with ⟨u, hu, hcond⟩
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
          exact ⟨u, hu, hcond.1, hcond.2⟩
        rcases hexBad with ⟨u, hu, hAu, hbad⟩
        rcases shrink_pendant_of_disconnect hsym hconn hAp hu hAu hbad with
          ⟨K, hKA, hKu, hKpend⟩
        have hlt := card_lt_of_subset_strict hKA hu hAu hKu
        exact ih K (by omega) (fun x hx hKx => hAS x hx (hKA x hx hKx)) hKpend
  exact hrec (card N S) S (Nat.le_refl _) (fun _ _ hx => hx) ⟨hSW, hp.2.1, hp.2.2⟩

/-- **Lemma 5.1(b)** (`arXiv:2612.22493v1`, line 477):
In a connected graph `D` without cut vertex, for any proper subset `W ⊂ D` and any pendant
subset `U ⊆ W`, some vertex of `U` has a `G`-neighbour in `D \ W`. -/
theorem lemma_5_1_b {N : Nat} {G : Nat → Nat → Bool} {D W U : Nat → Bool}
    (hDconn : Connected N G D)
    (hNoCut : ∀ b, b < N → D b = true → Connected N G (eraseSet b D))
    (hWD : Subset N W D)
    (hProper : ∃ z, z < N ∧ D z = true ∧ W z = false)
    (hp : IsPendant N G W U) :
    ∃ u z, u < N ∧ z < N ∧ U u = true ∧ D z = true ∧ W z = false ∧ G u z = true := by
  by_cases hex : anyFin N (fun u => U u && anyFin N (fun z => D z && !(W z) && G u z)) = true
  · rcases (anyFin_iff N _).mp hex with ⟨u, hu, hcond⟩
    simp only [Bool.and_eq_true] at hcond
    rcases (anyFin_iff N _).mp hcond.2 with ⟨z, hz, hzcond⟩
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hzcond
    exact ⟨u, z, hu, hz, hcond.1, hzcond.1.1, hzcond.1.2, hzcond.2⟩
  · have hnoOut := (anyFin_eq_false_iff N _).mp (Bool.eq_false_iff.mpr hex)
    have hnoEdge : ∀ u z, u < N → z < N → U u = true → D z = true → W z = false → G u z = false := by
      intro u z hu hz hUu hDz hWz
      have hu0 := hnoOut u hu
      simp [hUu] at hu0
      have hz0 := (anyFin_eq_false_iff N _).mp hu0 z hz
      simp [hDz, hWz] at hz0
      exact hz0
    rcases hp with ⟨hUW, hUne, ⟨b, hb⟩⟩
    rcases hProper with ⟨z0, hz0, hDz0, hWz0⟩
    have hUD : Subset N U D := fun x hx hUx => hWD x hx (hUW x hx hUx)
    by_cases hbIn : b < N ∧ D b = true ∧ W b = true ∧ U b = false
    · rcases hbIn with ⟨hbN, hDb, hWb, hUb⟩
      have hDelConn := hNoCut b hbN hDb
      rcases hUne with ⟨u0, hu0, hUu0⟩
      have hu0NeB : u0 ≠ b := by
        intro heq
        rw [heq] at hUu0
        rw [hUb] at hUu0
        cases hUu0
      have hDelNe : NonemptySet N (interSet (eraseSet b D) U) :=
        ⟨u0, hu0, by simp [interSet, eraseSet, hu0NeB, hUD u0 hu0 hUu0, hUu0]⟩
      have hDelSubU : Subset N (eraseSet b D) U := by
        apply hDelConn U hDelNe
        intro x y hx hy _ hUx hT'y hGxy
        rcases (eraseSet_apply b D y).mp hT'y with ⟨hyNeB, hDy⟩
        by_cases hWy : W y = true
        · by_cases hUy : U y = true
          · exact hUy
          · have hUyF := Bool.eq_false_iff.mpr hUy
            have hyb := hb x y hx hy hUx hWy hUyF hGxy
            exact False.elim (hyNeB hyb)
        · have hWyF := Bool.eq_false_iff.mpr hWy
          have hGf := hnoEdge x y hx hy hUx hDy hWyF
          rw [hGf] at hGxy
          cases hGxy
      have hz0NeB : z0 ≠ b := by
        intro heq
        rw [heq] at hWz0
        rw [hWb] at hWz0
        cases hWz0
      have hUz0 : U z0 = true := hDelSubU z0 hz0 (by simp [eraseSet, hz0NeB, hDz0])
      have hWz0True := hUW z0 hz0 hUz0
      rw [hWz0] at hWz0True
      cases hWz0True
    · rcases hUne with ⟨u0, hu0, hUu0⟩
      have hDNe : NonemptySet N (interSet D U) :=
        ⟨u0, hu0, by simp [interSet, hUD u0 hu0 hUu0, hUu0]⟩
      have hDSubU : Subset N D U := by
        apply hDconn U hDNe
        intro x y hx hy _ hUx hDy hGxy
        by_cases hWy : W y = true
        · by_cases hUy : U y = true
          · exact hUy
          · have hUyF := Bool.eq_false_iff.mpr hUy
            have hyb := hb x y hx hy hUx hWy hUyF hGxy
            rw [← hyb] at hbIn
            exact False.elim (hbIn ⟨hy, hDy, hWy, hUyF⟩)
        · have hWyF := Bool.eq_false_iff.mpr hWy
          have hGf := hnoEdge x y hx hy hUx hDy hWyF
          rw [hGf] at hGxy
          cases hGxy
      have hUz0 := hDSubU z0 hz0 hDz0
      have hWz0True := hUW z0 hz0 hUz0
      rw [hWz0] at hWz0True
      cases hWz0True

/-! ## Nested Cut-Vertex-Free Chains and Simultaneous `st`-Ordering (Lemma 5.2) -/

/-- A nested chain `Γ 0 ⊇ Γ 1 ⊇ ⋯ ⊇ Γ (L - 1)` of symmetric finite graphs on `{0, ..., N - 1}`
none of whose connected components has a cut vertex (paper Lemma 5.2 hypothesis). -/
structure NestedCutFreeChain (N L : Nat) (Γ : Nat → Nat → Nat → Bool) : Prop where
  /-- Every level graph `Γ d` (`d < L`) is symmetric. -/
  symm : ∀ d, d < L → SymmGraph N (Γ d)
  /-- Each `Γ (d + 1)` is a subgraph of `Γ d`. -/
  nested : ∀ d, d + 1 < L → ∀ x y, x < N → y < N → Γ (d + 1) x y = true → Γ d x y = true
  /-- Removing any vertex `b` from any connected component of `Γ d` leaves a connected set. -/
  noCut : ∀ d, d < L → ∀ c b, c < N → b < N →
    Connected N (Γ d) (eraseSet b (compOf N (Γ d) c))

/-- Transitive edge monotonicity across multi-step level indices `d ≤ e < L`. -/
theorem NestedCutFreeChain.mono {N L : Nat} {Γ : Nat → Nat → Nat → Bool}
    (H : NestedCutFreeChain N L Γ) {d e : Nat} (hde : d ≤ e) (he : e < L) :
    ∀ x y, x < N → y < N → Γ e x y = true → Γ d x y = true := by
  induction e with
  | zero =>
    have hd0 : d = 0 := by omega
    rw [hd0]
    intro _ _ _ _ h
    exact h
  | succ m ih =>
    by_cases hdm : d ≤ m
    · intro x y hx hy hGe
      exact ih hdm (by omega) x y hx hy (H.nested m he x y hx hy hGe)
    · have hdeq : d = m + 1 := by omega
      rw [hdeq]
      intro _ _ _ _ h
      exact h

/-- Transitive component inclusion `compOf (Γ e) c ⊆ compOf (Γ d) c` for `d ≤ e < L`. -/
theorem NestedCutFreeChain.comp_subset {N L : Nat} {Γ : Nat → Nat → Nat → Bool}
    (H : NestedCutFreeChain N L Γ) {d e c : Nat}
    (hde : d ≤ e) (he : e < L) (hc : c < N) :
    Subset N (compOf N (Γ e) c) (compOf N (Γ d) c) :=
  compOf_mono hc (H.mono hde he)

/-- White-connectedness invariant across all blocks (`compOf (Γ d) c ∩ R`) at every level. -/
def WhiteInvariant (N L : Nat) (Γ : Nat → Nat → Nat → Bool) (R : Nat → Bool) : Prop :=
  ∀ d c, d < L → c < N → Connected N (Γ d) (interSet (compOf N (Γ d) c) R)

/-- Properties (i) and (ii) required of the next white vertex `u` colored black in Lemma 5.2
(paper lines 522–526) on a block `D = compOf N (Γ d) c`. -/
def ValidWhiteChoiceAt (N : Nat) (G : Nat → Nat → Bool) (D R : Nat → Bool) (u : Nat) : Prop :=
  Connected N G (eraseSet u (interSet D R)) ∧
  ((∃ b, b < N ∧ D b = true ∧ R b = false) →
    ∃ z, z < N ∧ D z = true ∧ R z = false ∧ G u z = true)

/-- Transport `Connected` across extensionally equal vertex predicates on `{0, ..., N - 1}`. -/
theorem connected_congr_set {N : Nat} {G : Nat → Nat → Bool} {S T : Nat → Bool}
    (hST : SetEq N S T) (hconn : Connected N G S) : Connected N G T := by
  intro A hne hclosed z hz hTz
  rcases hne with ⟨a, ha, hTA⟩
  simp only [interSet, Bool.and_eq_true] at hTA
  have hSA : NonemptySet N (interSet S A) :=
    ⟨a, ha, by simp [interSet, hST a ha, hTA.1, hTA.2]⟩
  apply hconn A hSA _ z hz
  · rw [hST z hz]
    exact hTz
  · intro x y hx hy hSx hAx hSy hGxy
    rw [hST x hx] at hSx
    rw [hST y hy] at hSy
    exact hclosed x y hx hy hSx hAx hSy hGxy

/-- Unvisited blocks (`D ⊆ R`, i.e., no black vertex yet) automatically satisfy
`ValidWhiteChoiceAt` for every vertex `u` because `D` has no cut vertex. -/
theorem fresh_block_valid {N L d c u : Nat} {Γ : Nat → Nat → Nat → Bool} {R : Nat → Bool}
    (H : NestedCutFreeChain N L Γ) (hd : d < L) (hc : c < N) (hu : u < N)
    (hFresh : Subset N (compOf N (Γ d) c) R) :
    ValidWhiteChoiceAt N (Γ d) (compOf N (Γ d) c) R u := by
  refine ⟨?_, ?_⟩
  · have hEq : SetEq N (eraseSet u (compOf N (Γ d) c))
        (eraseSet u (interSet (compOf N (Γ d) c) R)) := by
      intro x hx
      by_cases hxu : x = u
      · rw [hxu]; simp [eraseSet]
      · by_cases hCx : compOf N (Γ d) c x = true
        · have hRx := hFresh x hx hCx
          simp [eraseSet, interSet, hCx, hRx]
        · have hCxf := Bool.eq_false_iff.mpr hCx
          simp [eraseSet, interSet, hCxf]
    exact connected_congr_set hEq (H.noCut d hd c u hc hu)
  · rintro ⟨b, hb, hCb, hRb⟩
    have hRbTrue := hFresh b hb hCb
    rw [hRb] at hRbTrue
    cases hRbTrue

/-- Level-recursive vertex selection inside an already-visited block `D_d = compOf N (Γ d) c`
(formalizing lines 533–558 of `arXiv:2612.22493v1`). -/
theorem select_in_visited_level {N L : Nat} {Γ : Nat → Nat → Nat → Bool} {R : Nat → Bool}
    (H : NestedCutFreeChain N L Γ) (hInv : WhiteInvariant N L Γ R) :
    ∀ rem d c (S : Nat → Bool),
      d < L → L - d ≤ rem → c < N →
      (∃ blk, blk < N ∧ compOf N (Γ d) c blk = true ∧ R blk = false) →
      Subset N S (interSet (compOf N (Γ d) c) R) →
      IsPendant N (Γ d) (interSet (compOf N (Γ d) c) R) S →
      ∃ u, u < N ∧ S u = true ∧
        ∀ e q, d ≤ e → e < L → q < N → compOf N (Γ e) q u = true →
          ValidWhiteChoiceAt N (Γ e) (compOf N (Γ e) q) R u := by
  intro rem
  induction rem with
  | zero =>
    intro d _ _ hd hrem
    omega
  | succ m ih =>
    intro d c S hd hrem hc hVisited hSsub hSpend
    let Dd := compOf N (Γ d) c
    let Wd := interSet Dd R
    have hWdConn : Connected N (Γ d) Wd := hInv d c hd hc
    rcases exists_safe_pendant (H.symm d hd) hWdConn hSsub hSpend with
      ⟨U, hUS, hUpend, hUsafe⟩
    have hUWd : Subset N U Wd := fun x hx hUx => hSsub x hx (hUS x hx hUx)
    by_cases hNext : d + 1 < L ∧
        anyFin N (fun x => U x && anyFin N (fun blk => compOf N (Γ (d + 1)) x blk && !(R blk))) = true
    · rcases hNext with ⟨hd1, hanyChild⟩
      rcases (anyFin_iff N _).mp hanyChild with ⟨x0, hx0, hxCond⟩
      simp only [Bool.and_eq_true] at hxCond
      rcases hxCond with ⟨hUx0, hanyBlk⟩
      rcases (anyFin_iff N _).mp hanyBlk with ⟨blk1, hblk1, hblkCond⟩
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hblkCond
      let Dnext := compOf N (Γ (d + 1)) x0
      let Wnext := interSet Dnext R
      have hx0Dd : Dd x0 = true := by
        have hw := hUWd x0 hx0 hUx0
        simp only [Wd, interSet, Bool.and_eq_true] at hw
        exact hw.1
      have hx0R : R x0 = true := by
        have hw := hUWd x0 hx0 hUx0
        simp only [Wd, interSet, Bool.and_eq_true] at hw
        exact hw.2
      have hDnextSubDd : Subset N Dnext Dd := by
        have hSub1 := H.comp_subset (Nat.le_succ d) hd1 hx0
        have hEq := compOf_eq_of_overlap (H.symm d hd) hx0 hc hx0
          (compOf_self (Γ d) hx0) hx0Dd
        intro z hz hDz
        change compOf N (Γ d) c z = true
        rw [← hEq z hz]
        exact hSub1 z hz hDz
      let Snext := interSet U Wnext
      have hSnextSub : Subset N Snext Wnext := by
        intro z _ hz
        simp only [Snext, interSet, Bool.and_eq_true] at hz
        exact hz.2
      have hSnextNe : NonemptySet N Snext :=
        ⟨x0, hx0, by simp [Snext, Wnext, Dnext, interSet, hUx0, compOf_self (Γ (d + 1)) hx0, hx0R]⟩
      have hSnextPend : IsPendant N (Γ (d + 1)) Wnext Snext := by
        rcases hUpend with ⟨_, _, ⟨b, hb⟩⟩
        refine ⟨hSnextSub, hSnextNe, ⟨b, ?_⟩⟩
        intro x y hx hy hSx hWy hSy hG1xy
        simp only [Snext, Wnext, interSet, Bool.and_eq_true] at hSx hWy
        have hUy : U y = false := by
          by_cases hUy' : U y = true
          · have hSyTrue : Snext y = true := by
              simp [Snext, Wnext, interSet, hUy', hWy.1, hWy.2]
            rw [hSy] at hSyTrue
            cases hSyTrue
          · exact Bool.eq_false_iff.mpr hUy'
        have hWdy : Wd y = true := by
          simp [Wd, interSet, hDnextSubDd y hy hWy.1, hWy.2]
        have hGdxy : Γ d x y = true := H.nested d hd1 x y hx hy hG1xy
        exact hb x y hx hy hSx.1 hWdy hUy hGdxy
      rcases ih (d + 1) x0 Snext hd1 (by omega) hx0 ⟨blk1, hblk1, hblkCond.1, hblkCond.2⟩
          hSnextSub hSnextPend with ⟨u, hu, hSnextU, hDeep⟩
      simp only [Snext, Wnext, interSet, Bool.and_eq_true] at hSnextU
      rcases hSnextU with ⟨hUu, hDnextU, _⟩
      refine ⟨u, hu, hUS u hu hUu, ?_⟩
      intro e q hde he hq hCeu
      by_cases hed : e = d
      · rw [hed] at hCeu ⊢
        have huDd : Dd u = true := hDnextSubDd u hu hDnextU
        have hEqComp := compOf_eq_of_overlap (H.symm d hd) hq hc hu hCeu huDd
        have hStep1 := hDeep (d + 1) x0 (Nat.le_refl _) hd1 hx0 hDnextU
        rcases hStep1.2 ⟨blk1, hblk1, hblkCond.1, hblkCond.2⟩ with ⟨z, hz, hDz, hRz, hG1uz⟩
        refine ⟨?_, ?_⟩
        · have hEqErase : SetEq N (eraseSet u Wd) (eraseSet u (interSet (compOf N (Γ d) q) R)) := by
            intro w hw
            simp [Wd, Dd, eraseSet, interSet, hEqComp w hw]
          exact connected_congr_set hEqErase (hUsafe u hu hUu)
        · intro _
          refine ⟨z, hz, ?_, hRz, H.nested d hd1 u z hu hz hG1uz⟩
          rw [hEqComp z hz]
          exact hDnextSubDd z hz hDz
      · have hd1le : d + 1 ≤ e := by omega
        exact hDeep e q hd1le he hq hCeu
    · have hDdConn : Connected N (Γ d) Dd := compOf_connected (H.symm d hd) hc
      have hDdNoCut : ∀ b, b < N → Dd b = true → Connected N (Γ d) (eraseSet b Dd) :=
        fun b hb _ => H.noCut d hd c b hc hb
      have hWdSubDd : Subset N Wd Dd := by
        intro x _ hx
        simp only [Wd, interSet, Bool.and_eq_true] at hx
        exact hx.1
      have hProper : ∃ z, z < N ∧ Dd z = true ∧ Wd z = false := by
        rcases hVisited with ⟨blk, hblk, hDblk, hRblk⟩
        exact ⟨blk, hblk, hDblk, by simp [Wd, interSet, hRblk]⟩
      rcases lemma_5_1_b hDdConn hDdNoCut hWdSubDd hProper hUpend with
        ⟨u, z, hu, hz, hUu, hDdz, hWdz, hGduz⟩
      have hRz : R z = false := by
        by_cases hRz' : R z = true
        · have hWdzTrue : Wd z = true := by simp [Wd, interSet, hDdz, hRz']
          rw [hWdz] at hWdzTrue
          cases hWdzTrue
        · exact Bool.eq_false_iff.mpr hRz'
      refine ⟨u, hu, hUS u hu hUu, ?_⟩
      intro e q hde he hq hCeu
      by_cases hed : e = d
      · rw [hed] at hCeu ⊢
        have huDd : Dd u = true := by
          have hw := hUWd u hu hUu
          simp only [Wd, interSet, Bool.and_eq_true] at hw
          exact hw.1
        have hEqComp := compOf_eq_of_overlap (H.symm d hd) hq hc hu hCeu huDd
        refine ⟨?_, ?_⟩
        · have hEqErase : SetEq N (eraseSet u Wd) (eraseSet u (interSet (compOf N (Γ d) q) R)) := by
            intro w hw
            simp [Wd, Dd, eraseSet, interSet, hEqComp w hw]
          exact connected_congr_set hEqErase (hUsafe u hu hUu)
        · intro _
          refine ⟨z, hz, ?_, hRz, hGduz⟩
          rw [hEqComp z hz]
          exact hDdz
      · have hd1lt : d + 1 < L := by omega
        have hd1le : d + 1 ≤ e := by omega
        have hSubNext : Subset N (compOf N (Γ e) q) (compOf N (Γ (d + 1)) u) := by
          have hEqE := compOf_eq_of_overlap (H.symm e he) hq hu hu hCeu (compOf_self (Γ e) hu)
          have hMono := H.comp_subset hd1le he hu
          intro w hw hCew
          rw [hEqE w hw] at hCew
          exact hMono w hw hCew
        have hFreshE : Subset N (compOf N (Γ e) q) R := by
          intro w hw hCew
          by_cases hRw : R w = true
          · exact hRw
          · have hRwF := Bool.eq_false_iff.mpr hRw
            have hC1w := hSubNext w hw hCew
            have hanyBlk : anyFin N (fun blk => compOf N (Γ (d + 1)) u blk && !(R blk)) = true :=
              (anyFin_iff N _).mpr ⟨w, hw, by simp [hC1w, hRwF]⟩
            have hanyChild : anyFin N (fun x => U x &&
                anyFin N (fun blk => compOf N (Γ (d + 1)) x blk && !(R blk))) = true :=
              (anyFin_iff N _).mpr ⟨u, hu, by simp [hUu, hanyBlk]⟩
            exact False.elim (hNext ⟨hd1lt, hanyChild⟩)
        exact fresh_block_valid H he hq hu hFreshE

/-- Top-level step selecting the next white vertex `u ∈ R` across all levels `0 ≤ d < L`. -/
theorem select_next_white {N L : Nat} {Γ : Nat → Nat → Nat → Bool} {R : Nat → Bool}
    (H : NestedCutFreeChain N L Γ) (hInv : WhiteInvariant N L Γ R)
    (hne : NonemptySet N R) :
    ∃ u, u < N ∧ R u = true ∧
      ∀ d c, d < L → c < N → compOf N (Γ d) c u = true →
        ValidWhiteChoiceAt N (Γ d) (compOf N (Γ d) c) R u := by
  rcases hne with ⟨u0, hu0, hRu0⟩
  by_cases hL0 : L = 0
  · refine ⟨u0, hu0, hRu0, ?_⟩
    intro d _ hd
    omega
  · have h0lt : 0 < L := by omega
    let D0 := compOf N (Γ 0) u0
    by_cases hVis0 : anyFin N (fun blk => D0 blk && !(R blk)) = true
    · rcases (anyFin_iff N _).mp hVis0 with ⟨blk0, hblk0, hbCond⟩
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hbCond
      let W0 := interSet D0 R
      have hW0Pend : IsPendant N (Γ 0) W0 W0 := by
        refine ⟨fun _ _ hx => hx, ⟨u0, hu0, by simp [W0, D0, interSet, compOf_self (Γ 0) hu0, hRu0]⟩, ⟨0, ?_⟩⟩
        intro _ y _ _ _ hWy hWyFalse _
        rw [hWy] at hWyFalse
        cases hWyFalse
      rcases select_in_visited_level H hInv L 0 u0 W0 h0lt (by omega) hu0
          ⟨blk0, hblk0, hbCond.1, hbCond.2⟩ (fun _ _ hx => hx) hW0Pend with
        ⟨u, hu, hW0u, hAll⟩
      simp only [W0, interSet, Bool.and_eq_true] at hW0u
      exact ⟨u, hu, hW0u.2, fun d c hd hc hCu => hAll d c (Nat.zero_le d) hd hc hCu⟩
    · have hNoBlk := (anyFin_eq_false_iff N _).mp (Bool.eq_false_iff.mpr hVis0)
      have hFresh0 : Subset N D0 R := by
        intro w hw hD0w
        have hw0 := hNoBlk w hw
        cases hRw : R w <;> simp_all
      refine ⟨u0, hu0, hRu0, ?_⟩
      intro d c hd hc hCdu0
      have hEq := compOf_eq_of_overlap (H.symm d hd) hc hu0 hu0 hCdu0 (compOf_self (Γ d) hu0)
      have hSub0 := H.comp_subset (Nat.zero_le d) hd hu0
      have hFreshD : Subset N (compOf N (Γ d) c) R := by
        intro w hw hCdw
        rw [hEq w hw] at hCdw
        exact hFresh0 w hw (hSub0 w hw hCdw)
      exact fresh_block_valid H hd hc hu0 hFreshD

/-- Prepend vertex `u` as rank `0` and shift remaining ranks by `+ 1`. -/
def prependRank (u : Nat) (f : Nat → Nat) (x : Nat) : Nat :=
  if x == u then 0 else f x + 1

/-- Partial `st`-ordering validity on the remaining white set `R` (black vertices `< R`). -/
def PartialStValid (N L : Nat) (Γ : Nat → Nat → Nat → Bool)
    (R : Nat → Bool) (f : Nat → Nat) : Prop :=
  ∀ d c i, d < L → c < N → i < N →
    compOf N (Γ d) c i = true → R i = true →
    ((∃ j, j < N ∧ compOf N (Γ d) c j = true ∧ (R j = false ∨ f j < f i)) →
      ∃ j, j < N ∧ compOf N (Γ d) c j = true ∧ Γ d i j = true ∧ (R j = false ∨ f j < f i)) ∧
    ((∃ k, k < N ∧ compOf N (Γ d) c k = true ∧ R k = true ∧ f i < f k) →
      ∃ k, k < N ∧ compOf N (Γ d) c k = true ∧ Γ d i k = true ∧ R k = true ∧ f i < f k)

/-- Preservation of the block white-connectedness invariant when `u` is colored black. -/
theorem whiteInvariant_erase {N L u : Nat} {Γ : Nat → Nat → Nat → Bool} {R : Nat → Bool}
    (hInv : WhiteInvariant N L Γ R)
    (hChoice : ∀ d c, d < L → c < N → compOf N (Γ d) c u = true →
      ValidWhiteChoiceAt N (Γ d) (compOf N (Γ d) c) R u) :
    WhiteInvariant N L Γ (eraseSet u R) := by
  intro d c hd hc
  have hEq : SetEq N (eraseSet u (interSet (compOf N (Γ d) c) R))
      (interSet (compOf N (Γ d) c) (eraseSet u R)) := by
    intro x _
    simp only [eraseSet, interSet]
    cases compOf N (Γ d) c x <;> cases R x <;> cases (x == u) <;> rfl
  by_cases hCu : compOf N (Γ d) c u = true
  · exact connected_congr_set hEq (hChoice d c hd hc hCu).1
  · have hCuF := Bool.eq_false_iff.mpr hCu
    have hSame : SetEq N (interSet (compOf N (Γ d) c) R)
        (eraseSet u (interSet (compOf N (Γ d) c) R)) := by
      intro x _
      by_cases hxu : x = u
      · rw [hxu]; simp [eraseSet, interSet, hCuF]
      · simp [eraseSet, hxu]
    exact connected_congr_set hEq (connected_congr_set hSame (hInv d c hd hc))

/-- Inductive step showing `prependRank u f` satisfies `PartialStValid` on `R`. -/
theorem partialStValid_prepend {N L u : Nat} {Γ : Nat → Nat → Nat → Bool}
    {R : Nat → Bool} {f : Nat → Nat}
    (hInv : WhiteInvariant N L Γ R)
    (hu : u < N) (hRu : R u = true)
    (hChoice : ∀ d c, d < L → c < N → compOf N (Γ d) c u = true →
      ValidWhiteChoiceAt N (Γ d) (compOf N (Γ d) c) R u)
    (hRec : PartialStValid N L Γ (eraseSet u R) f) :
    PartialStValid N L Γ R (prependRank u f) := by
  intro d c i hd hc hi hCi hRi
  by_cases hiu : i = u
  · rw [hiu] at hCi hRi ⊢
    have hpu : prependRank u f u = 0 := by simp [prependRank]
    constructor
    · rintro ⟨j, hj, hCj, hBefore⟩
      have hRjF : R j = false := by
        cases hBefore with
        | inl hF => exact hF
        | inr hLt => rw [hpu] at hLt; omega
      rcases (hChoice d c hd hc hCi).2 ⟨j, hj, hCj, hRjF⟩ with ⟨z, hz, hCz, hRzF, hGuz⟩
      exact ⟨z, hz, hCz, hGuz, Or.inl hRzF⟩
    · rintro ⟨k, hk, hCk, hRk, hLater⟩
      have hku : k ≠ u := by
        intro heq
        rw [heq] at hLater
        omega
      by_cases hexNbr : anyFin N (fun z =>
          compOf N (Γ d) c z && R z && !(z == u) && Γ d u z) = true
      · rcases (anyFin_iff N _).mp hexNbr with ⟨z, hz, hzCond⟩
        simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at hzCond
        rcases hzCond with ⟨⟨⟨hCz, hRz⟩, hzu⟩, hGuz⟩
        refine ⟨z, hz, hCz, hGuz, hRz, ?_⟩
        simp [prependRank, hzu]
      · have hNoNbr := (anyFin_eq_false_iff N _).mp (Bool.eq_false_iff.mpr hexNbr)
        let W := interSet (compOf N (Γ d) c) R
        have hWConn := hInv d c hd hc
        have hSingNe : NonemptySet N (interSet W (singletonSet u)) :=
          ⟨u, hu, by simp [W, interSet, singletonSet, hCi, hRu]⟩
        have hWsubSing : Subset N W (singletonSet u) := by
          apply hWConn (singletonSet u) hSingNe
          intro x y _ hy _ hSingX hWy hGxy
          simp only [singletonSet, beq_iff_eq] at hSingX
          rw [hSingX] at hGxy
          change (compOf N (Γ d) c y && R y) = true at hWy
          simp only [Bool.and_eq_true] at hWy
          by_cases hyu : y = u
          · simp [singletonSet, hyu]
          · have hy0 := hNoNbr y hy
            have hyNe : (y == u) = false := beq_false_of_ne hyu
            rw [hWy.1, hWy.2, hyNe, hGxy] at hy0
            cases hy0
        have hkSing := hWsubSing k hk (by simp [W, interSet, hCk, hRk])
        simp only [singletonSet, beq_iff_eq] at hkSing
        exact False.elim (hku hkSing)
  · have hpi : prependRank u f i = f i + 1 := by simp [prependRank, hiu]
    have hRi' : eraseSet u R i = true := by simp [eraseSet, hiu, hRi]
    rcases hRec d c i hd hc hi hCi hRi' with ⟨hEarlyRec, hLateRec⟩
    constructor
    · rintro ⟨j, hj, hCj, hBefore⟩
      have hBefore' : eraseSet u R j = false ∨ f j < f i := by
        by_cases hju : j = u
        · apply Or.inl
          rw [hju]
          simp [eraseSet]
        · cases hBefore with
          | inl hRjF =>
            apply Or.inl
            simp [eraseSet, hRjF]
          | inr hLt =>
            have hpj : prependRank u f j = f j + 1 := by simp [prependRank, hju]
            rw [hpj, hpi] at hLt
            exact Or.inr (by omega)
      rcases hEarlyRec ⟨j, hj, hCj, hBefore'⟩ with ⟨z, hz, hCz, hGiz, hZBefore⟩
      refine ⟨z, hz, hCz, hGiz, ?_⟩
      by_cases hzu : z = u
      · apply Or.inr
        rw [hzu, hpi]
        simp [prependRank]
      · cases hZBefore with
        | inl hErF =>
          by_cases hRz : R z = true
          · have hErT : eraseSet u R z = true := by simp [eraseSet, hzu, hRz]
            rw [hErF] at hErT
            cases hErT
          · exact Or.inl (Bool.eq_false_iff.mpr hRz)
        | inr hLt =>
          apply Or.inr
          have hpz : prependRank u f z = f z + 1 := by simp [prependRank, hzu]
          rw [hpz, hpi]
          omega
    · rintro ⟨k, hk, hCk, hRk, hLater⟩
      have hku : k ≠ u := by
        intro heq
        rw [heq, hpi] at hLater
        simp [prependRank] at hLater
      have hpk : prependRank u f k = f k + 1 := by simp [prependRank, hku]
      rw [hpi, hpk] at hLater
      have hRk' : eraseSet u R k = true := by simp [eraseSet, hku, hRk]
      rcases hLateRec ⟨k, hk, hCk, hRk', by omega⟩ with ⟨z, hz, hCz, hGiz, hRz', hLt⟩
      rcases (eraseSet_apply u R z).mp hRz' with ⟨hzu, hRz⟩
      have hpz : prependRank u f z = f z + 1 := by simp [prependRank, hzu]
      refine ⟨z, hz, hCz, hGiz, hRz, ?_⟩
      rw [hpi, hpz]
      omega

/-- Simultaneous `st`-ordering predicate across all components of all levels `0 ≤ d < L`
(paper Lemma 5.2 conclusion, lines 507–510). -/
def IsSimultaneousStOrder (N L : Nat) (Γ : Nat → Nat → Nat → Bool) (rank : Nat → Nat) : Prop :=
  (∀ x, x < N → rank x < N) ∧
  (∀ x y, x < N → y < N → rank x = rank y → x = y) ∧
  ∀ d c i, d < L → c < N → i < N → compOf N (Γ d) c i = true →
    ((∃ j, j < N ∧ compOf N (Γ d) c j = true ∧ rank j < rank i) →
      ∃ j, j < N ∧ compOf N (Γ d) c j = true ∧ Γ d i j = true ∧ rank j < rank i) ∧
    ((∃ k, k < N ∧ compOf N (Γ d) c k = true ∧ rank i < rank k) →
      ∃ k, k < N ∧ compOf N (Γ d) c k = true ∧ Γ d i k = true ∧ rank i < rank k)

/-- **Lemma 5.2 (`arXiv:2612.22493v1`, lines 504–511)**:
Every nested chain `Γ 0 ⊇ Γ 1 ⊇ ⋯ ⊇ Γ (L - 1)` of symmetric graphs on `{0, ..., N - 1}`
none of whose components has a cut vertex admits a simultaneous `st`-ordering `rank`. -/
theorem lemma_5_2_simultaneous_st_ordering {N L : Nat} {Γ : Nat → Nat → Nat → Bool}
    (H : NestedCutFreeChain N L Γ) :
    ∃ rank : Nat → Nat, IsSimultaneousStOrder N L Γ rank := by
  have hBuild : ∀ k (R : Nat → Bool),
      card N R = k →
      WhiteInvariant N L Γ R →
      ∃ f : Nat → Nat,
        (∀ x, x < N → R x = true → f x < k) ∧
        (∀ x y, x < N → y < N → R x = true → R y = true → f x = f y → x = y) ∧
        PartialStValid N L Γ R f := by
    intro k
    induction k with
    | zero =>
      intro R hcard0 _
      have hempty : ∀ x, x < N → R x = false := by
        intro x hx
        by_cases hRx : R x = true
        · have hpos := card_pos_of_nonempty ⟨x, hx, hRx⟩
          omega
        · exact Bool.eq_false_iff.mpr hRx
      refine ⟨fun _ => 0, ?_, ?_, ?_⟩
      · intro x hx hRx
        rw [hempty x hx] at hRx
        cases hRx
      · intro x _ hx _ hRx _ _
        rw [hempty x hx] at hRx
        cases hRx
      · intro _ _ i _ _ hi _ hRi
        rw [hempty i hi] at hRi
        cases hRi
    | succ m ih =>
      intro R hcard hInv
      have hne : NonemptySet N R := nonempty_of_card_pos (by omega)
      rcases select_next_white H hInv hne with ⟨u, hu, hRu, hChoice⟩
      have hcardEr : card N (eraseSet u R) = m := by
        have h1 := card_erase_add_one hu hRu
        omega
      have hInvEr := whiteInvariant_erase hInv hChoice
      rcases ih (eraseSet u R) hcardEr hInvEr with ⟨f, hBound, hInj, hValid⟩
      refine ⟨prependRank u f, ?_, ?_, partialStValid_prepend hInv hu hRu hChoice hValid⟩
      · intro x hx hRx
        by_cases hxu : x = u
        · rw [hxu]
          simp [prependRank]
        · have hRx' : eraseSet u R x = true := by simp [eraseSet, hxu, hRx]
          have hlt := hBound x hx hRx'
          simp [prependRank, hxu]
          omega
      · intro x y hx hy hRx hRy heq
        by_cases hxu : x = u
        · by_cases hyu : y = u
          · rw [hxu, hyu]
          · rw [hxu] at heq
            simp [prependRank, hyu] at heq
        · by_cases hyu : y = u
          · rw [hyu] at heq
            simp [prependRank, hxu] at heq
          · simp [prependRank, hxu, hyu] at heq
            exact hInj x y hx hy (by simp [eraseSet, hxu, hRx]) (by simp [eraseSet, hyu, hRy]) heq
  have hInitInv : WhiteInvariant N L Γ fullSet := by
    intro d c hd hc
    have hEq : SetEq N (compOf N (Γ d) c) (interSet (compOf N (Γ d) c) fullSet) := by
      intro x _
      simp [interSet, fullSet]
    exact connected_congr_set hEq (compOf_connected (H.symm d hd) hc)
  rcases hBuild N fullSet (card_fullSet N) hInitInv with ⟨rank, hBound, hInj, hValid⟩
  refine ⟨rank, ?_, ?_, ?_⟩
  · intro x hx
    exact hBound x hx rfl
  · intro x y hx hy heq
    exact hInj x y hx hy rfl rfl heq
  · intro d c i hd hc hi hCi
    rcases hValid d c i hd hc hi hCi rfl with ⟨hEarly, hLate⟩
    constructor
    · rintro ⟨j, hj, hCj, hLt⟩
      rcases hEarly ⟨j, hj, hCj, Or.inr hLt⟩ with ⟨z, hz, hCz, hGiz, hZ⟩
      cases hZ with
      | inl hF => cases hF
      | inr hZLt => exact ⟨z, hz, hCz, hGiz, hZLt⟩
    · rintro ⟨k, hk, hCk, hLt⟩
      rcases hLate ⟨k, hk, hCk, rfl, hLt⟩ with ⟨z, hz, hCz, hGiz, _, hZLt⟩
      exact ⟨z, hz, hCz, hGiz, hZLt⟩

end WhiteheadSection56
