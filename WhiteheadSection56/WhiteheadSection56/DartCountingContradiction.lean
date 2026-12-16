import WhiteheadSection56.SimultaneousStOrder

/-!
# Section 6: Dart Counting and the Euler-Characteristic Contradiction

Zero-Mathlib (`Init`-only) Lean 4 formalization of Section 6 (lines 560–644) of
Bartholdi–Ionin–Kuzminskiy–Mikhailov, *On the Whitehead asphericity conjecture*
(`arXiv:2612.22493v1`), combining Section 5's `lemma_5_2_simultaneous_st_ordering`
with Section 6's double-counting of marked darts to prove:

$$2F = \sum_{d=1}^{F} 2F_d \le \sum_{d=1}^{F} |I_d| \le |\{\text{marked darts of } P\}| \le 2E - 2V$$

and the resulting unconditional contradiction against $\chi(P) = V - E + F > 0$ (`E < V + F`).
-/

namespace WhiteheadSection56

/-- Non-extremal ("internal") vertices of a finite set `C ⊆ {0, ..., D - 1}` under `rank`. -/
def internalIn (rank : Nat → Nat) (D : Nat) (C : Nat → Bool) (i : Nat) : Bool :=
  C i &&
  anyFin D (fun j => C j && decide (rank j < rank i)) &&
  anyFin D (fun k => C k && decide (rank i < rank k))

/-- For any `rank` injective on `{0, ..., D - 1}` and any `C` with `2 ≤ |C|`, removing the
unique minimum- and maximum-rank elements leaves `|internalIn rank D C| + 2 = |C|`. -/
theorem card_internalIn_add_two {D : Nat} {rank : Nat → Nat} {C : Nat → Bool}
    (hInj : ∀ x y, x < D → y < D → rank x = rank y → x = y)
    (hCard : 2 ≤ card D C) :
    card D (internalIn rank D C) + 2 = card D C := by
  have hne : NonemptySet D C := nonempty_of_card_pos (by omega)
  rcases exists_min_on_set rank hne with ⟨xmin, hxmin, hCmin, hMin⟩
  rcases exists_max_on_set rank hne with ⟨xmax, hxmax, hCmax, hMax⟩
  have hNeMinMax : xmin ≠ xmax := by
    intro heq
    have hSubSing : Subset D C (singletonSet xmin) := by
      intro y hy hCy
      have h1 := hMin y hy hCy
      have h2 := hMax y hy hCy
      rw [← heq] at h2
      have hEqRank : rank y = rank xmin := by omega
      have hyEq := hInj y xmin hy hxmin hEqRank
      simp [singletonSet, hyEq]
    have hLe := card_le_of_subset hSubSing
    have hSingLe1 : card D (singletonSet xmin) ≤ 1 := by
      have h0 := card_erase_add_one (S := singletonSet xmin) hxmin (by simp [singletonSet])
      have he : card D (eraseSet xmin (singletonSet xmin)) = 0 := by
        rw [card_congr (B := fun _ => false)]
        · exact card_empty D
        · intro x _
          by_cases hxm : x = xmin <;> simp [eraseSet, singletonSet, hxm]
      omega
    omega
  have hSetEq : SetEq D (internalIn rank D C) (eraseSet xmax (eraseSet xmin C)) := by
    intro i hi
    by_cases hCi : C i = true
    · by_cases hiMin : i = xmin
      · rw [hiMin]
        have hNoEarly : anyFin D (fun j => C j && decide (rank j < rank xmin)) = false := by
          apply (anyFin_eq_false_iff D _).mpr
          intro j hj
          by_cases hCj : C j = true
          · have hle := hMin j hj hCj
            have hnot : ¬ (rank j < rank xmin) := by omega
            simp [hCj, hnot]
          · have hCjF := Bool.eq_false_iff.mpr hCj
            simp [hCjF]
        simp [internalIn, eraseSet, hNoEarly]
      · by_cases hiMax : i = xmax
        · rw [hiMax]
          have hNoLate : anyFin D (fun k => C k && decide (rank xmax < rank k)) = false := by
            apply (anyFin_eq_false_iff D _).mpr
            intro k hk
            by_cases hCk : C k = true
            · have hle := hMax k hk hCk
              have hnot : ¬ (rank xmax < rank k) := by omega
              simp [hCk, hnot]
            · have hCkF := Bool.eq_false_iff.mpr hCk
              simp [hCkF]
          simp [internalIn, eraseSet, hNoLate]
        · have hMinLt : rank xmin < rank i := by
            have hle := hMin i hi hCi
            have hneR : rank xmin ≠ rank i := fun hr => hiMin (hInj i xmin hi hxmin hr.symm)
            omega
          have hMaxGt : rank i < rank xmax := by
            have hle := hMax i hi hCi
            have hneR : rank i ≠ rank xmax := fun hr => hiMax (hInj i xmax hi hxmax hr)
            omega
          have hAnyEarly : anyFin D (fun j => C j && decide (rank j < rank i)) = true :=
            (anyFin_iff D _).mpr ⟨xmin, hxmin, by simp [hCmin, hMinLt]⟩
          have hAnyLate : anyFin D (fun k => C k && decide (rank i < rank k)) = true :=
            (anyFin_iff D _).mpr ⟨xmax, hxmax, by simp [hCmax, hMaxGt]⟩
          simp [internalIn, eraseSet, hCi, hiMin, hiMax, hAnyEarly, hAnyLate]
    · have hCiF := Bool.eq_false_iff.mpr hCi
      simp [internalIn, eraseSet, hCiF]
  rw [card_congr hSetEq]
  exact card_erase_two_add_two hxmin hxmax hNeMinMax hCmin hCmax

/-- Canonical minimum-index representative of the `G`-component containing `x`. -/
def compMin (D : Nat) (G : Nat → Nat → Bool) (x : Nat) : Nat :=
  match findFin D (compOf D G x) with
  | some m => m
  | none => x

/-- `compMin D G x < D` and lies in `compOf D G x` whenever `x < D`. -/
theorem compMin_mem {D x : Nat} (G : Nat → Nat → Bool) (hx : x < D) :
    compMin D G x < D ∧ compOf D G x (compMin D G x) = true := by
  unfold compMin
  cases hf : findFin D (compOf D G x) with
  | some m =>
    exact findFin_some hf
  | none =>
    have hnone := findFin_none hf x hx
    rw [compOf_self G hx] at hnone
    cases hnone

/-- Two vertices `x, y < D` have the same `compMin` iff `y ∈ compOf D G x`. -/
theorem compMin_eq_iff {D x y : Nat} {G : Nat → Nat → Bool}
    (hsym : SymmGraph D G) (hx : x < D) (hy : y < D) :
    compMin D G x = compMin D G y ↔ compOf D G x y = true := by
  constructor
  · intro heq
    rcases compMin_mem G hy with ⟨_, hCym⟩
    rw [← heq] at hCym
    rcases compMin_mem G hx with ⟨hmx, hCxm⟩
    have hSet := compOf_eq_of_overlap hsym hx hy hmx hCxm hCym
    rw [hSet y hy]
    exact compOf_self G hy
  · intro hCxy
    have hSet := compOf_eq_of_overlap hsym hx hy hy hCxy (compOf_self G hy)
    unfold compMin
    have hFindEq : ∀ n, n ≤ D → findFin n (compOf D G x) = findFin n (compOf D G y) := by
      intro n
      induction n with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk
        simp only [findFin, ih (by omega), hSet k (by omega)]
    rw [hFindEq D (Nat.le_refl D)]
    cases hf : findFin D (compOf D G y) with
    | some _ => rfl
    | none =>
      have hnone := findFin_none hf y hy
      rw [compOf_self G hy] at hnone
      cases hnone

/-- Internal darts `I_d` of a level turn graph `(G, activeDarts)` under `rank`
(paper Section 6 lines 634–635). -/
def levelInternal (rank : Nat → Nat) (D : Nat) (G : Nat → Nat → Bool)
    (activeDarts : Nat → Bool) (i : Nat) : Bool :=
  activeDarts i && internalIn rank D (compOf D G i) i

/-- **Corollary 4.3(c) Internal Dart Bound** (`#I_d ≥ 2 F_d`, paper lines 434–435 & 635–636):
Suppose `G` is symmetric on `{0, ..., D - 1}` with active darts closed under `G`-components,
each active face `β < J` (`activeFaces β = true`) sits in a component of `activeDarts` via
`faceRep β < D`, and every component containing `m ≥ 1` active faces has at least `2m + 2` darts.
Then for any injective `rank`, `2 * card J activeFaces ≤ card D (levelInternal rank D G activeDarts)`. -/
theorem corollary_4_3_c_internal_dart_bound {D J : Nat} {rank : Nat → Nat}
    {G : Nat → Nat → Bool} {activeDarts : Nat → Bool}
    {activeFaces : Nat → Bool} {faceRep : Nat → Nat}
    (hSym : SymmGraph D G)
    (hInj : ∀ x y, x < D → y < D → rank x = rank y → x = y)
    (hClosedActive : ∀ x y, x < D → y < D → activeDarts x = true → compOf D G x y = true →
      activeDarts y = true)
    (hFaceRep : ∀ β, β < J → activeFaces β = true →
      faceRep β < D ∧ activeDarts (faceRep β) = true)
    (hHallComponent : ∀ r, r < D →
      1 ≤ card J (fun β => activeFaces β && (compMin D G (faceRep β) == r)) →
      2 * card J (fun β => activeFaces β && (compMin D G (faceRep β) == r)) + 2 ≤
        card D (fun i => activeDarts i && (compMin D G i == r))) :
    2 * card J activeFaces ≤ card D (levelInternal rank D G activeDarts) := by
  have hFacePart := sumFin_fiber_card J D activeFaces (fun β => compMin D G (faceRep β)) (by
    intro β hβ hAf
    rcases hFaceRep β hβ hAf with ⟨hRepLt, _⟩
    exact (compMin_mem G hRepLt).1)
  have hIntPart := sumFin_fiber_card D D (levelInternal rank D G activeDarts) (compMin D G) (by
    intro i hi _
    exact (compMin_mem G hi).1)
  rw [← hFacePart, ← sumFin_const_mul D 2, ← hIntPart]
  apply sumFin_le_sumFin
  intro r hr
  by_cases hm0 : card J (fun β => activeFaces β && (compMin D G (faceRep β) == r)) = 0
  · rw [hm0]
    omega
  · have hm1 : 1 ≤ card J (fun β => activeFaces β && (compMin D G (faceRep β) == r)) := by omega
    have hHall := hHallComponent r hr hm1
    rcases nonempty_of_card_pos
        (N := J) (S := fun β => activeFaces β && (compMin D G (faceRep β) == r)) (by omega) with
      ⟨β0, hβ0, hCond0⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at hCond0
    rcases hCond0 with ⟨hAf0, hRoot0⟩
    rcases hFaceRep β0 hβ0 hAf0 with ⟨hRep0Lt, hAct0⟩
    have hDartFiberEqC :
        SetEq D (fun i => activeDarts i && (compMin D G i == r))
          (compOf D G (faceRep β0)) := by
      intro i hi
      by_cases hCi : compOf D G (faceRep β0) i = true
      · have hActI : activeDarts i = true := hClosedActive (faceRep β0) i hRep0Lt hi hAct0 hCi
        have hMinEq : compMin D G i = r := by
          rw [← hRoot0]
          symm
          exact (compMin_eq_iff hSym hRep0Lt hi).mpr hCi
        have hBeq : (compMin D G i == r) = true := beq_iff_eq.mpr hMinEq
        simp [hActI, hBeq, hCi]
      · have hCiF := Bool.eq_false_iff.mpr hCi
        by_cases hFib : (activeDarts i && (compMin D G i == r)) = true
        · simp only [Bool.and_eq_true, beq_iff_eq] at hFib
          have hEqMin : compMin D G (faceRep β0) = compMin D G i := hRoot0.trans hFib.2.symm
          have hInC := (compMin_eq_iff hSym hRep0Lt hi).mp hEqMin
          exact False.elim (hCi hInC)
        · have hFibF := Bool.eq_false_iff.mpr hFib
          change (activeDarts i && (compMin D G i == r)) = compOf D G (faceRep β0) i
          rw [hFibF, hCiF]
    have hIntFiberEq :
        SetEq D (fun i => levelInternal rank D G activeDarts i && (compMin D G i == r))
          (internalIn rank D (compOf D G (faceRep β0))) := by
      intro i hi
      by_cases hCi : compOf D G (faceRep β0) i = true
      · have hActI : activeDarts i = true := hClosedActive (faceRep β0) i hRep0Lt hi hAct0 hCi
        have hCompEq := compOf_eq_of_overlap hSym hi hRep0Lt hi (compOf_self G hi) hCi
        have hMinEq : (compMin D G i == r) = true := by
          apply beq_iff_eq.mpr
          rw [← hRoot0]
          symm
          exact (compMin_eq_iff hSym hRep0Lt hi).mpr hCi
        have hIntCongr :
            internalIn rank D (compOf D G i) i =
              internalIn rank D (compOf D G (faceRep β0)) i := by
          have hE1 : anyFin D (fun j => compOf D G i j && decide (rank j < rank i)) =
              anyFin D (fun j => compOf D G (faceRep β0) j && decide (rank j < rank i)) := by
            by_cases ha : anyFin D (fun j => compOf D G i j && decide (rank j < rank i)) = true
            · rcases (anyFin_iff D _).mp ha with ⟨j, hj, hc⟩
              rw [hCompEq j hj] at hc
              rw [ha, (anyFin_iff D _).mpr ⟨j, hj, hc⟩]
            · have haf := Bool.eq_false_iff.mpr ha
              rw [haf]
              symm
              apply (anyFin_eq_false_iff D _).mpr
              intro j hj
              have hfj := (anyFin_eq_false_iff D _).mp haf j hj
              rw [← hCompEq j hj]
              exact hfj
          have hE2 : anyFin D (fun k => compOf D G i k && decide (rank i < rank k)) =
              anyFin D (fun k => compOf D G (faceRep β0) k && decide (rank i < rank k)) := by
            by_cases ha : anyFin D (fun k => compOf D G i k && decide (rank i < rank k)) = true
            · rcases (anyFin_iff D _).mp ha with ⟨k, hk, hc⟩
              rw [hCompEq k hk] at hc
              rw [ha, (anyFin_iff D _).mpr ⟨k, hk, hc⟩]
            · have haf := Bool.eq_false_iff.mpr ha
              rw [haf]
              symm
              apply (anyFin_eq_false_iff D _).mpr
              intro k hk
              have hfk := (anyFin_eq_false_iff D _).mp haf k hk
              rw [← hCompEq k hk]
              exact hfk
          unfold internalIn
          rw [hCompEq i hi, hE1, hE2]
        simp [levelInternal, hActI, hMinEq, hIntCongr]
      · have hCiF := Bool.eq_false_iff.mpr hCi
        have hIntF : internalIn rank D (compOf D G (faceRep β0)) i = false := by
          simp [internalIn, hCiF]
        change (levelInternal rank D G activeDarts i && (compMin D G i == r)) =
          internalIn rank D (compOf D G (faceRep β0)) i
        rw [hIntF]
        by_cases hL : (levelInternal rank D G activeDarts i && (compMin D G i == r)) = true
        · simp only [levelInternal, Bool.and_eq_true] at hL
          have hFibT : (activeDarts i && (compMin D G i == r)) = true := by
            simp [hL.1.1, hL.2]
          have hFibEq := hDartFiberEqC i hi
          change (activeDarts i && (compMin D G i == r)) = compOf D G (faceRep β0) i at hFibEq
          rw [hFibEq] at hFibT
          exact False.elim (hCi hFibT)
        · exact Bool.eq_false_iff.mpr hL
    have hCardC :
        2 * card J (fun β => activeFaces β && (compMin D G (faceRep β) == r)) + 2 ≤
          card D (compOf D G (faceRep β0)) := by
      rw [← card_congr hDartFiberEqC]
      exact hHall
    have hIntCard := card_internalIn_add_two hInj
      (C := compOf D G (faceRep β0)) (by omega)
    rw [card_congr hIntFiberEq]
    omega

/-! ## Multiplicity Level Sum (`∑_{d=1}^{F} 2 F_d = 2 F`), Marked Darts, and Vertex Bound -/

/-- Exact unary sum identity: for `k ≤ M`, `|{d < M : d + 1 ≤ k}| = k`. -/
theorem sum_level_threshold (M k : Nat) (hk : k ≤ M) :
    sumFin M (fun d => if decide (d + 1 ≤ k) then 1 else 0) = k := by
  induction M with
  | zero =>
    have hk0 : k = 0 := by omega
    rw [hk0]
    rfl
  | succ m ih =>
    rw [sumFin]
    by_cases hkm : k ≤ m
    · have hnot : decide (m + 1 ≤ k) = false := decide_eq_false (by omega)
      rw [ih hkm, hnot]
      simp
    · have hke : k = m + 1 := by omega
      rw [hke]
      have h1 : sumFin m (fun d => if decide (d + 1 ≤ m + 1) then 1 else 0) = m := by
        have hEq : sumFin m (fun d => if decide (d + 1 ≤ m + 1) then 1 else 0) =
            sumFin m (fun _ => 1) := by
          apply sumFin_congr
          intro d hd
          have hok : decide (d + 1 ≤ m + 1) = true := decide_eq_true (by omega)
          rw [hok]
          simp
        rw [hEq, sumFin_const]
        omega
      have htop : decide (m + 1 ≤ m + 1) = true := decide_eq_true (Nat.le_refl _)
      rw [h1, htop]
      simp

/-- Prefix threshold cardinality bound: `|{d < M : d < K}| ≤ K`. -/
theorem card_lt_threshold_le (M K : Nat) :
    card M (fun d => decide (d < K)) ≤ K := by
  induction M with
  | zero => simp [card]
  | succ m ih =>
    rw [card]
    by_cases hmk : m < K
    · have h1 : decide (m < K) = true := decide_eq_true hmk
      have hleM : card m (fun d => decide (d < K)) ≤ m := card_le_bound m _
      rw [h1]
      simp
      omega
    · have h0 : decide (m < K) = false := decide_eq_false hmk
      rw [h0]
      simp
      exact ih

/-- Target face multiplicity `mult(β) = |{α < F : fFace α = β}|`. -/
def faceMult (F : Nat) (fFace : Nat → Nat) (β : Nat) : Nat :=
  card F (fun α => fFace α == β)

/-- Active target faces at level `d + 1` (`0 ≤ d < F`): `mult(β) ≥ d + 1`. -/
def activeTargetFace (F : Nat) (fFace : Nat → Nat) (d β : Nat) : Bool :=
  decide (d + 1 ≤ faceMult F fFace β)

/-- Level sum of active target faces equals `F` (`∑_{d=0}^{F-1} F_{d+1} = F`, paper lines 640–641). -/
theorem sum_activeTargetFaces_eq_F (F J : Nat) (fFace : Nat → Nat)
    (hFace : ∀ α, α < F → fFace α < J) :
    sumFin F (fun d => card J (activeTargetFace F fFace d)) = F := by
  have hRew : sumFin F (fun d => card J (activeTargetFace F fFace d)) =
      sumFin F (fun d => sumFin J (fun β => if activeTargetFace F fFace d β then 1 else 0)) := by
    apply sumFin_congr
    intro d _
    exact (sumFin_indicator_eq_card J (activeTargetFace F fFace d)).symm
  rw [hRew, sumFin_swap F J]
  have hCol : sumFin J (fun β => sumFin F (fun d => if activeTargetFace F fFace d β then 1 else 0)) =
      sumFin J (fun β => faceMult F fFace β) := by
    apply sumFin_congr
    intro β _
    unfold activeTargetFace
    exact sum_level_threshold F (faceMult F fFace β) (card_le_bound F _)
  rw [hCol]
  have hPart := sumFin_fiber_card F J fullSet fFace (fun α hα _ => hFace α hα)
  have hCong : sumFin J (fun β => faceMult F fFace β) =
      sumFin J (fun β => card F (fun α => fullSet α && (fFace α == β))) := by
    apply sumFin_congr
    intro _ _
    rfl
  rw [hCong, hPart, card_fullSet]

/-- Marked source dart predicate on `0 .. 2*E - 1` (paper Section 6 lines 566–568):
a source dart `s` of `P` is marked iff it has a corner partner with an earlier label
and a corner partner with a later label. -/
def isMarkedDart (E : Nat) (Partner : Nat → Nat → Bool) (srcLabel : Nat → Nat)
    (rank : Nat → Nat) (s : Nat) : Bool :=
  anyFin (2 * E) (fun s1 => Partner s s1 && decide (rank (srcLabel s1) < rank (srcLabel s))) &&
  anyFin (2 * E) (fun s2 => Partner s s2 && decide (rank (srcLabel s) < rank (srcLabel s2)))

/-- **Vertex Extremal Unmarked-Dart Bound (`#marked + 2V ≤ 2E`, paper lines 628–632)**:
If `Γ₀` has no self-loops, corner partners lie at the same vertex of `P` and make a turn in `Γ₀`,
and every vertex `v < V` of `P` lies at a corner of a face, then at every vertex of `P` both
a minimum-rank and a maximum-rank dart are unmarked and distinct, so `#marked + 2V ≤ 2E`. -/
theorem marked_darts_add_two_V_le_two_E {D V E : Nat}
    {Γ0 : Nat → Nat → Bool} {srcVertex srcLabel : Nat → Nat}
    {Partner : Nat → Nat → Bool} {rank : Nat → Nat}
    (hInj : ∀ x y, x < D → y < D → rank x = rank y → x = y)
    (hNoLoop : ∀ i, i < D → Γ0 i i = false)
    (hVert : ∀ s, s < 2 * E → srcVertex s < V)
    (hLab : ∀ s, s < 2 * E → srcLabel s < D)
    (hPartnerVert : ∀ s1 s2, s1 < 2 * E → s2 < 2 * E → Partner s1 s2 = true →
      srcVertex s1 = srcVertex s2)
    (hPartnerTurn : ∀ s1 s2, s1 < 2 * E → s2 < 2 * E → Partner s1 s2 = true →
      Γ0 (srcLabel s1) (srcLabel s2) = true)
    (hCornerAtEveryVertex : ∀ v, v < V →
      ∃ s1 s2, s1 < 2 * E ∧ s2 < 2 * E ∧ srcVertex s1 = v ∧ Partner s1 s2 = true) :
    card (2 * E) (isMarkedDart E Partner srcLabel rank) + 2 * V ≤ 2 * E := by
  have hMarkPart := sumFin_fiber_card (2 * E) V
    (isMarkedDart E Partner srcLabel rank) srcVertex (fun s hs _ => hVert s hs)
  have hFullPart := sumFin_fiber_card (2 * E) V fullSet srcVertex (fun s hs _ => hVert s hs)
  have hTwoV : 2 * V = sumFin V (fun _ => 2) := by
    rw [sumFin_const]
    omega
  have hLHS :
      card (2 * E) (isMarkedDart E Partner srcLabel rank) + 2 * V =
        sumFin V (fun v =>
          card (2 * E) (fun s => isMarkedDart E Partner srcLabel rank s && (srcVertex s == v)) + 2) := by
    rw [← hMarkPart, hTwoV, ← sumFin_add]
  have hRHS :
      2 * E = sumFin V (fun v => card (2 * E) (fun s => fullSet s && (srcVertex s == v))) := by
    rw [hFullPart, card_fullSet]
  suffices hSumLe :
      sumFin V (fun v =>
        card (2 * E) (fun s => isMarkedDart E Partner srcLabel rank s && (srcVertex s == v)) + 2) ≤
      sumFin V (fun v => card (2 * E) (fun s => fullSet s && (srcVertex s == v))) by
    omega
  apply sumFin_le_sumFin
  intro v hv
  rcases hCornerAtEveryVertex v hv with ⟨s1, s2, hs1, hs2, hvs1, hPs12⟩
  have hvs2 : srcVertex s2 = v := (hPartnerVert s1 s2 hs1 hs2 hPs12).symm.trans hvs1
  have hdv1 : (fullSet s1 && (srcVertex s1 == v)) = true := by simp [fullSet, hvs1]
  have hdv2 : (fullSet s2 && (srcVertex s2 == v)) = true := by simp [fullSet, hvs2]
  have hTurn12 := hPartnerTurn s1 s2 hs1 hs2 hPs12
  have hDiffLab : srcLabel s1 ≠ srcLabel s2 := by
    intro heq
    rw [heq, hNoLoop (srcLabel s2) (hLab s2 hs2)] at hTurn12
    cases hTurn12
  have hDiffRank12 : rank (srcLabel s1) ≠ rank (srcLabel s2) :=
    fun hr => hDiffLab (hInj (srcLabel s1) (srcLabel s2) (hLab s1 hs1) (hLab s2 hs2) hr)
  rcases exists_min_on_set (N := 2 * E) (S := fun s => fullSet s && (srcVertex s == v))
      (fun s => rank (srcLabel s)) ⟨s1, hs1, hdv1⟩ with
    ⟨smin, hsmin, hdvMin, hMin⟩
  rcases exists_max_on_set (N := 2 * E) (S := fun s => fullSet s && (srcVertex s == v))
      (fun s => rank (srcLabel s)) ⟨s1, hs1, hdv1⟩ with
    ⟨smax, hsmax, hdvMax, hMax⟩
  have hMinNeMax : smin ≠ smax := by
    intro heq
    have h1min := hMin s1 hs1 hdv1
    have h2min := hMin s2 hs2 hdv2
    have h1max := hMax s1 hs1 hdv1
    have h2max := hMax s2 hs2 hdv2
    rw [← heq] at h1max h2max
    exact hDiffRank12 (by omega)
  have hUnmarkedMin :
      (isMarkedDart E Partner srcLabel rank smin && (srcVertex smin == v)) = false := by
    by_cases hmv : (isMarkedDart E Partner srcLabel rank smin && (srcVertex smin == v)) = true
    · simp only [isMarkedDart, Bool.and_eq_true, beq_iff_eq] at hmv
      rcases hmv with ⟨⟨hEarly, _⟩, hvsmin⟩
      rcases (anyFin_iff (2 * E) _).mp hEarly with ⟨p, hp, hpCond⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hpCond
      have hvp : srcVertex p = v := (hPartnerVert smin p hsmin hp hpCond.1).symm.trans hvsmin
      have hdvp : (fullSet p && (srcVertex p == v)) = true := by simp [fullSet, hvp]
      have hle := hMin p hp hdvp
      omega
    · exact Bool.eq_false_iff.mpr hmv
  have hUnmarkedMax :
      (isMarkedDart E Partner srcLabel rank smax && (srcVertex smax == v)) = false := by
    by_cases hmv : (isMarkedDart E Partner srcLabel rank smax && (srcVertex smax == v)) = true
    · simp only [isMarkedDart, Bool.and_eq_true, beq_iff_eq] at hmv
      rcases hmv with ⟨⟨_, hLate⟩, hvsmax⟩
      rcases (anyFin_iff (2 * E) _).mp hLate with ⟨p, hp, hpCond⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hpCond
      have hvp : srcVertex p = v := (hPartnerVert smax p hsmax hp hpCond.1).symm.trans hvsmax
      have hdvp : (fullSet p && (srcVertex p == v)) = true := by simp [fullSet, hvp]
      have hle := hMax p hp hdvp
      omega
    · exact Bool.eq_false_iff.mpr hmv
  have hSubErase :
      Subset (2 * E)
        (fun s => isMarkedDart E Partner srcLabel rank s && (srcVertex s == v))
        (eraseSet smax (eraseSet smin (fun s => fullSet s && (srcVertex s == v)))) := by
    intro s _ hmvs
    dsimp only at hmvs
    have hneMax : s ≠ smax := by
      intro heq; rw [heq] at hmvs; rw [hUnmarkedMax] at hmvs; cases hmvs
    have hneMin : s ≠ smin := by
      intro heq; rw [heq] at hmvs; rw [hUnmarkedMin] at hmvs; cases hmvs
    simp only [Bool.and_eq_true] at hmvs
    simp [eraseSet, fullSet, hneMax, hneMin, hmvs.2]
  have hLe := card_le_of_subset hSubErase
  have hTwo := card_erase_two_add_two (S := fun s => fullSet s && (srcVertex s == v))
    hsmin hsmax hMinNeMax hdvMin hdvMax
  omega

/-- **Marked-Dart Double-Count Lower Bound (`∑_{d=0}^{F-1} |I_{d+1}| ≤ #marked`, paper lines 636–640)**:
Under a simultaneous `st`-ordering `rank` across `Γ 0 ⊇ ⋯ ⊇ Γ (F - 1)` and Lemma 6.1's
split-minimality bound, summing `|I_{d+1}|` over `0 ≤ d < F` is at most `#marked`. -/
theorem sum_internal_le_marked_darts {D E F : Nat}
    {Γ : Nat → Nat → Nat → Bool} {activeDarts : Nat → Nat → Bool}
    {srcLabel : Nat → Nat} {Partner : Nat → Nat → Bool} {rank : Nat → Nat}
    (hSt : IsSimultaneousStOrder D F Γ rank)
    (hLab : ∀ s, s < 2 * E → srcLabel s < D)
    (hLemma61Split : ∀ d i, d < F → i < D → activeDarts d i = true →
      (∃ j, j < D ∧ Γ d i j = true ∧ rank j < rank i) →
      (∃ k, k < D ∧ Γ d i k = true ∧ rank i < rank k) →
      d + 1 ≤ card (2 * E)
        (fun s => isMarkedDart E Partner srcLabel rank s && (srcLabel s == i))) :
    sumFin F (fun d => card D (levelInternal rank D (Γ d) (activeDarts d))) ≤
      card (2 * E) (isMarkedDart E Partner srcLabel rank) := by
  have hRewL : sumFin F (fun d => card D (levelInternal rank D (Γ d) (activeDarts d))) =
      sumFin F (fun d => sumFin D (fun i =>
        if levelInternal rank D (Γ d) (activeDarts d) i then 1 else 0)) := by
    apply sumFin_congr
    intro d _
    exact (sumFin_indicator_eq_card D _).symm
  rw [hRewL, sumFin_swap F D]
  have hMarkByLab := sumFin_fiber_card (2 * E) D
    (isMarkedDart E Partner srcLabel rank) srcLabel (fun s hs _ => hLab s hs)
  rw [← hMarkByLab]
  apply sumFin_le_sumFin
  intro i hi
  rw [sumFin_indicator_eq_card F (fun d => levelInternal rank D (Γ d) (activeDarts d) i)]
  have hSubThresh :
      Subset F (fun d => levelInternal rank D (Γ d) (activeDarts d) i)
        (fun d => decide (d < card (2 * E)
          (fun s => isMarkedDart E Partner srcLabel rank s && (srcLabel s == i)))) := by
    intro d hd hId
    simp only [levelInternal, internalIn, Bool.and_eq_true] at hId
    rcases hId with ⟨hAct, ⟨⟨hCi, hAnyEarly⟩, hAnyLate⟩⟩
    rcases (anyFin_iff D _).mp hAnyEarly with ⟨j0, hj0, hjCond⟩
    rcases (anyFin_iff D _).mp hAnyLate with ⟨k0, hk0, hkCond⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hjCond hkCond
    rcases hSt.2.2 d i i hd hi hi hCi with ⟨hStEarly, hStLate⟩
    rcases hStEarly ⟨j0, hj0, hjCond.1, hjCond.2⟩ with ⟨j, hj, _, hGij, hRj⟩
    rcases hStLate ⟨k0, hk0, hkCond.1, hkCond.2⟩ with ⟨k, hk, _, hGik, hRk⟩
    have hGe := hLemma61Split d i hd hi hAct ⟨j, hj, hGij, hRj⟩ ⟨k, hk, hGik, hRk⟩
    exact decide_eq_true (by omega)
  exact Nat.le_trans (card_le_of_subset hSubThresh)
    (card_lt_threshold_le F
      (card (2 * E) (fun s => isMarkedDart E Partner srcLabel rank s && (srcLabel s == i))))

/-! ## Master End-to-End Combined Sections 5 + 6 Contradiction Theorem -/

/-- Complete combinatorial data of a minimal reduced counterexample `f : X → Y` and
`P = ⋃ closedFaces(X)` entering Sections 5 and 6 of `arXiv:2612.22493v1`. -/
structure MinimalCounterexampleCombinatorics where
  /-- Number of target darts of `Y`. -/
  D : Nat
  /-- Number of vertices of `P = ⋃ closedFaces(X)`. -/
  V : Nat
  /-- Number of edges of `P` (so `P` has `2 * E` source darts). -/
  E : Nat
  /-- Number of faces of `P` (and canonical level horizon `1 .. F`). -/
  F : Nat
  /-- Number of target faces of `Y`. -/
  J : Nat
  /-- Level turn graphs `Γ d` (`0 ≤ d < F` representing paper `Γ_{d+1}`). -/
  Γ : Nat → Nat → Nat → Bool
  /-- Active target darts at level `d + 1` (`0 ≤ d < F`). -/
  activeDarts : Nat → Nat → Bool
  /-- Map from source faces `α < F` to target faces `fFace α < J`. -/
  fFace : Nat → Nat
  /-- Representative target dart `faceRep d β < D` on the boundary of active target face `β`. -/
  faceRep : Nat → Nat → Nat
  /-- Incident vertex `srcVertex s < V` of source dart `s < 2 * E` in `P`. -/
  srcVertex : Nat → Nat
  /-- Target dart label `srcLabel s < D` of source dart `s < 2 * E`. -/
  srcLabel : Nat → Nat
  /-- Corner partner relation `Partner s1 s2` on source darts `0 .. 2*E - 1` of `P`. -/
  Partner : Nat → Nat → Bool
  /-- Corollary 4.3(a) + Definition 3.2: `Γ 0 ⊇ ⋯ ⊇ Γ (F - 1)` is symmetric, nested, and cut-vertex-free. -/
  chainCutFree : NestedCutFreeChain D F Γ
  /-- Corollary 4.3(a): `Γ 0` (`Γ_1` in paper) has no self-loops. -/
  noLoopsLevel0 : ∀ i, i < D → Γ 0 i i = false
  /-- Active darts at level `d` are closed under `Γ d`-components. -/
  activeClosed : ∀ d x y, d < F → x < D → y < D →
    activeDarts d x = true → compOf D (Γ d) x y = true → activeDarts d y = true
  /-- Source faces map into `< J`. -/
  faceMapValid : ∀ α, α < F → fFace α < J
  /-- Each active face at level `d` has a representative active dart `faceRep d β < D`. -/
  faceRepValid : ∀ d β, d < F → β < J → activeTargetFace F fFace d β = true →
    faceRep d β < D ∧ activeDarts d (faceRep d β) = true
  /-- Lemma 4.1 + Corollary 4.3(b): any component of `Γ d` supporting `m ≥ 1` active faces has `≥ 2m + 2` darts. -/
  hallComponentExcess : ∀ d r, d < F → r < D →
    1 ≤ card J (fun β => activeTargetFace F fFace d β && (compMin D (Γ d) (faceRep d β) == r)) →
    2 * card J (fun β => activeTargetFace F fFace d β && (compMin D (Γ d) (faceRep d β) == r)) + 2 ≤
      card D (fun i => activeDarts d i && (compMin D (Γ d) i == r))
  /-- Source dart endpoints lie in `< V`. -/
  srcVertexValid : ∀ s, s < 2 * E → srcVertex s < V
  /-- Source dart labels lie in `< D`. -/
  srcLabelValid : ∀ s, s < 2 * E → srcLabel s < D
  /-- Corner partner darts meet at the same vertex of `P`. -/
  partnerSameVertex : ∀ s1 s2, s1 < 2 * E → s2 < 2 * E → Partner s1 s2 = true →
    srcVertex s1 = srcVertex s2
  /-- Corner partner darts map to a turn in `Γ 0` (`Γ_1`). -/
  partnerMakesTurn : ∀ s1 s2, s1 < 2 * E → s2 < 2 * E → Partner s1 s2 = true →
    Γ 0 (srcLabel s1) (srcLabel s2) = true
  /-- Every vertex of `P = ⋃ closedFaces(X)` lies at a face corner. -/
  vertexAtCorner : ∀ v, v < V →
    ∃ s1 s2, s1 < 2 * E ∧ s2 < 2 * E ∧ srcVertex s1 = v ∧ Partner s1 s2 = true
  /-- Lemma 6.1 (bigon edge-splitting minimality): for any dart order `rank`, if active dart `i`
  at level `d + 1` has both an earlier and a later `Γ d`-neighbour, at least `d + 1` marked
  source darts carry label `i`. -/
  lemma61Split : ∀ (rank : Nat → Nat) d i, d < F → i < D → activeDarts d i = true →
    (∃ j, j < D ∧ Γ d i j = true ∧ rank j < rank i) →
    (∃ k, k < D ∧ Γ d i k = true ∧ rank i < rank k) →
    d + 1 ≤ card (2 * E)
      (fun s => isMarkedDart E Partner srcLabel rank s && (srcLabel s == i))

/-- **Combined Sections 5 & 6 Master Dart Inequality (`2F + 2V ≤ 2E`)**:
Constructing the simultaneous `st`-ordering `rank` via **Lemma 5.2** and chaining
Corollary 4.3(c), Lemma 6.1 double-counting, and the vertex unmarked-dart bound proves
`2 * M.F + 2 * M.V ≤ 2 * M.E` (`χ(P) = V - E + F ≤ 0`). -/
theorem whitehead_sections_5_6_dart_inequality (M : MinimalCounterexampleCombinatorics) :
    2 * M.F + 2 * M.V ≤ 2 * M.E := by
  rcases lemma_5_2_simultaneous_st_ordering M.chainCutFree with ⟨rank, hSt⟩
  have hInj : ∀ x y, x < M.D → y < M.D → rank x = rank y → x = y := hSt.2.1
  have h2F : 2 * M.F = sumFin M.F (fun d => 2 * card M.J (activeTargetFace M.F M.fFace d)) := by
    rw [sumFin_const_mul, sum_activeTargetFaces_eq_F M.F M.J M.fFace M.faceMapValid]
  have h2F_le_I :
      sumFin M.F (fun d => 2 * card M.J (activeTargetFace M.F M.fFace d)) ≤
        sumFin M.F (fun d => card M.D (levelInternal rank M.D (M.Γ d) (M.activeDarts d))) := by
    apply sumFin_le_sumFin
    intro d hd
    exact corollary_4_3_c_internal_dart_bound
      (M.chainCutFree.symm d hd)
      hInj
      (fun x y => M.activeClosed d x y hd)
      (fun β => M.faceRepValid d β hd)
      (fun r => M.hallComponentExcess d r hd)
  have hI_le_Marked :
      sumFin M.F (fun d => card M.D (levelInternal rank M.D (M.Γ d) (M.activeDarts d))) ≤
        card (2 * M.E) (isMarkedDart M.E M.Partner M.srcLabel rank) :=
    sum_internal_le_marked_darts hSt M.srcLabelValid (M.lemma61Split rank)
  have hMarked_le :
      card (2 * M.E) (isMarkedDart M.E M.Partner M.srcLabel rank) + 2 * M.V ≤ 2 * M.E :=
    marked_darts_add_two_V_le_two_E
      hInj
      M.noLoopsLevel0
      M.srcVertexValid
      M.srcLabelValid
      M.partnerSameVertex
      M.partnerMakesTurn
      M.vertexAtCorner
  omega

/-- **Theorem A Final Combinatorial Contradiction (`arXiv:2612.22493v1`, lines 618–644)**:
No `MinimalCounterexampleCombinatorics` can satisfy positive Euler characteristic
`χ(P) = V - E + F > 0` (`E < V + F`). -/
theorem whitehead_sections_5_6_euler_contradiction
    (M : MinimalCounterexampleCombinatorics) (hChiPos : M.E < M.V + M.F) : False := by
  have hDart := whitehead_sections_5_6_dart_inequality M
  omega

end WhiteheadSection56
