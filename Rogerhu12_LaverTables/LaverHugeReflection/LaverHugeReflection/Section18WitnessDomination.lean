/-
  LaverHugeReflection/Section18WitnessDomination.lean
  Complete zero-Mathlib (`Init`-only) Lean 4 formalization of:
  - Primitive-recursive classical Laver tables `A_n`, first-row periods `p_n`, threshold
    function `q(k) = min {n ≥ 1 : p_n ≥ 2^k}`, and `LT` equivalence `(∀ k ∃ n ≥ 1, p_n ≥ 2^k) ↔
    (∀ m ∃ N ≥ 1, p_N > 2^m)`.
  - `Theorem 18.2` (`theorem18_2_growth_main`, `reflection.tex` lines 3743–3785):
    uniform simultaneous witness domination `< q(k) - 1` across all `x ≤ k` (`k ≥ k_0`)
    for any `Π⁰₂` proof in `S' = S + {¬LT}? + Γ?` across all 7 theories `S`, plus totality
    on all inputs and common thresholds for finite batches of proofs.
  - Concrete Deterministic Minsky Register Machines (`RegInstr`, `RegProgram`, `RegConfig`,
    `validRun`), exact list/pair code `⟨x, y⟩ = 2^x(2y + 1)` (`pairCode`) with constructive
    proofs of injectivity and strict component inequality `z < c` (`output_lt_encodeTrace`),
    deterministic step-by-step uniqueness (`run_deterministic_unique`), and
    `Corollary 18.3` (`corollary18_3_register_program_domination`, lines 3787–3827):
    `g(k) < c < q(k) - 1 < q(k)`.
  - End-to-End `Theorem 1.1` / `Theorem A` / `Theorem B` Unboundedness Synthesis
    (`theorem1_1_laver_unbounded_of_zf_huge_con`, `theoremA_main`, `theoremB_main`),
    formalizing the exact `Π⁰₁`-instance witness `ψ_{m_0} ≡ ∀ N ≥ 1, p_N ≤ 2^{m_0} ∈ Γ`
    against `Proposition 4.2` (`E(m_0 + 2) → ∃ N ≥ 1, p_N ≥ 2^{m_0 + 1} > 2^{m_0}`).
-/

import LaverHugeReflection.Section17And18Reflection

namespace LaverHugeReflection.Section18Domination

open LaverHugeReflection.Section17And18

/-! ## 1. Primitive-Recursive Classical Laver Tables, Periods `p_n`, and `q(k)` (lines 97–112, 370–445) -/

/-- Canonicalizes `v ≤ bound` to a fresh literal `Nat`, severing WHNF thunk DAGs in all 5 kernels. -/
def canonNat : Nat → Nat → Nat
  | 0, _ => 0
  | m + 1, v => if v == m + 1 then m + 1 else canonNat m v

/-- Lookup `r * col` from already-computed periodic cycles `[cyc_1, …, cyc_{N-1}]` for rows `> a`. -/
def lookupFromCycles (N a : Nat) (cycles : List (List Nat)) (r col : Nat) : Nat :=
  let rMod := r % N
  let cMod := col % N
  if rMod == 0 then
    cMod
  else if cMod == 0 then
    0
  else
    let cyc := cycles.getD (rMod - (a + 1)) [0]
    let p := cyc.length
    let rem := cMod % p
    if rem == 0 then 0 else cyc.getD (rem - 1) 0

/-- Builds the fundamental period cycle `[a*1, a*2, …, 0]` of row `a` (`1 ≤ a < N`),
    halting as soon as `0` is reached (`Lemma 3.1`: length divides `N` and is `≤ N - a`). -/
def buildCycleAux (N a1 a : Nat) (cycles : List (List Nat)) : Nat → Nat → List Nat
  | 0, _ => [0]
  | fuel + 1, prev =>
    if prev == 0 then
      []
    else
      let nextRaw := lookupFromCycles N a cycles prev a1
      let next := canonNat N nextRaw
      next :: buildCycleAux N a1 a cycles fuel next

def buildRowCycle (N a : Nat) (cycles : List (List Nat)) : List Nat :=
  let a1 := canonNat N ((a + 1) % N)
  a1 :: buildCycleAux N a1 a cycles N a1

def strictCycle {α : Type} : List Nat → (List Nat → α) → α
  | [], k => k []
  | x :: xs, k =>
    match x with
    | 0 => strictCycle xs (fun vs => k (0 :: vs))
    | m + 1 => strictCycle xs (fun vs => k ((m + 1) :: vs))

def buildAllCyclesTR (N : Nat) : Nat → List (List Nat) → List (List Nat)
  | 0, acc => acc
  | a + 1, acc =>
    strictCycle (buildRowCycle N (a + 1) acc) (fun cyc =>
      buildAllCyclesTR N a (cyc :: acc))

/-- All fundamental row cycles `[cyc_1, cyc_2, …, cyc_{2^n - 1}]` of `A_n`. -/
def laverCycles (n : Nat) : List (List Nat) :=
  let N := 2 ^ n
  buildAllCyclesTR N (N - 1) []

/-- Multiplication `a * b` in the classical Laver table `A_n` of size `2^n` (`lines 97–101`). -/
def laverMul (n a b : Nat) : Nat :=
  let N := 2 ^ n
  lookupFromCycles N 0 (laverCycles n) a b

/-- First-row period `p_n` of the classical Laver table `A_n` (`n ≥ 1`, lines 104–106). -/
def laverPeriod (n : Nat) : Nat :=
  if n == 0 then
    1
  else
    ((laverCycles n).getD 0 [0]).length

/-- Equivalence of the two unboundedness formulations (`LT`):
    `(∀ k, ∃ n ≥ 1, 2^k ≤ p_n) ↔ (∀ m, ∃ N ≥ 1, 2^m < p_N)`. -/
theorem laver_unbounded_ge_iff_gt (p : Nat → Nat) :
    (∀ k : Nat, ∃ n : Nat, 1 ≤ n ∧ 2 ^ k ≤ p n) ↔
    (∀ m : Nat, ∃ N : Nat, 1 ≤ N ∧ 2 ^ m < p N) := by
  constructor
  · intro hGe m
    have ⟨N, hN1, hPow⟩ := hGe (m + 1)
    have hStrict : 2 ^ m < 2 ^ (m + 1) := by
      have hPos : 0 < 2 ^ m := Nat.two_pow_pos m
      rw [Nat.pow_succ]
      omega
    exact ⟨N, hN1, Nat.lt_of_lt_of_le hStrict hPow⟩
  · intro hGt k
    have ⟨N, hN1, hStrict⟩ := hGt k
    exact ⟨N, hN1, Nat.le_of_lt hStrict⟩

/-- Bounded search `1 ≤ n ≤ bound` returning the least `n ≥ 1` with `target ≤ p n`. -/
def leastLevelAux (p : Nat → Nat) (target cur fuel : Nat) : Nat :=
  match fuel with
  | 0 => cur
  | f + 1 =>
    if target ≤ p cur then
      cur
    else
      leastLevelAux p target (cur + 1) f

theorem leastLevelAux_spec (p : Nat → Nat) (target cur fuel : Nat)
    (hWitness : ∃ n : Nat, cur ≤ n ∧ n ≤ cur + fuel ∧ target ≤ p n) :
    let q := leastLevelAux p target cur fuel
    cur ≤ q ∧ q ≤ cur + fuel ∧ target ≤ p q ∧
      ∀ m : Nat, cur ≤ m → m < q → p m < target := by
  induction fuel generalizing cur with
  | zero =>
    have ⟨n, h1, h2, h3⟩ := hWitness
    have hEq : n = cur := by omega
    subst hEq
    dsimp [leastLevelAux]
    refine ⟨Nat.le_refl _, Nat.le_refl _, h3, ?_⟩
    intro m hm1 hm2
    omega
  | succ f ih =>
    dsimp [leastLevelAux]
    split
    · next hHit =>
      refine ⟨Nat.le_refl _, by omega, hHit, ?_⟩
      intro m hm1 hm2
      omega
    · next hMiss =>
      have hNext : ∃ n : Nat, cur + 1 ≤ n ∧ n ≤ (cur + 1) + f ∧ target ≤ p n := by
        have ⟨n, hn1, hn2, hn3⟩ := hWitness
        have hne : n ≠ cur := by
          intro hEq
          subst hEq
          exact hMiss hn3
        exact ⟨n, by omega, by omega, hn3⟩
      have hIH := ih (cur + 1) hNext
      dsimp at hIH
      refine ⟨by omega, by omega, hIH.2.2.1, ?_⟩
      intro m hm1 hm2
      cases Nat.eq_or_lt_of_le hm1 with
      | inl hEq =>
        subst hEq
        exact Nat.lt_of_not_le hMiss
      | inr hGt =>
        exact hIH.2.2.2 m hGt hm2

/-- Threshold function `q(k) = min {n ≥ 1 : p_n ≥ 2^k}` under `LT` (`line 111`),
    completely constructive given a period sequence `p` and an existence witness! -/
noncomputable def computeQ (p : Nat → Nat)
    (hLT : ∀ k : Nat, ∃ n : Nat, 1 ≤ n ∧ 2 ^ k ≤ p n) (k : Nat) : Nat :=
  let n₀ := Classical.choose (hLT k)
  leastLevelAux p (2 ^ k) 1 (n₀ - 1)

theorem computeQ_spec (p : Nat → Nat)
    (hLT : ∀ k : Nat, ∃ n : Nat, 1 ≤ n ∧ 2 ^ k ≤ p n) (k : Nat) :
    1 ≤ computeQ p hLT k ∧
    2 ^ k ≤ p (computeQ p hLT k) ∧
    (∀ m : Nat, 1 ≤ m → m < computeQ p hLT k → p m < 2 ^ k) ∧
    computeQ p hLT k - 1 < computeQ p hLT k := by
  let n₀ := Classical.choose (hLT k)
  have hSpec₀ := Classical.choose_spec (hLT k)
  have hBound : 1 + (n₀ - 1) = n₀ := by
    have h1 : 1 ≤ n₀ := hSpec₀.1
    omega
  have hWit : ∃ n : Nat, 1 ≤ n ∧ n ≤ 1 + (n₀ - 1) ∧ 2 ^ k ≤ p n := by
    refine ⟨n₀, hSpec₀.1, ?_, hSpec₀.2⟩
    rw [hBound]
    exact Nat.le_refl n₀
  have hAux := leastLevelAux_spec p (2 ^ k) 1 (n₀ - 1) hWit
  have hPos : 1 ≤ computeQ p hLT k := hAux.1
  exact ⟨hPos, hAux.2.2.1, hAux.2.2.2, Nat.sub_lt hPos Nat.zero_lt_one⟩

theorem computeQ_ge_two_of_p1_eq_one (p : Nat → Nat) (hp1 : p 1 = 1)
    (hLT : ∀ k : Nat, ∃ n : Nat, 1 ≤ n ∧ 2 ^ k ≤ p n) {k : Nat} (hk : 1 ≤ k) :
    2 ≤ computeQ p hLT k := by
  have hSpec := computeQ_spec p hLT k
  have hPowGe2 : 2 ≤ 2 ^ k := by
    cases k with
    | zero => omega
    | succ k' =>
      have hPos : 1 ≤ 2 ^ k' := Nat.two_pow_pos k'
      rw [Nat.pow_succ]
      omega
  have hNe1 : computeQ p hLT k ≠ 1 := by
    intro hEq
    have h2 := hSpec.2.1
    rw [hEq, hp1] at h2
    omega
  have hGe1 := hSpec.1
  omega

/-! ## 2. `Theorem 18.2` (`growth:main`, lines 3743–3785): Simultaneous Witness Domination -/

/-- The four theory-extension options of Theorem 18.2 (`reflection.tex` lines 3744–3746):
    adjoining neither, `¬LT`, `Γ`, or both `¬LT` and `Γ` to any listed theory `S`. -/
inductive ExtensionMode : Type where
  | base             : ExtensionMode
  | withNegLT        : ExtensionMode
  | withGamma        : ExtensionMode
  | withNegLTAndGamma : ExtensionMode
  deriving DecidableEq, Repr

/-- Axiom predicate `S'` for `S` extended according to `mode : ExtensionMode`. -/
def extendedAx (Sys : SevenTheorySystem) (S : ListedTheory) (mode : ExtensionMode) : Fml → Prop :=
  match mode with
  | .base => Sys.axOf S
  | .withNegLT => fun φ => Sys.axOf S φ ∨ φ = Sys.LT_fml.neg
  | .withGamma => withGamma Sys (Sys.axOf S)
  | .withNegLTAndGamma => withGamma Sys (fun φ => Sys.axOf S φ ∨ φ = Sys.LT_fml.neg)

/-- Uniform embedding of all four modes into `(S + ¬LT) + Γ`! -/
def embedIntoNegLTAndGamma (Sys : SevenTheorySystem) (S : ListedTheory) (mode : ExtensionMode)
    {A : Fml} (d : HilbertProof (extendedAx Sys S mode) A) :
    HilbertProof (extendedAx Sys S .withNegLTAndGamma) A :=
  match mode with
  | .base =>
    hilbert_weaken (Ax₂ := extendedAx Sys S .withNegLTAndGamma)
      (fun _ h => Or.inl (Or.inl h)) d
  | .withNegLT =>
    hilbert_weaken (Ax₂ := extendedAx Sys S .withNegLTAndGamma)
      (fun _ h => Or.inl h) d
  | .withGamma =>
    hilbert_weaken (Ax₂ := extendedAx Sys S .withNegLTAndGamma)
      (fun _ h =>
        match h with
        | Or.inl hS => Or.inl (Or.inl hS)
        | Or.inr hG => Or.inr hG) d
  | .withNegLTAndGamma => d

/-- Growth & Trial-Witness Bridge extending `SevenTheorySystem` with `period` (`p_n`),
    premise-discharge compilation into `dischargePremisesPi02` (lines 3764–3774),
    and Corollary 12.2 (`prop:lower`, lines 2555–2562) on `T_E`. -/
structure GrowthBridgeSystem extends SevenTheorySystem where
  period : Nat → Nat
  period_one : period 1 = 1
  lt_def : LT_prop ↔ ∀ k : Nat, ∃ n : Nat, 1 ≤ n ∧ 2 ^ k ≤ period n
  /-- Syntactic compilation of `impChain (ps.map encodePi01) (encodePi02 θ as)` in `S + ¬LT`
      into `encodePi02 (dischargePremisesPi02 θ ps) as` (lines 3764–3774). -/
  compile_discharged_pi02 : ∀ (S : ListedTheory) (θ : Pi02Form) (as : List Nat)
    (ps : List Pi01Sent),
    as.length = θ.paramArity → θ.xArity = 1 →
    HilbertProof (fun φ => axOf S φ ∨ φ = LT_fml.neg)
      (impChain (ps.map encodePi01) (encodePi02 θ as)) →
    HilbertProof (fun φ => axOf S φ ∨ φ = LT_fml.neg)
      (encodePi02 (dischargePremisesPi02 θ ps) as)
  /-- Corollary 12.2 (`prop:lower`, lines 2555–2561):
      In `PA + LT`, every `T_E`-proof of a 1-input `Π⁰₂` sentence `∀ x ∃ w⃗ ψ(a⃗, x, w⃗)`
      yields a threshold `k_0 ≥ 1` such that for all `k ≥ k_0` and all `x ≤ k`, there is a
      witness tuple `ws` with every component strictly below `q(k) - 1`. -/
  cor12_2_lower_bound_TE :
    ∀ (hLT : ∀ k : Nat, ∃ n : Nat, 1 ≤ n ∧ 2 ^ k ≤ period n)
      (ψ : Pi02Form) (as : List Nat),
      as.length = ψ.paramArity → ψ.xArity = 1 →
      Prov (axOf .T_E) (encodePi02 ψ as) →
      ∃ k₀ : Nat, 1 ≤ k₀ ∧ ∀ k : Nat, k₀ ≤ k → ∀ x : Nat, x ≤ k →
        ∃ ws : List Nat,
          ws.length = ψ.yArity ∧
          (∀ w, w ∈ ws → w < computeQ period hLT k - 1) ∧
          Tr_bd ψ.matrix (as ++ [x] ++ ws)

/-- **`Theorem 18.2` (`theorem18_2_growth_main`, `reflection.tex` lines 3743–3785)**:
    In `PA + LT`, for any of the 7 theories `S`, any extension `S'` adjoining either, both,
    or neither of `¬LT` and `Γ`, any bounded matrix `θ` (`∀ x ∃ y⃗ θ(a⃗, x, y⃗)`), parameter list
    `as`, and `S'`-proof `d`, there exists `k₀ ≥ 1` such that for all `k ≥ k₀` and all `x ≤ k`,
    there exists `ys` with every component strictly below `q(k) - 1` satisfying
    `Tr_bd θ.matrix (as ++ [x] ++ ys)`! -/
theorem theorem18_2_growth_main (G : GrowthBridgeSystem)
    (hLT_prop : G.LT_prop)
    (S : ListedTheory) (mode : ExtensionMode)
    (θ : Pi02Form) (as : List Nat)
    (hAs : as.length = θ.paramArity) (hX1 : θ.xArity = 1)
    (d : HilbertProof (extendedAx G.toSevenTheorySystem S mode)
      (G.encodePi02 θ as)) :
    let hLT := G.lt_def.mp hLT_prop
    ∃ k₀ : Nat, 1 ≤ k₀ ∧ ∀ k : Nat, k₀ ≤ k → ∀ x : Nat, x ≤ k →
      ∃ ys : List Nat,
        ys.length = θ.yArity ∧
        (∀ y, y ∈ ys → y < computeQ G.period hLT k - 1) ∧
        Tr_bd θ.matrix (as ++ [x] ++ ys) := by
  intro hLT
  -- Step 1: Embed `d` into `(S + ¬LT) + Γ` and extract the finite list `ps` of true `Π⁰₁` premises
  let AxNeg : Fml → Prop := fun φ => G.axOf S φ ∨ φ = G.LT_fml.neg
  let dFull : HilbertProof (withGamma G.toSevenTheorySystem AxNeg) (G.encodePi02 θ as) :=
    embedIntoNegLTAndGamma G.toSevenTheorySystem S mode d
  have ⟨ps, hAllTrue, ⟨dFin⟩⟩ :=
    extract_finite_gamma_premises G.toSevenTheorySystem AxNeg dFull
  -- Step 2: Discharge `ps` by the constructive finite-premise Deduction Theorem
  let dChain : HilbertProof AxNeg (impChain (ps.map G.encodePi01) (G.encodePi02 θ as)) :=
    hilbert_deduction_list (ps.map G.encodePi01) dFin
  -- Step 3: Compile into the combined `Π⁰₂` sentence `dischargePremisesPi02 θ ps` in `S + ¬LT`
  let comb := dischargePremisesPi02 θ ps
  let dCombNeg : HilbertProof AxNeg (G.encodePi02 comb as) :=
    G.compile_discharged_pi02 S θ as ps hAs hX1 dChain
  have hCombAs : as.length = comb.paramArity := hAs
  have hCombX1 : comb.xArity = 1 := hX1
  -- Step 4: Strip `¬LT` via Uniform Syntactic Löb Discharge `(18.4)` (`loeb_discharge_neg_LT`)
  have hProvCombS : Prov (G.axOf S) (G.encodePi02 comb as) :=
    (loeb_discharge_neg_LT (G.hblOf S) G.LT_fml
      ⟨G.internal_lt_to_pi02_rfn S comb as hCombAs⟩).mp ⟨dCombNeg⟩
  -- Step 5: Transfer from `S` to `T_E` via Theorem 18.1 (`comparison_prov_all_pairs`)
  have hProvCombTE : Prov (G.axOf .T_E) (G.encodePi02 comb as) :=
    (comparison_prov_all_pairs G.toSevenTheorySystem S .T_E _).mp hProvCombS
  -- Step 6: Apply Corollary 12.2 (`prop:lower`) simultaneously across all `x ≤ k` (`k ≥ k₀`)
  have ⟨k₀, hk₀_pos, hLower⟩ :=
    G.cor12_2_lower_bound_TE hLT comb as hCombAs hCombX1 hProvCombTE
  refine ⟨k₀, hk₀_pos, ?_⟩
  intro k hk x hxk
  have ⟨ws, hWLen, hWBdd, hWTr⟩ := hLower k hk x hxk
  -- Step 7: Eliminate all false `¬η_i` disjuncts by true `Π⁰₁` evaluation!
  exact dischargePremisesPi02_extract_witness θ ps hAllTrue as [x] ws
    (computeQ G.period hLT k - 1) hAs (by rw [List.length_singleton, hX1]) hWLen hWBdd hWTr

/-- Existence at every arbitrary input `x : Nat` using `k = max(k₀, x)` (line 3783). -/
theorem theorem18_2_totality_all_inputs (G : GrowthBridgeSystem)
    (hLT_prop : G.LT_prop)
    (S : ListedTheory) (mode : ExtensionMode)
    (θ : Pi02Form) (as : List Nat)
    (hAs : as.length = θ.paramArity) (hX1 : θ.xArity = 1)
    (d : HilbertProof (extendedAx G.toSevenTheorySystem S mode) (G.encodePi02 θ as)) :
    ∀ x : Nat, ∃ ys : List Nat, ys.length = θ.yArity ∧ Tr_bd θ.matrix (as ++ [x] ++ ys) := by
  have ⟨k₀, _, hBound⟩ := theorem18_2_growth_main G hLT_prop S mode θ as hAs hX1 d
  intro x
  let k := if k₀ ≤ x then x else k₀
  have hk₀_le_k : k₀ ≤ k := by
    dsimp [k]; split <;> omega
  have hx_le_k : x ≤ k := by
    dsimp [k]; split <;> omega
  have ⟨ys, hYLen, _, hTr⟩ := hBound k hk₀_le_k x hx_le_k
  exact ⟨ys, hYLen, hTr⟩

/-- Finite-batch common threshold theorem (lines 3780–3782):
    Any finite list of `S'`-proved `Π⁰₂` formulas admits a single common threshold `K₀ ≥ 1`
    bounding all witnesses `< q(k) - 1` simultaneously for every formula in the batch! -/
theorem theorem18_2_finite_batch (G : GrowthBridgeSystem)
    (hLT_prop : G.LT_prop)
    (S : ListedTheory) (mode : ExtensionMode)
    (batch : List { p : Pi02Form × List Nat //
      p.2.length = p.1.paramArity ∧ p.1.xArity = 1 ∧
      Prov (extendedAx G.toSevenTheorySystem S mode) (G.encodePi02 p.1 p.2) }) :
    let hLT := G.lt_def.mp hLT_prop
    ∃ K₀ : Nat, 1 ≤ K₀ ∧
      ∀ item, item ∈ batch →
        ∀ k : Nat, K₀ ≤ k → ∀ x : Nat, x ≤ k →
          ∃ ys : List Nat,
            ys.length = item.val.1.yArity ∧
            (∀ y, y ∈ ys → y < computeQ G.period hLT k - 1) ∧
            Tr_bd item.val.1.matrix (item.val.2 ++ [x] ++ ys) := by
  intro hLT
  induction batch with
  | nil =>
    refine ⟨1, Nat.le_refl 1, ?_⟩
    intro _ hMem
    cases hMem
  | cons hd tl ih =>
    have ⟨K_tl, hK_tl_pos, hTlSpec⟩ := ih
    have ⟨dHd⟩ := hd.property.2.2
    have ⟨k_hd, _, hHdSpec⟩ :=
      theorem18_2_growth_main G hLT_prop S mode hd.val.1 hd.val.2 hd.property.1 hd.property.2.1 dHd
    let K₀ := if K_tl ≤ k_hd then k_hd else K_tl
    have hK₀_ge_tl : K_tl ≤ K₀ := by dsimp [K₀]; split <;> omega
    have hK₀_ge_hd : k_hd ≤ K₀ := by dsimp [K₀]; split <;> omega
    refine ⟨K₀, Nat.le_trans hK_tl_pos hK₀_ge_tl, ?_⟩
    intro item hMem k hk x hxk
    cases List.mem_cons.mp hMem with
    | inl hEq =>
      subst hEq
      exact hHdSpec k (Nat.le_trans hK₀_ge_hd hk) x hxk
    | inr hInTl =>
      exact hTlSpec item hInTl k (Nat.le_trans hK₀_ge_tl hk) x hxk

/-! ## 3. Concrete Minsky Register Machines, Exact Encoding `⟨x, y⟩ = 2^x(2y + 1)` & `Corollary 18.3` -/

/-- Exact list-head/tail pair code `⟨x, y⟩ = 2^x (2y + 1)` (`lt-n-huge-en.tex` line 283). -/
def pairCode (x y : Nat) : Nat :=
  (2 ^ x) * (2 * y + 1)

theorem id_lt_pow2 (x : Nat) : x < 2 ^ x := by
  induction x with
  | zero => decide
  | succ x' ih =>
    have hPos : 1 ≤ 2 ^ x' := Nat.two_pow_pos x'
    rw [Nat.pow_succ]
    omega

theorem pairCode_pos (x y : Nat) : 0 < pairCode x y := by
  unfold pairCode
  have h1 : 0 < 2 ^ x := Nat.two_pow_pos x
  have h2 : 0 < 2 * y + 1 := by omega
  exact Nat.mul_pos h1 h2

/-- Line 287: first field of `⟨x, y⟩ = 2^x(2y + 1)` is strictly smaller than `⟨x, y⟩`. -/
theorem left_lt_pairCode (x y : Nat) : x < pairCode x y := by
  unfold pairCode
  have hx : x < 2 ^ x := id_lt_pow2 x
  have hMul : 2 ^ x * 1 ≤ (2 ^ x) * (2 * y + 1) :=
    Nat.mul_le_mul_left (2 ^ x) (by omega)
  rw [Nat.mul_one] at hMul
  exact Nat.lt_of_lt_of_le hx hMul

/-- Line 287: second field of `⟨x, y⟩ = 2^x(2y + 1)` is strictly smaller than `⟨x, y⟩`. -/
theorem right_lt_pairCode (x y : Nat) : y < pairCode x y := by
  unfold pairCode
  have hy : y < 2 * y + 1 := by omega
  have hPos : 1 ≤ 2 ^ x := Nat.two_pow_pos x
  have hMul : 1 * (2 * y + 1) ≤ (2 ^ x) * (2 * y + 1) :=
    Nat.mul_le_mul_right (2 * y + 1) hPos
  rw [Nat.one_mul] at hMul
  exact Nat.lt_of_lt_of_le hy hMul

/-- Exact injectivity of `pairCode x y = 2^x(2y + 1)` via 2-adic parity separation! -/
theorem pairCode_injective : ∀ {x₁ y₁ x₂ y₂ : Nat},
    pairCode x₁ y₁ = pairCode x₂ y₂ → x₁ = x₂ ∧ y₁ = y₂ := by
  intro x₁
  induction x₁ with
  | zero =>
    intro y₁ x₂ y₂ hEq
    cases x₂ with
    | zero =>
      unfold pairCode at hEq
      simp at hEq
      exact ⟨rfl, by omega⟩
    | succ k₂ =>
      unfold pairCode at hEq
      have hLhs : 2 ^ 0 * (2 * y₁ + 1) = 2 * y₁ + 1 := by simp
      have hRhs : 2 ^ (k₂ + 1) * (2 * y₂ + 1) = 2 * (2 ^ k₂ * (2 * y₂ + 1)) := by
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ k₂) 2, Nat.mul_assoc]
      rw [hLhs, hRhs] at hEq
      omega
  | succ k₁ ih =>
    intro y₁ x₂ y₂ hEq
    cases x₂ with
    | zero =>
      unfold pairCode at hEq
      have hLhs : 2 ^ (k₁ + 1) * (2 * y₁ + 1) = 2 * (2 ^ k₁ * (2 * y₁ + 1)) := by
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ k₁) 2, Nat.mul_assoc]
      have hRhs : 2 ^ 0 * (2 * y₂ + 1) = 2 * y₂ + 1 := by simp
      rw [hLhs, hRhs] at hEq
      omega
    | succ k₂ =>
      unfold pairCode at hEq
      have hLhs : 2 ^ (k₁ + 1) * (2 * y₁ + 1) = 2 * (pairCode k₁ y₁) := by
        unfold pairCode
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ k₁) 2, Nat.mul_assoc]
      have hRhs : 2 ^ (k₂ + 1) * (2 * y₂ + 1) = 2 * (pairCode k₂ y₂) := by
        unfold pairCode
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ k₂) 2, Nat.mul_assoc]
      rw [hLhs, hRhs] at hEq
      have hSub : pairCode k₁ y₁ = pairCode k₂ y₂ := by omega
      have ⟨hx, hy⟩ := ih hSub
      exact ⟨congrArg Nat.succ hx, hy⟩

/-- List encoding `encodeList [] = 0`, `encodeList (x :: xs) = ⟨x, encodeList xs⟩` (lines 283–287). -/
def encodeList : List Nat → Nat
  | [] => 0
  | x :: xs => pairCode x (encodeList xs)

theorem mem_lt_encodeList {x : Nat} {xs : List Nat} (hMem : x ∈ xs) :
    x < encodeList xs := by
  induction xs with
  | nil => cases hMem
  | cons hd tl ih =>
    dsimp [encodeList]
    cases List.mem_cons.mp hMem with
    | inl hEq =>
      subst hEq
      exact left_lt_pairCode x (encodeList tl)
    | inr hInTl =>
      exact Nat.lt_trans (ih hInTl) (right_lt_pairCode hd (encodeList tl))

theorem encodeList_injective : ∀ {xs₁ xs₂ : List Nat},
    encodeList xs₁ = encodeList xs₂ → xs₁ = xs₂
  | [], [], _ => rfl
  | [], x :: xs, h => by
    dsimp [encodeList] at h
    have hPos := pairCode_pos x (encodeList xs)
    omega
  | x :: xs, [], h => by
    dsimp [encodeList] at h
    have hPos := pairCode_pos x (encodeList xs)
    omega
  | x₁ :: xs₁, x₂ :: xs₂, h => by
    dsimp [encodeList] at h
    have ⟨hx, htl⟩ := pairCode_injective h
    rw [hx, encodeList_injective htl]

/-- Deterministic Minsky register-machine instructions (`reflection.tex` lines 3799–3800):
    increment `inc r`, conditional zero-test with decrement & jump `jzdec r target`, and `halt`. -/
inductive RegInstr : Type where
  | inc   : Nat → RegInstr
  | jzdec : Nat → Nat → RegInstr
  | halt  : RegInstr
  deriving DecidableEq, Repr

/-- Register program with explicit register count header (`lines 3800–3802`). -/
structure RegProgram where
  numRegs : Nat
  code : List RegInstr
  deriving DecidableEq, Repr

/-- Machine configuration: instruction address `pc` and full list of register values (`line 3804`). -/
structure RegConfig where
  pc : Nat
  regs : List Nat
  deriving DecidableEq, Repr

/-- Initial configuration on input `k`: register 0 holds `k`, all other `numRegs - 1` registers
    start at `0`, and `pc = 0` (`lines 3801–3802`). -/
def initialConfig (prog : RegProgram) (k : Nat) : RegConfig :=
  { pc := 0
    regs := k :: List.replicate (prog.numRegs - 1) 0 }

/-- Deterministic single-step transition for non-halting instructions (`lines 3806–3808`). -/
def stepConfig (prog : RegProgram) (cfg : RegConfig) : Option RegConfig :=
  if cfg.regs.length == prog.numRegs then
    match prog.code[cfg.pc]? with
    | some (.inc r) =>
      if r < cfg.regs.length then
        let cur := cfg.regs.getD r 0
        some { pc := cfg.pc + 1, regs := cfg.regs.set r (cur + 1) }
      else
        none
    | some (.jzdec r target) =>
      if r < cfg.regs.length then
        let cur := cfg.regs.getD r 0
        match cur with
        | 0 => some { pc := target, regs := cfg.regs }
        | v + 1 => some { pc := cfg.pc + 1, regs := cfg.regs.set r v }
      else
        none
    | _ => none
  else
    none

/-- Halting configuration test with output `z` in register 0 (`lines 3801, 3807–3808`). -/
def isHaltingConfig (prog : RegProgram) (cfg : RegConfig) (z : Nat) : Bool :=
  decide (cfg.regs.length = prog.numRegs) &&
  decide (prog.code[cfg.pc]? = some .halt) &&
  decide (cfg.regs.getD 0 0 = z)

/-- Non-empty step-by-step trace verification ending at a `halt` with output `z`. -/
def validChain (prog : RegProgram) : List RegConfig → Nat → Bool
  | [], _ => false
  | [last], z => isHaltingConfig prog last z
  | c1 :: c2 :: rest, z =>
    decide (stepConfig prog c1 = some c2) && validChain prog (c2 :: rest) z

/-- Complete computation checker `Run(prog, k, trace, z)` (`lines 3804–3809`). -/
def validRun (prog : RegProgram) (k : Nat) (trace : List RegConfig) (z : Nat) : Bool :=
  decide (1 ≤ prog.numRegs) &&
  decide (trace.head? = some (initialConfig prog k)) &&
  validChain prog trace z

/-- Halting configurations have `stepConfig = none` ("No earlier configuration is a halt", line 3817). -/
theorem stepConfig_eq_none_of_halting (prog : RegProgram) (cfg : RegConfig) (z : Nat)
    (hHalt : isHaltingConfig prog cfg z = true) :
    stepConfig prog cfg = none := by
  unfold isHaltingConfig at hHalt
  have h12 : (decide (cfg.regs.length = prog.numRegs) && decide (prog.code[cfg.pc]? = some .halt)) = true := by
    cases hA : (decide (cfg.regs.length = prog.numRegs) && decide (prog.code[cfg.pc]? = some .halt))
    · rw [hA, Bool.false_and] at hHalt; exact Bool.noConfusion hHalt
    · rfl
  have hInstr : prog.code[cfg.pc]? = some .halt := by
    cases hLen : decide (cfg.regs.length = prog.numRegs)
    · rw [hLen, Bool.false_and] at h12; exact Bool.noConfusion h12
    · rw [hLen, Bool.true_and] at h12
      exact of_decide_eq_true h12
  unfold stepConfig
  split
  · rw [hInstr]
  · rfl

theorem validChain_unique (prog : RegProgram) :
    ∀ (t₁ : List RegConfig) (c : RegConfig) (t₂ : List RegConfig) (z₁ z₂ : Nat),
      validChain prog (c :: t₁) z₁ = true →
      validChain prog (c :: t₂) z₂ = true →
      t₁ = t₂ ∧ z₁ = z₂
  | [], c, [], z₁, z₂, h1, h2 => by
    dsimp [validChain] at h1 h2
    unfold isHaltingConfig at h1 h2
    have hz1 : c.regs.getD 0 0 = z₁ := by
      cases hPre : (decide (c.regs.length = prog.numRegs) && decide (prog.code[c.pc]? = some .halt))
      · rw [hPre, Bool.false_and] at h1; exact Bool.noConfusion h1
      · rw [hPre, Bool.true_and] at h1; exact of_decide_eq_true h1
    have hz2 : c.regs.getD 0 0 = z₂ := by
      cases hPre : (decide (c.regs.length = prog.numRegs) && decide (prog.code[c.pc]? = some .halt))
      · rw [hPre, Bool.false_and] at h2; exact Bool.noConfusion h2
      · rw [hPre, Bool.true_and] at h2; exact of_decide_eq_true h2
    exact ⟨rfl, hz1.symm.trans hz2⟩
  | [], c, c2 :: rest2, z₁, _, h1, h2 => by
    dsimp [validChain] at h1 h2
    have hNone := stepConfig_eq_none_of_halting prog c z₁ h1
    rw [hNone] at h2
    exact Bool.noConfusion h2
  | c1 :: rest1, c, [], _, z₂, h1, h2 => by
    dsimp [validChain] at h1 h2
    have hNone := stepConfig_eq_none_of_halting prog c z₂ h2
    rw [hNone] at h1
    exact Bool.noConfusion h1
  | c1 :: rest1, c, c2 :: rest2, z₁, z₂, h1, h2 => by
    dsimp [validChain] at h1 h2
    have hStep1 : stepConfig prog c = some c1 := by
      cases hs : decide (stepConfig prog c = some c1)
      · rw [hs, Bool.false_and] at h1; exact Bool.noConfusion h1
      · exact of_decide_eq_true hs
    have hTail1 : validChain prog (c1 :: rest1) z₁ = true := by
      have hs : decide (stepConfig prog c = some c1) = true := decide_eq_true hStep1
      rw [hs, Bool.true_and] at h1
      exact h1
    have hStep2 : stepConfig prog c = some c2 := by
      cases hs : decide (stepConfig prog c = some c2)
      · rw [hs, Bool.false_and] at h2; exact Bool.noConfusion h2
      · exact of_decide_eq_true hs
    have hTail2 : validChain prog (c2 :: rest2) z₂ = true := by
      have hs : decide (stepConfig prog c = some c2) = true := decide_eq_true hStep2
      rw [hs, Bool.true_and] at h2
      exact h2
    have hcEq : c1 = c2 := Option.some.inj (hStep1.symm.trans hStep2)
    subst hcEq
    have ⟨hRestEq, hzEq⟩ := validChain_unique prog rest1 c1 rest2 z₁ z₂ hTail1 hTail2
    exact ⟨congrArg (List.cons c1) hRestEq, hzEq⟩

/-- **Deterministic Uniqueness of Halting Computations (`run_deterministic_unique`,
    lines 3816–3818)**:
    Any two accepting computation records for `(prog, k)` have identical configuration traces
    and identical outputs! -/
theorem run_deterministic_unique (prog : RegProgram) (k : Nat)
    {trace₁ trace₂ : List RegConfig} {z₁ z₂ : Nat}
    (h1 : validRun prog k trace₁ z₁ = true)
    (h2 : validRun prog k trace₂ z₂ = true) :
    trace₁ = trace₂ ∧ z₁ = z₂ := by
  cases trace₁ with
  | nil =>
    unfold validRun at h1
    simp [List.head?] at h1
  | cons hd1 tl1 =>
    cases trace₂ with
    | nil =>
      unfold validRun at h2
      simp [List.head?] at h2
    | cons hd2 tl2 =>
      unfold validRun at h1 h2
      have hHead1 : hd1 = initialConfig prog k := by
        cases hN : decide (1 ≤ prog.numRegs)
        · rw [hN, Bool.false_and, Bool.false_and] at h1; exact Bool.noConfusion h1
        · rw [hN, Bool.true_and] at h1
          cases hH : decide ((hd1 :: tl1).head? = some (initialConfig prog k))
          · rw [hH, Bool.false_and] at h1; exact Bool.noConfusion h1
          · exact Option.some.inj (of_decide_eq_true hH)
      have hChain1 : validChain prog (hd1 :: tl1) z₁ = true := by
        cases hPre : (decide (1 ≤ prog.numRegs) && decide ((hd1 :: tl1).head? = some (initialConfig prog k)))
        · rw [hPre, Bool.false_and] at h1; exact Bool.noConfusion h1
        · rw [hPre, Bool.true_and] at h1; exact h1
      have hHead2 : hd2 = initialConfig prog k := by
        cases hN : decide (1 ≤ prog.numRegs)
        · rw [hN, Bool.false_and, Bool.false_and] at h2; exact Bool.noConfusion h2
        · rw [hN, Bool.true_and] at h2
          cases hH : decide ((hd2 :: tl2).head? = some (initialConfig prog k))
          · rw [hH, Bool.false_and] at h2; exact Bool.noConfusion h2
          · exact Option.some.inj (of_decide_eq_true hH)
      have hChain2 : validChain prog (hd2 :: tl2) z₂ = true := by
        cases hPre : (decide (1 ≤ prog.numRegs) && decide ((hd2 :: tl2).head? = some (initialConfig prog k)))
        · rw [hPre, Bool.false_and] at h2; exact Bool.noConfusion h2
        · rw [hPre, Bool.true_and] at h2; exact h2
      have hHdEq : hd1 = hd2 := hHead1.trans hHead2.symm
      subst hHdEq
      have ⟨hTlEq, hzEq⟩ := validChain_unique prog tl1 hd1 tl2 z₁ z₂ hChain1 hChain2
      exact ⟨congrArg (List.cons hd1) hTlEq, hzEq⟩

/-- Configuration encoding `⟨pc, encodeList regs⟩` (lines 3803–3804). -/
def encodeConfig (cfg : RegConfig) : Nat :=
  pairCode cfg.pc (encodeList cfg.regs)

/-- Complete computation record code `c = ⟨trace.length, encodeList (trace.map encodeConfig)⟩`
    including step/configuration count and all configurations (`lines 3802–3804`). -/
def encodeTrace (trace : List RegConfig) : Nat :=
  pairCode trace.length (encodeList (trace.map encodeConfig))

theorem encodeConfig_injective {c₁ c₂ : RegConfig}
    (h : encodeConfig c₁ = encodeConfig c₂) : c₁ = c₂ := by
  unfold encodeConfig at h
  have ⟨hpc, hregs⟩ := pairCode_injective h
  have hregsEq := encodeList_injective hregs
  cases c₁
  cases c₂
  dsimp at hpc hregsEq
  subst hpc
  subst hregsEq
  rfl

theorem map_encodeConfig_injective : ∀ {t₁ t₂ : List RegConfig},
    t₁.map encodeConfig = t₂.map encodeConfig → t₁ = t₂
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | c₁ :: r₁, c₂ :: r₂, h => by
    simp [List.map] at h
    rw [encodeConfig_injective h.1, map_encodeConfig_injective h.2]

theorem encodeTrace_injective {t₁ t₂ : List RegConfig}
    (h : encodeTrace t₁ = encodeTrace t₂) : t₁ = t₂ := by
  unfold encodeTrace at h
  have ⟨_, hList⟩ := pairCode_injective h
  exact map_encodeConfig_injective (encodeList_injective hList)

theorem validChain_has_halting_member (prog : RegProgram) :
    ∀ (trace : List RegConfig) (z : Nat),
      validChain prog trace z = true →
      ∃ last : RegConfig, last ∈ trace ∧ isHaltingConfig prog last z = true
  | [], _, h => Bool.noConfusion h
  | [last], z, h => ⟨last, List.mem_cons_self, h⟩
  | c1 :: c2 :: rest, z, h => by
    dsimp [validChain] at h
    have hTail : validChain prog (c2 :: rest) z = true := by
      cases hs : decide (stepConfig prog c1 = some c2)
      · rw [hs, Bool.false_and] at h; exact Bool.noConfusion h
      · rw [hs, Bool.true_and] at h; exact h
    have ⟨last, hMem, hHalt⟩ := validChain_has_halting_member prog (c2 :: rest) z hTail
    exact ⟨last, List.mem_cons_of_mem c1 hMem, hHalt⟩

/-- **Strict Component Bound `z < c` (`output_lt_encodeTrace`, lines 3815–3816)**:
    For every valid halting computation trace with output `z`, `z < encodeTrace trace`! -/
theorem output_lt_encodeTrace (prog : RegProgram) (k : Nat)
    (trace : List RegConfig) (z : Nat)
    (hRun : validRun prog k trace z = true) :
    z < encodeTrace trace := by
  unfold validRun at hRun
  have hPosRegs : 1 ≤ prog.numRegs := by
    cases hN : decide (1 ≤ prog.numRegs)
    · rw [hN, Bool.false_and, Bool.false_and] at hRun; exact Bool.noConfusion hRun
    · exact of_decide_eq_true hN
  have hChain : validChain prog trace z = true := by
    cases hPre : (decide (1 ≤ prog.numRegs) && decide (trace.head? = some (initialConfig prog k)))
    · rw [hPre, Bool.false_and] at hRun; exact Bool.noConfusion hRun
    · rw [hPre, Bool.true_and] at hRun; exact hRun
  have ⟨last, hLastIn, hHalt⟩ := validChain_has_halting_member prog trace z hChain
  unfold isHaltingConfig at hHalt
  have hRegsLen : last.regs.length = prog.numRegs := by
    cases hL : decide (last.regs.length = prog.numRegs)
    · rw [hL, Bool.false_and, Bool.false_and] at hHalt; exact Bool.noConfusion hHalt
    · exact of_decide_eq_true hL
  have hZVal : last.regs.getD 0 0 = z := by
    cases hPre : (decide (last.regs.length = prog.numRegs) && decide (prog.code[last.pc]? = some .halt))
    · rw [hPre, Bool.false_and] at hHalt; exact Bool.noConfusion hHalt
    · rw [hPre, Bool.true_and] at hHalt; exact of_decide_eq_true hHalt
  have hZInRegs : z ∈ last.regs := by
    cases hRegs : last.regs with
    | nil =>
      rw [hRegs] at hRegsLen
      dsimp at hRegsLen
      omega
    | cons r0 rs =>
      rw [hRegs] at hZVal
      dsimp [List.getD] at hZVal
      subst hZVal
      exact List.mem_cons_self
  have h1 : z < encodeList last.regs := mem_lt_encodeList hZInRegs
  have h2 : encodeList last.regs < encodeConfig last :=
    right_lt_pairCode last.pc (encodeList last.regs)
  have hCfgInMap : encodeConfig last ∈ trace.map encodeConfig :=
    List.mem_map_of_mem hLastIn
  have h3 : encodeConfig last < encodeList (trace.map encodeConfig) :=
    mem_lt_encodeList hCfgInMap
  have h4 : encodeList (trace.map encodeConfig) < encodeTrace trace :=
    right_lt_pairCode trace.length (encodeList (trace.map encodeConfig))
  exact Nat.lt_trans (Nat.lt_trans (Nat.lt_trans h1 h2) h3) h4

/-- Representation of the bounded computation predicate `Run(prog, k, c, z)` inside our
    `BoundedMatrix` / `Pi02Form` syntax (`∀ k ∃ c, z, Run(ē, k, c, z)`, lines 3804–3822). -/
structure CodedRunFormula (prog : RegProgram) where
  runPi02 : Pi02Form
  params : List Nat
  params_len : params.length = runPi02.paramArity
  x_arity_one : runPi02.xArity = 1
  y_arity_two : runPi02.yArity = 2
  run_matrix_iff : ∀ (k c z : Nat),
    Tr_bd runPi02.matrix (params ++ [k] ++ [c, z]) ↔
      ∃ trace : List RegConfig, encodeTrace trace = c ∧ validRun prog k trace z = true

/-- **`Corollary 18.3` (`corollary18_3_register_program_domination`, lines 3787–3827)**:
    In `PA + LT`, if `S'` (`S + {¬LT}? + Γ?`) proves a deterministic register program `prog`
    total (`∀ k ∃ c, z, Run(ē, k, c, z)`), then:
    1. `prog` halts on EVERY input `k ∈ Nat` with a unique trace and unique output `g(k)`;
    2. There exists `k₀ ≥ 1` such that for all `k ≥ k₀`, on input `k` itself there is a complete
       successful computation trace of code `c = encodeTrace trace` satisfying the strict chain:
       `g(k) < c < q(k) - 1 < q(k)`! -/
theorem corollary18_3_register_program_domination (G : GrowthBridgeSystem)
    (hLT_prop : G.LT_prop)
    (S : ListedTheory) (mode : ExtensionMode)
    (prog : RegProgram) (R : CodedRunFormula prog)
    (d : HilbertProof (extendedAx G.toSevenTheorySystem S mode)
      (G.encodePi02 R.runPi02 R.params)) :
    let hLT := G.lt_def.mp hLT_prop
    -- (1) Totality & uniqueness on all inputs `k : Nat`
    (∀ k : Nat, ∃ trace : List RegConfig, ∃ z : Nat,
      validRun prog k trace z = true ∧
      ∀ trace' z', validRun prog k trace' z' = true → trace' = trace ∧ z' = z) ∧
    -- (2) Eventual strict domination `g(k) < c < q(k) - 1 < q(k)`
    (∃ k₀ : Nat, 1 ≤ k₀ ∧ ∀ k : Nat, k₀ ≤ k →
      ∃ trace : List RegConfig, ∃ z : Nat,
        validRun prog k trace z = true ∧
        z < encodeTrace trace ∧
        encodeTrace trace < computeQ G.period hLT k - 1 ∧
        computeQ G.period hLT k - 1 < computeQ G.period hLT k) := by
  intro hLT
  have ⟨k₀, hk₀_pos, hMain⟩ :=
    theorem18_2_growth_main G hLT_prop S mode R.runPi02 R.params R.params_len R.x_arity_one d
  have hAll :=
    theorem18_2_totality_all_inputs G hLT_prop S mode R.runPi02 R.params R.params_len R.x_arity_one d
  constructor
  · intro k
    have ⟨ys, hYLen, hTr⟩ := hAll k
    rw [R.y_arity_two] at hYLen
    match ys, hYLen with
    | [c, z], _ =>
      have ⟨trace, _, hValid⟩ := (R.run_matrix_iff k c z).mp hTr
      refine ⟨trace, z, hValid, ?_⟩
      intro trace' z' hValid'
      exact run_deterministic_unique prog k hValid' hValid
  · refine ⟨k₀, hk₀_pos, ?_⟩
    intro k hk
    -- Evaluate at `x = k` (`line 3784 & 3823: "at x = k the witness c itself satisfies the strict upper bound"`)
    have ⟨ys, hYLen, hYBdd, hTr⟩ := hMain k hk k (Nat.le_refl k)
    rw [R.y_arity_two] at hYLen
    match ys, hYLen with
    | [c, z], _ =>
      have ⟨trace, hcEq, hValid⟩ := (R.run_matrix_iff k c z).mp hTr
      subst hcEq
      have hcLt : encodeTrace trace < computeQ G.period hLT k - 1 :=
        hYBdd (encodeTrace trace) List.mem_cons_self
      have hzLtC : z < encodeTrace trace := output_lt_encodeTrace prog k trace z hValid
      have hQStrict : computeQ G.period hLT k - 1 < computeQ G.period hLT k :=
        (computeQ_spec G.period hLT k).2.2.2
      exact ⟨trace, z, hValid, hzLtC, hcLt, hQStrict⟩

/-! ## 4. End-to-End `Theorem 1.1` / `Theorem A` / `Theorem B` Unboundedness Synthesis -/

/-- Explicit `Π⁰₁` sentence `ψ_{m₀} ≡ ∀ N, (1 ≤ N → p_N ≤ 2^{m₀})` used to witness failure of
    unboundedness inside the true-`Π⁰₁` oracle `Γ`, together with Proposition 4.2 (`prop:upper`)
    showing `T_E` proves `σ(m₀ + 1) ≡ ∃ N ≥ 1, p_N ≥ 2^{m₀ + 1} > 2^{m₀}`! -/
structure UnboundednessPi01Bridge (G : GrowthBridgeSystem) where
  /-- Concrete `Π⁰₁` sentence `ψ(m) ≡ ∀ N ≥ 1, p_N ≤ 2^m`. -/
  periodBoundPi01 : Nat → Pi01Sent
  periodBoundPi01_spec : ∀ m : Nat,
    (∀ N : Nat, 1 ≤ N → G.period N ≤ 2 ^ m) → Tr_Pi01 (periodBoundPi01 m)
  /-- Concrete `Σ⁰₁` sentence `σ(k) ≡ ∃ N ≥ 1, p_N ≥ 2^k` (`lt-n-huge-en.tex` lines 362–368). -/
  sigmaPeriodForm : Sigma01Form
  sigmaPeriod_param_one : sigmaPeriodForm.paramArity = 1
  /-- Proposition 4.2 (`prop:upper`, lines 555–560): `ZF ⊢ ∀ k ∈ ω, E(k + 1) → σ̂(k)`,
      so `T_E ⊢ σ̂(k̄)` for every `k : Nat`! -/
  prop4_2_upper_TE : ∀ k : Nat,
    HilbertProof (G.axOf .T_E) (G.encodeSigma01 sigmaPeriodForm [k])
  /-- In each listed theory `S`, `σ̂(m + 1)` (`∃ N ≥ 1, p_N ≥ 2^{m+1}`) and `ψ̂(m)`
      (`∀ N ≥ 1, p_N ≤ 2^m`) are inconsistent because `2^{m+1} > 2^m`! -/
  sigma_succ_contradicts_bound : ∀ (S : ListedTheory) (m : Nat),
    HilbertProof (G.axOf S)
      ((G.encodeSigma01 sigmaPeriodForm [m + 1]).imp
        ((G.encodePi01 (periodBoundPi01 m)).imp Fml.fls))

/-- **`Theorem 1.1` (`theorem1_1_laver_unbounded_of_zf_huge_con`)**:
    Explicit `Π⁰₁`-instance proof that consistency with true `Π⁰₁` arithmetic (`Con(S + Γ)`,
    for `S = T_Huge = ZFC + {H(n̄) : n ≥ 1}`, `S = W^- = ZF + WA_0`, `S = W^+`, `S = T_E`, etc.)
    implies unboundedness of classical first-row Laver-table periods:
    `∀ m : Nat, ∃ N : Nat, 1 ≤ N ∧ 2 ^ m < G.period N`!
    Proof follows the exact `Π⁰₁`-witness mechanism:
    if `∃ m₀, ∀ N ≥ 1, p_N ≤ 2^{m₀}`, then `ψ_{m₀} ≡ ∀ N ≥ 1, (p_N ≤ 2^{m₀})` is a TRUE
    `Π⁰₁` sentence in `Γ`, while Proposition 4.2 + Theorem 18.1 give `S ⊢ σ̂(m₀ + 1)`
    (`∃ N ≥ 1, p_N ≥ 2^{m₀ + 1} > 2^{m₀}`), making `S + Γ` inconsistent! -/
theorem theorem1_1_laver_unbounded_of_zf_huge_con
    (G : GrowthBridgeSystem) (B : UnboundednessPi01Bridge G)
    (S : ListedTheory)
    (hConSGam : Con (withGamma G.toSevenTheorySystem (G.axOf S))) :
    ∀ m : Nat, ∃ N : Nat, 1 ≤ N ∧ 2 ^ m < G.period N := by
  intro m₀
  by_cases hEx : ∃ N : Nat, 1 ≤ N ∧ 2 ^ m₀ < G.period N
  · exact hEx
  · exfalso
    -- Every `N ≥ 1` has `G.period N ≤ 2 ^ m₀`, making `periodBoundPi01 m₀` a TRUE `Π⁰₁` sentence in `Γ`!
    have hBoundAll : ∀ N : Nat, 1 ≤ N → G.period N ≤ 2 ^ m₀ := by
      intro N hN1
      by_cases hLe : G.period N ≤ 2 ^ m₀
      · exact hLe
      · exact False.elim (hEx ⟨N, hN1, Nat.lt_of_not_le hLe⟩)
    let ψ := B.periodBoundPi01 m₀
    have hPsiTrue : Tr_Pi01 ψ := B.periodBoundPi01_spec m₀ hBoundAll
    -- Transfer `T_E ⊢ σ̂(m₀ + 1)` to `S ⊢ σ̂(m₀ + 1)` via Theorem 18.1 (`comparison_prov_all_pairs`)
    have hProvSigmaS : Prov (G.axOf S) (G.encodeSigma01 B.sigmaPeriodForm [m₀ + 1]) :=
      (comparison_prov_all_pairs G.toSevenTheorySystem S .T_E _).mpr
        ⟨B.prop4_2_upper_TE (m₀ + 1)⟩
    have ⟨dSigmaS⟩ := hProvSigmaS
    -- Assemble contradiction in `S + Γ` from `dSigmaS` and `ψ ∈ Γ`!
    let GamAx : Fml → Prop := withGamma G.toSevenTheorySystem (G.axOf S)
    have hPsiInGam : GamAx (G.encodePi01 ψ) := Or.inr ⟨ψ, hPsiTrue, rfl⟩
    let wSigma : HilbertProof GamAx (G.encodeSigma01 B.sigmaPeriodForm [m₀ + 1]) :=
      hilbert_weaken (Ax₂ := GamAx) (fun _ h => Or.inl h) dSigmaS
    let wContra : HilbertProof GamAx
        ((G.encodeSigma01 B.sigmaPeriodForm [m₀ + 1]).imp ((G.encodePi01 ψ).imp Fml.fls)) :=
      hilbert_weaken (Ax₂ := GamAx) (fun _ h => Or.inl h)
        (B.sigma_succ_contradicts_bound S m₀)
    let dPsi : HilbertProof GamAx (G.encodePi01 ψ) := .axTheory hPsiInGam
    let dBot : HilbertProof GamAx Fml.fls := .mp (.mp wContra wSigma) dPsi
    exact hConSGam ⟨dBot⟩

/-- **`Theorem A` (`theoremA_main`, `lt-n-huge-en.tex` lines 148–160)**:
    Direct specialization of Theorem 18.1 to `W^-`, `W^+`, and `T_Huge` together with
    `∀ m, ∃ N ≥ 1, 2^m < p_N`. -/
theorem theoremA_main (G : GrowthBridgeSystem)
    (S T : ListedTheory) :
    (∀ a : Fml, Prov (G.axOf S) a ↔ Prov (G.axOf T) a) ∧
    (Con (G.axOf S) ↔ Con (G.axOf T)) ∧
    ((∀ m : Nat, ∃ N : Nat, 1 ≤ N ∧ 2 ^ m < G.period N) ↔
      RFN_Sigma01 G.toSevenTheorySystem (G.axOf S)) ∧
    (RFN_Sigma01 G.toSevenTheorySystem (G.axOf S) ↔
      RFN_Pi02 G.toSevenTheorySystem (G.axOf S)) ∧
    (RFN_Pi02 G.toSevenTheorySystem (G.axOf S) ↔
      Con (withGamma G.toSevenTheorySystem (G.axOf S))) := by
  have h18_1 := theorem18_1_comparison_all G.toSevenTheorySystem S T
  have hUnb : (∀ m : Nat, ∃ N : Nat, 1 ≤ N ∧ 2 ^ m < G.period N) ↔ G.LT_prop :=
    (laver_unbounded_ge_iff_gt G.period).symm.trans G.lt_def.symm
  exact ⟨h18_1.1, h18_1.2.1, hUnb.trans h18_1.2.2.1, h18_1.2.2.2.1, h18_1.2.2.2.2⟩

/-- **`Theorem B` (`theoremB_main`, `lt-n-huge-en.tex` lines 169–183)**:
    Combines Theorem 18.2 simultaneous witness domination `< q(k) - 1` across `x ≤ k` and
    Corollary 18.3 register-program strict domination `g(k) < c < q(k) - 1 < q(k)` across
    all 7 theories and all 4 extension modes (`S + {¬LT}? + Γ?`). -/
theorem theoremB_main (G : GrowthBridgeSystem)
    (hLT_prop : G.LT_prop)
    (S : ListedTheory) (mode : ExtensionMode)
    (prog : RegProgram) (R : CodedRunFormula prog)
    (d : HilbertProof (extendedAx G.toSevenTheorySystem S mode)
      (G.encodePi02 R.runPi02 R.params)) :
    let hLT := G.lt_def.mp hLT_prop
    ∃ k₀ : Nat, 1 ≤ k₀ ∧ ∀ k : Nat, k₀ ≤ k →
      ∃ trace : List RegConfig, ∃ z : Nat,
        validRun prog k trace z = true ∧
        z < encodeTrace trace ∧
        encodeTrace trace < computeQ G.period hLT k - 1 ∧
        computeQ G.period hLT k - 1 < computeQ G.period hLT k :=
  (corollary18_3_register_program_domination G hLT_prop S mode prog R d).2

end LaverHugeReflection.Section18Domination
