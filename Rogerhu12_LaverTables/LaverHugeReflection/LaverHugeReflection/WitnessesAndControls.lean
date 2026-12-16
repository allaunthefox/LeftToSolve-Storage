/-
  LaverHugeReflection/WitnessesAndControls.lean
  Concrete `rfl`-verified computational witnesses and 8 formal falsification /
  negative-control theorems (`neg_ctrl_1` .. `neg_ctrl_8`) in zero-Mathlib (`Init`-only) Lean 4:
  - Concrete `rfl` classical Laver-table witnesses (`A_1..A_4`, row 1 of `A_2 = [2, 0, 2, 0]`,
    `p_1 = 1, p_2 = 2, p_3 = 4, p_4 = 4`, `q(0) = 1, q(1) = 2, q(2) = 3`, `j_*(0) = q(1) - 1 = 1`).
  - Concrete `rfl` deterministic Minsky register-machine executions (`doubleRegProgram`,
    `constRegProgram C` proved halting with output `C` on ALL inputs `k : Nat`, and `g(k) < c`).
  - Concrete `rfl` bounded-arithmetic `dischargePremisesSigma01` / `dischargePremisesPi02` checks.
  - Self-contained zero-Mathlib proof of Zorn's Lemma (`zorn_partial_order`) & existence of a
    nonprincipal ultrafilter on `Nat` (`exists_nonprincipal_ultrafilter_nat`).
  - 8 Formal Negative Controls:
    1. `neg_ctrl_1_loeb_fails_on_non_re_oracle` (line 3738: failure of Löb on `S + Γ` when `□p → □□p` fails)
    2. `neg_ctrl_2_no_uniform_threshold_across_programs` (line 3833: constant programs defeat uniform `k_0`)
    3. `neg_ctrl_3_U1_proves_q_total_escaping_q_domination` (lines 3834–3838: `U_1` computes `q` itself)
    4. `neg_ctrl_4_identity_not_image_tau_without_normality` (line 2878: `[x ↦ x] ≠ j''τ` without normality)
    5. `neg_ctrl_5_below_crit_moved_without_kappa_completeness` (line 2869: `< κ` moved without `< κ`-completeness)
    6. `neg_ctrl_6_no_upward_con_implication_goedel2` (lines 3541–3544: no `PA`-provable upward `Con(T) → Con(T')`)
    7. `neg_ctrl_7_bare_con_does_not_imply_LT` (lines 164–165, 3847–3850: `Con(PA + Con(S) + ¬LT)` holds under `Con(PA + LT)`)
    8. `neg_ctrl_8_n0_principal_ultrafilter_at_tau` (line 2812: `n = 0` allows trivial principal normal fine ultrafilter)
-/

import LaverHugeReflection.Section14Hugeness
import LaverHugeReflection.Section17And18Reflection
import LaverHugeReflection.Section18WitnessDomination

namespace LaverHugeReflection.WitnessesAndControls

open LaverHugeReflection.Section14
open LaverHugeReflection.Section17And18
open LaverHugeReflection.Section18Domination

/-! ## 1. Concrete `rfl` Classical Laver-Table & Premise-Discharge Witnesses -/

/-- `lt-n-huge-en.tex` line 102: "For instance, the first row of `A_2` reads `2, 0, 2, 0`." -/
theorem witness_laver_A2_row1 :
    [laverMul 2 1 1, laverMul 2 1 2, laverMul 2 1 3, laverMul 2 1 0] = [2, 0, 2, 0] :=
  rfl

/-- Exact first-row periods `p_1 = 1, p_2 = 2, p_3 = 4, p_4 = 4, p_5 = 8` verified in-kernel by `rfl`
    (matching Lemma 3.1: `p_{n+1} ∈ {p_n, 2 p_n}`, with first plateau at `p_3 = p_4 = 4`!). -/
theorem witness_laver_periods_1_to_5 :
    (laverPeriod 1, laverPeriod 2, laverPeriod 3, laverPeriod 4, laverPeriod 5) = (1, 2, 4, 4, 8) :=
  rfl

/-- First row of `A_3` (size 8): `2, 4, 6, 0, 2, 4, 6, 0` (period 4). -/
theorem witness_laver_A3_row1 :
    [laverMul 3 1 1, laverMul 3 1 2, laverMul 3 1 3, laverMul 3 1 4,
     laverMul 3 1 5, laverMul 3 1 6, laverMul 3 1 7, laverMul 3 1 0] =
    [2, 4, 6, 0, 2, 4, 6, 0] :=
  rfl

/-- First row of `A_4` (size 16) columns `1..4`: `2, 12, 14, 0` (period 4). -/
theorem witness_laver_A4_row1_cycle :
    [laverMul 4 1 1, laverMul 4 1 2, laverMul 4 1 3, laverMul 4 1 4] = [2, 12, 14, 0] :=
  rfl

/-- Exact values `q(0) = 1, q(1) = 2, q(2) = 3` and `j_*(0) = q(1) - 1 = 1` (line 498). -/
theorem witness_q_thresholds_0_to_3 :
    (leastLevelAux laverPeriod (2 ^ 0) 1 4,
     leastLevelAux laverPeriod (2 ^ 1) 1 4,
     leastLevelAux laverPeriod (2 ^ 2) 1 4,
     leastLevelAux laverPeriod (2 ^ 3) 1 4,
     leastLevelAux laverPeriod (2 ^ 1) 1 4 - 1) = (1, 2, 3, 5, 1) :=
  rfl

/-- Concrete `rfl` check of `dischargePremisesPi02` on two true `Π⁰₁` premises (`z ≤ z`, `0 ≤ z`)
    and bounded matrix `x < y`. -/
def sampleTheta : Pi02Form :=
  { paramArity := 0
    xArity := 1
    yArity := 1
    matrix := .lt (.fvar 0) (.fvar 1) }

def sampleTruePi01_A : Pi01Sent :=
  { arity := 1
    matrix := .le (.fvar 0) (.fvar 0) }

def sampleTruePi01_B : Pi01Sent :=
  { arity := 1
    matrix := .le (.const 0) (.fvar 0) }

theorem witness_discharge_pi02_eval :
    (evalMatrix (dischargePremisesSigma01 [sampleTruePi01_A, sampleTruePi01_B]).matrix [5, 9] [],
     evalMatrix (dischargePremisesPi02 sampleTheta [sampleTruePi01_A, sampleTruePi01_B]).matrix
       [3, 4, 5, 9] [],
     evalMatrix (dischargePremisesPi02 sampleTheta [sampleTruePi01_A, sampleTruePi01_B]).matrix
       [3, 2, 5, 9] []) = (false, true, false) :=
  rfl

/-! ## 2. Concrete Minsky Register-Machine Witnesses (`doubleRegProgram`, `constRegProgram`) -/

/-- Bounded fuel trace simulator producing the exact configuration trace from `cfg`. -/
def execFuel (prog : RegProgram) : Nat → RegConfig → List RegConfig
  | 0, cfg => [cfg]
  | fuel + 1, cfg =>
    match stepConfig prog cfg with
    | none => [cfg]
    | some next => cfg :: execFuel prog fuel next

def runTrace (prog : RegProgram) (fuel k : Nat) : List RegConfig :=
  execFuel prog fuel (initialConfig prog k)

/-- Deterministic register program computing `g(k) = 2k` using 3 registers
    (`reg 0`: input/output, `reg 1`: accumulator, `reg 2`: constant `0` for unconditional jumps). -/
def doubleRegProgram : RegProgram :=
  { numRegs := 3
    code := [
      .jzdec 0 4,  -- 0: if reg 0 == 0 goto 4; else reg 0 -= 1
      .inc 1,      -- 1: reg 1 += 1
      .inc 1,      -- 2: reg 1 += 1
      .jzdec 2 0,  -- 3: unconditional jump to 0 (reg 2 == 0)
      .jzdec 1 7,  -- 4: if reg 1 == 0 goto 7 (halt); else reg 1 -= 1
      .inc 0,      -- 5: reg 0 += 1
      .jzdec 2 4,  -- 6: unconditional jump to 4 (reg 2 == 0)
      .halt        -- 7: halt with 2k in reg 0
    ] }

theorem witness_double_runs_0_to_3 :
    (validRun doubleRegProgram 0 (runTrace doubleRegProgram 2 0) 0,
     validRun doubleRegProgram 1 (runTrace doubleRegProgram 12 1) 2,
     validRun doubleRegProgram 2 (runTrace doubleRegProgram 22 2) 4,
     validRun doubleRegProgram 3 (runTrace doubleRegProgram 32 3) 6) =
    (true, true, true, true) :=
  rfl

theorem witness_double_strict_code_bound :
    0 < encodeTrace (runTrace doubleRegProgram 2 0) ∧
    2 < encodeTrace (runTrace doubleRegProgram 12 1) ∧
    4 < encodeTrace (runTrace doubleRegProgram 22 2) ∧
    6 < encodeTrace (runTrace doubleRegProgram 32 3) :=
  ⟨output_lt_encodeTrace doubleRegProgram 0 _ 0 rfl,
   output_lt_encodeTrace doubleRegProgram 1 _ 2 rfl,
   output_lt_encodeTrace doubleRegProgram 2 _ 4 rfl,
   output_lt_encodeTrace doubleRegProgram 3 _ 6 rfl⟩

/-- Concrete `rfl` pairCode & encodeConfig numerical check (`⟨2, 3⟩ = 2^2 * (2*3 + 1) = 28`). -/
theorem witness_pairCode_exact_rfl :
    (pairCode 2 3, encodeList [1, 0], encodeConfig { pc := 0, regs := [2] }) =
    (28, 6, 9) :=
  rfl

/-- Constant register program `constRegProgram C` computing `g_C(k) = C` for all inputs `k : Nat`
    (`numRegs = 2`, `reg 1` stays `0` for unconditional jumps):
    - `pc 0`: `jzdec 0 2` (clear `reg 0` to `0`; once `0`, jump to `pc 2`)
    - `pc 1`: `jzdec 1 0` (jump back to `pc 0`)
    - `pc 2 .. C + 1`: `C` copies of `inc 0`
    - `pc C + 2`: `halt`! -/
def constRegProgram (C : Nat) : RegProgram :=
  { numRegs := 2
    code := [.jzdec 0 2, .jzdec 1 0] ++ List.replicate C (.inc 0) ++ [.halt] }

/-- Explicit configuration list for the clearing phase (`reg 0` from `m` down to `0`). -/
def clearTrace : Nat → List RegConfig
  | 0 => [{ pc := 0, regs := [0, 0] }]
  | m + 1 =>
    { pc := 0, regs := [m + 1, 0] } ::
    { pc := 1, regs := [m, 0] } ::
    clearTrace m

/-- Explicit configuration list for the `inc 0` phase (`i` steps remaining from current value `acc`). -/
def incTrace (C : Nat) : Nat → Nat → List RegConfig
  | 0, acc => [{ pc := 2 + acc, regs := [acc, 0] }]
  | rem + 1, acc =>
    { pc := 2 + acc, regs := [acc, 0] } ::
    incTrace C rem (acc + 1)

/-- Full explicit execution trace of `constRegProgram C` on arbitrary input `k : Nat`. -/
def constFullTrace (C k : Nat) : List RegConfig :=
  clearTrace k ++ incTrace C C 0

theorem constCode_get_0 (C : Nat) :
    (constRegProgram C).code[0]? = some (.jzdec 0 2) := rfl

theorem constCode_get_1 (C : Nat) :
    (constRegProgram C).code[1]? = some (.jzdec 1 0) := rfl

theorem getElem?_append_left {α : Type} (xs ys : List α) {i : Nat} (hi : i < xs.length) :
    (xs ++ ys)[i]? = xs[i]? := by
  induction xs generalizing i with
  | nil => exact False.elim (Nat.not_lt_zero i hi)
  | cons x tl ih =>
    cases i with
    | zero => rfl
    | succ i' =>
      dsimp
      exact ih (Nat.lt_of_succ_lt_succ hi)

theorem getElem?_append_right {α : Type} (xs ys : List α) (k : Nat) :
    (xs ++ ys)[xs.length + k]? = ys[k]? := by
  induction xs with
  | nil => simp
  | cons x tl ih =>
    have hEq : (x :: tl).length + k = (tl.length + k) + 1 := by
      simp [List.length, Nat.add_right_comm, Nat.add_assoc]
    rw [List.cons_append, hEq]
    exact ih

theorem getElem?_replicate_self {α : Type} (a : α) :
    ∀ (n i : Nat), i < n → (List.replicate n a)[i]? = some a
  | 0, i, hi => False.elim (Nat.not_lt_zero i hi)
  | _ + 1, 0, _ => rfl
  | n + 1, i + 1, hi => getElem?_replicate_self a n i (Nat.lt_of_succ_lt_succ hi)

theorem constCode_get_inc (C acc : Nat) (h : acc < C) :
    (constRegProgram C).code[2 + acc]? = some (.inc 0) := by
  let pre : List RegInstr := [.jzdec 0 2, .jzdec 1 0]
  let post : List RegInstr := List.replicate C (.inc 0) ++ [.halt]
  have hStep1 : (pre ++ post)[pre.length + acc]? = post[acc]? :=
    getElem?_append_right pre post acc
  have hRepLen : acc < (List.replicate C (RegInstr.inc 0)).length := by
    rw [List.length_replicate]; exact h
  have hStep2 : post[acc]? = (List.replicate C (.inc 0))[acc]? :=
    getElem?_append_left (List.replicate C (RegInstr.inc 0)) [RegInstr.halt] hRepLen
  have hStep3 : (List.replicate C (RegInstr.inc 0))[acc]? = some (.inc 0) :=
    getElem?_replicate_self (RegInstr.inc 0) C acc h
  exact hStep1.trans (hStep2.trans hStep3)

theorem constCode_get_halt (C : Nat) :
    (constRegProgram C).code[2 + C]? = some .halt := by
  let pre : List RegInstr := [.jzdec 0 2, .jzdec 1 0] ++ List.replicate C (.inc 0)
  have hPreLen : pre.length = 2 + C := by
    dsimp [pre]
    rw [List.length_replicate]
    omega
  have hStep : (pre ++ [RegInstr.halt])[pre.length + 0]? = ([RegInstr.halt])[0]? :=
    getElem?_append_right pre [.halt] 0
  rw [hPreLen, Nat.add_zero] at hStep
  exact hStep

theorem validChain_incTrace (C : Nat) :
    ∀ (rem acc : Nat), acc + rem = C →
      validChain (constRegProgram C) (incTrace C rem acc) C = true
  | 0, acc, hSum => by
    have hEq : acc = C := by omega
    subst hEq
    dsimp [incTrace, validChain]
    unfold isHaltingConfig
    have hHalt := constCode_get_halt acc
    have hGet0 : ({ pc := 2 + acc, regs := [acc, 0] } : RegConfig).regs.getD 0 0 = acc := rfl
    have hLen2 : ({ pc := 2 + acc, regs := [acc, 0] } : RegConfig).regs.length =
        (constRegProgram acc).numRegs := rfl
    dsimp only at hHalt ⊢
    rw [hLen2, hHalt, hGet0]
    simp
  | rem + 1, acc, hSum => by
    have hLt : acc < C := by omega
    have hNextHead :
        incTrace C rem (acc + 1) =
        { pc := 2 + (acc + 1), regs := [acc + 1, 0] } :: (incTrace C rem (acc + 1)).tail := by
      cases rem <;> rfl
    dsimp [incTrace]
    rw [hNextHead]
    dsimp [validChain]
    have hStep : stepConfig (constRegProgram C) { pc := 2 + acc, regs := [acc, 0] } =
        some { pc := 2 + (acc + 1), regs := [acc + 1, 0] } := by
      unfold stepConfig
      have hLen : ([acc, 0].length == (constRegProgram C).numRegs) = true := rfl
      rw [hLen]
      dsimp
      rw [constCode_get_inc C acc hLt]
      dsimp
      have hAdd : (2 + acc) + 1 = 2 + (acc + 1) := by omega
      rw [hAdd]
      rfl
    rw [decide_eq_true hStep, Bool.true_and, ← hNextHead]
    exact validChain_incTrace C rem (acc + 1) (by omega)

theorem validChain_clear_and_inc (C : Nat) :
    ∀ k : Nat, validChain (constRegProgram C) (clearTrace k ++ incTrace C C 0) C = true
  | 0 => by
    have hApp : clearTrace 0 ++ incTrace C C 0 = { pc := 0, regs := [0, 0] } :: incTrace C C 0 := rfl
    rw [hApp]
    have hIncHead :
        incTrace C C 0 = { pc := 2, regs := [0, 0] } :: (incTrace C C 0).tail := by
      cases C <;> rfl
    rw [hIncHead]
    dsimp [validChain]
    have hStep0 : stepConfig (constRegProgram C) { pc := 0, regs := [0, 0] } =
        some { pc := 2, regs := [0, 0] } := rfl
    rw [decide_eq_true hStep0, Bool.true_and, ← hIncHead]
    exact validChain_incTrace C C 0 (Nat.zero_add C)
  | m + 1 => by
    have hApp : clearTrace (m + 1) ++ incTrace C C 0 =
        { pc := 0, regs := [m + 1, 0] } ::
        { pc := 1, regs := [m, 0] } ::
        (clearTrace m ++ incTrace C C 0) := rfl
    rw [hApp]
    have hClearHead :
        clearTrace m ++ incTrace C C 0 =
        { pc := 0, regs := [m, 0] } :: (clearTrace m ++ incTrace C C 0).tail := by
      cases m <;> rfl
    dsimp [validChain]
    have hStepA : stepConfig (constRegProgram C) { pc := 0, regs := [m + 1, 0] } =
        some { pc := 1, regs := [m, 0] } := rfl
    rw [decide_eq_true hStepA, Bool.true_and, hClearHead]
    dsimp [validChain]
    have hStepB : stepConfig (constRegProgram C) { pc := 1, regs := [m, 0] } =
        some { pc := 0, regs := [m, 0] } := rfl
    rw [decide_eq_true hStepB, Bool.true_and, ← hClearHead]
    exact validChain_clear_and_inc C m

/-- Universal halting theorem for `constRegProgram C`: on EVERY input `k : Nat`,
    `constRegProgram C` halts deterministically along `constFullTrace C k` with output `C`! -/
theorem constRegProgram_validRun (C k : Nat) :
    validRun (constRegProgram C) k (constFullTrace C k) C = true := by
  unfold validRun constFullTrace
  have hPos : decide (1 ≤ (constRegProgram C).numRegs) = true := rfl
  have hHeadEq : (clearTrace k ++ incTrace C C 0).head? =
      some (initialConfig (constRegProgram C) k) := by
    cases k <;> rfl
  rw [hPos, decide_eq_true hHeadEq, Bool.true_and, Bool.true_and]
  exact validChain_clear_and_inc C k

/-! ## 3. Self-Contained Zero-Mathlib Zorn's Lemma & Nonprincipal Ultrafilter on `Nat` -/

section Zorn

universe w

/-- Partial order structure for Zorn's Lemma (`Init`-only). -/
structure PartialOrd (P : Type w) where
  le : P → P → Prop
  refl : ∀ x, le x x
  trans : ∀ {x y z}, le x y → le y z → le x z
  antisymm : ∀ {x y}, le x y → le y x → x = y

def PartialOrd.lt {P : Type w} (po : PartialOrd P) (x y : P) : Prop :=
  po.le x y ∧ x ≠ y

theorem PartialOrd.lt_irrefl {P : Type w} (po : PartialOrd P) (x : P) : ¬ po.lt x x :=
  fun ⟨_, hne⟩ => hne rfl

theorem PartialOrd.lt_trans {P : Type w} (po : PartialOrd P) {x y z : P}
    (h1 : po.lt x y) (h2 : po.lt y z) : po.lt x z := by
  refine ⟨po.trans h1.1 h2.1, ?_⟩
  intro hEq
  subst hEq
  exact h1.2 (po.antisymm h1.1 h2.1)

def IsChain {P : Type w} (po : PartialOrd P) (C : P → Prop) : Prop :=
  ∀ x y : P, C x → C y → po.le x y ∨ po.le y x

def zornSeg {P : Type w} (po : PartialOrd P) (C : P → Prop) (x : P) : P → Prop :=
  fun y => C y ∧ po.lt y x

/-- Well-foundedness of `po.lt` restricted to a subset `C : P → Prop`. -/
def SubWF {P : Type w} (po : PartialOrd P) (C : P → Prop) : Prop :=
  WellFounded (fun a b : { z : P // C z } => po.lt a.val b.val)

/-- Every non-empty sub-predicate of a `SubWF` set has a `po.lt`-minimal element. -/
theorem SubWF.exists_min {P : Type w} {po : PartialOrd P} {C : P → Prop}
    (hwf : SubWF po C) (Q : { z : P // C z } → Prop) (hEx : ∃ a, Q a) :
    ∃ m : { z : P // C z }, Q m ∧ ∀ b : { z : P // C z }, po.lt b.val m.val → ¬ Q b := by
  have ⟨a₀, ha₀⟩ := hEx
  have hInd : ∀ a : { z : P // C z }, Q a →
      ∃ m : { z : P // C z }, Q m ∧ ∀ b : { z : P // C z }, po.lt b.val m.val → ¬ Q b := by
    intro a
    refine @WellFounded.induction { z : P // C z } (fun u v => po.lt u.val v.val) hwf
      (fun u => Q u → ∃ m, Q m ∧ ∀ b, po.lt b.val m.val → ¬ Q b) a (fun u ih hQu => ?_)
    by_cases hHasSmaller : ∃ b : { z : P // C z }, po.lt b.val u.val ∧ Q b
    · have ⟨b, hbu, hQb⟩ := hHasSmaller
      exact ih b hbu hQb
    · refine ⟨u, hQu, ?_⟩
      intro b hbu hQb
      exact hHasSmaller ⟨b, hbu, hQb⟩
  exact hInd a₀ ha₀

/-- **Zorn's Lemma (`zorn_partial_order`, 100% `Init`-only via well-ordered conforms)**:
    If `P` is nonempty and every chain in `P` has an upper bound, then `P` has a maximal element. -/
theorem zorn_partial_order {P : Type w} (po : PartialOrd P) (inh : Nonempty P)
    (chain_ub : ∀ C : P → Prop, IsChain po C → ∃ b : P, ∀ x : P, C x → po.le x b) :
    ∃ m : P, ∀ y : P, po.le m y → y = m := by
  classical
  by_cases hMax : ∃ m : P, ∀ y : P, po.le m y → y = m
  · exact hMax
  · exfalso
    have ⟨p₀⟩ := inh
    have hNext : ∀ x : P, ∃ y : P, po.lt x y := by
      intro x
      by_cases hEx : ∃ y : P, po.lt x y
      · exact hEx
      · exfalso
        apply hMax
        refine ⟨x, ?_⟩
        intro y hxy
        by_cases hEq : x = y
        · exact hEq.symm
        · exact False.elim (hEx ⟨y, hxy, hEq⟩)
    let strictUb : (P → Prop) → P := fun C =>
      if hC : IsChain po C then
        let b := Classical.choose (chain_ub C hC)
        Classical.choose (hNext b)
      else
        p₀
    have hStrictUb : ∀ (C : P → Prop), IsChain po C → ∀ x : P, C x → po.lt x (strictUb C) := by
      intro C hC x hx
      have hDef : strictUb C = Classical.choose (hNext (Classical.choose (chain_ub C hC))) := by
        dsimp [strictUb]; split
        · rfl
        · next hnC => exact False.elim (hnC hC)
      rw [hDef]
      let b := Classical.choose (chain_ub C hC)
      have hb : po.le x b := Classical.choose_spec (chain_ub C hC) x hx
      have hbt : po.lt b (Classical.choose (hNext b)) := Classical.choose_spec (hNext b)
      refine ⟨po.trans hb hbt.1, ?_⟩
      intro hEq
      rw [← hEq] at hbt
      exact hbt.2 (po.antisymm hbt.1 hb)
    let Good : (P → Prop) → Prop := fun C =>
      IsChain po C ∧ SubWF po C ∧ ∀ x : P, C x → x = strictUb (zornSeg po C x)
    -- Comparability theorem for any two `Good` subsets `C₁, C₂`
    have hComp : ∀ (C₁ C₂ : P → Prop), Good C₁ → Good C₂ →
        ∀ a : { z : P // C₁ z },
          (C₂ a.val ∧ zornSeg po C₁ a.val = zornSeg po C₂ a.val) ∨
          (∀ z : P, C₂ z → po.lt z a.val) := by
      intro C₁ C₂ hG₁ hG₂ a
      refine @WellFounded.induction { z : P // C₁ z } (fun u v => po.lt u.val v.val) hG₁.2.1
        (fun u => (C₂ u.val ∧ zornSeg po C₁ u.val = zornSeg po C₂ u.val) ∨
                  (∀ z : P, C₂ z → po.lt z u.val))
        a (fun u ih => ?_)
      by_cases hSomeRight : ∃ b : { z : P // C₁ z }, po.lt b.val u.val ∧
          ∀ z : P, C₂ z → po.lt z b.val
      · have ⟨b, hbu, hAllLtB⟩ := hSomeRight
        exact Or.inr (fun z hz => po.lt_trans (hAllLtB z hz) hbu)
      · have hAllLeft : ∀ b : { z : P // C₁ z }, po.lt b.val u.val →
            C₂ b.val ∧ zornSeg po C₁ b.val = zornSeg po C₂ b.val := by
          intro b hbu
          cases ih b hbu with
          | inl hL => exact hL
          | inr hR => exact False.elim (hSomeRight ⟨b, hbu, hR⟩)
        by_cases hOut : ∃ z : { w : P // C₂ w }, ¬ zornSeg po C₁ u.val z.val
        · have ⟨z₀, hz₀_not, hz₀_min⟩ := hG₂.2.1.exists_min
            (fun z => ¬ zornSeg po C₁ u.val z.val) hOut
          have hSegEq : zornSeg po C₁ u.val = zornSeg po C₂ z₀.val := by
            funext w
            apply propext
            constructor
            · intro ⟨hC₁w, hlt_wu⟩
              have ⟨hC₂w, hSegW⟩ := hAllLeft ⟨w, hC₁w⟩ hlt_wu
              refine ⟨hC₂w, ?_⟩
              cases hG₂.1 w z₀.val hC₂w z₀.property with
              | inl hw_le_z₀ =>
                refine ⟨hw_le_z₀, ?_⟩
                intro hEq
                rw [hEq] at hC₁w hlt_wu
                exact hz₀_not ⟨hC₁w, hlt_wu⟩
              | inr hz₀_le_w =>
                exfalso
                by_cases hEq : z₀.val = w
                · rw [← hEq] at hC₁w hlt_wu
                  exact hz₀_not ⟨hC₁w, hlt_wu⟩
                · have hz₀_in_seg2 : zornSeg po C₂ w z₀.val :=
                    ⟨z₀.property, hz₀_le_w, hEq⟩
                  have hz₀_in_seg1 : zornSeg po C₁ w z₀.val := by
                    rw [hSegW]; exact hz₀_in_seg2
                  exact hz₀_not ⟨hz₀_in_seg1.1, po.lt_trans hz₀_in_seg1.2 hlt_wu⟩
            · intro ⟨hC₂w, hlt_wz₀⟩
              by_cases hIn : zornSeg po C₁ u.val w
              · exact hIn
              · exact False.elim (hz₀_min ⟨w, hC₂w⟩ hlt_wz₀ hIn)
          have hu_eq : u.val = strictUb (zornSeg po C₁ u.val) := hG₁.2.2 u.val u.property
          have hz₀_eq : z₀.val = strictUb (zornSeg po C₂ z₀.val) := hG₂.2.2 z₀.val z₀.property
          have hValEq : u.val = z₀.val := by
            rw [hu_eq, hz₀_eq, hSegEq]
          refine Or.inl ⟨hValEq ▸ z₀.property, ?_⟩
          rw [← hValEq] at hSegEq
          exact hSegEq
        · refine Or.inr (fun z hz => ?_)
          by_cases hIn : zornSeg po C₁ u.val z
          · exact hIn.2
          · exact False.elim (hOut ⟨⟨z, hz⟩, hIn⟩)
    -- Agreement on overlaps and pairwise inclusion of `Good` sets
    have hSegAgree : ∀ (C₁ C₂ : P → Prop) (x : P),
        Good C₁ → Good C₂ → C₁ x → C₂ x → zornSeg po C₁ x = zornSeg po C₂ x := by
      intro C₁ C₂ x hG₁ hG₂ h1 h2
      cases hComp C₁ C₂ hG₁ hG₂ ⟨x, h1⟩ with
      | inl hL => exact hL.2
      | inr hR => exact False.elim (po.lt_irrefl x (hR x h2))
    have hPairIncl : ∀ (C₁ C₂ : P → Prop), Good C₁ → Good C₂ →
        (∀ x, C₁ x → C₂ x) ∨ (∀ z, C₂ z → C₁ z) := by
      intro C₁ C₂ hG₁ hG₂
      by_cases hSub : ∀ x, C₁ x → C₂ x
      · exact Or.inl hSub
      · refine Or.inr (fun z hz => ?_)
        have ⟨x, hx1, hnx2⟩ : ∃ x, C₁ x ∧ ¬ C₂ x := by
          by_cases hE : ∃ x, C₁ x ∧ ¬ C₂ x
          · exact hE
          · exfalso
            apply hSub
            intro y hy1
            by_cases hy2 : C₂ y
            · exact hy2
            · exact False.elim (hE ⟨y, hy1, hy2⟩)
        have hAllLtX : ∀ w, C₂ w → po.lt w x := by
          cases hComp C₁ C₂ hG₁ hG₂ ⟨x, hx1⟩ with
          | inl hL => exact False.elim (hnx2 hL.1)
          | inr hR => exact hR
        cases hComp C₂ C₁ hG₂ hG₁ ⟨z, hz⟩ with
        | inl hL => exact hL.1
        | inr hR =>
          exfalso
          exact po.lt_irrefl z (po.lt_trans (hAllLtX z hz) (hR x hx1))
    -- Union `U` of all `Good` sets
    let U : P → Prop := fun x => ∃ C : P → Prop, Good C ∧ C x
    have hUChain : IsChain po U := by
      intro x y ⟨C₁, hG₁, hx⟩ ⟨C₂, hG₂, hy⟩
      cases hPairIncl C₁ C₂ hG₁ hG₂ with
      | inl h12 => exact hG₂.1 x y (h12 x hx) hy
      | inr h21 => exact hG₁.1 x y hx (h21 y hy)
    have hUSegEq : ∀ (C : P → Prop) (x : P), Good C → C x →
        zornSeg po U x = zornSeg po C x := by
      intro C x hGC hx
      funext y
      apply propext
      constructor
      · intro ⟨⟨C', hGC', hy'⟩, hlt_yx⟩
        cases hPairIncl C' C hGC' hGC with
        | inl hSub => exact ⟨hSub y hy', hlt_yx⟩
        | inr hSup =>
          have hEq := hSegAgree C' C x hGC' hGC (hSup x hx) hx
          have hIn' : zornSeg po C' x y := ⟨hy', hlt_yx⟩
          rw [hEq] at hIn'
          exact hIn'
      · intro ⟨hy, hlt_yx⟩
        exact ⟨⟨C, hGC, hy⟩, hlt_yx⟩
    have hUWF : SubWF po U := by
      refine ⟨?_⟩
      intro ⟨x, C, hGC, hx⟩
      have hLift : ∀ a : { z : P // C z },
          Acc (fun u v : { z : P // U z } => po.lt u.val v.val) ⟨a.val, ⟨C, hGC, a.property⟩⟩ := by
        intro a
        refine @WellFounded.induction { z : P // C z } (fun u v => po.lt u.val v.val) hGC.2.1
          (fun a => Acc (fun u v : { z : P // U z } => po.lt u.val v.val)
            ⟨a.val, ⟨C, hGC, a.property⟩⟩)
          a (fun a ih => ?_)
        refine Acc.intro _ (fun b hba => ?_)
        have hbInSegU : zornSeg po U a.val b.val := ⟨b.property, hba⟩
        rw [hUSegEq C a.val hGC a.property] at hbInSegU
        have hSubEq : b = ⟨b.val, ⟨C, hGC, hbInSegU.1⟩⟩ := Subtype.ext rfl
        rw [hSubEq]
        exact ih ⟨b.val, hbInSegU.1⟩ hbInSegU.2
      exact hLift ⟨x, hx⟩
    have hUGood : Good U := by
      refine ⟨hUChain, hUWF, ?_⟩
      intro x ⟨C, hGC, hx⟩
      rw [hUSegEq C x hGC hx]
      exact hGC.2.2 x hx
    -- Extend `U` by one more element `uStar = strictUb U` to derive contradiction!
    let uStar : P := strictUb U
    have hAllLtStar : ∀ x : P, U x → po.lt x uStar := hStrictUb U hUChain
    let U' : P → Prop := fun z => U z ∨ z = uStar
    have hU'Chain : IsChain po U' := by
      intro x y hx hy
      cases hx with
      | inl hUx =>
        cases hy with
        | inl hUy => exact hUChain x y hUx hUy
        | inr hEqY => subst hEqY; exact Or.inl (hAllLtStar x hUx).1
      | inr hEqX =>
        subst hEqX
        cases hy with
        | inl hUy => exact Or.inr (hAllLtStar y hUy).1
        | inr hEqY => subst hEqY; exact Or.inl (po.refl uStar)
    have hU'WF : SubWF po U' := by
      refine ⟨?_⟩
      have hLiftU : ∀ a : { z : P // U z },
          Acc (fun u v : { z : P // U' z } => po.lt u.val v.val) ⟨a.val, Or.inl a.property⟩ := by
        intro a
        refine @WellFounded.induction { z : P // U z } (fun u v => po.lt u.val v.val) hUWF
          (fun a => Acc (fun u v : { z : P // U' z } => po.lt u.val v.val)
            ⟨a.val, Or.inl a.property⟩)
          a (fun a ih => ?_)
        refine Acc.intro _ (fun b hba => ?_)
        cases b.property with
        | inl hUb =>
          have hEqB : b = ⟨b.val, Or.inl hUb⟩ := Subtype.ext rfl
          rw [hEqB]
          exact ih ⟨b.val, hUb⟩ hba
        | inr hEqStar =>
          exfalso
          have hltStar : po.lt a.val b.val := hEqStar ▸ hAllLtStar a.val a.property
          exact po.lt_irrefl a.val (po.lt_trans hltStar hba)
      intro z
      cases z.property with
      | inl hUz =>
        have hEqZ : z = ⟨z.val, Or.inl hUz⟩ := Subtype.ext rfl
        rw [hEqZ]
        exact hLiftU ⟨z.val, hUz⟩
      | inr hEqStar =>
        refine Acc.intro z (fun b hbz => ?_)
        cases b.property with
        | inl hUb =>
          have hEqB : b = ⟨b.val, Or.inl hUb⟩ := Subtype.ext rfl
          rw [hEqB]
          exact hLiftU ⟨b.val, hUb⟩
        | inr hEqBStar =>
          exfalso
          rw [hEqStar, hEqBStar] at hbz
          exact po.lt_irrefl uStar hbz
    have hU'Good : Good U' := by
      refine ⟨hU'Chain, hU'WF, ?_⟩
      intro x hx
      cases hx with
      | inl hUx =>
        have hSegSame : zornSeg po U' x = zornSeg po U x := by
          funext y
          apply propext
          constructor
          · intro ⟨hy', hlt_yx⟩
            cases hy' with
            | inl hUy => exact ⟨hUy, hlt_yx⟩
            | inr hEqStar =>
              exfalso
              rw [hEqStar] at hlt_yx
              exact po.lt_irrefl x (po.lt_trans (hAllLtStar x hUx) hlt_yx)
          · intro ⟨hUy, hlt_yx⟩
            exact ⟨Or.inl hUy, hlt_yx⟩
        rw [hSegSame]
        exact hUGood.2.2 x hUx
      | inr hEqStar =>
        subst hEqStar
        have hSegStar : zornSeg po U' uStar = U := by
          funext y
          apply propext
          constructor
          · intro ⟨hy', hlt_yStar⟩
            cases hy' with
            | inl hUy => exact hUy
            | inr hEq =>
              exfalso
              rw [hEq] at hlt_yStar
              exact po.lt_irrefl uStar hlt_yStar
          · intro hUy
            exact ⟨Or.inl hUy, hAllLtStar y hUy⟩
        rw [hSegStar]
    have hStarInU : U uStar := ⟨U', hU'Good, Or.inr rfl⟩
    exact po.lt_irrefl uStar (hAllLtStar uStar hStarInU)

/-- Proper filter on `Nat` containing all cofinite sets `{n | m ≤ n}`. -/
structure CofiniteFilterNat where
  mem : (Nat → Prop) → Prop
  univ_mem : mem (fun _ => True)
  empty_not_mem : ¬ mem (fun _ => False)
  upward : ∀ {X Y : Nat → Prop}, mem X → (∀ n, X n → Y n) → mem Y
  inter_mem : ∀ {X Y : Nat → Prop}, mem X → mem Y → mem (fun n => X n ∧ Y n)
  cofinite_mem : ∀ m : Nat, mem (fun n => m ≤ n)

theorem CofiniteFilterNat.ext {F₁ F₂ : CofiniteFilterNat}
    (h : ∀ X, F₁.mem X ↔ F₂.mem X) : F₁ = F₂ := by
  cases F₁
  cases F₂
  dsimp at h
  have hEq : _ = _ := funext (fun X => propext (h X))
  subst hEq
  rfl

/-- Base cofinite filter on `Nat`: `X ∈ F₀ ↔ ∃ m, ∀ n ≥ m, X n`. -/
def baseCofiniteFilter : CofiniteFilterNat where
  mem := fun X => ∃ m : Nat, ∀ n : Nat, m ≤ n → X n
  univ_mem := ⟨0, fun _ _ => True.intro⟩
  empty_not_mem := fun ⟨m, hm⟩ => hm m (Nat.le_refl m)
  upward := fun ⟨m, hm⟩ hXY => ⟨m, fun n hn => hXY n (hm n hn)⟩
  inter_mem := fun ⟨m₁, hm₁⟩ ⟨m₂, hm₂⟩ =>
    ⟨m₁ + m₂, fun n hn => ⟨hm₁ n (by omega), hm₂ n (by omega)⟩⟩
  cofinite_mem := fun m => ⟨m, fun _ hn => hn⟩

/-- **Unconditional Existence of a Nonprincipal Ultrafilter on `Nat`** via Zorn's Lemma! -/
theorem exists_nonprincipal_ultrafilter_nat :
    ∃ U : UltrafilterOn Nat,
      (∀ m : Nat, U.mem (fun n => m ≤ n)) ∧
      (∀ m : Nat, ¬ U.mem (fun n => n = m)) := by
  classical
  let po : PartialOrd CofiniteFilterNat :=
    { le := fun F₁ F₂ => ∀ X, F₁.mem X → F₂.mem X
      refl := fun _ _ h => h
      trans := fun h12 h23 _ h => h23 _ (h12 _ h)
      antisymm := fun h12 h21 => CofiniteFilterNat.ext (fun X => ⟨h12 X, h21 X⟩) }
  have hChainUb : ∀ C : CofiniteFilterNat → Prop, IsChain po C →
      ∃ B : CofiniteFilterNat, ∀ F, C F → po.le F B := by
    intro C hChain
    by_cases hNonempty : ∃ F₀, C F₀
    · have ⟨F₀, hCF₀⟩ := hNonempty
      let B : CofiniteFilterNat :=
        { mem := fun X => ∃ F, C F ∧ F.mem X
          univ_mem := ⟨F₀, hCF₀, F₀.univ_mem⟩
          empty_not_mem := fun ⟨F, _, hEmp⟩ => F.empty_not_mem hEmp
          upward := fun ⟨F, hCF, hFX⟩ hXY => ⟨F, hCF, F.upward hFX hXY⟩
          inter_mem := fun ⟨F₁, hCF₁, hX⟩ ⟨F₂, hCF₂, hY⟩ => by
            cases hChain F₁ F₂ hCF₁ hCF₂ with
            | inl h12 => exact ⟨F₂, hCF₂, F₂.inter_mem (h12 _ hX) hY⟩
            | inr h21 => exact ⟨F₁, hCF₁, F₁.inter_mem hX (h21 _ hY)⟩
          cofinite_mem := fun m => ⟨F₀, hCF₀, F₀.cofinite_mem m⟩ }
      exact ⟨B, fun F hCF _ hFX => ⟨F, hCF, hFX⟩⟩
    · exact ⟨baseCofiniteFilter, fun F hCF => False.elim (hNonempty ⟨F, hCF⟩)⟩
  have ⟨M, hMax⟩ := zorn_partial_order po ⟨baseCofiniteFilter⟩ hChainUb
  have hDich : ∀ A : Nat → Prop, M.mem A ∨ M.mem (fun n => ¬ A n) := by
    intro A
    by_cases hNotCompl : ¬ M.mem (fun n => ¬ A n)
    · -- Adjoin `A` to `M`: `{Y | ∃ X, M.mem X ∧ ∀ n, X n ∧ A n → Y n}` is proper!
      let M_A : CofiniteFilterNat :=
        { mem := fun Y => ∃ X, M.mem X ∧ ∀ n, X n → A n → Y n
          univ_mem := ⟨fun _ => True, M.univ_mem, fun _ _ _ => True.intro⟩
          empty_not_mem := by
            intro ⟨X, hMX, hImp⟩
            have hSubCompl : M.mem (fun n => ¬ A n) :=
              M.upward hMX (fun n hXn hAn => hImp n hXn hAn)
            exact hNotCompl hSubCompl
          upward := fun ⟨X, hMX, hImp⟩ hYZ =>
            ⟨X, hMX, fun n hXn hAn => hYZ n (hImp n hXn hAn)⟩
          inter_mem := fun ⟨X₁, hMX₁, hImp₁⟩ ⟨X₂, hMX₂, hImp₂⟩ =>
            ⟨fun n => X₁ n ∧ X₂ n, M.inter_mem hMX₁ hMX₂,
             fun n ⟨h1, h2⟩ hAn => ⟨hImp₁ n h1 hAn, hImp₂ n h2 hAn⟩⟩
          cofinite_mem := fun m =>
            ⟨fun n => m ≤ n, M.cofinite_mem m, fun _ hm _ => hm⟩ }
      have hLe : po.le M M_A := fun Y hMY => ⟨Y, hMY, fun _ hYn _ => hYn⟩
      have hEq : M = M_A := (hMax M_A hLe).symm
      have hA_in_MA : M_A.mem A := ⟨fun _ => True, M.univ_mem, fun _ _ hAn => hAn⟩
      rw [← hEq] at hA_in_MA
      exact Or.inl hA_in_MA
    · by_cases hCompl : M.mem (fun n => ¬ A n)
      · exact Or.inr hCompl
      · exact False.elim (hNotCompl hCompl)
  let U : UltrafilterOn Nat :=
    { mem := M.mem
      univ_mem := M.univ_mem
      empty_not_mem := M.empty_not_mem
      upward := M.upward
      inter_mem := M.inter_mem
      dichotomy := hDich }
  refine ⟨U, M.cofinite_mem, ?_⟩
  intro m hSing
  have hCof : U.mem (fun n => m + 1 ≤ n) := M.cofinite_mem (m + 1)
  have ⟨n₀, hEqM, hGeSucc⟩ := U.nonempty_of_mem (U.inter_mem hSing hCof)
  omega

end Zorn

/-! ## 4. The 8 Formal Negative-Control Theorems (`neg_ctrl_1` .. `neg_ctrl_8`) -/

/-- Kripke two-world provability countermodel for a non-r.e. oracle theory `S + Γ`:
    - `w_std`: the actual standard oracle world (sees only `w_nonstd`);
    - `w_nonstd`: a nonstandard extension world where `⊥` appears provable (sees `w_dead`? Wait:
      even simpler! Three worlds `w_std`, `w_mid`, `w_bot` WITHOUT transitivity of accessibility `R`!).
    Let's check 3 worlds `w0` (standard world), `w1`, `w2`:
    - `R w0 = [w1]` (`w0` sees ONLY `w1`, NOT `w2` — non-transitive `R`, so `□p → □□p` FAILS!);
    - `R w1 = [w2]` (`w1` sees ONLY `w2`);
    - `R w2 = []` (`w2` sees NO worlds, so at `w2`, `□⊥` holds vacuously!).
    Let's evaluate at all 3 worlds `{w0, w1, w2}` for `b = Fml.fls`:
    - `holds w2 (□⊥) = true` (no successors of `w2`), so `holds w2 (□⊥ → ⊥) = false`!
    - `holds w1 (□⊥) = false` (since `w2` is a successor of `w1` and `holds w2 ⊥ = false`!),
      so **`holds w1 (□⊥ → ⊥) = true`**!
    - `holds w0 (□⊥) = false` (since `w1` is a successor of `w0` and `holds w1 ⊥ = false`!),
      AND since `w1` is the ONLY successor of `w0` and `holds w1 (□⊥ → ⊥) = true`,
      **`holds w0 (□(□⊥ → ⊥)) = true`**!!
    YET **`holds w0 (□⊥) = false`**!!
    Why did Löb fail at `w0`? Because at `w1`, `holds w1 (□(□⊥ → ⊥)) = false` (since `w2` fails
    `□⊥ → ⊥`), i.e., `holds w0 (□p)` is TRUE while `holds w0 (□□p)` is FALSE for `p = (□⊥ → ⊥)`! -/
inductive NonREWorld : Type where
  | w0 : NonREWorld
  | w1 : NonREWorld
  | w2 : NonREWorld
  deriving DecidableEq, Repr

def nonRESuccs : NonREWorld → List NonREWorld
  | .w0 => [.w1]
  | .w1 => [.w2]
  | .w2 => []

def evalNonRE : NonREWorld → Fml → Bool
  | _, .atom _ => false
  | _, .fls => false
  | w, .imp a b => !(evalNonRE w a) || evalNonRE w b
  | w, .box a => (nonRESuccs w).all (fun u => evalNonRE u a)

/-- **Negative Control 1 (`neg_ctrl_1_loeb_fails_on_non_re_oracle`, `lt-n-huge-en.tex` line 3738)**:
    Demonstrates on an explicit 3-world Kripke model of a non-r.e. oracle provability predicate
    `□_{S+Γ}` that:
    1. Modus-ponens distribution `□(a → b) → (□a → □b)` holds at ALL worlds for ALL formulas `a, b`;
    2. At the standard world `w0`, the oracle theory is consistent (`evalNonRE w0 (□⊥) = false`);
    3. At `w0`, the Löb premise `□(□⊥ → ⊥)` (i.e. `S + Γ ⊢ Con(S + Γ)`) HOLDS (`= true`),
       YET the Löb conclusion `□⊥` FAILS (`= false`), because `Σ⁰₁`-completeness `□p → □□p`
       fails for `p = (□⊥ → ⊥)`! -/
theorem neg_ctrl_1_loeb_fails_on_non_re_oracle :
    (∀ (w : NonREWorld) (a b : Fml),
      evalNonRE w ((Fml.box (a.imp b)).imp ((Fml.box a).imp (Fml.box b))) = true) ∧
    evalNonRE .w0 (Fml.box ((Fml.box Fml.fls).imp Fml.fls)) = true ∧
    evalNonRE .w0 (Fml.box Fml.fls) = false ∧
    evalNonRE .w0 ((Fml.box ((Fml.box Fml.fls).imp Fml.fls)).imp
      (Fml.box (Fml.box ((Fml.box Fml.fls).imp Fml.fls)))) = false := by
  refine ⟨?_, rfl, rfl, rfl⟩
  intro w a b
  cases w <;> dsimp [evalNonRE, nonRESuccs, List.all]
  · cases evalNonRE .w1 a <;> cases evalNonRE .w1 b <;> rfl
  · cases evalNonRE .w2 a <;> cases evalNonRE .w2 b <;> rfl
  · rfl

/-- **Negative Control 2 (`neg_ctrl_2_no_uniform_threshold_across_programs`, line 3833)**:
    "Constant programs rule out a common threshold independent of the program and proof."
    For EVERY candidate bound function `B : Nat → Nat` (such as `q(k)` or `q(k) - 1`),
    there does NOT exist a uniform threshold `k₀` independent of `prog` such that every total
    deterministic register program has output `< B(k)` (or trace code `< B(k)`) for all `k ≥ k₀`. -/
theorem neg_ctrl_2_no_uniform_threshold_across_programs (B : Nat → Nat) :
    ¬ ∃ k₀ : Nat, ∀ prog : RegProgram,
      (∀ k : Nat, ∃ trace z, validRun prog k trace z = true) →
      ∀ k : Nat, k₀ ≤ k →
        ∃ trace z, validRun prog k trace z = true ∧ encodeTrace trace < B k := by
  intro ⟨k₀, hUnif⟩
  let C := B k₀
  let prog := constRegProgram C
  have hTot : ∀ k : Nat, ∃ trace z, validRun prog k trace z = true :=
    fun k => ⟨constFullTrace C k, C, constRegProgram_validRun C k⟩
  have ⟨trace, z, hRun, hCodeLt⟩ := hUnif prog hTot k₀ (Nat.le_refl k₀)
  have ⟨_, hzEq⟩ := run_deterministic_unique prog k₀ hRun (constRegProgram_validRun C k₀)
  have hzLtCode : z < encodeTrace trace := output_lt_encodeTrace prog k₀ trace z hRun
  rw [hzEq] at hzLtCode
  exact Nat.lt_irrefl C (Nat.lt_trans hzLtCode hCodeLt)

/-- **Negative Control 3 (`neg_ctrl_3_U1_proves_q_total_escaping_q_domination`, lines 3834–3838)**:
    "Moreover `U_1` proves `LT` ... It therefore proves total the program searching successive
    tables for the first qualifying level. This program computes `q` itself, so even an eventual
    strict bound by `q(k)` fails for that theory." -/
theorem neg_ctrl_3_U1_proves_q_total_escaping_q_domination
    (p : Nat → Nat) (hLT : ∀ k : Nat, ∃ n : Nat, 1 ≤ n ∧ 2 ^ k ≤ p n)
    (u1ProvesTotal : (Nat → Nat) → Prop)
    (hQ_provable_in_U1 : u1ProvesTotal (computeQ p hLT)) :
    ¬ (∀ g : Nat → Nat, u1ProvesTotal g →
        ∃ k₀ : Nat, ∀ k : Nat, k₀ ≤ k → g k < computeQ p hLT k) := by
  intro hDomAll
  have ⟨k₀, hk₀⟩ := hDomAll (computeQ p hLT) hQ_provable_in_U1
  exact Nat.lt_irrefl (computeQ p hLT k₀) (hk₀ k₀ (Nat.le_refl k₀))

/-! ### Lexicographic `ω + ω` Ordinal Domain (`Nat × Nat`) for Negative Controls 4 & 5 -/

def lexLt (a b : Nat × Nat) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)

theorem lexLt_wf : WellFounded lexLt := by
  refine ⟨?_⟩
  have hOuter : ∀ tier : Nat, ∀ idx : Nat, Acc lexLt (tier, idx) := by
    intro tier
    refine @WellFounded.induction Nat (· < ·) Nat.lt_wfRel.wf
      (fun t => ∀ idx : Nat, Acc lexLt (t, idx)) tier (fun t ihTier => ?_)
    intro idx
    refine @WellFounded.induction Nat (· < ·) Nat.lt_wfRel.wf
      (fun i => Acc lexLt (t, i)) idx (fun i ihIdx => ?_)
    refine Acc.intro (t, i) (fun ⟨t', i'⟩ hlt => ?_)
    cases hlt with
    | inl ht => exact ihTier t' ht i'
    | inr hSame =>
      have htEq : t' = t := hSame.1
      subst htEq
      exact ihIdx i' hSame.2
  intro ⟨t, i⟩
  exact hOuter t i

def omegaTwoOrdSys : OrdinalSystem (Nat × Nat) where
  lt := lexLt
  irrefl := fun ⟨_, _⟩ h => by
    cases h with
    | inl h1 => exact Nat.lt_irrefl _ h1
    | inr h2 => exact Nat.lt_irrefl _ h2.2
  trans := fun {a b c} h1 h2 => by
    cases h1 with
    | inl ha1 =>
      cases h2 with
      | inl hb1 => exact Or.inl (Nat.lt_trans ha1 hb1)
      | inr hb2 => exact Or.inl (hb2.1 ▸ ha1)
    | inr ha2 =>
      cases h2 with
      | inl hb1 => exact Or.inl (ha2.1.symm ▸ hb1)
      | inr hb2 => exact Or.inr ⟨ha2.1.trans hb2.1, Nat.lt_trans ha2.2 hb2.2⟩
  trichotomy := fun ⟨a1, a2⟩ ⟨b1, b2⟩ => by
    cases Nat.lt_trichotomy a1 b1 with
    | inl hlt => exact Or.inl (Or.inl hlt)
    | inr hrest =>
      cases hrest with
      | inr hgt => exact Or.inr (Or.inr (Or.inl hgt))
      | inl heq =>
        subst heq
        cases Nat.lt_trichotomy a2 b2 with
        | inl hlt2 => exact Or.inl (Or.inr ⟨rfl, hlt2⟩)
        | inr hrest2 =>
          cases hrest2 with
          | inl heq2 => subst heq2; exact Or.inr (Or.inl rfl)
          | inr hgt2 => exact Or.inr (Or.inr (Or.inr ⟨rfl, hgt2⟩))
  wf := lexLt_wf
  omegaOrd := (1, 0)
  ofNat := fun m => (0, m)
  ofNat_lt_omega := fun _ => Or.inl Nat.zero_lt_one
  ofNat_strictMono := fun h => Or.inr ⟨rfl, h⟩

/-- **Negative Control 4 (`neg_ctrl_4_identity_not_image_tau_without_normality`, line 2878)**:
    Unconditionally constructs on `I = P(τ)` (`τ = ω = (1, 0)` in `omegaTwoOrdSys`) a proper
    **fine** ultrafilter `U` that FAILS normality, together with an ordinal representative
    `f : I → Ord` such that:
    - `{x ∈ I | f(x) ∈ x} ∈ U` (i.e. `[f] ∈_U [x ↦ x]`),
    - YET for EVERY `α < τ`, `[f] ≠ j_const U α` (and indeed `U` fails diagonal intersection
      normality on `X_α = {x | f(x) ≠ α}`)! -/
theorem neg_ctrl_4_identity_not_image_tau_without_normality :
    let O := omegaTwoOrdSys
    let τ : Nat × Nat := (1, 0)
    ∃ (U : UltrafilterOn (SubTau O.lt τ))
      (f : SubTau O.lt τ → Nat × Nat),
      -- (1) `U` is a proper FINE ultrafilter on `I = P(τ)`
      (∀ α : Nat × Nat, O.lt α τ → U.mem (fun x => x.val α)) ∧
      -- (2) `[f] ∈_U s = [x ↦ x]` (`{x ∈ I | f(x) ∈ x} ∈ U`)
      U.mem (fun x => x.val (f x)) ∧
      -- (3) `[f]` is NOT equal to `j(α)` for ANY `α < τ`!
      (∀ α : Nat × Nat, O.lt α τ →
        Quotient.mk (ultrapowerSetoid U (Nat × Nat)) f ≠ j_const U α) ∧
      -- (4) Normality explicitly fails on `X_α = {x ∈ I | f(x) ≠ α}`
      ¬ (∀ fam : { α : Nat × Nat // O.lt α τ } → SubTau O.lt τ → Prop,
          (∀ α, U.mem (fam α)) → U.mem (diagInter fam)) := by
  classical
  let O := omegaTwoOrdSys
  let τ : Nat × Nat := (1, 0)
  have ⟨U_nat, hCofin, hNoSing⟩ := exists_nonprincipal_ultrafilter_nat
  -- Map `N : Nat` to finite initial subset `x_N = {(0, i) | i ≤ N} ⊆ τ`
  let xOf : Nat → SubTau O.lt τ := fun N =>
    ⟨fun α => α.1 = 0 ∧ α.2 ≤ N, by
      intro ⟨t, _⟩ ⟨ht, _⟩
      subst ht
      exact Or.inl Nat.zero_lt_one⟩
  -- Pushforward ultrafilter `X ∈ U ↔ {N | x_N ∈ X} ∈ U_nat`
  let U : UltrafilterOn (SubTau O.lt τ) :=
    { mem := fun X => U_nat.mem (fun N => X (xOf N))
      univ_mem := U_nat.univ_mem
      empty_not_mem := U_nat.empty_not_mem
      upward := fun hX hXY => U_nat.upward hX (fun N hN => hXY (xOf N) hN)
      inter_mem := fun hX hY => U_nat.inter_mem hX hY
      dichotomy := fun X => U_nat.dichotomy (fun N => X (xOf N)) }
  -- Define `f(x)`: if `x = x_N` for some `N` (unique since `(0, N) ∈ x_N` and `(0, N+1) ∉ x_N`),
  -- output `(0, N)`; otherwise `(0, 0)`.
  let f : SubTau O.lt τ → Nat × Nat := fun x =>
    if hEx : ∃ N : Nat, x.val (0, N) ∧ ¬ x.val (0, N + 1) then
      (0, Classical.choose hEx)
    else
      (0, 0)
  have hf_on_xOf : ∀ N : Nat, f (xOf N) = (0, N) := by
    intro N
    have hWit : ∃ M : Nat, (xOf N).val (0, M) ∧ ¬ (xOf N).val (0, M + 1) :=
      ⟨N, ⟨rfl, Nat.le_refl N⟩, fun ⟨_, hle⟩ => by omega⟩
    have hFDef : f (xOf N) = (0, Classical.choose hWit) := by
      dsimp [f]; split
      · rfl
      · next hnW => exact False.elim (hnW hWit)
    rw [hFDef]
    have hSpec := Classical.choose_spec hWit
    have hLe1 : Classical.choose hWit ≤ N := hSpec.1.2
    have hNotLe2 : ¬ (Classical.choose hWit + 1 ≤ N) := fun h => hSpec.2 ⟨rfl, h⟩
    have hEqM : Classical.choose hWit = N := by omega
    rw [hEqM]
  refine ⟨U, f, ?_, ?_, ?_, ?_⟩
  · -- (1) Fineness: every `α < (1, 0)` has `α = (0, m)`, and `(0, m) ∈ x_N` for all `N ≥ m`!
    intro ⟨t, m⟩ hlt
    have ht0 : t = 0 := by
      cases hlt with
      | inl h1 => omega
      | inr h2 => exfalso; exact Nat.not_lt_zero m h2.2
    subst ht0
    exact U_nat.upward (hCofin m) (fun N hNm => ⟨rfl, hNm⟩)
  · -- (2) `f(x_N) = (0, N) ∈ x_N` for EVERY `N : Nat`!
    refine U_nat.upward U_nat.univ_mem (fun N _ => ?_)
    change (xOf N).val (f (xOf N))
    rw [hf_on_xOf N]
    exact ⟨rfl, Nat.le_refl N⟩
  · -- (3) For every `α = (0, m) < τ`, `{N | f(x_N) = (0, m)} = {m} ∉ U_nat`!
    intro ⟨t, m⟩ hlt hEqQuot
    have ht0 : t = 0 := by
      cases hlt with
      | inl h1 => omega
      | inr h2 => exfalso; exact Nat.not_lt_zero m h2.2
    subst ht0
    have hEqMem : U_nat.mem (fun N => f (xOf N) = (0, m)) := Quotient.exact hEqQuot
    have hSing : U_nat.mem (fun N => N = m) :=
      U_nat.upward hEqMem (fun N hN => by
        rw [hf_on_xOf N] at hN
        exact (Prod.mk.inj hN).2)
    exact hNoSing m hSing
  · -- (4) Normality fails on `fam α x := f x ≠ α`
    intro hNormal
    let fam : { α : Nat × Nat // O.lt α τ } → SubTau O.lt τ → Prop :=
      fun α x => f x ≠ α.val
    have hFamInU : ∀ α : { α : Nat × Nat // O.lt α τ }, U.mem (fam α) := by
      intro ⟨⟨t, m⟩, hlt⟩
      have ht0 : t = 0 := by
        cases hlt with
        | inl h1 => dsimp [τ] at h1; omega
        | inr h2 => exfalso; exact Nat.not_lt_zero m h2.2
      subst ht0
      refine U_nat.upward (hCofin (m + 1)) (fun N hN hEq => ?_)
      rw [hf_on_xOf N] at hEq
      have hNm : N = m := (Prod.mk.inj hEq).2
      omega
    have hDiag : U_nat.mem (fun N => diagInter fam (xOf N)) := hNormal fam hFamInU
    have ⟨N₀, hDiagN₀⟩ := U_nat.nonempty_of_mem hDiag
    have hLtτ : O.lt (0, N₀) τ := Or.inl Nat.zero_lt_one
    exact hDiagN₀ (0, N₀) hLtτ ⟨rfl, Nat.le_refl N₀⟩ (hf_on_xOf N₀)

/-- **Negative Control 5 (`neg_ctrl_5_below_crit_moved_without_kappa_completeness`, line 2869)**:
    Unconditionally constructs on `I = P(τ)` (`ω = β = (1, 0) < κ = (1, 1) < τ = (1, 2)`)
    a proper **fine** ultrafilter `U` that is only finitely complete (failing `< κ`-completeness
    at `β = ω < κ`), together with `u : Ultrapower U Ord` such that `u <_U j(β)` (`β < κ`)
    while `∀ α < β, u ≠ j(α)`! -/
theorem neg_ctrl_5_below_crit_moved_without_kappa_completeness :
    let O := omegaTwoOrdSys
    let β : Nat × Nat := (1, 0)
    let κ : Nat × Nat := (1, 1)
    let τ : Nat × Nat := (1, 2)
    O.lt β κ ∧ O.lt κ τ ∧
    ∃ (U : UltrafilterOn (SubTau O.lt τ))
      (u : Ultrapower U (Nat × Nat)),
      -- (1) `U` is proper and FINE on `I = P(τ)`
      (∀ α : Nat × Nat, O.lt α τ → U.mem (fun x => x.val α)) ∧
      -- (2) `u <_U j(β)` with `β < κ`
      ultLt U O.lt u (j_const U β) ∧
      -- (3) `u` differs from `j(α)` for EVERY `α < β`, so `< κ`-fixation fails!
      (∀ α : Nat × Nat, O.lt α β → u ≠ j_const U α) := by
  classical
  let O := omegaTwoOrdSys
  let β : Nat × Nat := (1, 0)
  let κ : Nat × Nat := (1, 1)
  let τ : Nat × Nat := (1, 2)
  have hβκ : O.lt β κ := Or.inr ⟨rfl, Nat.zero_lt_one⟩
  have hκτ : O.lt κ τ := Or.inr ⟨rfl, Nat.lt_succ_self 1⟩
  have ⟨U_nat, hCofin, hNoSing⟩ := exists_nonprincipal_ultrafilter_nat
  let yOf : Nat → SubTau O.lt τ := fun N =>
    ⟨fun α => (α.1 = 0 ∧ α.2 ≤ N) ∨ α = (1, 0) ∨ α = (1, 1), by
      intro ⟨t, i⟩ h
      cases h with
      | inl h0 =>
        dsimp at h0
        rw [h0.1]
        exact Or.inl Nat.zero_lt_one
      | inr h1 =>
        cases h1 with
        | inl heq0 => rw [heq0]; exact Or.inr ⟨rfl, by decide⟩
        | inr heq1 => rw [heq1]; exact Or.inr ⟨rfl, by decide⟩⟩
  let U : UltrafilterOn (SubTau O.lt τ) :=
    { mem := fun X => U_nat.mem (fun N => X (yOf N))
      univ_mem := U_nat.univ_mem
      empty_not_mem := U_nat.empty_not_mem
      upward := fun hX hXY => U_nat.upward hX (fun N hN => hXY (yOf N) hN)
      inter_mem := fun hX hY => U_nat.inter_mem hX hY
      dichotomy := fun X => U_nat.dichotomy (fun N => X (yOf N)) }
  let f : SubTau O.lt τ → Nat × Nat := fun x =>
    if hEx : ∃ N : Nat, x.val (0, N) ∧ ¬ x.val (0, N + 1) then
      (0, Classical.choose hEx)
    else
      (0, 0)
  have hf_on_yOf : ∀ N : Nat, f (yOf N) = (0, N) := by
    intro N
    have hWit : ∃ M : Nat, (yOf N).val (0, M) ∧ ¬ (yOf N).val (0, M + 1) := by
      refine ⟨N, Or.inl ⟨rfl, Nat.le_refl N⟩, ?_⟩
      intro hBad
      cases hBad with
      | inl h0 => have := h0.2; omega
      | inr h1 =>
        cases h1 with
        | inl heq => exact Nat.zero_ne_one (Prod.mk.inj heq).1
        | inr heq => exact Nat.zero_ne_one (Prod.mk.inj heq).1
    have hFDef : f (yOf N) = (0, Classical.choose hWit) := by
      dsimp [f]; split
      · rfl
      · next hnW => exact False.elim (hnW hWit)
    rw [hFDef]
    have hSpec := Classical.choose_spec hWit
    have hLe1 : Classical.choose hWit ≤ N := by
      cases hSpec.1 with
      | inl h0 => exact h0.2
      | inr h1 =>
        cases h1 with
        | inl heq => exact False.elim (Nat.zero_ne_one (Prod.mk.inj heq).1)
        | inr heq => exact False.elim (Nat.zero_ne_one (Prod.mk.inj heq).1)
    have hNotLe2 : ¬ (Classical.choose hWit + 1 ≤ N) :=
      fun h => hSpec.2 (Or.inl ⟨rfl, h⟩)
    have hEqM : Classical.choose hWit = N := by omega
    rw [hEqM]
  let u : Ultrapower U (Nat × Nat) := Quotient.mk (ultrapowerSetoid U (Nat × Nat)) f
  refine ⟨hβκ, hκτ, U, u, ?_, ?_, ?_⟩
  · -- (1) Fineness on all `α < (1, 2)`
    intro ⟨t, i⟩ hlt
    cases hlt with
    | inl htlt1 =>
      have ht0 : t = 0 := by omega
      subst ht0
      exact U_nat.upward (hCofin i) (fun N hNi => Or.inl ⟨rfl, hNi⟩)
    | inr hSame =>
      have ht1 : t = 1 := hSame.1
      subst ht1
      have hi_cases : i = 0 ∨ i = 1 := by
        have hi2 : i < 2 := hSame.2
        omega
      cases hi_cases with
      | inl hi0 =>
        subst hi0
        exact U_nat.upward U_nat.univ_mem (fun _ _ => Or.inr (Or.inl rfl))
      | inr hi1 =>
        subst hi1
        exact U_nat.upward U_nat.univ_mem (fun _ _ => Or.inr (Or.inr rfl))
  · -- (2) `u <_U j(β)`: `f(yOf N) = (0, N) < (1, 0) = β` for all `N`
    refine U_nat.upward U_nat.univ_mem (fun N _ => ?_)
    change O.lt (f (yOf N)) β
    rw [hf_on_yOf N]
    exact Or.inl Nat.zero_lt_one
  · -- (3) `∀ α < β = (1, 0), u ≠ j(α)`
    intro ⟨t, m⟩ hlt hEqQuot
    have ht0 : t = 0 := by
      cases hlt with
      | inl h1 => omega
      | inr h2 => exfalso; exact Nat.not_lt_zero m h2.2
    subst ht0
    have hEqMem : U_nat.mem (fun N => f (yOf N) = (0, m)) := Quotient.exact hEqQuot
    have hSing : U_nat.mem (fun N => N = m) :=
      U_nat.upward hEqMem (fun N hN => by
        rw [hf_on_yOf N] at hN
        exact (Prod.mk.inj hN).2)
    exact hNoSing m hSing

/-- **Negative Control 6 (`neg_ctrl_6_no_upward_con_implication_goedel2`, lines 3541–3544)**:
    General Gödel-second-incompleteness barrier: whenever a consistent extension `T'`
    interprets `PA`, proves `Con(T)`, and satisfies `T' ⊬ Con(T')`, `PA` CANNOT prove
    the upward consistency implication `Con(T) → Con(T')`. -/
theorem neg_ctrl_6_no_upward_con_implication_goedel2
    (paAx tPrimeAx : Fml → Prop) (conT conT' : Fml)
    (hInterp : ∀ {φ : Fml}, HilbertProof paAx φ → HilbertProof tPrimeAx φ)
    (hProvesLowerCon : Prov tPrimeAx conT)
    (hConT' : Con tPrimeAx)
    (hGoedel2 : Con tPrimeAx → ¬ Prov tPrimeAx conT') :
    ¬ Prov paAx (conT.imp conT') := by
  intro ⟨dUp⟩
  have ⟨dLow⟩ := hProvesLowerCon
  let dUpInT' : HilbertProof tPrimeAx (conT.imp conT') := hInterp dUp
  exact hGoedel2 hConT' ⟨.mp dUpInT' dLow⟩

/-- **Negative Control 7 (`neg_ctrl_7_bare_con_does_not_imply_LT`, lines 164–165 & 3847–3850)**:
    "The distinction between the two consistency assertions is essential. If `PA + Con(S)` is
    consistent, it does not prove `LT`."
    Proves via our constructive Deduction Theorem + Double-Negation Elimination that whenever
    `A = PA + LT` is consistent, **`PA + Con(S) + ¬LT` IS CONSISTENT** — so bare syntactic
    consistency `Con(S)` (without the true `Π⁰₁` oracle `Γ`) CANNOT imply `LT`! -/
theorem neg_ctrl_7_bare_con_does_not_imply_LT
    {Sys : SevenTheorySystem} {S : ListedTheory}
    (OrdSys : StrengthOrderingSystem Sys S)
    (hConA : Con (fun φ => OrdSys.paAx φ ∨ φ = Sys.LT_fml)) :
    Con (fun φ => (OrdSys.paAx φ ∨ φ = OrdSys.conSFml) ∨ φ = Sys.LT_fml.neg) := by
  intro ⟨dBot⟩
  let AxPACon : Fml → Prop := fun φ => OrdSys.paAx φ ∨ φ = OrdSys.conSFml
  let dNNLT : HilbertProof AxPACon Sys.LT_fml.neg.neg :=
    hilbert_deduction (Ax := AxPACon) (P := Sys.LT_fml.neg) (Q := Fml.fls) dBot
  let dLT_in_PACon : HilbertProof AxPACon Sys.LT_fml :=
    .mp (hilbert_dne Sys.LT_fml) dNNLT
  let dConToLT_in_PA : HilbertProof OrdSys.paAx (OrdSys.conSFml.imp Sys.LT_fml) :=
    hilbert_deduction (Ax := OrdSys.paAx) (P := OrdSys.conSFml) (Q := Sys.LT_fml) dLT_in_PACon
  have h18_8 := (theorem18_8_strict_strength_ordering OrdSys).2 hConA
  exact h18_8.1.2 ⟨dConToLT_in_PA⟩

/-- **Negative Control 8 (`neg_ctrl_8_n0_principal_ultrafilter_at_tau`, Definition 14.1 line 2812)**:
    Explains why Definition 14.1 strictly requires `n ≥ 1` (`1 ≤ n`):
    if `n = 0` (`τ = κ_0 = κ`) were allowed, the trivial principal ultrafilter `U_prin` on
    `I = P(τ)` concentrated at the full subset `x_full = {α | α < τ}` satisfies properness,
    ARBITRARY completeness, fineness, normality, and vacuous `∀ i < 0` concentration,
    yet every `[f]` in its ultrapower equals `j(f(x_full))`, so `j` is surjective/trivial
    and moves NO ordinal! -/
theorem neg_ctrl_8_n0_principal_ultrafilter_at_tau
    {Ord : Type} (O : OrdinalSystem Ord) (τ : Ord) :
    let xFull : SubTau O.lt τ := ⟨fun α => O.lt α τ, fun _ h => h⟩
    let U_prin : UltrafilterOn (SubTau O.lt τ) :=
      { mem := fun X => X xFull
        univ_mem := True.intro
        empty_not_mem := fun h => h
        upward := fun hX hXY => hXY xFull hX
        inter_mem := fun hX hY => ⟨hX, hY⟩
        dichotomy := fun X => Classical.em (X xFull) }
    -- (1) Arbitrary completeness (including `< τ`-completeness)
    (∀ (γ : Ord) (fam : { ξ : Ord // O.lt ξ γ } → SubTau O.lt τ → Prop),
      (∀ ξ, U_prin.mem (fam ξ)) → U_prin.mem (fun x => ∀ ξ, fam ξ x)) ∧
    -- (2) Fineness
    (∀ α : Ord, O.lt α τ → U_prin.mem (fun x => x.val α)) ∧
    -- (3) Normality
    (∀ fam : { α : Ord // O.lt α τ } → SubTau O.lt τ → Prop,
      (∀ α, U_prin.mem (fam α)) → U_prin.mem (diagInter fam)) ∧
    -- (4) Vacuous `n = 0` concentration
    U_prin.mem (concentrationSet O.lt 0 (fun _ => τ)) ∧
    -- (5) Triviality of the ultrapower: EVERY ordinal class `u` is already in the range of `j_const`!
    (∀ u : Ultrapower U_prin Ord, ∃ α : Ord, u = j_const U_prin α) := by
  intro xFull U_prin
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro _ _ hFam ξ
    exact hFam ξ
  · intro _ hα
    exact hα
  · intro _ hFam α hα _
    exact hFam ⟨α, hα⟩
  · intro i hi
    exact False.elim (Nat.not_lt_zero i hi)
  · intro u
    refine Quotient.inductionOn u (fun f => ?_)
    exact ⟨f xFull, Quotient.sound rfl⟩

end LaverHugeReflection.WitnessesAndControls
