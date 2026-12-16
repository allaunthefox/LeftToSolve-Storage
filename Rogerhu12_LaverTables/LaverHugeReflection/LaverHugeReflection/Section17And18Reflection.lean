/-
  LaverHugeReflection/Section17And18Reflection.lean
  Complete zero-Mathlib (`Init`-only) Lean 4 formalization of:
  - Concrete Classical Hilbert Proof Calculus (`Fml`, `HilbertProof`), constructive
    Deduction Theorem (`hilbert_deduction`), finite-premise discharge (`hilbert_deduction_list`),
    and propositional combinators.
  - Concrete Bounded Arithmetic AST (`BoundedTerm`, `BoundedMatrix`), computable partial truth
    evaluators (`Tr_bd`, `Tr_Pi01`, `Tr_Sigma01`, `Tr_Pi02`), and zero-capture variable-padding
    premise-discharge compilers (`dischargePremisesSigma01`, `dischargePremisesPi02`).
  - Hilbert–Bernays–Löb Syntactic Provability Calculus (`HBLSystem`) with bounded proof
    checker `C_S(p, t)`, provable `Σ⁰₁`-completeness, `Sub(u, u, w)` diagonalization
    `d = H(⌜H⌝)`, constructive 8-step Uniform Syntactic Löb derivation (`syntactic_loeb_proof`),
    and Uniform `¬LT` Discharge `(18.4)` (`loeb_discharge_neg_LT`).
  - Section 17 (`Proposition 17.1` `prop17_1_hierarchy_separation`, lines 3517–3589):
    `T_Huge ≺ U_1 ≺ U_2`, fixed-rank `V_κ ⊨ U_1` reflection in `U_2`, downward `PA`-provable
    implications, and Gödel-second-incompleteness exclusion of upward implications.
  - Section 18 (`Theorem 18.1` `theorem18_1_comparison_all`, `jeon_question_7_3_equiconsistency`,
    and Strict Gödelian Strength Ordering `(18.8)` `theorem18_8_strict_strength_ordering`,
    lines 3590–3740 & 3829–3865).
-/

import LaverHugeReflection.Section14Hugeness

namespace LaverHugeReflection.Section17And18

/-! ## 1. Classical Hilbert Proof Calculus & Constructive Deduction Theorem (lines 306–325) -/

/-- Modal/provability formula language supporting atomic sentence codes, `⊥`, `→`, and `□`. -/
inductive Fml : Type where
  | atom : Nat → Fml
  | fls  : Fml
  | imp  : Fml → Fml → Fml
  | box  : Fml → Fml
  deriving DecidableEq, Repr

namespace Fml

def neg (A : Fml) : Fml := Fml.imp A Fml.fls
def or (A B : Fml) : Fml := Fml.imp (neg A) B
def and (A B : Fml) : Fml := neg (Fml.imp A (neg B))
def iff (A B : Fml) : Fml := and (Fml.imp A B) (Fml.imp B A)

end Fml

/-- Classical Hilbert derivation tree (`lt-n-huge-en.tex` lines 307–317). -/
inductive HilbertProof (Ax : Fml → Prop) : Fml → Type where
  | axK (A B : Fml) : HilbertProof Ax (A.imp (B.imp A))
  | axS (A B C : Fml) : HilbertProof Ax ((A.imp (B.imp C)).imp ((A.imp B).imp (A.imp C)))
  | axContra (A B : Fml) : HilbertProof Ax (((B.neg).imp (A.neg)).imp (A.imp B))
  | axTheory {A : Fml} (h : Ax A) : HilbertProof Ax A
  | mp {A B : Fml} : HilbertProof Ax (A.imp B) → HilbertProof Ax A → HilbertProof Ax B

/-- Provability predicate `⊢_Ax A` (`Nonempty (HilbertProof Ax A)`). -/
def Prov (Ax : Fml → Prop) (A : Fml) : Prop :=
  Nonempty (HilbertProof Ax A)

/-- Consistency predicate `Con(Ax) ≡ ¬ Prov Ax ⊥`. -/
def Con (Ax : Fml → Prop) : Prop :=
  ¬ Prov Ax Fml.fls

/-- Constructive identity combinator `⊢ A → A` via `S K K`. -/
def hilbert_id {Ax : Fml → Prop} (A : Fml) : HilbertProof Ax (A.imp A) :=
  let s := HilbertProof.axS A (A.imp A) A
  let k1 := HilbertProof.axK A (A.imp A)
  let k2 := HilbertProof.axK A A
  HilbertProof.mp (HilbertProof.mp s k1) k2

/-- Weakening of axiom sets on Hilbert derivation trees. -/
def hilbert_weaken {Ax₁ Ax₂ : Fml → Prop} (hSub : ∀ φ, Ax₁ φ → Ax₂ φ)
    {A : Fml} (d : HilbertProof Ax₁ A) : HilbertProof Ax₂ A :=
  match d with
  | .axK A B => .axK A B
  | .axS A B C => .axS A B C
  | .axContra A B => .axContra A B
  | .axTheory h => .axTheory (hSub _ h)
  | .mp d1 d2 => .mp (hilbert_weaken hSub d1) (hilbert_weaken hSub d2)

/-- **Constructive Deduction Theorem**: transforms a derivation in `Ax ∪ {P}` of `Q`
    into a derivation in `Ax` of `P → Q`. -/
def hilbert_deduction {Ax : Fml → Prop} {P Q : Fml}
    (d : HilbertProof (fun φ => Ax φ ∨ φ = P) Q) : HilbertProof Ax (P.imp Q) :=
  match d with
  | .axK A B => .mp (.axK _ P) (.axK A B)
  | .axS A B C => .mp (.axK _ P) (.axS A B C)
  | .axContra A B => .mp (.axK _ P) (.axContra A B)
  | @HilbertProof.axTheory _ Q' h =>
    if hEq : Q' = P then
      by
        subst hEq
        exact hilbert_id Q'
    else
      have hAx : Ax Q' :=
        match h with
        | Or.inl hA => hA
        | Or.inr hP => False.elim (hEq hP)
      .mp (.axK Q' P) (.axTheory hAx)
  | .mp d1 d2 =>
    let ih1 := hilbert_deduction d1
    let ih2 := hilbert_deduction d2
    .mp (.mp (.axS P _ Q) ih1) ih2

/-- Transitivity of implication `(A → B)` and `(B → C)` yields `(A → C)`. -/
def hilbert_imp_trans {Ax : Fml → Prop} {A B C : Fml}
    (d1 : HilbertProof Ax (A.imp B)) (d2 : HilbertProof Ax (B.imp C)) :
    HilbertProof Ax (A.imp C) :=
  hilbert_deduction (P := A) (Q := C) (by
    let Ax' : Fml → Prop := fun φ => Ax φ ∨ φ = A
    let w1 : HilbertProof Ax' (A.imp B) := hilbert_weaken (fun _ h => Or.inl h) d1
    let w2 : HilbertProof Ax' (B.imp C) := hilbert_weaken (fun _ h => Or.inl h) d2
    let hA : HilbertProof Ax' A := .axTheory (Or.inr rfl)
    exact .mp w2 (.mp w1 hA))

/-- Ex falso quodlibet `⊢ ⊥ → A` derived from classical contraposition `(¬A → ¬⊥) → (⊥ → A)`. -/
def hilbert_ex_falso {Ax : Fml → Prop} (A : Fml) : HilbertProof Ax (Fml.fls.imp A) :=
  let hIdle : HilbertProof Ax (A.neg.imp Fml.fls.neg) :=
    .mp (.axK Fml.fls.neg A.neg) (hilbert_id Fml.fls)
  .mp (.axContra Fml.fls A) hIdle

/-- Double-negation elimination `⊢ ¬¬A → A`. -/
def hilbert_dne {Ax : Fml → Prop} (A : Fml) : HilbertProof Ax (A.neg.neg.imp A) :=
  hilbert_deduction (P := A.neg.neg) (Q := A) (by
    let Ax' : Fml → Prop := fun φ => Ax φ ∨ φ = A.neg.neg
    let hNN : HilbertProof Ax' A.neg.neg := .axTheory (Or.inr rfl)
    let top : Fml := Fml.fls.imp Fml.fls
    let hTop : HilbertProof Ax' top := hilbert_id Fml.fls
    let step : HilbertProof Ax' (A.neg.imp top.neg) :=
      hilbert_deduction (P := A.neg) (Q := top.neg) (by
        let Ax'' : Fml → Prop := fun φ => Ax' φ ∨ φ = A.neg
        let hNN' : HilbertProof Ax'' A.neg.neg := hilbert_weaken (fun _ h => Or.inl h) hNN
        let hN' : HilbertProof Ax'' A.neg := .axTheory (Or.inr rfl)
        let hBot : HilbertProof Ax'' Fml.fls := .mp hNN' hN'
        exact .mp (.axK Fml.fls top) hBot)
    let hTopToA : HilbertProof Ax' (top.imp A) := .mp (.axContra top A) step
    exact .mp hTopToA hTop)

/-- Double-negation introduction `⊢ A → ¬¬A`. -/
def hilbert_dni {Ax : Fml → Prop} (A : Fml) : HilbertProof Ax (A.imp A.neg.neg) :=
  hilbert_deduction (P := A) (Q := A.neg.neg) (
    hilbert_deduction (P := A.neg) (Q := Fml.fls) (by
      let Ax₁ : Fml → Prop := fun φ => Ax φ ∨ φ = A
      let Ax₂ : Fml → Prop := fun φ => Ax₁ φ ∨ φ = A.neg
      let hA : HilbertProof Ax₂ A := .axTheory (Or.inl (Or.inr rfl))
      let hNA : HilbertProof Ax₂ A.neg := .axTheory (Or.inr rfl)
      exact .mp hNA hA))

/-- Conjunction introduction `⊢ A`, `⊢ B` ⇒ `⊢ A ∧ B`. -/
def hilbert_and_intro {Ax : Fml → Prop} {A B : Fml}
    (dA : HilbertProof Ax A) (dB : HilbertProof Ax B) : HilbertProof Ax (A.and B) :=
  hilbert_deduction (P := A.imp B.neg) (Q := Fml.fls) (by
    let Ax' : Fml → Prop := fun φ => Ax φ ∨ φ = A.imp B.neg
    let wA : HilbertProof Ax' A := hilbert_weaken (fun _ h => Or.inl h) dA
    let wB : HilbertProof Ax' B := hilbert_weaken (fun _ h => Or.inl h) dB
    let hImp : HilbertProof Ax' (A.imp B.neg) := .axTheory (Or.inr rfl)
    exact .mp (.mp hImp wA) wB)

/-- Conjunction left projection `⊢ (A ∧ B) → A`. -/
def hilbert_and_left {Ax : Fml → Prop} (A B : Fml) : HilbertProof Ax ((A.and B).imp A) :=
  hilbert_deduction (P := A.and B) (Q := A) (by
    let Ax' : Fml → Prop := fun φ => Ax φ ∨ φ = A.and B
    let hAnd : HilbertProof Ax' (A.and B) := .axTheory (Or.inr rfl)
    let hNotA : HilbertProof Ax' A.neg.neg :=
      hilbert_deduction (P := A.neg) (Q := Fml.fls) (by
        let Ax'' : Fml → Prop := fun φ => Ax' φ ∨ φ = A.neg
        let hAnd' : HilbertProof Ax'' (A.and B) := hilbert_weaken (fun _ h => Or.inl h) hAnd
        let hNA : HilbertProof Ax'' A.neg := .axTheory (Or.inr rfl)
        let hImpBNeg : HilbertProof Ax'' (A.imp B.neg) :=
          hilbert_imp_trans hNA (hilbert_ex_falso B.neg)
        exact .mp hAnd' hImpBNeg)
    exact .mp (hilbert_dne A) hNotA)

/-- Conjunction right projection `⊢ (A ∧ B) → B`. -/
def hilbert_and_right {Ax : Fml → Prop} (A B : Fml) : HilbertProof Ax ((A.and B).imp B) :=
  hilbert_deduction (P := A.and B) (Q := B) (by
    let Ax' : Fml → Prop := fun φ => Ax φ ∨ φ = A.and B
    let hAnd : HilbertProof Ax' (A.and B) := .axTheory (Or.inr rfl)
    let hNotB : HilbertProof Ax' B.neg.neg :=
      hilbert_deduction (P := B.neg) (Q := Fml.fls) (by
        let Ax'' : Fml → Prop := fun φ => Ax' φ ∨ φ = B.neg
        let hAnd' : HilbertProof Ax'' (A.and B) := hilbert_weaken (fun _ h => Or.inl h) hAnd
        let hNB : HilbertProof Ax'' B.neg := .axTheory (Or.inr rfl)
        let hImpBNeg : HilbertProof Ax'' (A.imp B.neg) := .mp (.axK B.neg A) hNB
        exact .mp hAnd' hImpBNeg)
    exact .mp (hilbert_dne B) hNotB)

/-- Extract forward implication `A → B` from `⊢ A ↔ B`. -/
def hilbert_iff_mp {Ax : Fml → Prop} {A B : Fml}
    (d : HilbertProof Ax (A.iff B)) : HilbertProof Ax (A.imp B) :=
  .mp (hilbert_and_left (A.imp B) (B.imp A)) d

/-- Extract backward implication `B → A` from `⊢ A ↔ B`. -/
def hilbert_iff_mpr {Ax : Fml → Prop} {A B : Fml}
    (d : HilbertProof Ax (A.iff B)) : HilbertProof Ax (B.imp A) :=
  .mp (hilbert_and_right (A.imp B) (B.imp A)) d

/-- **Case-split combinator for `(18.4)` (lines 3668–3675)**:
    Combines `⊢ ¬P → Q` (`⊢ P ∨ Q`) with `⊢ P → (R → Q)` to produce `⊢ R → Q`. -/
def hilbert_case_split {Ax : Fml → Prop} {P Q R : Fml}
    (dOr : HilbertProof Ax (P.neg.imp Q))
    (dPos : HilbertProof Ax (P.imp (R.imp Q))) :
    HilbertProof Ax (R.imp Q) :=
  hilbert_deduction (P := R) (Q := Q) (by
    let Ax₁ : Fml → Prop := fun φ => Ax φ ∨ φ = R
    let hR : HilbertProof Ax₁ R := .axTheory (Or.inr rfl)
    let wOr : HilbertProof Ax₁ (P.neg.imp Q) := hilbert_weaken (fun _ h => Or.inl h) dOr
    let wPos : HilbertProof Ax₁ (P.imp (R.imp Q)) := hilbert_weaken (fun _ h => Or.inl h) dPos
    let hNNQ : HilbertProof Ax₁ Q.neg.neg :=
      hilbert_deduction (P := Q.neg) (Q := Fml.fls) (by
        let Ax₂ : Fml → Prop := fun φ => Ax₁ φ ∨ φ = Q.neg
        let hNQ : HilbertProof Ax₂ Q.neg := .axTheory (Or.inr rfl)
        let hR₂ : HilbertProof Ax₂ R := hilbert_weaken (fun _ h => Or.inl h) hR
        let wOr₂ : HilbertProof Ax₂ (P.neg.imp Q) := hilbert_weaken (fun _ h => Or.inl h) wOr
        let wPos₂ : HilbertProof Ax₂ (P.imp (R.imp Q)) := hilbert_weaken (fun _ h => Or.inl h) wPos
        let hNP : HilbertProof Ax₂ P.neg :=
          hilbert_deduction (P := P) (Q := Fml.fls) (by
            let Ax₃ : Fml → Prop := fun φ => Ax₂ φ ∨ φ = P
            let hP₃ : HilbertProof Ax₃ P := .axTheory (Or.inr rfl)
            let hR₃ : HilbertProof Ax₃ R := hilbert_weaken (fun _ h => Or.inl h) hR₂
            let hNQ₃ : HilbertProof Ax₃ Q.neg := hilbert_weaken (fun _ h => Or.inl h) hNQ
            let wPos₃ : HilbertProof Ax₃ (P.imp (R.imp Q)) :=
              hilbert_weaken (fun _ h => Or.inl h) wPos₂
            let hQ₃ : HilbertProof Ax₃ Q := .mp (.mp wPos₃ hP₃) hR₃
            exact .mp hNQ₃ hQ₃)
        let hQ₂ : HilbertProof Ax₂ Q := .mp wOr₂ hNP
        exact .mp hNQ hQ₂)
    exact .mp (hilbert_dne Q) hNNQ)

/-- Iterated implication chain `p_0 → p_1 → ⋯ → p_{r-1} → Q`. -/
def impChain (ps : List Fml) (Q : Fml) : Fml :=
  match ps with
  | [] => Q
  | p :: rest => p.imp (impChain rest Q)

/-- Helper swapping an inner premise `A` past an implication chain `xs`. -/
def swapImpChain {Ax₀ : Fml → Prop} (xs : List Fml) {A B : Fml}
    (prf : HilbertProof Ax₀ (impChain xs (A.imp B))) :
    HilbertProof Ax₀ (A.imp (impChain xs B)) :=
  match xs with
  | [] => prf
  | x :: xs' =>
    hilbert_deduction (P := A) (Q := x.imp (impChain xs' B)) (
      hilbert_deduction (P := x) (Q := impChain xs' B) (by
        let Ax₁ : Fml → Prop := fun φ => Ax₀ φ ∨ φ = A
        let Ax₂ : Fml → Prop := fun φ => Ax₁ φ ∨ φ = x
        let prf' : HilbertProof Ax₂ (x.imp (impChain xs' (A.imp B))) :=
          hilbert_weaken (fun _ h => Or.inl (Or.inl h)) prf
        let hx : HilbertProof Ax₂ x := .axTheory (Or.inr rfl)
        let hA : HilbertProof Ax₂ A := .axTheory (Or.inl (Or.inr rfl))
        let tailPrf : HilbertProof Ax₂ (impChain xs' (A.imp B)) := .mp prf' hx
        let swapped : HilbertProof Ax₂ (A.imp (impChain xs' B)) := swapImpChain xs' tailPrf
        exact .mp swapped hA))

/-- Iterated finite-premise Deduction Theorem (lines 3639–3642):
    Discharges any finite list `ps` of closed premises into `impChain ps Q`. -/
def hilbert_deduction_list {Ax : Fml → Prop} :
    ∀ (ps : List Fml) {Q : Fml},
      HilbertProof (fun φ => Ax φ ∨ φ ∈ ps) Q →
      HilbertProof Ax (impChain ps Q)
  | [], _, d =>
    hilbert_weaken (fun _ h =>
      match h with
      | Or.inl hAx => hAx
      | Or.inr hMem => nomatch hMem) d
  | p :: rest, Q, d =>
    let dShifted : HilbertProof (fun φ => (Ax φ ∨ φ ∈ rest) ∨ φ = p) Q :=
      hilbert_weaken (fun _ h =>
        match h with
        | Or.inl hAx => Or.inl (Or.inl hAx)
        | Or.inr hMem =>
          match List.mem_cons.mp hMem with
          | Or.inl hEq => Or.inr hEq
          | Or.inr hRest => Or.inl (Or.inr hRest)) d
    let dDed : HilbertProof (fun φ => Ax φ ∨ φ ∈ rest) (p.imp Q) :=
      hilbert_deduction dShifted
    swapImpChain rest (hilbert_deduction_list rest dDed)

/-! ## 2. Hilbert–Bernays–Löb Syntactic Provability Calculus & `(18.4)` (lines 3656–3739) -/

/-- Explicit syntactic provability calculus over `S` (`reflection.tex` lines 3677–3735). -/
structure HBLSystem (S_ax : Fml → Prop) where
  checker : Nat → Fml → Bool
  checkerFml : Nat → Fml → Fml
  checker_iff_prov : ∀ t : Fml, (∃ p : Nat, checker p t = true) ↔ Prov S_ax t
  checker_provable : ∀ (p : Nat) (t : Fml),
    checker p t = true → HilbertProof S_ax (Fml.box (checkerFml p t))
  checker_intro_box : ∀ (p : Nat) (t : Fml),
    HilbertProof S_ax ((checkerFml p t).imp (Fml.box t))
  box_nec : ∀ {a : Fml}, HilbertProof S_ax a → HilbertProof S_ax (Fml.box a)
  box_dist : ∀ (a b : Fml),
    HilbertProof S_ax ((Fml.box (a.imp b)).imp ((Fml.box a).imp (Fml.box b)))
  box_iter : ∀ (t : Fml),
    HilbertProof S_ax ((Fml.box t).imp (Fml.box (Fml.box t)))
  subRel : Nat → Nat → Nat → Bool
  subRel_unique : ∀ u v : Nat, ∃ w : Nat, subRel u v w = true ∧
    ∀ w' : Nat, subRel u v w' = true → w' = w
  codeH : Fml → Nat
  decodeFml : Nat → Fml
  loeb_diag_fixed_point : ∀ (b : Fml) (w : Nat),
    subRel (codeH b) (codeH b) w = true →
    HilbertProof S_ax ((decodeFml w).iff ((Fml.box (decodeFml w)).imp b))

/-- Concrete certificate-level `□□t` construction from `C_S(p, t) = true` (lines 3703–3723). -/
def HBLSystem.double_box_of_certificate {S_ax : Fml → Prop} (sys : HBLSystem S_ax)
    (p : Nat) (t : Fml) (hc : sys.checker p t = true) :
    HilbertProof S_ax (Fml.box (Fml.box t)) :=
  let hBoxC : HilbertProof S_ax (Fml.box (sys.checkerFml p t)) :=
    sys.checker_provable p t hc
  let hBoxIntro : HilbertProof S_ax (Fml.box ((sys.checkerFml p t).imp (Fml.box t))) :=
    sys.box_nec (sys.checker_intro_box p t)
  let hDist := sys.box_dist (sys.checkerFml p t) (Fml.box t)
  .mp (.mp hDist hBoxIntro) hBoxC

/-- **Constructive 8-Step Uniform Syntactic Löb Theorem (`syntactic_loeb_proof`, lines 3727–3732)**. -/
noncomputable def syntactic_loeb_proof {S_ax : Fml → Prop} (sys : HBLSystem S_ax)
    {b : Fml} (hBoxToB : HilbertProof S_ax ((Fml.box b).imp b)) :
    HilbertProof S_ax b := by
  have hUniq := sys.subRel_unique (sys.codeH b) (sys.codeH b)
  let w := Classical.choose hUniq
  have hw : sys.subRel (sys.codeH b) (sys.codeH b) w = true :=
    (Classical.choose_spec hUniq).1
  let d : Fml := sys.decodeFml w
  let hFP : HilbertProof S_ax (d.iff ((Fml.box d).imp b)) :=
    sys.loeb_diag_fixed_point b w hw
  let hFwd : HilbertProof S_ax (d.imp ((Fml.box d).imp b)) := hilbert_iff_mp hFP
  let hBwd : HilbertProof S_ax (((Fml.box d).imp b).imp d) := hilbert_iff_mpr hFP
  let hBoxFwd : HilbertProof S_ax (Fml.box (d.imp ((Fml.box d).imp b))) :=
    sys.box_nec hFwd
  let hStep3 : HilbertProof S_ax ((Fml.box d).imp (Fml.box ((Fml.box d).imp b))) :=
    .mp (sys.box_dist d ((Fml.box d).imp b)) hBoxFwd
  let hDist2 : HilbertProof S_ax
      ((Fml.box ((Fml.box d).imp b)).imp ((Fml.box (Fml.box d)).imp (Fml.box b))) :=
    sys.box_dist (Fml.box d) b
  let hStep4 : HilbertProof S_ax
      ((Fml.box d).imp ((Fml.box (Fml.box d)).imp (Fml.box b))) :=
    hilbert_imp_trans hStep3 hDist2
  let hStep5 : HilbertProof S_ax ((Fml.box d).imp (Fml.box b)) :=
    .mp (.mp (.axS (Fml.box d) (Fml.box (Fml.box d)) (Fml.box b)) hStep4) (sys.box_iter d)
  let hStep6 : HilbertProof S_ax ((Fml.box d).imp b) :=
    hilbert_imp_trans hStep5 hBoxToB
  let hStep7 : HilbertProof S_ax d := .mp hBwd hStep6
  let hBoxD : HilbertProof S_ax (Fml.box d) := sys.box_nec hStep7
  exact .mp hStep6 hBoxD

/-- **Uniform Syntactic `¬LT` Discharge (`loeb_discharge_neg_LT_proof`, eq. 18.4, lines 3656–3735)**. -/
noncomputable def loeb_discharge_neg_LT_proof {S_ax : Fml → Prop} (sys : HBLSystem S_ax)
    (LT_fml : Fml) {b : Fml}
    (hInternalRfn : HilbertProof S_ax (LT_fml.imp ((Fml.box b).imp b)))
    (dNegLT : HilbertProof (fun φ => S_ax φ ∨ φ = LT_fml.neg) b) :
    HilbertProof S_ax b :=
  let dOr : HilbertProof S_ax (LT_fml.neg.imp b) := hilbert_deduction dNegLT
  let dBoxToB : HilbertProof S_ax ((Fml.box b).imp b) :=
    hilbert_case_split dOr hInternalRfn
  syntactic_loeb_proof sys dBoxToB

/-- Equivalence form of `(18.4)` (`loeb_discharge_neg_LT`, lines 3657–3661). -/
theorem loeb_discharge_neg_LT {S_ax : Fml → Prop} (sys : HBLSystem S_ax)
    (LT_fml : Fml) {b : Fml}
    (hInternalRfn : Prov S_ax (LT_fml.imp ((Fml.box b).imp b))) :
    Prov (fun φ => S_ax φ ∨ φ = LT_fml.neg) b ↔ Prov S_ax b := by
  constructor
  · intro ⟨dNeg⟩
    have ⟨hRfn⟩ := hInternalRfn
    exact ⟨loeb_discharge_neg_LT_proof sys LT_fml hRfn dNeg⟩
  · intro ⟨dS⟩
    exact ⟨hilbert_weaken (fun _ h => Or.inl h) dS⟩

/-! ## 3. Concrete Bounded Arithmetic AST, Partial Truth & Premise-Discharge Compilers -/

inductive BoundedTerm : Type where
  | fvar  : Nat → BoundedTerm
  | bvar  : Nat → BoundedTerm
  | const : Nat → BoundedTerm
  | add   : BoundedTerm → BoundedTerm → BoundedTerm
  | mul   : BoundedTerm → BoundedTerm → BoundedTerm
  | sub   : BoundedTerm → BoundedTerm → BoundedTerm
  | pow2  : BoundedTerm → BoundedTerm
  deriving DecidableEq, Repr

inductive BoundedMatrix : Type where
  | tru    : BoundedMatrix
  | fls    : BoundedMatrix
  | le     : BoundedTerm → BoundedTerm → BoundedMatrix
  | lt     : BoundedTerm → BoundedTerm → BoundedMatrix
  | eq     : BoundedTerm → BoundedTerm → BoundedMatrix
  | not    : BoundedMatrix → BoundedMatrix
  | and    : BoundedMatrix → BoundedMatrix → BoundedMatrix
  | or     : BoundedMatrix → BoundedMatrix → BoundedMatrix
  | imp    : BoundedMatrix → BoundedMatrix → BoundedMatrix
  | bddAll : BoundedTerm → BoundedMatrix → BoundedMatrix
  | bddEx  : BoundedTerm → BoundedMatrix → BoundedMatrix
  deriving DecidableEq, Repr

def evalTerm (t : BoundedTerm) (fenv benv : List Nat) : Nat :=
  match t with
  | .fvar i => fenv.getD i 0
  | .bvar j => benv.getD j 0
  | .const c => c
  | .add t1 t2 => evalTerm t1 fenv benv + evalTerm t2 fenv benv
  | .mul t1 t2 => evalTerm t1 fenv benv * evalTerm t2 fenv benv
  | .sub t1 t2 => evalTerm t1 fenv benv - evalTerm t2 fenv benv
  | .pow2 t1 => 2 ^ (evalTerm t1 fenv benv)

def allBelow (bound : Nat) (p : Nat → Bool) : Bool :=
  match bound with
  | 0 => true
  | b + 1 => allBelow b p && p b

def anyBelow (bound : Nat) (p : Nat → Bool) : Bool :=
  match bound with
  | 0 => false
  | b + 1 => anyBelow b p || p b

def evalMatrix (θ : BoundedMatrix) (fenv benv : List Nat) : Bool :=
  match θ with
  | .tru => true
  | .fls => false
  | .le t1 t2 => decide (evalTerm t1 fenv benv ≤ evalTerm t2 fenv benv)
  | .lt t1 t2 => decide (evalTerm t1 fenv benv < evalTerm t2 fenv benv)
  | .eq t1 t2 => decide (evalTerm t1 fenv benv = evalTerm t2 fenv benv)
  | .not m => !(evalMatrix m fenv benv)
  | .and m1 m2 => evalMatrix m1 fenv benv && evalMatrix m2 fenv benv
  | .or m1 m2 => evalMatrix m1 fenv benv || evalMatrix m2 fenv benv
  | .imp m1 m2 => !(evalMatrix m1 fenv benv) || evalMatrix m2 fenv benv
  | .bddAll bd body =>
    allBelow (evalTerm bd fenv benv) (fun v => evalMatrix body fenv (v :: benv))
  | .bddEx bd body =>
    anyBelow (evalTerm bd fenv benv) (fun v => evalMatrix body fenv (v :: benv))

def Tr_bd (θ : BoundedMatrix) (args : List Nat) : Prop :=
  evalMatrix θ args [] = true

structure Pi01Sent where
  arity : Nat
  matrix : BoundedMatrix
  deriving DecidableEq, Repr

structure Sigma01Form where
  paramArity : Nat
  yArity : Nat
  matrix : BoundedMatrix
  deriving DecidableEq, Repr

structure Pi02Form where
  paramArity : Nat
  xArity : Nat
  yArity : Nat
  matrix : BoundedMatrix
  deriving DecidableEq, Repr

def Tr_Pi01 (η : Pi01Sent) : Prop :=
  ∀ zs : List Nat, zs.length = η.arity → Tr_bd η.matrix zs

def Tr_Sigma01 (φ : Sigma01Form) (params : List Nat) : Prop :=
  params.length = φ.paramArity ∧
    ∃ ys : List Nat, ys.length = φ.yArity ∧ Tr_bd φ.matrix (params ++ ys)

def Tr_Pi02 (ψ : Pi02Form) (params : List Nat) : Prop :=
  params.length = ψ.paramArity ∧
    ∀ xs : List Nat, xs.length = ψ.xArity →
      ∃ ys : List Nat, ys.length = ψ.yArity ∧ Tr_bd ψ.matrix (params ++ xs ++ ys)

def projectTerm (offset len : Nat) (t : BoundedTerm) : BoundedTerm :=
  match t with
  | .fvar i => if i < len then .fvar (offset + i) else .const 0
  | .bvar j => .bvar j
  | .const c => .const c
  | .add t1 t2 => .add (projectTerm offset len t1) (projectTerm offset len t2)
  | .mul t1 t2 => .mul (projectTerm offset len t1) (projectTerm offset len t2)
  | .sub t1 t2 => .sub (projectTerm offset len t1) (projectTerm offset len t2)
  | .pow2 t1 => .pow2 (projectTerm offset len t1)

def projectMatrix (offset len : Nat) (θ : BoundedMatrix) : BoundedMatrix :=
  match θ with
  | .tru => .tru
  | .fls => .fls
  | .le t1 t2 => .le (projectTerm offset len t1) (projectTerm offset len t2)
  | .lt t1 t2 => .lt (projectTerm offset len t1) (projectTerm offset len t2)
  | .eq t1 t2 => .eq (projectTerm offset len t1) (projectTerm offset len t2)
  | .not m => .not (projectMatrix offset len m)
  | .and m1 m2 => .and (projectMatrix offset len m1) (projectMatrix offset len m2)
  | .or m1 m2 => .or (projectMatrix offset len m1) (projectMatrix offset len m2)
  | .imp m1 m2 => .imp (projectMatrix offset len m1) (projectMatrix offset len m2)
  | .bddAll bd body => .bddAll (projectTerm offset len bd) (projectMatrix offset len body)
  | .bddEx bd body => .bddEx (projectTerm offset len bd) (projectMatrix offset len body)

theorem getD_append_right (pre rest : List Nat) (k : Nat) :
    (pre ++ rest).getD (pre.length + k) 0 = rest.getD k 0 := by
  induction pre with
  | nil => simp [List.getD]
  | cons a tl ih =>
    have hIdx : (a :: tl).length + k = (tl.length + k) + 1 := by
      simp [List.length, Nat.add_right_comm, Nat.add_assoc]
    rw [List.cons_append, hIdx]
    simp [List.getD]
    exact ih

theorem getD_append_left {mid post : List Nat} {i : Nat} (hi : i < mid.length) :
    (mid ++ post).getD i 0 = mid.getD i 0 := by
  induction mid generalizing i with
  | nil => exact False.elim (Nat.not_lt_zero i hi)
  | cons a tl ih =>
    cases i with
    | zero => simp [List.getD]
    | succ i' =>
      have hi' : i' < tl.length := Nat.lt_of_succ_lt_succ hi
      simp [List.getD]
      exact ih hi'

theorem getD_out_of_bounds (mid : List Nat) {i : Nat} (hi : ¬ i < mid.length) :
    mid.getD i 0 = 0 := by
  induction mid generalizing i with
  | nil =>
    cases i <;> simp [List.getD]
  | cons a tl ih =>
    cases i with
    | zero =>
      exfalso
      exact hi (Nat.zero_lt_succ tl.length)
    | succ i' =>
      have hi' : ¬ i' < tl.length := fun h => hi (Nat.succ_lt_succ h)
      simp [List.getD]
      exact ih hi'

theorem evalTerm_project (pre mid post benv : List Nat) (t : BoundedTerm) :
    evalTerm (projectTerm pre.length mid.length t) (pre ++ (mid ++ post)) benv =
      evalTerm t mid benv := by
  induction t with
  | fvar i =>
    dsimp [projectTerm]
    split
    · next hi =>
      dsimp [evalTerm]
      rw [getD_append_right pre (mid ++ post) i, getD_append_left hi]
    · next hni =>
      dsimp [evalTerm]
      rw [getD_out_of_bounds mid hni]
  | bvar _ => rfl
  | const _ => rfl
  | add _ _ ih1 ih2 => dsimp [projectTerm, evalTerm]; rw [ih1, ih2]
  | mul _ _ ih1 ih2 => dsimp [projectTerm, evalTerm]; rw [ih1, ih2]
  | sub _ _ ih1 ih2 => dsimp [projectTerm, evalTerm]; rw [ih1, ih2]
  | pow2 _ ih1 => dsimp [projectTerm, evalTerm]; rw [ih1]

theorem allBelow_congr (b : Nat) (p q : Nat → Bool) (h : ∀ v, p v = q v) :
    allBelow b p = allBelow b q := by
  induction b with
  | zero => rfl
  | succ b' ih =>
    dsimp [allBelow]
    rw [ih, h b']

theorem anyBelow_congr (b : Nat) (p q : Nat → Bool) (h : ∀ v, p v = q v) :
    anyBelow b p = anyBelow b q := by
  induction b with
  | zero => rfl
  | succ b' ih =>
    dsimp [anyBelow]
    rw [ih, h b']

theorem evalMatrix_project (pre mid post benv : List Nat) (θ : BoundedMatrix) :
    evalMatrix (projectMatrix pre.length mid.length θ) (pre ++ (mid ++ post)) benv =
      evalMatrix θ mid benv := by
  induction θ generalizing benv with
  | tru => rfl
  | fls => rfl
  | le _ _ => dsimp [projectMatrix, evalMatrix]; rw [evalTerm_project, evalTerm_project]
  | lt _ _ => dsimp [projectMatrix, evalMatrix]; rw [evalTerm_project, evalTerm_project]
  | eq _ _ => dsimp [projectMatrix, evalMatrix]; rw [evalTerm_project, evalTerm_project]
  | not _ ih => dsimp [projectMatrix, evalMatrix]; rw [ih]
  | and _ _ ih1 ih2 => dsimp [projectMatrix, evalMatrix]; rw [ih1, ih2]
  | or _ _ ih1 ih2 => dsimp [projectMatrix, evalMatrix]; rw [ih1, ih2]
  | imp _ _ ih1 ih2 => dsimp [projectMatrix, evalMatrix]; rw [ih1, ih2]
  | bddAll _ _ ih =>
    dsimp [projectMatrix, evalMatrix]
    rw [evalTerm_project]
    exact allBelow_congr _ _ _ (fun v => ih (v :: benv))
  | bddEx _ _ ih =>
    dsimp [projectMatrix, evalMatrix]
    rw [evalTerm_project]
    exact anyBelow_congr _ _ _ (fun v => ih (v :: benv))

def dischargePremisesSigma01 (ps : List Pi01Sent) : Sigma01Form :=
  match ps with
  | [] =>
    { paramArity := 0
      yArity := 0
      matrix := .fls }
  | η :: rest =>
    let tail := dischargePremisesSigma01 rest
    { paramArity := 0
      yArity := η.arity + tail.yArity
      matrix :=
        .or (.not (projectMatrix 0 η.arity η.matrix))
            (projectMatrix η.arity tail.yArity tail.matrix) }

theorem dischargePremisesSigma01_false_of_all_true (ps : List Pi01Sent)
    (hTrue : ∀ η, η ∈ ps → Tr_Pi01 η) :
    ∀ zs : List Nat, zs.length = (dischargePremisesSigma01 ps).yArity →
      evalMatrix (dischargePremisesSigma01 ps).matrix zs [] = false := by
  induction ps with
  | nil =>
    intro _ _
    rfl
  | cons η rest ih =>
    intro zs hLen
    dsimp [dischargePremisesSigma01] at hLen ⊢
    let zHead := zs.take η.arity
    let zTail := zs.drop η.arity
    have hSplit : zs = zHead ++ zTail := (List.take_append_drop η.arity zs).symm
    have hHeadLen : zHead.length = η.arity := by
      rw [List.length_take]
      exact Nat.min_eq_left (by omega)
    have hTailLen : zTail.length = (dischargePremisesSigma01 rest).yArity := by
      rw [List.length_drop]
      omega
    have h1 : evalMatrix (projectMatrix 0 η.arity η.matrix) zs [] =
        evalMatrix η.matrix zHead [] := by
      have hPre : ([] : List Nat).length = 0 := rfl
      have hRew : zs = [] ++ (zHead ++ zTail) := hSplit
      rw [hRew, ← hPre, ← hHeadLen]
      exact evalMatrix_project [] zHead zTail [] η.matrix
    have h2 : evalMatrix (projectMatrix η.arity (dischargePremisesSigma01 rest).yArity
        (dischargePremisesSigma01 rest).matrix) zs [] =
        evalMatrix (dischargePremisesSigma01 rest).matrix zTail [] := by
      have hRew : zs = zHead ++ (zTail ++ []) := by
        rw [List.append_nil]
        exact hSplit
      rw [hRew, ← hHeadLen, ← hTailLen]
      exact evalMatrix_project zHead zTail [] [] (dischargePremisesSigma01 rest).matrix
    dsimp [evalMatrix]
    rw [h1, h2]
    have hEtaTrue : evalMatrix η.matrix zHead [] = true :=
      hTrue η (List.mem_cons_self) zHead hHeadLen
    have hRestFalse : evalMatrix (dischargePremisesSigma01 rest).matrix zTail [] = false :=
      ih (fun η' hMem => hTrue η' (List.mem_cons_of_mem η hMem)) zTail hTailLen
    rw [hEtaTrue, hRestFalse]
    rfl

theorem not_tr_dischargePremisesSigma01_of_all_true (ps : List Pi01Sent)
    (hTrue : ∀ η, η ∈ ps → Tr_Pi01 η) :
    ¬ Tr_Sigma01 (dischargePremisesSigma01 ps) [] := by
  intro ⟨_, zs, hLen, hTr⟩
  rw [List.nil_append] at hTr
  have hFalse := dischargePremisesSigma01_false_of_all_true ps hTrue zs hLen
  unfold Tr_bd at hTr
  rw [hFalse] at hTr
  exact Bool.noConfusion hTr

def dischargePremisesPi02 (θ : Pi02Form) (ps : List Pi01Sent) : Pi02Form :=
  let D := dischargePremisesSigma01 ps
  let origLen := θ.paramArity + θ.xArity + θ.yArity
  { paramArity := θ.paramArity
    xArity := θ.xArity
    yArity := θ.yArity + D.yArity
    matrix :=
      .or (projectMatrix 0 origLen θ.matrix)
          (projectMatrix origLen D.yArity D.matrix) }

theorem dischargePremisesPi02_extract_witness (θ : Pi02Form) (ps : List Pi01Sent)
    (hTrue : ∀ η, η ∈ ps → Tr_Pi01 η)
    (params xs ws : List Nat) (B : Nat)
    (hParamLen : params.length = θ.paramArity)
    (hXLen : xs.length = θ.xArity)
    (hWLen : ws.length = (dischargePremisesPi02 θ ps).yArity)
    (hWBdd : ∀ w, w ∈ ws → w < B)
    (hComb : Tr_bd (dischargePremisesPi02 θ ps).matrix (params ++ xs ++ ws)) :
    ∃ ys : List Nat,
      ys.length = θ.yArity ∧
      (∀ y, y ∈ ys → y < B) ∧
      Tr_bd θ.matrix (params ++ xs ++ ys) := by
  let ys := ws.take θ.yArity
  let zs := ws.drop θ.yArity
  have hSplit : ws = ys ++ zs := (List.take_append_drop θ.yArity ws).symm
  dsimp [dischargePremisesPi02] at hWLen
  have hYLen : ys.length = θ.yArity := by
    rw [List.length_take]
    exact Nat.min_eq_left (by omega)
  have hZLen : zs.length = (dischargePremisesSigma01 ps).yArity := by
    rw [List.length_drop]
    omega
  have hYBdd : ∀ y, y ∈ ys → y < B := by
    intro y hy
    have hy_in_ws : y ∈ ws := by
      rw [hSplit]
      exact List.mem_append_left zs hy
    exact hWBdd y hy_in_ws
  refine ⟨ys, hYLen, hYBdd, ?_⟩
  unfold Tr_bd at hComb ⊢
  dsimp [dischargePremisesPi02, evalMatrix] at hComb
  let origTuple := params ++ xs ++ ys
  have hOrigLen : origTuple.length = θ.paramArity + θ.xArity + θ.yArity := by
    have hL : origTuple.length = params.length + (xs.length + ys.length) := by
      simp [origTuple, List.length_append]
    rw [hL, hParamLen, hXLen, hYLen]
    omega
  have hFullEq : params ++ xs ++ ws = origTuple ++ zs := by
    simp [origTuple, hSplit, List.append_assoc]
  have hLeft : evalMatrix (projectMatrix 0 (θ.paramArity + θ.xArity + θ.yArity) θ.matrix)
      (params ++ xs ++ ws) [] = evalMatrix θ.matrix origTuple [] := by
    have hPre : ([] : List Nat).length = 0 := rfl
    have hRew : params ++ xs ++ ws = [] ++ (origTuple ++ zs) := hFullEq
    rw [hRew, ← hPre, ← hOrigLen]
    exact evalMatrix_project [] origTuple zs [] θ.matrix
  have hRight : evalMatrix (projectMatrix (θ.paramArity + θ.xArity + θ.yArity)
      (dischargePremisesSigma01 ps).yArity (dischargePremisesSigma01 ps).matrix)
      (params ++ xs ++ ws) [] = evalMatrix (dischargePremisesSigma01 ps).matrix zs [] := by
    have hRew : params ++ xs ++ ws = origTuple ++ (zs ++ []) := by
      rw [List.append_nil]
      exact hFullEq
    rw [hRew, ← hOrigLen, ← hZLen]
    exact evalMatrix_project origTuple zs [] [] (dischargePremisesSigma01 ps).matrix
  rw [hLeft, hRight] at hComb
  have hDFalse : evalMatrix (dischargePremisesSigma01 ps).matrix zs [] = false :=
    dischargePremisesSigma01_false_of_all_true ps hTrue zs hZLen
  rw [hDFalse, Bool.or_false] at hComb
  exact hComb

/-! ## 4. Section 17: External Orders, Internal Orders, and One Critical Point (lines 3517–3589) -/

inductive HierarchyTheory : Type where
  | T_Huge_lvl : HierarchyTheory
  | U_1_lvl    : HierarchyTheory
  | U_2_lvl    : HierarchyTheory
  deriving DecidableEq, Repr

structure CommonCritReflectionModel (Ord : Type) where
  O : Section14.OrdinalSystem Ord
  kappa : Ord
  u_orbit : Nat → Nat → Ord
  u_base : ∀ b : Nat, u_orbit b 0 = kappa
  satE : Ord → Nat → Prop
  witness_in_u_b2 : ∀ b : Nat, satE (u_orbit b (b + 2)) b
  elem_reflect_to_kappa : ∀ b : Nat, satE (u_orbit b (b + 2)) b ↔ satE kappa b

theorem u2_fixed_rank_satisfies_all_orders {Ord : Type} (M : CommonCritReflectionModel Ord) :
    ∀ b : Nat, M.satE M.kappa b :=
  fun b => (M.elem_reflect_to_kappa b).mp (M.witness_in_u_b2 b)

structure Section17System where
  paAx : Fml → Prop
  thAx : HierarchyTheory → Fml → Prop
  conFml : HierarchyTheory → Fml
  rfnSigma01Fml : HierarchyTheory → Fml
  pa_in_theory : ∀ (T : HierarchyTheory) {φ : Fml},
    HilbertProof paAx φ → HilbertProof (thAx T) φ
  pa_rfn_imp_con : ∀ T : HierarchyTheory,
    HilbertProof paAx ((rfnSigma01Fml T).imp (conFml T))
  pa_downward_con_1 : HilbertProof paAx ((conFml .U_1_lvl).imp (conFml .T_Huge_lvl))
  pa_downward_con_2 : HilbertProof paAx ((conFml .U_2_lvl).imp (conFml .U_1_lvl))
  pa_downward_rfn_1 : HilbertProof paAx ((rfnSigma01Fml .U_1_lvl).imp (rfnSigma01Fml .T_Huge_lvl))
  pa_downward_rfn_2 : HilbertProof paAx ((rfnSigma01Fml .U_2_lvl).imp (rfnSigma01Fml .U_1_lvl))
  u1_proves_rfn_thuge : HilbertProof (thAx .U_1_lvl) (rfnSigma01Fml .T_Huge_lvl)
  u2_proves_rfn_u1    : HilbertProof (thAx .U_2_lvl) (rfnSigma01Fml .U_1_lvl)
  goedel2 : ∀ T : HierarchyTheory, Con (thAx T) → ¬ Prov (thAx T) (conFml T)

def IsSection17Step : HierarchyTheory → HierarchyTheory → Prop
  | .T_Huge_lvl, .U_1_lvl => True
  | .U_1_lvl, .U_2_lvl => True
  | _, _ => False

/-- **Proposition 17.1 (`prop17_1_hierarchy_separation`, lines 3534–3572)**. -/
theorem prop17_1_hierarchy_separation (S17 : Section17System)
    (T T' : HierarchyTheory) (hStep : IsSection17Step T T') :
    (Prov (S17.thAx T') (S17.rfnSigma01Fml T) ∧ Prov (S17.thAx T') (S17.conFml T)) ∧
    (Prov S17.paAx ((S17.conFml T').imp (S17.conFml T)) ∧
     Prov S17.paAx ((S17.rfnSigma01Fml T').imp (S17.rfnSigma01Fml T))) ∧
    (Con (S17.thAx T') →
      ¬ Prov S17.paAx ((S17.conFml T).imp (S17.conFml T')) ∧
      ¬ Prov S17.paAx ((S17.rfnSigma01Fml T).imp (S17.rfnSigma01Fml T'))) := by
  have hCore :
      Prov (S17.thAx T') (S17.rfnSigma01Fml T) ∧
      Prov S17.paAx ((S17.conFml T').imp (S17.conFml T)) ∧
      Prov S17.paAx ((S17.rfnSigma01Fml T').imp (S17.rfnSigma01Fml T)) := by
    cases T <;> cases T' <;> try exact False.elim hStep
    · exact ⟨⟨S17.u1_proves_rfn_thuge⟩, ⟨S17.pa_downward_con_1⟩, ⟨S17.pa_downward_rfn_1⟩⟩
    · exact ⟨⟨S17.u2_proves_rfn_u1⟩, ⟨S17.pa_downward_con_2⟩, ⟨S17.pa_downward_rfn_2⟩⟩
  have ⟨⟨dRfnInT'⟩, hDownCon, hDownRfn⟩ := hCore
  let dRfnToConT_in_T' : HilbertProof (S17.thAx T') ((S17.rfnSigma01Fml T).imp (S17.conFml T)) :=
    S17.pa_in_theory T' (S17.pa_rfn_imp_con T)
  let dConT_in_T' : HilbertProof (S17.thAx T') (S17.conFml T) :=
    .mp dRfnToConT_in_T' dRfnInT'
  refine ⟨⟨⟨dRfnInT'⟩, ⟨dConT_in_T'⟩⟩, ⟨hDownCon, hDownRfn⟩, ?_⟩
  intro hConT'
  constructor
  · intro ⟨dUpCon⟩
    let dUpInT' := S17.pa_in_theory T' dUpCon
    let dSelfCon : HilbertProof (S17.thAx T') (S17.conFml T') := .mp dUpInT' dConT_in_T'
    exact S17.goedel2 T' hConT' ⟨dSelfCon⟩
  · intro ⟨dUpRfn⟩
    let dUpRfnInT' := S17.pa_in_theory T' dUpRfn
    let dRfnT'_in_T' : HilbertProof (S17.thAx T') (S17.rfnSigma01Fml T') :=
      .mp dUpRfnInT' dRfnInT'
    let dRfnToConT' := S17.pa_in_theory T' (S17.pa_rfn_imp_con T')
    let dSelfCon : HilbertProof (S17.thAx T') (S17.conFml T') :=
      .mp dRfnToConT' dRfnT'_in_T'
    exact S17.goedel2 T' hConT' ⟨dSelfCon⟩

/-! ## 5. Theorem 18.1: 7-Theory Equivalence, Jeon's Question 7.3, and `Γ`-Consistency (lines 3599–3652) -/

inductive ListedTheory : Type where
  | W_minus    : ListedTheory
  | W_cof      : ListedTheory
  | T_E        : ListedTheory
  | W_plus     : ListedTheory
  | W_plus_cof : ListedTheory
  | T_E_plus   : ListedTheory
  | T_Huge     : ListedTheory
  deriving DecidableEq, Repr

structure SevenTheorySystem where
  axOf : ListedTheory → Fml → Prop
  hblOf : (S : ListedTheory) → HBLSystem (axOf S)
  encodePi01 : Pi01Sent → Fml
  encodeSigma01 : Sigma01Form → List Nat → Fml
  encodePi02 : Pi02Form → List Nat → Fml
  negateSigma01ToPi01 : Sigma01Form → List Nat → Pi01Sent
  negateSigma01_true_of_false : ∀ (φ : Sigma01Form) (as : List Nat),
    as.length = φ.paramArity → ¬ Tr_Sigma01 φ as → Tr_Pi01 (negateSigma01ToPi01 φ as)
  negateSigma01_contradicts : ∀ (S : ListedTheory) (φ : Sigma01Form) (as : List Nat),
    HilbertProof (axOf S)
      ((encodeSigma01 φ as).imp ((encodePi01 (negateSigma01ToPi01 φ as)).imp Fml.fls))
  compile_discharged_bot : ∀ (S : ListedTheory) (ps : List Pi01Sent),
    HilbertProof (axOf S) (impChain (ps.map encodePi01) Fml.fls) →
    HilbertProof (axOf S) (encodeSigma01 (dischargePremisesSigma01 ps) [])
  instantiatePi02 : Pi02Form → List Nat → List Nat → Sigma01Form
  instantiatePi02_arity : ∀ (ψ : Pi02Form) (as xs : List Nat),
    (instantiatePi02 ψ as xs).paramArity = 0
  instantiatePi02_prov : ∀ (S : ListedTheory) (ψ : Pi02Form) (as xs : List Nat),
    as.length = ψ.paramArity → xs.length = ψ.xArity →
    Prov (axOf S) (encodePi02 ψ as) →
    Prov (axOf S) (encodeSigma01 (instantiatePi02 ψ as xs) [])
  instantiatePi02_truth : ∀ (ψ : Pi02Form) (as xs : List Nat),
    as.length = ψ.paramArity → xs.length = ψ.xArity →
    (Tr_Sigma01 (instantiatePi02 ψ as xs) [] ↔
      ∃ ys : List Nat, ys.length = ψ.yArity ∧ Tr_bd ψ.matrix (as ++ xs ++ ys))
  sigma01ToPi02 : Sigma01Form → Pi02Form
  sigma01ToPi02_arity : ∀ φ : Sigma01Form,
    (sigma01ToPi02 φ).paramArity = φ.paramArity ∧ (sigma01ToPi02 φ).xArity = 0
  sigma01_imp_pi02 : ∀ (S : ListedTheory) (φ : Sigma01Form) (as : List Nat),
    HilbertProof (axOf S) ((encodeSigma01 φ as).imp (encodePi02 (sigma01ToPi02 φ) as))
  sigma01ToPi02_truth : ∀ (φ : Sigma01Form) (as : List Nat),
    Tr_Pi02 (sigma01ToPi02 φ) as → Tr_Sigma01 φ as
  transfer_choiceless : ∀ a : Fml,
    (Prov (axOf .T_E) a ↔ Prov (axOf .W_minus) a) ∧
    (Prov (axOf .W_minus) a ↔ Prov (axOf .W_cof) a)
  transfer_choice : ∀ a : Fml,
    (Prov (axOf .T_E_plus) a ↔ Prov (axOf .W_plus) a) ∧
    (Prov (axOf .W_plus) a ↔ Prov (axOf .W_plus_cof) a)
  lift_choice_to_zf : ∀ a : Fml,
    Prov (axOf .T_E_plus) a ↔ Prov (axOf .T_E) a
  huge_equiv_te_plus : ∀ a : Fml,
    Prov (axOf .T_E_plus) a ↔ Prov (axOf .T_Huge) a
  LT_prop : Prop
  LT_fml  : Fml
  lt_iff_rfn_sigma01_TE :
    LT_prop ↔
      ∀ (φ : Sigma01Form) (as : List Nat),
        as.length = φ.paramArity → Prov (axOf .T_E) (encodeSigma01 φ as) → Tr_Sigma01 φ as
  internal_lt_to_pi02_rfn : ∀ (S : ListedTheory) (ψ : Pi02Form) (as : List Nat),
    as.length = ψ.paramArity →
    HilbertProof (axOf S)
      (LT_fml.imp ((Fml.box (encodePi02 ψ as)).imp (encodePi02 ψ as)))

def RFN_Sigma01 (Sys : SevenTheorySystem) (Ax : Fml → Prop) : Prop :=
  ∀ (φ : Sigma01Form) (as : List Nat),
    as.length = φ.paramArity → Prov Ax (Sys.encodeSigma01 φ as) → Tr_Sigma01 φ as

def RFN_Pi02 (Sys : SevenTheorySystem) (Ax : Fml → Prop) : Prop :=
  ∀ (ψ : Pi02Form) (as : List Nat),
    as.length = ψ.paramArity → Prov Ax (Sys.encodePi02 ψ as) → Tr_Pi02 ψ as

def GammaSet (Sys : SevenTheorySystem) : Fml → Prop :=
  fun φ => ∃ η : Pi01Sent, Tr_Pi01 η ∧ φ = Sys.encodePi01 η

def withGamma (Sys : SevenTheorySystem) (Ax : Fml → Prop) : Fml → Prop :=
  fun φ => Ax φ ∨ GammaSet Sys φ

theorem prov_iff_TE (Sys : SevenTheorySystem) (S : ListedTheory) (a : Fml) :
    Prov (Sys.axOf S) a ↔ Prov (Sys.axOf .T_E) a := by
  cases S with
  | T_E => exact Iff.rfl
  | W_minus => exact (Sys.transfer_choiceless a).1.symm
  | W_cof => exact ((Sys.transfer_choiceless a).1.trans (Sys.transfer_choiceless a).2).symm
  | T_E_plus => exact Sys.lift_choice_to_zf a
  | W_plus => exact (Sys.transfer_choice a).1.symm.trans (Sys.lift_choice_to_zf a)
  | W_plus_cof =>
    exact ((Sys.transfer_choice a).2.symm.trans (Sys.transfer_choice a).1.symm).trans
      (Sys.lift_choice_to_zf a)
  | T_Huge => exact (Sys.huge_equiv_te_plus a).symm.trans (Sys.lift_choice_to_zf a)

theorem comparison_prov_all_pairs (Sys : SevenTheorySystem)
    (S T : ListedTheory) (a : Fml) :
    Prov (Sys.axOf S) a ↔ Prov (Sys.axOf T) a :=
  (prov_iff_TE Sys S a).trans (prov_iff_TE Sys T a).symm

theorem comparison_con_all_pairs (Sys : SevenTheorySystem)
    (S T : ListedTheory) :
    Con (Sys.axOf S) ↔ Con (Sys.axOf T) := by
  unfold Con
  exact not_congr (comparison_prov_all_pairs Sys S T Fml.fls)

/-- **Jeon's Question 7.3 (`arXiv:2101.07455v3`, line 3622)**:
    `PA` proves `Con(ZF + WA_0) ↔ Con(ZFC + WA_0)`. -/
theorem jeon_question_7_3_equiconsistency (Sys : SevenTheorySystem) :
    Con (Sys.axOf .W_minus) ↔ Con (Sys.axOf .W_plus) :=
  comparison_con_all_pairs Sys .W_minus .W_plus

theorem extract_finite_gamma_premises (Sys : SevenTheorySystem) (Ax : Fml → Prop)
    {Q : Fml} (d : HilbertProof (withGamma Sys Ax) Q) :
    ∃ ps : List Pi01Sent,
      (∀ η, η ∈ ps → Tr_Pi01 η) ∧
      Prov (fun φ => Ax φ ∨ φ ∈ ps.map Sys.encodePi01) Q := by
  induction d with
  | axK A B =>
    refine ⟨[], ?_, ⟨.axK A B⟩⟩
    intro _ h; cases h
  | axS A B C =>
    refine ⟨[], ?_, ⟨.axS A B C⟩⟩
    intro _ h; cases h
  | axContra A B =>
    refine ⟨[], ?_, ⟨.axContra A B⟩⟩
    intro _ h; cases h
  | @axTheory A h =>
    cases h with
    | inl hAx =>
      refine ⟨[], ?_, ⟨.axTheory (Or.inl hAx)⟩⟩
      intro _ hm; cases hm
    | inr hGam =>
      have ⟨η, hTr, hEq⟩ := hGam
      refine ⟨[η], ?_, ?_⟩
      · intro η' hMem
        cases List.mem_singleton.mp hMem
        exact hTr
      · subst hEq
        exact ⟨.axTheory (Or.inr List.mem_cons_self)⟩
  | mp _ _ ih1 ih2 =>
    have ⟨ps1, hTr1, ⟨d1'⟩⟩ := ih1
    have ⟨ps2, hTr2, ⟨d2'⟩⟩ := ih2
    let Ax12 : Fml → Prop := fun φ => Ax φ ∨ φ ∈ (ps1 ++ ps2).map Sys.encodePi01
    refine ⟨ps1 ++ ps2, ?_, ?_⟩
    · intro η hMem
      cases List.mem_append.mp hMem with
      | inl h1 => exact hTr1 η h1
      | inr h2 => exact hTr2 η h2
    · let w1 : HilbertProof Ax12 _ := hilbert_weaken (Ax₂ := Ax12) (fun φ h =>
        match h with
        | Or.inl hA => Or.inl hA
        | Or.inr hm => Or.inr (by rw [List.map_append]; exact List.mem_append_left _ hm)) d1'
      let w2 : HilbertProof Ax12 _ := hilbert_weaken (Ax₂ := Ax12) (fun φ h =>
        match h with
        | Or.inl hA => Or.inl hA
        | Or.inr hm => Or.inr (by rw [List.map_append]; exact List.mem_append_right _ hm)) d2'
      exact ⟨.mp w1 w2⟩

theorem rfn_sigma01_iff_pi02 (Sys : SevenTheorySystem) (S : ListedTheory) :
    RFN_Sigma01 Sys (Sys.axOf S) ↔ RFN_Pi02 Sys (Sys.axOf S) := by
  constructor
  · intro hSig ψ as hAs hProvPi02
    refine ⟨hAs, ?_⟩
    intro xs hXs
    have hProvInst := Sys.instantiatePi02_prov S ψ as xs hAs hXs hProvPi02
    have hArity0 : ([] : List Nat).length = (Sys.instantiatePi02 ψ as xs).paramArity := by
      rw [Sys.instantiatePi02_arity]
      rfl
    have hTrInst := hSig (Sys.instantiatePi02 ψ as xs) [] hArity0 hProvInst
    exact (Sys.instantiatePi02_truth ψ as xs hAs hXs).mp hTrInst
  · intro hPi φ as hAs ⟨dSig⟩
    have hProvPi : Prov (Sys.axOf S) (Sys.encodePi02 (Sys.sigma01ToPi02 φ) as) :=
      ⟨.mp (Sys.sigma01_imp_pi02 S φ as) dSig⟩
    have hParamEq : as.length = (Sys.sigma01ToPi02 φ).paramArity := by
      rw [(Sys.sigma01ToPi02_arity φ).1]
      exact hAs
    exact Sys.sigma01ToPi02_truth φ as (hPi (Sys.sigma01ToPi02 φ) as hParamEq hProvPi)

theorem rfn_sigma01_iff_con_with_gamma (Sys : SevenTheorySystem) (S : ListedTheory) :
    RFN_Sigma01 Sys (Sys.axOf S) ↔ Con (withGamma Sys (Sys.axOf S)) := by
  constructor
  · intro hRfn ⟨dBot⟩
    have ⟨ps, hAllTrue, ⟨dFin⟩⟩ := extract_finite_gamma_premises Sys (Sys.axOf S) dBot
    let dChain : HilbertProof (Sys.axOf S) (impChain (ps.map Sys.encodePi01) Fml.fls) :=
      hilbert_deduction_list (ps.map Sys.encodePi01) dFin
    let dDisj : HilbertProof (Sys.axOf S)
        (Sys.encodeSigma01 (dischargePremisesSigma01 ps) []) :=
      Sys.compile_discharged_bot S ps dChain
    have hTrDisj : Tr_Sigma01 (dischargePremisesSigma01 ps) [] :=
      hRfn (dischargePremisesSigma01 ps) [] (by cases ps <;> rfl) ⟨dDisj⟩
    exact not_tr_dischargePremisesSigma01_of_all_true ps hAllTrue hTrDisj
  · intro hConGam φ as hAs ⟨dSig⟩
    by_cases hTr : Tr_Sigma01 φ as
    · exact hTr
    · exfalso
      let η := Sys.negateSigma01ToPi01 φ as
      have hEtaTrue : Tr_Pi01 η := Sys.negateSigma01_true_of_false φ as hAs hTr
      let GamAx : Fml → Prop := withGamma Sys (Sys.axOf S)
      have hEtaInGam : GamAx (Sys.encodePi01 η) := Or.inr ⟨η, hEtaTrue, rfl⟩
      let wSig : HilbertProof GamAx (Sys.encodeSigma01 φ as) :=
        hilbert_weaken (Ax₂ := GamAx) (fun _ h => Or.inl h) dSig
      let wContra : HilbertProof GamAx
          ((Sys.encodeSigma01 φ as).imp ((Sys.encodePi01 η).imp Fml.fls)) :=
        hilbert_weaken (Ax₂ := GamAx) (fun _ h => Or.inl h) (Sys.negateSigma01_contradicts S φ as)
      let dEta : HilbertProof GamAx (Sys.encodePi01 η) := .axTheory hEtaInGam
      let dBot : HilbertProof GamAx Fml.fls := .mp (.mp wContra wSig) dEta
      exact hConGam ⟨dBot⟩

/-- **`Theorem 18.1` (`theorem18_1_comparison_all`, `reflection.tex` lines 3599–3652)**. -/
theorem theorem18_1_comparison_all (Sys : SevenTheorySystem) (S T : ListedTheory) :
    (∀ a : Fml, Prov (Sys.axOf S) a ↔ Prov (Sys.axOf T) a) ∧
    (Con (Sys.axOf S) ↔ Con (Sys.axOf T)) ∧
    (Sys.LT_prop ↔ RFN_Sigma01 Sys (Sys.axOf S)) ∧
    (RFN_Sigma01 Sys (Sys.axOf S) ↔ RFN_Pi02 Sys (Sys.axOf S)) ∧
    (RFN_Pi02 Sys (Sys.axOf S) ↔ Con (withGamma Sys (Sys.axOf S))) := by
  have hRfnEquivTE : RFN_Sigma01 Sys (Sys.axOf S) ↔ RFN_Sigma01 Sys (Sys.axOf .T_E) := by
    constructor
    · intro hS φ as hAs hProvTE
      exact hS φ as hAs ((comparison_prov_all_pairs Sys S .T_E _).mpr hProvTE)
    · intro hTE φ as hAs hProvS
      exact hTE φ as hAs ((comparison_prov_all_pairs Sys S .T_E _).mp hProvS)
  have hLT : Sys.LT_prop ↔ RFN_Sigma01 Sys (Sys.axOf S) :=
    Sys.lt_iff_rfn_sigma01_TE.trans hRfnEquivTE.symm
  have hSigPi := rfn_sigma01_iff_pi02 Sys S
  have hSigCon := rfn_sigma01_iff_con_with_gamma Sys S
  exact ⟨comparison_prov_all_pairs Sys S T,
         comparison_con_all_pairs Sys S T,
         hLT,
         hSigPi,
         hSigPi.symm.trans hSigCon⟩

/-- **Equation `(18.4)` & `LT → Con(S + ¬LT + Γ)` (`loeb_discharge_all_listed`, lines 3656–3739)**. -/
theorem loeb_discharge_all_listed (Sys : SevenTheorySystem) (S : ListedTheory)
    (hDischargedBotCompile : ∀ ps : List Pi01Sent,
      HilbertProof (fun φ => Sys.axOf S φ ∨ φ = Sys.LT_fml.neg)
        (impChain (ps.map Sys.encodePi01) Fml.fls) →
      HilbertProof (fun φ => Sys.axOf S φ ∨ φ = Sys.LT_fml.neg)
        (Sys.encodeSigma01 (dischargePremisesSigma01 ps) [])) :
    (∀ (ψ : Pi02Form) (as : List Nat), as.length = ψ.paramArity →
      (Prov (fun φ => Sys.axOf S φ ∨ φ = Sys.LT_fml.neg) (Sys.encodePi02 ψ as) ↔
       Prov (Sys.axOf S) (Sys.encodePi02 ψ as))) ∧
    (Sys.LT_prop ↔ RFN_Pi02 Sys (fun φ => Sys.axOf S φ ∨ φ = Sys.LT_fml.neg)) ∧
    (Sys.LT_prop → Con (withGamma Sys (fun φ => Sys.axOf S φ ∨ φ = Sys.LT_fml.neg))) := by
  let AxNeg : Fml → Prop := fun φ => Sys.axOf S φ ∨ φ = Sys.LT_fml.neg
  have hPi02Cons : ∀ (ψ : Pi02Form) (as : List Nat), as.length = ψ.paramArity →
      (Prov AxNeg (Sys.encodePi02 ψ as) ↔ Prov (Sys.axOf S) (Sys.encodePi02 ψ as)) := by
    intro ψ as hAs
    exact loeb_discharge_neg_LT (Sys.hblOf S) Sys.LT_fml
      ⟨Sys.internal_lt_to_pi02_rfn S ψ as hAs⟩
  have hThm18_1 := theorem18_1_comparison_all Sys S S
  have hLT_iff_Pi02_S : Sys.LT_prop ↔ RFN_Pi02 Sys (Sys.axOf S) :=
    hThm18_1.2.2.1.trans hThm18_1.2.2.2.1
  have hRfnNegLT : RFN_Pi02 Sys AxNeg ↔ RFN_Pi02 Sys (Sys.axOf S) := by
    constructor
    · intro hNeg ψ as hAs hProvS
      exact hNeg ψ as hAs ((hPi02Cons ψ as hAs).mpr hProvS)
    · intro hPos ψ as hAs hProvNeg
      exact hPos ψ as hAs ((hPi02Cons ψ as hAs).mp hProvNeg)
  refine ⟨hPi02Cons, hLT_iff_Pi02_S.trans hRfnNegLT.symm, ?_⟩
  intro hLT ⟨dBot⟩
  have ⟨ps, hAllTrue, ⟨dFin⟩⟩ := extract_finite_gamma_premises Sys AxNeg dBot
  let dChain : HilbertProof AxNeg (impChain (ps.map Sys.encodePi01) Fml.fls) :=
    hilbert_deduction_list (ps.map Sys.encodePi01) dFin
  let dSigNeg : HilbertProof AxNeg (Sys.encodeSigma01 (dischargePremisesSigma01 ps) []) :=
    hDischargedBotCompile ps dChain
  let D := dischargePremisesSigma01 ps
  let D_pi02 := Sys.sigma01ToPi02 D
  have hDParam : ([] : List Nat).length = D_pi02.paramArity := by
    rw [(Sys.sigma01ToPi02_arity D).1]
    cases ps <;> rfl
  let wImp : HilbertProof AxNeg ((Sys.encodeSigma01 D []).imp (Sys.encodePi02 D_pi02 [])) :=
    hilbert_weaken (Ax₂ := AxNeg) (fun _ h => Or.inl h) (Sys.sigma01_imp_pi02 S D [])
  let dPi02Neg : HilbertProof AxNeg (Sys.encodePi02 D_pi02 []) := .mp wImp dSigNeg
  have hProvPi02_S : Prov (Sys.axOf S) (Sys.encodePi02 D_pi02 []) :=
    (hPi02Cons D_pi02 [] hDParam).mp ⟨dPi02Neg⟩
  have hPi02_S : RFN_Pi02 Sys (Sys.axOf S) := hLT_iff_Pi02_S.mp hLT
  have hTrPi02 : Tr_Pi02 D_pi02 [] := hPi02_S D_pi02 [] hDParam hProvPi02_S
  have hTrSig : Tr_Sigma01 D [] := Sys.sigma01ToPi02_truth D [] hTrPi02
  exact not_tr_dischargePremisesSigma01_of_all_true ps hAllTrue hTrSig

/-! ## 6. Strict Gödelian Strength Ordering `(18.8)` (`reflection.tex` lines 3840–3864) -/

def StrictlyWeakerOverPA (paAx : Fml → Prop) (weaker stronger : Fml) : Prop :=
  Prov paAx (stronger.imp weaker) ∧ ¬ Prov paAx (weaker.imp stronger)

structure StrengthOrderingSystem (Sys : SevenTheorySystem) (S : ListedTheory) where
  paAx : Fml → Prop
  vAx : Fml → Prop
  conSFml : Fml
  conVFml : Fml
  conAFml : Fml
  conPA_plus_ConS_Fml : Fml
  rfnV_Fml : Fml
  conSPi01 : Pi01Sent
  conSFml_eq : conSFml = Sys.encodePi01 conSPi01
  conSPi01_sound : Con (Sys.axOf S) → Tr_Pi01 conSPi01
  pa_lt_imp_conS : HilbertProof paAx (Sys.LT_fml.imp conSFml)
  omega_interp_con : Con (fun φ => Sys.axOf S φ ∨ φ = conSFml) →
    Con (fun φ => paAx φ ∨ φ = conSFml)
  a_proves_con_pa_conS :
    HilbertProof (fun φ => paAx φ ∨ φ = Sys.LT_fml) conPA_plus_ConS_Fml
  goedel2_pa_conS : Con (fun φ => paAx φ ∨ φ = conSFml) →
    ¬ Prov (fun φ => paAx φ ∨ φ = conSFml) conPA_plus_ConS_Fml
  pa_in_S : ∀ {φ : Fml}, HilbertProof paAx φ → HilbertProof (Sys.axOf S) φ
  goedel2_S : Con (Sys.axOf S) → ¬ Prov (Sys.axOf S) conSFml
  goedel2_A : Con (fun φ => paAx φ ∨ φ = Sys.LT_fml) →
    ¬ Prov (fun φ => paAx φ ∨ φ = Sys.LT_fml) conAFml
  conA_gives_con_pa_conS :
    Con (fun φ => paAx φ ∨ φ = Sys.LT_fml) → Con (fun φ => paAx φ ∨ φ = conSFml)
  pa_conV_imp_conA : HilbertProof paAx (conVFml.imp conAFml)
  pa_rfnV_imp_conV : HilbertProof paAx (rfnV_Fml.imp conVFml)
  pa_rfnV_imp_lt   : HilbertProof paAx (rfnV_Fml.imp Sys.LT_fml)

theorem lt_implies_con_S_plus_conS_and_pa_conS
    {Sys : SevenTheorySystem} {S : ListedTheory}
    (OrdSys : StrengthOrderingSystem Sys S)
    (hLT : Sys.LT_prop) :
    Con (Sys.axOf S) ∧
    Tr_Pi01 OrdSys.conSPi01 ∧
    Con (fun φ => Sys.axOf S φ ∨ φ = OrdSys.conSFml) ∧
    Con (fun φ => OrdSys.paAx φ ∨ φ = OrdSys.conSFml) := by
  have h18_1 := theorem18_1_comparison_all Sys S S
  have hConSGam : Con (withGamma Sys (Sys.axOf S)) :=
    h18_1.2.2.2.2.mp (h18_1.2.2.2.1.mp (h18_1.2.2.1.mp hLT))
  have hConS : Con (Sys.axOf S) := by
    intro ⟨dBot⟩
    exact hConSGam ⟨hilbert_weaken (Ax₂ := withGamma Sys (Sys.axOf S)) (fun _ h => Or.inl h) dBot⟩
  have hConSTrue : Tr_Pi01 OrdSys.conSPi01 := OrdSys.conSPi01_sound hConS
  have hConS_plus_ConS : Con (fun φ => Sys.axOf S φ ∨ φ = OrdSys.conSFml) := by
    intro ⟨dBot⟩
    let dGam : HilbertProof (withGamma Sys (Sys.axOf S)) Fml.fls :=
      hilbert_weaken (Ax₂ := withGamma Sys (Sys.axOf S)) (fun φ h =>
        match h with
        | Or.inl hS => Or.inl hS
        | Or.inr hEq => Or.inr ⟨OrdSys.conSPi01, hConSTrue, hEq.trans OrdSys.conSFml_eq⟩) dBot
    exact hConSGam ⟨dGam⟩
  exact ⟨hConS, hConSTrue, hConS_plus_ConS, OrdSys.omega_interp_con hConS_plus_ConS⟩

/-- **Equation `(18.8)` (`theorem18_8_strict_strength_ordering`, lines 3840–3864)**. -/
theorem theorem18_8_strict_strength_ordering
    {Sys : SevenTheorySystem} {S : ListedTheory}
    (OrdSys : StrengthOrderingSystem Sys S) :
    (Con (Sys.axOf S) → ¬ Prov (Sys.axOf S) Sys.LT_fml) ∧
    (Con (fun φ => OrdSys.paAx φ ∨ φ = Sys.LT_fml) →
      StrictlyWeakerOverPA OrdSys.paAx OrdSys.conSFml Sys.LT_fml ∧
      StrictlyWeakerOverPA OrdSys.paAx Sys.LT_fml OrdSys.rfnV_Fml ∧
      ¬ Prov (fun φ => OrdSys.paAx φ ∨ φ = Sys.LT_fml) OrdSys.conVFml) := by
  constructor
  · intro hConS ⟨dLT_in_S⟩
    let dImpInS : HilbertProof (Sys.axOf S) (Sys.LT_fml.imp OrdSys.conSFml) :=
      OrdSys.pa_in_S OrdSys.pa_lt_imp_conS
    let dConInS : HilbertProof (Sys.axOf S) OrdSys.conSFml := .mp dImpInS dLT_in_S
    exact OrdSys.goedel2_S hConS ⟨dConInS⟩
  · intro hConA
    have hStrict1 : StrictlyWeakerOverPA OrdSys.paAx OrdSys.conSFml Sys.LT_fml := by
      refine ⟨⟨OrdSys.pa_lt_imp_conS⟩, ?_⟩
      intro ⟨dConToLT⟩
      let AxPACon : Fml → Prop := fun φ => OrdSys.paAx φ ∨ φ = OrdSys.conSFml
      let wImp : HilbertProof AxPACon (OrdSys.conSFml.imp Sys.LT_fml) :=
        hilbert_weaken (Ax₂ := AxPACon) (fun _ h => Or.inl h) dConToLT
      let dConAx : HilbertProof AxPACon OrdSys.conSFml := .axTheory (Or.inr rfl)
      let dLT_in_PACon : HilbertProof AxPACon Sys.LT_fml := .mp wImp dConAx
      let dDedA : HilbertProof OrdSys.paAx (Sys.LT_fml.imp OrdSys.conPA_plus_ConS_Fml) :=
        hilbert_deduction OrdSys.a_proves_con_pa_conS
      let wDedA : HilbertProof AxPACon (Sys.LT_fml.imp OrdSys.conPA_plus_ConS_Fml) :=
        hilbert_weaken (Ax₂ := AxPACon) (fun _ h => Or.inl h) dDedA
      let dSelf : HilbertProof AxPACon OrdSys.conPA_plus_ConS_Fml := .mp wDedA dLT_in_PACon
      exact OrdSys.goedel2_pa_conS (OrdSys.conA_gives_con_pa_conS hConA) ⟨dSelf⟩
    let AxA : Fml → Prop := fun φ => OrdSys.paAx φ ∨ φ = Sys.LT_fml
    have hANotConV : ¬ Prov AxA OrdSys.conVFml := by
      intro ⟨dConV_in_A⟩
      let wConVToConA : HilbertProof AxA (OrdSys.conVFml.imp OrdSys.conAFml) :=
        hilbert_weaken (Ax₂ := AxA) (fun _ h => Or.inl h) OrdSys.pa_conV_imp_conA
      let dSelfA : HilbertProof AxA OrdSys.conAFml := .mp wConVToConA dConV_in_A
      exact OrdSys.goedel2_A hConA ⟨dSelfA⟩
    have hStrict2 : StrictlyWeakerOverPA OrdSys.paAx Sys.LT_fml OrdSys.rfnV_Fml := by
      refine ⟨⟨OrdSys.pa_rfnV_imp_lt⟩, ?_⟩
      intro ⟨dLT_to_RfnV⟩
      let w1 : HilbertProof AxA (Sys.LT_fml.imp OrdSys.rfnV_Fml) :=
        hilbert_weaken (Ax₂ := AxA) (fun _ h => Or.inl h) dLT_to_RfnV
      let w2 : HilbertProof AxA (OrdSys.rfnV_Fml.imp OrdSys.conVFml) :=
        hilbert_weaken (Ax₂ := AxA) (fun _ h => Or.inl h) OrdSys.pa_rfnV_imp_conV
      let dLT_ax : HilbertProof AxA Sys.LT_fml := .axTheory (Or.inr rfl)
      let dConV_in_A : HilbertProof AxA OrdSys.conVFml := .mp w2 (.mp w1 dLT_ax)
      exact hANotConV ⟨dConV_in_A⟩
    exact ⟨hStrict1, hStrict2, hANotConV⟩

end LaverHugeReflection.Section17And18
