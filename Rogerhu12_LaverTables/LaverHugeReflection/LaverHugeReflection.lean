/-
  LaverHugeReflection.lean
  Standalone zero-Mathlib (`Init`-only) Lean `v4.37.0-rc2` formalization of:
  - Section 14 (`LaverHugeReflection.Section14Hugeness`): `n`-huge normal fine ultrafilters
    on `P(τ)`, seed derivation `s = e''τ`, quotient ultrapower `< κ`-fixation, identity seed
    `s = [x ↦ x] = j''τ`, `τ`-sequence closure, order shifts `H(m + 2, κ) ⇒ E(m, κ)` and
    `H(m + 1) ⇒ E(m)`, fixed-order Gödelian separation, and `T_E^+ ↔ T_Huge` scheme equivalence.
  - Sections 17 & 18 (`LaverHugeReflection.Section17And18Reflection`): classical Hilbert
    calculus, constructive Deduction Theorem, bounded arithmetic AST & partial truth compilers,
    Hilbert–Bernays–Löb syntactic provability calculus, Proposition 17.1 (`T_Huge ≺ U_1 ≺ U_2`),
    Theorem 18.1 (`7`-theory equivalence & Jeon's Question 7.3), Uniform Syntactic Löb
    Discharge `(18.4)` (`Prov_{S + ¬LT}(b̂) ↔ Prov_S(b̂)`), and Strict Gödelian Strength Ordering
    `(18.8)` (`Con(S) < LT < RFN_{Σ⁰₁}(V)`).
  - Section 18.3 & Synthesis (`LaverHugeReflection.Section18WitnessDomination`): primitive
    recursive classical Laver tables, Theorem 18.2 (`growth:main`), deterministic Minsky
    register machines with `⟨x, y⟩ = 2^x(2y + 1)` trace codes `g(k) < c < q(k) - 1 < q(k)`,
    Corollary 18.3 (`growth:program`), and Theorem 1.1 / Theorem A / Theorem B unboundedness.
  - Concrete Witnesses & Negative Controls (`LaverHugeReflection.WitnessesAndControls`):
    `rfl`-verified Laver-table periods `p_1..p_5`, register-machine runs, zero-Mathlib Zorn's
    Lemma & nonprincipal ultrafilter on `Nat`, and 8 formal negative-control theorems.
-/

import LaverHugeReflection.Section14Hugeness
import LaverHugeReflection.Section17And18Reflection
import LaverHugeReflection.Section18WitnessDomination
import LaverHugeReflection.WitnessesAndControls
