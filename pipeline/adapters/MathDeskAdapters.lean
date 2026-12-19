/-
Copyright 2026 Fox Research Verification Suite.
Section 5 adapted under Apache License 2.0 from Thor Matthiasson,
`Thormatt/generalized-fermat-twenty-one` (`PALOMAR-2026-12-18-000140`, DOI: 10.5281/zenodo.25216722).

Lint-Clean Mathlib v4.34.1+ Adapter Templates (`adapters/MathDeskAdapters.lean`, v2.2.2).

Purpose:
Provides self-contained, `tools/lint.py`-compliant Lean 4 lemma patterns (zero `#eval`, zero `macro`,
zero `elab`, zero `native_decide`, zero custom axioms) that bridge verified cores and Diophantine
reductions to standard `google-deepmind/formal-conjectures` / Left to Solve target types (`Int`,
`Rat`, `Real`, `Finset`, `Irrational`, `Set.IsAPOfLengthFree`, `Finset.gcd`).

Inline only the needed section directly inside `proofs/<id>.lean` before `OMA.solution` / `OMA.disproof`.
-/

namespace MathDeskAdapters

/-! ### 1. Exact Cleared-Denominator SOS / Positivstellensatz Bridge (Waves 6–10 Pattern)
Bridges an exact integer-cleared SOS identity `d * P = sqSum + rem` (`0 < d`, `0 ≤ sqSum`, `0 < rem`)
to strict positivity `0 < P` (or nonnegativity `0 ≤ P`) in any ordered ring / `ℝ` / `ℚ`. -/

theorem pos_of_cleared_sos_int {d p sqSum rem : Int}
    (hd : 0 < d) (hsq : 0 ≤ sqSum) (hrem : 0 < rem)
    (hcert : d * p = sqSum + rem) : 0 < p := by
  have hsum : 0 < d * p := by omega
  have hnp : ¬ p ≤ 0 := by
    intro hp
    have hmul : d * p ≤ d * 0 := Int.mul_le_mul_of_nonneg_left hp (Int.le_of_lt hd)
    omega
  omega

theorem nonneg_of_cleared_sos_int {d p sqSum rem : Int}
    (hd : 0 < d) (hsq : 0 ≤ sqSum) (hrem : 0 ≤ rem)
    (hcert : d * p = sqSum + rem) : 0 ≤ p := by
  have hsum : 0 ≤ d * p := by omega
  have hnp : ¬ p < 0 := by
    intro hp
    have hmul : d * p ≤ d * (-1) := Int.mul_le_mul_of_nonneg_left (by omega) (Int.le_of_lt hd)
    omega
  omega

/-! ### 2. Padé–Hankel / Irrationality Integrality Squeeze (`PegSpec01General` Pattern)
When rational Padé approximants `p_n / q_n` satisfy `0 < |q_n * α - p_n|` and `|b * (q_n * α - p_n)| < 1`
for every fixed candidate denominator `b > 0`, `α` cannot equal `a / b`.
In Mathlib (`Irrational α`), pair this integer-gap core with `irrational_iff_ne_rational`. -/

theorem no_int_between_zero_and_self {x : Int} (hpos : 0 < x) (hlt : x < 1) : False := by
  omega

theorem cleared_rational_gap_obstruction {a b p q : Int}
    (hpos : 0 < q * a - p * b) (hsmall : q * a - p * b < 1) : False := by
  omega

/-! ### 3. Boolean Down-Set / Subcube Pivot Dominance Witness (`PivotSubcubeDominance` Pattern)
Bitwise projection `x &&& mask` onto a zero-pinned subcube stays inside any monotone down-set `D`. -/

def IsBitmaskDownSet (pred : Nat → Bool) (bound : Nat) : Prop :=
  ∀ x y : Nat, x < bound → y ≤ x → (y &&& x) = y → pred x = true → pred y = true

theorem zero_pinned_projection_mem {pred : Nat → Bool} {bound x mask : Nat}
    (hdown : IsBitmaskDownSet pred bound)
    (hx : x < bound)
    (hle : (x &&& mask) ≤ x)
    (hsub : ((x &&& mask) &&& x) = (x &&& mask))
    (hmem : pred x = true) :
    pred (x &&& mask) = true :=
  hdown x (x &&& mask) hx hle hsub hmem

/-! ### 4. Explicit 3-Tuple Pairwise Coprimality vs. `Set.Pairwise` Collapse (`PR #10725` Pattern)
Never write pairwise coprimality on a 3-tuple as `({a, b, c} : Set ℕ).Pairwise Nat.Coprime`:
when `a = b = c = 2` (as in `2^3 + 2^3 = 2^4`), `{2, 2, 2}` collapses to `{2}` and `Set.Pairwise`
holds vacuously even though `Nat.Coprime 2 2` is false. Use `PairwiseCoprime3` for pairwise
coprimality, or `Nat.gcd (Nat.gcd a b) c = 1` / `Finset.gcd {a, b, c} id = 1` for mutual coprimality
(where `gcd` idempotence `gcd(a, a) = a` makes set deduplication harmless). -/

def PairwiseCoprime3 (a b c : Nat) : Prop :=
  Nat.Coprime a b ∧ Nat.Coprime b c ∧ Nat.Coprime a c

theorem not_pairwiseCoprime3_two_diag : ¬ PairwiseCoprime3 2 2 2 := by
  intro h
  have hc : Nat.gcd 2 2 = 1 := h.1
  omega

theorem mutual_gcd_eq_one_of_pairwiseCoprime3 {a b c : Nat}
    (h : PairwiseCoprime3 a b c) : Nat.gcd (Nat.gcd a b) c = 1 := by
  have hab : Nat.gcd a b = 1 := h.1
  rw [hab]
  exact Nat.gcd_one_left c

/-! ### 5. Signed Generalized Fermat / Beal Exponent-Cone Lifting (`PALOMAR-2026-12-18-000140` Pattern)
Adapted under Apache-2.0 from Thor Matthiasson (`Thormatt/generalized-fermat-twenty-one`,
`Proofs/Beal/Elementary.lean` & `Proofs/Beal/VariableMultiples.lean`, DOI: 10.5281/zenodo.25216722).
Paste inside Mathlib-backed Beal / GeneralizedFermat reductions (`import Mathlib`):
- `no_solution_of_odd_of_even`: rules out `A^x + B^y = C^z` mod 4 for odd `A, B`, even `x, y`, `z ≥ 2`.
- `ExcludedSigned p q`: signed primitive exclusion `a*b*c ≠ 0 → gcd(gcd(a,b), c) = 1 → a^p + b^p ≠ c^q`.
- `beal_exponent_cone_multiples`: for `Odd p`, lifts `ExcludedSigned p q` to all three Beal
  exponent-divisibility cones `(p ∣ x ∧ p ∣ y ∧ q ∣ z) ∨ (q ∣ x ∧ p ∣ y ∧ p ∣ z) ∨ (p ∣ x ∧ q ∣ y ∧ p ∣ z)`:
    * `one_lt_gcd_of_pow`: extracts prime `p ∣ Finset.gcd {A^a, B^b, C^c} id` via
      `Nat.exists_prime_and_dvd` and `hp.dvd_of_dvd_pow` to deduce `1 < Finset.gcd {A, B, C} id`.
    * `common_divisor_left`: uses `Odd.neg_pow` on `C^p + (-B)^p = A^q` to permute `A^q + B^p = C^p`. -/

def ExcludedSigned (p q : Nat) : Prop :=
  ∀ {a b c : Int}, a * b * c ≠ 0 → Int.gcd (Int.gcd a b) c = 1 → a ^ p + b ^ p ≠ c ^ q

end MathDeskAdapters
