import OMAReductions.R_Firoozbakht_firoozbakht_conjecture_consequence_R3_H1_R1
import Mathlib

/-! Unbundles `R3.H1.R1.H1` into its two independent components so the finite rational sign
certificate on `[14, 200]` can be closed separately from the analytic explicit-formula bound:

* `H1`: certified 80-point rational sign table (`LOW`) for `completedRiemannZeta` on `[14, 200]`.
* `H2`: finite-height Riemann Hypothesis up to `15000000` (with zero-free `[0, 14]`) implies
  Dusart's prime-counting lower bound `n / (log n - 1) ≤ π(n)` for all `n ≥ 5393`. -/

namespace OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R3_H1_R1_H1_R1

open Real

/-- Certified 80-point rational sign sequence (`LOW`) on `[14, 200]`. -/
def H1 : Prop := ∃ τ : ℕ → ℚ, StrictMono τ ∧ τ 0 = 14 ∧ τ 79 = 200 ∧
    ∀ i : ℕ, i ≤ 79 →
      0 < (-1:ℝ)^(i+1) * (completedRiemannZeta (1/2 + ((τ i : ℚ) : ℝ) * Complex.I)).re

/-- Finite-height Riemann Hypothesis up to ordinate `15000000` with no zeros up to `14` implies
Dusart's prime-counting inequality from `5393` onward. -/
def H2 : Prop := (∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → |ρ.im| ≤ 15000000 →
    ρ.re = 1/2 ∧ 14 < |ρ.im|) →
   (∀ n : ℕ, 5393 ≤ n → (n:ℝ)/(log (n:ℝ)-1) ≤ n.primeCounting)

theorem main : H1 → H2 →
    OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R3_H1_R1.H1 :=
  fun h1 h2 => ⟨h1, h2⟩

end OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R3_H1_R1_H1_R1
