import OMAReductions.R_Firoozbakht_firoozbakht_conjecture_consequence_R3_H1_R1
import Mathlib

/-! Unbundles `R3.H1.R1.H2` into its two distinct Riemann–Siegel remainder theorems (`RS1` and
`RS2`) so each order of the asymptotic expansion can be proved independently:

* `H1`: first-order Riemann–Siegel remainder bound `≤ 5 * t^(-3/4)` for `t ≥ 200`.
* `H2`: second-order (Gabcke) Riemann–Siegel remainder bound `≤ 20 * t^(-5/4)` for `t ≥ 1000`. -/

namespace OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R3_H1_R1_H2_R1

open Real

/-- First-order Riemann–Siegel remainder bound (`RS1`) on `[200, ∞)`. -/
def H1 : Prop := ∀ t : ℝ, 200 ≤ t →
  cos (2*π*(√(t/(2*π)) - ⌊√(t/(2*π))⌋₊)) ≠ 0 →
  |(completedRiemannZeta (1/2 + t*Complex.I)).re / ‖Complex.Gammaℝ (1/2 + t*Complex.I)‖
    - (2 * ∑ n ∈ Finset.Icc 1 ⌊√(t/(2*π))⌋₊,
          cos (t/2*log (t/(2*π)) - t/2 - π/8 + 1/(48*t) - t*log n) / √n
       + (-1)^(⌊√(t/(2*π))⌋₊+1) * (t/(2*π))^(-(1/4:ℝ)) *
          (cos (2*π*((√(t/(2*π)) - ⌊√(t/(2*π))⌋₊)^2 - (√(t/(2*π)) - ⌊√(t/(2*π))⌋₊) - 1/16))
            / cos (2*π*(√(t/(2*π)) - ⌊√(t/(2*π))⌋₊))))| ≤ 5 * t^(-(3/4:ℝ))

/-- Second-order Riemann–Siegel remainder bound (`RS2`) on `[1000, ∞)`. -/
def H2 : Prop := ∀ t : ℝ, 1000 ≤ t →
  cos (2*π*(√(t/(2*π)) - ⌊√(t/(2*π))⌋₊)) ≠ 0 →
  |(completedRiemannZeta (1/2 + t*Complex.I)).re / ‖Complex.Gammaℝ (1/2 + t*Complex.I)‖
    - (2 * ∑ n ∈ Finset.Icc 1 ⌊√(t/(2*π))⌋₊,
          cos (t/2*log (t/(2*π)) - t/2 - π/8 + 1/(48*t) - t*log n) / √n
       + (-1)^(⌊√(t/(2*π))⌋₊+1) * (t/(2*π))^(-(1/4:ℝ)) *
          (cos (2*π*((√(t/(2*π)) - ⌊√(t/(2*π))⌋₊)^2 - (√(t/(2*π)) - ⌊√(t/(2*π))⌋₊) - 1/16))
            / cos (2*π*(√(t/(2*π)) - ⌊√(t/(2*π))⌋₊))
           - iteratedDeriv 3 (fun q : ℝ => cos (2*π*(q^2 - q - 1/16)) / cos (2*π*q))
               (√(t/(2*π)) - ⌊√(t/(2*π))⌋₊) / (96*π^2*√(t/(2*π)))))| ≤ 20 * t^(-(5/4:ℝ))

theorem main : H1 → H2 →
    OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R3_H1_R1.H2 :=
  fun h1 h2 => ⟨h1, h2⟩

end OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R3_H1_R1_H2_R1
