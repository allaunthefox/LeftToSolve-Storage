import OMAReductions.R_Firoozbakht_firoozbakht_conjecture_consequence_R3_H1_R1
import Mathlib

/-! Unbundles `R3.H1.R1.H3` into Turing's analytic zero-count integral bound (`TURTH`) and the
finite rational Riemann–Siegel window certificate (`TAIL`) on `[15000000, 15000040]`:

* `H1`: Turing's bound `|∫_{t₁}^{t₂} (N(t) - M(t)) dt| ≤ 3 + (1/5) log t₂` for `600 ≤ t₁ < t₂`.
* `H2`: finite rational sample sequence in `[15000000, 15000040]` with alternating first-order
  Riemann–Siegel signs and tail weight sum `≥ 1852`. -/

namespace OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R3_H1_R1_H3_R1

open Real

/-- Turing's bound (`TURTH`) for the integrated zero-counting error on `[600, ∞)`. -/
def H1 : Prop := ∀ t₁ t₂ : ℝ, 600 ≤ t₁ → t₁ < t₂ →
    |∫ t in t₁..t₂,
        ((∑' ρ : ℂ, if 0 < ρ.im ∧ ρ.im ≤ t then ((analyticOrderAt riemannZeta ρ).toNat : ℝ) else 0)
          - ((t/2*log (t/(2*π)) - t/2 - π/8 + 1/(48*t))/π + 1))| ≤ 3 + 1/5 * log t₂

/-- Finite rational Riemann–Siegel sign certificate (`TAIL`) on `[15000000, 15000040]`. -/
def H2 : Prop := ∃ (m : ℕ) (τ : ℕ → ℚ), (∀ i : ℕ, i < m → τ i < τ (i+1)) ∧ τ 0 = 15000000 ∧
    τ m ≤ 15000040 ∧
    (∀ i : ℕ, i ≤ m →
      let t : ℝ := (τ i : ℝ)
      let a : ℝ := √(t/(2*π))
      let p : ℝ := a - ⌊a⌋₊
      5 * t^(-(3/4:ℝ)) < (-1:ℝ)^(32672085+i) *
        (2 * ∑ n ∈ Finset.Icc 1 ⌊a⌋₊,
            cos (t/2*log (t/(2*π)) - t/2 - π/8 + 1/(48*t) - t*log n) / √n
         + (-1)^(⌊a⌋₊+1) * (t/(2*π))^(-(1/4:ℝ)) * (cos (2*π*(p^2 - p - 1/16)) / cos (2*π*p)))) ∧
    (1852:ℚ) ≤ ∑ i ∈ Finset.Icc 1 m, (15000040 - τ i)

theorem main : H1 → H2 →
    OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R3_H1_R1.H3 :=
  fun h1 h2 => ⟨h1, h2⟩

end OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R3_H1_R1_H3_R1
