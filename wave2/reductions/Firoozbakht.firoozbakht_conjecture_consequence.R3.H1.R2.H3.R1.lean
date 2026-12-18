import OMAReductions.R_Firoozbakht_firoozbakht_conjecture_consequence_R3_H1_R2
import Mathlib

/-! Unbundles the three-way conjunction `R3.H1.R2.H3` so the two finite Riemann–Siegel sign
certificates (`TAIL` on `[15000000, 15000040]` and the low punctured block on `[200, 2573599/256]`)
can be closed independently of Turing's analytic zero-count integral bound (`TURTH`):

* `H1`: Turing's integral bound on `[600, ∞)`.
* `H2`: finite rational sign certificate (`TAIL`) on `[15000000, 15000040]`.
* `H3`: finite 10126-step punctured sign block on `[200, 2573599/256]` with 8 listed exceptions. -/

namespace OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R3_H1_R2_H3_R1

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

/-- Finite 10126-point punctured Riemann–Siegel sign block on `[200, 2573599/256]`. -/
def H3 : Prop := ∃ τ : ℕ → ℚ, (∀ i : ℕ, i < 10126 → τ i < τ (i+1)) ∧ τ 0 = 200 ∧
 τ 10126 = 2573599/256 ∧
 ∀ i : ℕ, i < 10126 →
 (let t : ℝ := (τ i : ℝ)
 let a : ℝ := √(t/(2*π))
 let p : ℝ := a - ⌊a⌋₊
 5 * t^(-(3/4:ℝ)) < (-1:ℝ)^(0+i) *
 (2 * ∑ n ∈ Finset.Icc 1 ⌊a⌋₊,
 cos (t/2*log (t/(2*π)) - t/2 - π/8 + 1/(48*t) - t*log n) / √n
 + (-1)^(⌊a⌋₊+1) * (t/(2*π))^(-(1/4:ℝ)) * (cos (2*π*(p^2 - p - 1/16)) / cos (2*π*p))))
 ∨ (τ i, (0+i) % 2) ∈ ([(69133301/65536,0), (87105469/65536,1), (129579248/65536,1), (281331107/65536,0), (300790398/65536,0), (327050637/65536,1), (342702182/65536,0), (459085044/65536,0)] : List (ℚ × ℕ))

theorem main : H1 → H2 → H3 →
    OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R3_H1_R2.H3 :=
  fun h1 h2 h3 => ⟨⟨h1, h2⟩, h3⟩

end OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R3_H1_R2_H3_R1
