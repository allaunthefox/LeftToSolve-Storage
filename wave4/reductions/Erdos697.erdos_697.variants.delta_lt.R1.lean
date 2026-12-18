import FormalConjectures.ErdosProblems.«697»
import Mathlib

/-!
# Left to Solve Reduction R1 for `Erdos697.erdos_697.variants.delta_lt`

Decomposes `Erdos697.erdos_697.variants.delta_lt`:
  `∀ (m : ℕ) (α : ℝ), 0 < m → Erdos697.δ m α < (m ^ α + 1) / m`
into two self-contained, `Erdos697.δ`-free Mathlib steps:
1. `H1`: Finite arithmetic-progression natural-density union bound reducing any density `d0`
   of `{n : ℕ | ∃ d, d ≡ 1 [MOD m] ∧ (d : ℝ) ∈ Set.Ioo 1 (Real.exp (m ^ α)) ∧ d ∣ n}`
   to a finite harmonic progression sum `∑ k ∈ Finset.Icc 1 K, 1 / (k * m + 1)` with
   `(K : ℝ) * m + 1 ≤ Real.exp (m ^ α)`.
2. `H2`: Telescoping exponential upper bound `∑ k ∈ Finset.Icc 1 K, 1 / (k * m + 1) ≤ m ^ α / m`
   whenever `(K : ℝ) * m + 1 ≤ Real.exp (m ^ α)` and `0 < m`.
-/

namespace OMA.R_Erdos697_erdos_697_variants_delta_lt_R1

def H1 : Prop :=
  ∀ (m : ℕ) (α d0 : ℝ),
    0 < m →
    Set.HasDensity
      {n : ℕ | ∃ d : ℕ, d ≡ 1 [MOD m] ∧
        (d : ℝ) ∈ Set.Ioo (1 : ℝ) (Real.exp ((m : ℝ) ^ α)) ∧ d ∣ n} d0 →
    ∃ K : ℕ, (K : ℝ) * (m : ℝ) + (1 : ℝ) ≤ Real.exp ((m : ℝ) ^ α) ∧
      d0 ≤ Finset.sum (Finset.Icc 1 K) (fun k : ℕ => (1 : ℝ) / ((k : ℝ) * (m : ℝ) + (1 : ℝ)))

def H2 : Prop :=
  ∀ (m K : ℕ) (α : ℝ),
    0 < m →
    (K : ℝ) * (m : ℝ) + (1 : ℝ) ≤ Real.exp ((m : ℝ) ^ α) →
    Finset.sum (Finset.Icc 1 K) (fun k : ℕ => (1 : ℝ) / ((k : ℝ) * (m : ℝ) + (1 : ℝ))) ≤
      ((m : ℝ) ^ α) / (m : ℝ)

theorem main : H1 → H2 → type_of% @Erdos697.erdos_697.variants.delta_lt := by
  intro h1 h2 m α hm
  have hdens :
      Set.HasDensity
        {n : ℕ | ∃ d : ℕ, d ≡ 1 [MOD m] ∧
          (d : ℝ) ∈ Set.Ioo (1 : ℝ) (Real.exp ((m : ℝ) ^ α)) ∧ d ∣ n}
        (Erdos697.δ m α) :=
    (Erdos697.density_exists m α).choose_spec
  rcases h1 m α (Erdos697.δ m α) hm hdens with ⟨K, hK_exp, hle1⟩
  have hle2 :
      Finset.sum (Finset.Icc 1 K) (fun k : ℕ => (1 : ℝ) / ((k : ℝ) * (m : ℝ) + (1 : ℝ))) ≤
        ((m : ℝ) ^ α) / (m : ℝ) :=
    h2 m K α hm hK_exp
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hnum : (m : ℝ) ^ α < (m : ℝ) ^ α + (1 : ℝ) := by linarith
  have hlt : ((m : ℝ) ^ α) / (m : ℝ) < ((m : ℝ) ^ α + (1 : ℝ)) / (m : ℝ) :=
    div_lt_div_of_pos_right hnum hm_pos
  exact lt_of_le_of_lt (le_trans hle1 hle2) hlt

end OMA.R_Erdos697_erdos_697_variants_delta_lt_R1
