import FormalConjectures.GreensOpenProblems.«40»

/-!
Reduction of Ben Green's Open Problem 40 (arbitrary subsets) to Struik's discrete
over-covering excess sum (Struik 1994, Section 2.4, Eq. 2.10).

Eliminates `ENNReal`, `Filter.liminf`, and `Set` cardinalities in favor of:
  - `H1`: asymptotic linear-in-`2^n` growth of total vertex over-covering excess
    `∑ x, (|B_r(x) ∩ C| - 1)` for arbitrary radius-`r` covering codes `C ⊆ 𝔽₂ n`.
  - `H2`: Struik's finite double-counting excess identity
    `(∑ x, (|B_r(x) ∩ C| - 1)) + 2^n = |C| * |B(n, r)|`.
-/

namespace OMA.R_Green40_green_40_variants_arbitrary_subsets_R3

open Filter Topology
open scoped Pointwise BigOperators ENNReal

/-- Asymptotic over-covering excess growth for radius-`r` covering codes in `𝔽₂ n`. -/
def H1 : Prop :=
  ∀ M : ℕ, ∀ᶠ r : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
    ∀ C : Finset (𝔽₂ n), Green40.IsCoveringFinset n r C →
      M * 2 ^ n ≤ ∑ x : 𝔽₂ n,
        ((C.filter (fun c => hammingNorm (x - c) ≤ r)).card - 1)

/-- Struik's double-counting excess identity (`Struik 1994, Eq. 2.10`). -/
def H2 : Prop :=
  ∀ (n r : ℕ) (C : Finset (𝔽₂ n)), Green40.IsCoveringFinset n r C →
    (∑ x : 𝔽₂ n, ((C.filter (fun c => hammingNorm (x - c) ≤ r)).card - 1)) + 2 ^ n =
      C.card * Nat.card (Green40.hammingBall n r)

theorem main : H1 → H2 → type_of% @Green40.green_40.variants.arbitrary_subsets := by
  intro hExcess hDoubleCount
  change Tendsto Green40.f_tilde atTop (𝓝 ⊤)
  refine ENNReal.tendsto_nhds_top_iff_nat.mpr fun k => ?_
  filter_upwards [hExcess k] with r hr
  have hdens : ∀ᶠ n : ℕ in atTop, ((k + 1 : ℕ) : ℝ≥0∞) ≤ Green40.minDensityFinset n r := by
    filter_upwards [hr] with n hn
    refine le_iInf₂ fun C hc => ?_
    have hsum : k * 2 ^ n ≤ ∑ x : 𝔽₂ n, ((C.filter (fun c => hammingNorm (x - c) ≤ r)).card - 1) :=
      hn C hc
    have hid : (∑ x : 𝔽₂ n, ((C.filter (fun c => hammingNorm (x - c) ≤ r)).card - 1)) + 2 ^ n =
        C.card * Nat.card (Green40.hammingBall n r) :=
      hDoubleCount n r C hc
    have hcost : (k + 1) * 2 ^ n ≤ C.card * Nat.card (Green40.hammingBall n r) := by
      calc
        (k + 1) * 2 ^ n = k * 2 ^ n + 2 ^ n := by ring
        _ ≤ (∑ x : 𝔽₂ n, ((C.filter (fun c => hammingNorm (x - c) ≤ r)).card - 1)) + 2 ^ n :=
          Nat.add_le_add_right hsum (2 ^ n)
        _ = C.card * Nat.card (Green40.hammingBall n r) := hid
    rw [ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl (by simp))]
    exact_mod_cast hcost
  have hk : (k : ℝ≥0∞) < ((k + 1 : ℕ) : ℝ≥0∞) := by
    exact_mod_cast Nat.lt_succ_self k
  exact hk.trans_le (le_liminf_of_le (by isBoundedDefault) hdens)

end OMA.R_Green40_green_40_variants_arbitrary_subsets_R3
