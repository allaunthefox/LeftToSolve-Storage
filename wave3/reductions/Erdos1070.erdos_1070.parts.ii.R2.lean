-- Left to Solve Collision-Free Reduction R2 for Erdos1070.erdos_1070.parts.ii
-- Decomposes Erdos 1070 Part (ii) directly in EuclideanSpace R (Fin 2) via:
--   H1: Exact 29-vertex planar unit-distance witness and integer Euclidean-isometry dual LP certificate
--   H2: Finite Folner / Minkowski-sum averaging over Euclidean isometries yielding 4 * indepNum < card

import FormalConjectures.ErdosProblems.«1070»

namespace OMA.R_Erdos1070_erdos_1070_parts_ii_R2

def H1 : Prop :=
  ∃ p : Fin 29 → EuclideanSpace ℝ (Fin 2),
    Function.Injective p ∧
    ∃ C : List (ℤ × Finset (Fin 29) × Finset (Fin 29)),
      (∀ r ∈ C, ∃ f : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2),
        r.2.1.image (f ∘ p) = r.2.2.image p) ∧
      ∃ D N : ℤ,
        0 < D ∧
        4 * D < N ∧
        ∀ I : Finset (Fin 29),
          (∀ i ∈ I, ∀ j ∈ I, dist (p i) (p j) ≠ 1) →
          N * (if (0 : Fin 29) ∈ I then 1 else 0) ≤
            D + (C.map fun r =>
              r.1 * ((if r.2.1 ⊆ I then (1 : ℤ) else 0) -
                     (if r.2.2 ⊆ I then (1 : ℤ) else 0))).sum

def H2 : Prop :=
  (∃ p : Fin 29 → EuclideanSpace ℝ (Fin 2),
    Function.Injective p ∧
    ∃ C : List (ℤ × Finset (Fin 29) × Finset (Fin 29)),
      (∀ r ∈ C, ∃ f : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2),
        r.2.1.image (f ∘ p) = r.2.2.image p) ∧
      ∃ D N : ℤ,
        0 < D ∧
        4 * D < N ∧
        ∀ I : Finset (Fin 29),
          (∀ i ∈ I, ∀ j ∈ I, dist (p i) (p j) ≠ 1) →
          N * (if (0 : Fin 29) ∈ I then 1 else 0) ≤
            D + (C.map fun r =>
              r.1 * ((if r.2.1 ⊆ I then (1 : ℤ) else 0) -
                     (if r.2.2 ⊆ I then (1 : ℤ) else 0))).sum) →
  ∃ X : Finset (EuclideanSpace ℝ (Fin 2)),
    0 < X.card ∧
    4 * (UnitDistancePlaneGraph (X : Set (EuclideanSpace ℝ (Fin 2)))).indepNum < X.card

theorem main : H1 → H2 → type_of% @Erdos1070.erdos_1070.parts.ii := by
  intro h1 h2 hall
  obtain ⟨X, _, hlt⟩ := h2 h1
  have hfle : Erdos1070.f X.card ≤
      (UnitDistancePlaneGraph (X : Set (EuclideanSpace ℝ (Fin 2)))).indepNum :=
    Erdos1070.f_le X
  have hfn_lt : 4 * Erdos1070.f X.card < X.card :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 4 hfle) hlt
  have hreal_lt : (4 : ℝ) * (Erdos1070.f X.card : ℝ) < (X.card : ℝ) := by
    exact_mod_cast hfn_lt
  have hge : (X.card : ℝ) / 4 ≤ (Erdos1070.f X.card : ℝ) := hall X.card
  linarith

end OMA.R_Erdos1070_erdos_1070_parts_ii_R2
