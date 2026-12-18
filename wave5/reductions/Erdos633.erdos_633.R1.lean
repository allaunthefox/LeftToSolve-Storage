import FormalConjectures.ErdosProblems.«633»

/-!
# Left to Solve Reduction R1 for Erdos Problem 633 (`Erdos633.erdos_633`)

Decomposes `Erdos633.erdos_633` via the complete 8-family classification of
Beeson, Laczkovich, and Zhang [BLZ26, Theorem 1] (arXiv:2604.03609v4, Nov 2026):
  * `H1`: Explicit specification of the upstream `erdos_633.answer` set as the
    complement of the 8 non-square tiling triangle families `(1)-(8)`.
  * `H2`: Forward (necessity) direction [BLZ26, Section 3, Theorem 1 (->)]:
    every triangle admitting a non-square congruent dissection satisfies at
    least one of the 8 geometric/arithmetic conditions under some vertex
    permutation `σ : Equiv.Perm (Fin 3)`.
  * `H3`: Reverse (sufficiency & rank-0 elliptic-curve non-squareness) direction
    [BLZ26, Sections 4-5, Theorem 1 (<-)]: every triangle satisfying any of the
    8 conditions admits an `n`-congruent dissection with `¬ IsSquare n`.
-/

open Affine Erdos633
open scoped EuclideanGeometry

namespace OMA.R_Erdos633_erdos_633_R1

def H1 : Prop :=
  ∀ T : Triangle ℝ ℝ²,
    T ∈ erdos_633.answer ↔
      ¬ (∃ σ : Equiv.Perm (Fin 3),
        let A : ℝ := ∠ (T.points (σ 2)) (T.points (σ 0)) (T.points (σ 1))
        let B : ℝ := ∠ (T.points (σ 0)) (T.points (σ 1)) (T.points (σ 2))
        let C : ℝ := ∠ (T.points (σ 1)) (T.points (σ 2)) (T.points (σ 0))
        let a : ℝ := dist (T.points (σ 1)) (T.points (σ 2))
        let b : ℝ := dist (T.points (σ 2)) (T.points (σ 0))
        (A = B) ∨
        (C = Real.pi / 2 ∧
          ∃ M K : ℕ, M ≠ 0 ∧ K ≠ 0 ∧ ¬ IsSquare (M ^ 2 + K ^ 2) ∧ a * (K : ℝ) = b * (M : ℝ)) ∨
        (A = Real.pi / 6 ∧ B = Real.pi / 2 ∧ C = Real.pi / 3) ∨
        (C = Real.pi / 3 ∧ ∃ q : ℚ, Real.sqrt 3 * Real.tan (A / 2) = (q : ℝ)) ∨
        (B = 2 * A ∧ ∃ q : ℚ, Real.sqrt 3 * Real.tan (A / 2) = (q : ℝ)) ∨
        (B = 2 * A ∧ ∃ q : ℚ, Real.sin (A / 2) = (q : ℝ)) ∨
        (C = A / 2 + B ∧
          ∃ M K : ℤ, K ≠ 0 ∧ ¬ IsSquare (2 * K ^ 2 - M ^ 2) ∧
            2 * Real.sin (A / 4) = (M : ℝ) / (K : ℝ)) ∨
        (C = 2 * A + B / 2 ∧ ∃ q : ℚ, Real.sqrt 3 * Real.tan (A / 2) = (q : ℝ)))

def H2 : Prop :=
  ∀ (T : Triangle ℝ ℝ²) (n : ℕ),
    IsCuttable n T → ¬ IsSquare n →
      ∃ σ : Equiv.Perm (Fin 3),
        let A : ℝ := ∠ (T.points (σ 2)) (T.points (σ 0)) (T.points (σ 1))
        let B : ℝ := ∠ (T.points (σ 0)) (T.points (σ 1)) (T.points (σ 2))
        let C : ℝ := ∠ (T.points (σ 1)) (T.points (σ 2)) (T.points (σ 0))
        let a : ℝ := dist (T.points (σ 1)) (T.points (σ 2))
        let b : ℝ := dist (T.points (σ 2)) (T.points (σ 0))
        (A = B) ∨
        (C = Real.pi / 2 ∧
          ∃ M K : ℕ, M ≠ 0 ∧ K ≠ 0 ∧ ¬ IsSquare (M ^ 2 + K ^ 2) ∧ a * (K : ℝ) = b * (M : ℝ)) ∨
        (A = Real.pi / 6 ∧ B = Real.pi / 2 ∧ C = Real.pi / 3) ∨
        (C = Real.pi / 3 ∧ ∃ q : ℚ, Real.sqrt 3 * Real.tan (A / 2) = (q : ℝ)) ∨
        (B = 2 * A ∧ ∃ q : ℚ, Real.sqrt 3 * Real.tan (A / 2) = (q : ℝ)) ∨
        (B = 2 * A ∧ ∃ q : ℚ, Real.sin (A / 2) = (q : ℝ)) ∨
        (C = A / 2 + B ∧
          ∃ M K : ℤ, K ≠ 0 ∧ ¬ IsSquare (2 * K ^ 2 - M ^ 2) ∧
            2 * Real.sin (A / 4) = (M : ℝ) / (K : ℝ)) ∨
        (C = 2 * A + B / 2 ∧ ∃ q : ℚ, Real.sqrt 3 * Real.tan (A / 2) = (q : ℝ))

def H3 : Prop :=
  ∀ T : Triangle ℝ ℝ²,
    (∃ σ : Equiv.Perm (Fin 3),
      let A : ℝ := ∠ (T.points (σ 2)) (T.points (σ 0)) (T.points (σ 1))
      let B : ℝ := ∠ (T.points (σ 0)) (T.points (σ 1)) (T.points (σ 2))
      let C : ℝ := ∠ (T.points (σ 1)) (T.points (σ 2)) (T.points (σ 0))
      let a : ℝ := dist (T.points (σ 1)) (T.points (σ 2))
      let b : ℝ := dist (T.points (σ 2)) (T.points (σ 0))
      (A = B) ∨
      (C = Real.pi / 2 ∧
        ∃ M K : ℕ, M ≠ 0 ∧ K ≠ 0 ∧ ¬ IsSquare (M ^ 2 + K ^ 2) ∧ a * (K : ℝ) = b * (M : ℝ)) ∨
      (A = Real.pi / 6 ∧ B = Real.pi / 2 ∧ C = Real.pi / 3) ∨
      (C = Real.pi / 3 ∧ ∃ q : ℚ, Real.sqrt 3 * Real.tan (A / 2) = (q : ℝ)) ∨
      (B = 2 * A ∧ ∃ q : ℚ, Real.sqrt 3 * Real.tan (A / 2) = (q : ℝ)) ∨
      (B = 2 * A ∧ ∃ q : ℚ, Real.sin (A / 2) = (q : ℝ)) ∨
      (C = A / 2 + B ∧
        ∃ M K : ℤ, K ≠ 0 ∧ ¬ IsSquare (2 * K ^ 2 - M ^ 2) ∧
          2 * Real.sin (A / 4) = (M : ℝ) / (K : ℝ)) ∨
      (C = 2 * A + B / 2 ∧ ∃ q : ℚ, Real.sqrt 3 * Real.tan (A / 2) = (q : ℝ))) →
    ∃ n : ℕ, IsCuttable n T ∧ ¬ IsSquare n

theorem main : H1 → H2 → H3 → type_of% @Erdos633.erdos_633 := by
  intro h1 h2 h3 T
  constructor
  · intro hmem n hcut
    exact Classical.byContradiction (fun hnsq => (h1 T).mp hmem (h2 T n hcut hnsq))
  · intro hall
    exact (h1 T).mpr (fun hblz =>
      let ⟨n, hcut, hnsq⟩ := h3 T hblz
      hnsq (hall n hcut))

end OMA.R_Erdos633_erdos_633_R1
