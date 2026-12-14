import DiophantineParanoid.Cert.IntervalTrans

/-!
# Hot-Loaded Isolated Certificate Module `Chunk35`

Process-isolated kernel certificate row `35` (`0` axioms):
Sprint 16 codimension-2 `3 × 5` Cauchy–Binet compound minor identity (`det(A A^T) = 1025`
across all `C(5, 3) = 10` minors) and `5 × 5` Gram rank-collapse `det(A^T A) = 0`.
-/

namespace DiophantineParanoid.Chunks

/-- Structural finite integer sum `∑_{c=0}^{n-1} f(c)` (`rfl`-reducible). -/
def c35_finSum : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => c35_finSum n f + f n

/-- Structural integer Laplace determinant of order `L` (`rfl`-reducible). -/
def c35_det : Nat → (Nat → Nat → Int) → Int
  | 0, _ => 1
  | n + 1, M =>
    c35_finSum (n + 1) (fun c =>
      let sign : Int := if c % 2 == 0 then 1 else -1
      sign * M 0 c * c35_det n (fun i j => M (i + 1) (if j < c then j else j + 1)))


/-- `3 × 5` integer matrix `A`. -/
def c35_A (i j : Nat) : Int :=
  match i, j with
  | 0, 0 => 1
  | 0, 1 => 0
  | 0, 2 => 2
  | 0, 3 => (-1)
  | 0, 4 => 1
  | 1, 0 => 0
  | 1, 1 => 2
  | 1, 2 => (-1)
  | 1, 3 => 1
  | 1, 4 => 2
  | 2, 0 => 2
  | 2, 1 => (-1)
  | 2, 2 => 1
  | 2, 3 => 3
  | _, _ => 0

/-- Lexicographic `3`-subset column lookup (`10` subsets of `{0, 1, 2, 3, 4}`). -/
def c35_sub (k j : Nat) : Nat :=
  match k, j with
  | 0, 0 => 0
  | 0, 1 => 1
  | 0, _ => 2
  | 1, 0 => 0
  | 1, 1 => 1
  | 1, _ => 3
  | 2, 0 => 0
  | 2, 1 => 1
  | 2, _ => 4
  | 3, 0 => 0
  | 3, 1 => 2
  | 3, _ => 3
  | 4, 0 => 0
  | 4, 1 => 2
  | 4, _ => 4
  | 5, 0 => 0
  | 5, 1 => 3
  | 5, _ => 4
  | 6, 0 => 1
  | 6, 1 => 2
  | 6, _ => 3
  | 7, 0 => 1
  | 7, 1 => 2
  | 7, _ => 4
  | 8, 0 => 1
  | 8, 1 => 3
  | 8, _ => 4
  | 9, 0 => 2
  | 9, 1 => 3
  | 9, _ => 4
  | _, _ => 0

/-- Proposition certified in isolated subprocess `Chunk35`. -/
abbrev Chunk35Stmt : Prop :=
  c35_det 3 (fun i j => c35_finSum 5 (fun t => c35_A i t * c35_A j t)) = 1025 ∧
  c35_finSum 10 (fun k =>
    let m := c35_det 3 (fun i j => c35_A i (c35_sub k j))
    m * m) = 1025 ∧
  c35_det 5 (fun i j => c35_finSum 3 (fun t => c35_A t i * c35_A t j)) = 0

/-- Zero-axiom (`[]`) kernel-reduced certificate for `Chunk35Stmt`. -/
theorem chunk35_cert : Chunk35Stmt :=
  ⟨rfl, rfl, rfl⟩

end DiophantineParanoid.Chunks
