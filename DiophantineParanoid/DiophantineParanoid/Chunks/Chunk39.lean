import DiophantineParanoid.Cert.IntervalTrans

/-!
# Hot-Loaded Isolated Certificate Module `Chunk39`

Process-isolated kernel certificate row `39` (`0` axioms):
Sprint 16 codimension-4 `2 × 6` Cauchy–Binet Gram identity (`det(A A^T) = 379`
across all `C(6, 2) = 15` `2 × 2` minors).
-/

namespace DiophantineParanoid.Chunks

/-- Structural finite integer sum `∑_{c=0}^{n-1} f(c)` (`rfl`-reducible). -/
def c39_finSum : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => c39_finSum n f + f n

/-- Structural integer Laplace determinant of order `L` (`rfl`-reducible). -/
def c39_det : Nat → (Nat → Nat → Int) → Int
  | 0, _ => 1
  | n + 1, M =>
    c39_finSum (n + 1) (fun c =>
      let sign : Int := if c % 2 == 0 then 1 else -1
      sign * M 0 c * c39_det n (fun i j => M (i + 1) (if j < c then j else j + 1)))


/-- `2 × 6` integer matrix `A`. -/
def c39_A (i j : Nat) : Int :=
  match i, j with
  | 0, 0 => 2
  | 0, 1 => 1
  | 0, 2 => (-1)
  | 0, 3 => 3
  | 0, 4 => 0
  | 0, 5 => (-2)
  | 1, 0 => 1
  | 1, 1 => (-2)
  | 1, 2 => 2
  | 1, 3 => 1
  | 1, 4 => 3
  | _, _ => 1

/-- Lexicographic `2`-subset column lookup (`15` subsets of `{0, 1, 2, 3, 4, 5}`). -/
def c39_sub (k j : Nat) : Nat :=
  match k, j with
  | 0, 0 => 0
  | 0, _ => 1
  | 1, 0 => 0
  | 1, _ => 2
  | 2, 0 => 0
  | 2, _ => 3
  | 3, 0 => 0
  | 3, _ => 4
  | 4, 0 => 0
  | 4, _ => 5
  | 5, 0 => 1
  | 5, _ => 2
  | 6, 0 => 1
  | 6, _ => 3
  | 7, 0 => 1
  | 7, _ => 4
  | 8, 0 => 1
  | 8, _ => 5
  | 9, 0 => 2
  | 9, _ => 3
  | 10, 0 => 2
  | 10, _ => 4
  | 11, 0 => 2
  | 11, _ => 5
  | 12, 0 => 3
  | 12, _ => 4
  | 13, 0 => 3
  | 13, _ => 5
  | 14, 0 => 4
  | 14, _ => 5
  | _, _ => 0

/-- Proposition certified in isolated subprocess `Chunk39`. -/
abbrev Chunk39Stmt : Prop :=
  c39_det 2 (fun i j => c39_finSum 6 (fun t => c39_A i t * c39_A j t)) = 379 ∧
  c39_finSum 15 (fun k =>
    let m := c39_det 2 (fun i j => c39_A i (c39_sub k j))
    m * m) = 379

/-- Zero-axiom (`[]`) kernel-reduced certificate for `Chunk39Stmt`. -/
theorem chunk39_cert : Chunk39Stmt :=
  ⟨rfl, rfl⟩

end DiophantineParanoid.Chunks
