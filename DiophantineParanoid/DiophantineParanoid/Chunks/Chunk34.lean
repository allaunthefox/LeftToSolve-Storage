import DiophantineParanoid.Cert.IntervalTrans

/-!
# Hot-Loaded Isolated Certificate Module `Chunk34`

Process-isolated kernel certificate row `34` (`0` axioms):
Sprint 16 `3 × 4` Cauchy–Binet Gram identity (`det(A A^T) = 616 = ∑_{|I|=3} Δ_I(A)^2`)
paired with the rank-deficiency identity `det(A^T A) = 0` (`4 > 3`).
-/

namespace DiophantineParanoid.Chunks

/-- Structural finite integer sum `∑_{c=0}^{n-1} f(c)` (`rfl`-reducible). -/
def c34_finSum : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => c34_finSum n f + f n

/-- Structural integer Laplace determinant of order `L` (`rfl`-reducible). -/
def c34_det : Nat → (Nat → Nat → Int) → Int
  | 0, _ => 1
  | n + 1, M =>
    c34_finSum (n + 1) (fun c =>
      let sign : Int := if c % 2 == 0 then 1 else -1
      sign * M 0 c * c34_det n (fun i j => M (i + 1) (if j < c then j else j + 1)))


/-- `3 × 4` integer matrix `A`. -/
def c34_A (i j : Nat) : Int :=
  match i, j with
  | 0, 0 => 1
  | 0, 1 => 2
  | 0, 2 => (-1)
  | 0, 3 => 1
  | 1, 0 => 2
  | 1, 1 => (-1)
  | 1, 2 => 1
  | 1, 3 => 3
  | 2, 0 => (-1)
  | 2, 1 => 1
  | 2, 2 => 2
  | _, _ => (-2)

/-- Lexicographic `3`-subset column lookup (`4` subsets of `{0, 1, 2, 3}`). -/
def c34_sub (k j : Nat) : Nat :=
  match k, j with
  | 0, 0 => 0
  | 0, 1 => 1
  | 0, _ => 2
  | 1, 0 => 0
  | 1, 1 => 1
  | 1, _ => 3
  | 2, 0 => 0
  | 2, 1 => 2
  | 2, _ => 3
  | 3, 0 => 1
  | 3, 1 => 2
  | 3, _ => 3
  | _, _ => 0

/-- Proposition certified in isolated subprocess `Chunk34`. -/
abbrev Chunk34Stmt : Prop :=
  c34_det 3 (fun i j => c34_finSum 4 (fun t => c34_A i t * c34_A j t)) = 616 ∧
  c34_finSum 4 (fun k =>
    let m := c34_det 3 (fun i j => c34_A i (c34_sub k j))
    m * m) = 616 ∧
  c34_det 4 (fun i j => c34_finSum 3 (fun t => c34_A t i * c34_A t j)) = 0

/-- Zero-axiom (`[]`) kernel-reduced certificate for `Chunk34Stmt`. -/
theorem chunk34_cert : Chunk34Stmt :=
  ⟨rfl, rfl, rfl⟩

end DiophantineParanoid.Chunks
