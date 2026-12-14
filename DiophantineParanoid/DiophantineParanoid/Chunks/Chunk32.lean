import DiophantineParanoid.Cert.IntervalTrans

/-!
# Hot-Loaded Isolated Certificate Module `Chunk32`

Process-isolated kernel certificate row `32` (`0` axioms):
Sprint 16 `2 × 4` Cauchy–Binet Gram determinant identity (`det(A A^T) = 225 = ∑_{|I|=2} Δ_I(A)^2`
across all `6` two-column subsets) paired with the missing-minor negative control (`∑_{k=0}^4 Δ_k^2 = 125 ≠ 225`).
-/

namespace DiophantineParanoid.Chunks

/-- Structural finite integer sum `∑_{c=0}^{n-1} f(c)` (`rfl`-reducible). -/
def c32_finSum : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => c32_finSum n f + f n

/-- Structural integer Laplace determinant of order `L` (`rfl`-reducible). -/
def c32_det : Nat → (Nat → Nat → Int) → Int
  | 0, _ => 1
  | n + 1, M =>
    c32_finSum (n + 1) (fun c =>
      let sign : Int := if c % 2 == 0 then 1 else -1
      sign * M 0 c * c32_det n (fun i j => M (i + 1) (if j < c then j else j + 1)))


/-- `2 × 4` integer test matrix `[[1, 2, -1, 3], [2, -1, 3, 1]]`. -/
def c32_A (i j : Nat) : Int :=
  match i, j with
  | 0, 0 => 1
  | 0, 1 => 2
  | 0, 2 => (-1)
  | 0, 3 => 3
  | 1, 0 => 2
  | 1, 1 => (-1)
  | 1, 2 => 3
  | _, _ => 1

/-- Lexicographic `2`-subset column lookup (`6` subsets of `{0, 1, 2, 3}`). -/
def c32_sub (k j : Nat) : Nat :=
  match k, j with
  | 0, 0 => 0
  | 0, _ => 1
  | 1, 0 => 0
  | 1, _ => 2
  | 2, 0 => 0
  | 2, _ => 3
  | 3, 0 => 1
  | 3, _ => 2
  | 4, 0 => 1
  | 4, _ => 3
  | 5, 0 => 2
  | 5, _ => 3
  | _, _ => 0

/-- `k`-th `2 × 2` compound minor of `c32_A`. -/
def c32_minor (k : Nat) : Int :=
  c32_det 2 (fun i j => c32_A i (c32_sub k j))

/-- `(i, j)` entry of Gram matrix `A A^T`. -/
def c32_gram (i j : Nat) : Int :=
  c32_finSum 4 (fun t => c32_A i t * c32_A j t)

/-- Proposition certified in isolated subprocess `Chunk32`. -/
abbrev Chunk32Stmt : Prop :=
  c32_det 2 c32_gram = 225 ∧
  c32_finSum 6 (fun k => c32_minor k * c32_minor k) = 225 ∧
  c32_finSum 5 (fun k => c32_minor k * c32_minor k) = 125

/-- Zero-axiom (`[]`) kernel-reduced certificate for `Chunk32Stmt`. -/
theorem chunk32_cert : Chunk32Stmt :=
  ⟨rfl, rfl, rfl⟩

end DiophantineParanoid.Chunks
