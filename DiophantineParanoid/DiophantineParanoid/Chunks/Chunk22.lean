import DiophantineParanoid.Cert.IntervalTrans

/-!
# Hot-Loaded Isolated Certificate Module `Chunk22`

Process-isolated kernel certificate row `22` (`0` axioms):
Exact `4 × 4` Vandermonde Laplace determinant identity on `[-3, -1, 2, 5]` (`det = 4320`) vs
`∏_{0 ≤ i < j < 4} (x_j - x_i)`, plus colliding-node vanishing check on `[-3, 2, 2, 5]` (`det = 0`).
-/

namespace DiophantineParanoid.Chunks

/-- Pure integer `3 × 3` determinant helper. -/
def det3Int (a00 a01 a02 a10 a11 a12 a20 a21 a22 : Int) : Int :=
  a00 * (a11 * a22 - a12 * a21) -
  a01 * (a10 * a22 - a12 * a20) +
  a02 * (a10 * a21 - a11 * a20)

/-- Pure integer `4 × 4` Vandermonde determinant on `(x0, x1, x2, x3)`. -/
def vdm4Int (x0 x1 x2 x3 : Int) : Int :=
  1 * det3Int x1 (x1*x1) (x1*x1*x1) x2 (x2*x2) (x2*x2*x2) x3 (x3*x3) (x3*x3*x3) -
  x0 * det3Int 1 (x1*x1) (x1*x1*x1) 1 (x2*x2) (x2*x2*x2) 1 (x3*x3) (x3*x3*x3) +
  (x0*x0) * det3Int 1 x1 (x1*x1*x1) 1 x2 (x2*x2*x2) 1 x3 (x3*x3*x3) -
  (x0*x0*x0) * det3Int 1 x1 (x1*x1) 1 x2 (x2*x2) 1 x3 (x3*x3)

/-- Proposition certified in isolated subprocess `Chunk22`. -/
abbrev Chunk22Stmt : Prop :=
  vdm4Int (-3) (-1) 2 5 = 4320 ∧
  ((-1 : Int) - (-3)) * (2 - (-3)) * (5 - (-3)) * (2 - (-1)) * (5 - (-1)) * (5 - 2) = 4320 ∧
  vdm4Int (-3) 2 2 5 = 0

/-- Zero-axiom (`[]`) kernel-reduced certificate for `Chunk22Stmt`. -/
theorem chunk22_cert : Chunk22Stmt :=
  ⟨rfl, rfl, rfl⟩

end DiophantineParanoid.Chunks
