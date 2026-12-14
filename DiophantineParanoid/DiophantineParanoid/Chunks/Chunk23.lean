import DiophantineParanoid.Cert.IntervalTrans

/-!
# Hot-Loaded Isolated Certificate Module `Chunk23`

Process-isolated kernel certificate row `23` (`0` axioms):
Exact `5 × 5` Row-0 Laplace Vandermonde determinant on `[-2, -1, 0, 1, 3]` (`det = 1440`) vs
`∏_{0 ≤ i < j < 5} (x_j - x_i) = 1440`.
-/

namespace DiophantineParanoid.Chunks

/-- Structural finite integer sum `∑_{c=0}^{n-1} f(c)` (kernel-reducible by `rfl`). -/
def chunkFinSumInt : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => chunkFinSumInt n f + f n

/-- Pure integer Laplace determinant of order `L` via structural recursion (`rfl`-reducible). -/
def chunkIntDet : Nat → (Nat → Nat → Int) → Int
  | 0, _ => 1
  | n + 1, M =>
    chunkFinSumInt (n + 1) (fun c =>
      let sign : Int := if c % 2 == 0 then 1 else -1
      sign * M 0 c * chunkIntDet n (fun i j => M (i + 1) (if j < c then j else j + 1)))

/-- `5 × 5` Vandermonde node lookup `[-2, -1, 0, 1, 3]`. -/
def vdm5Node : Nat → Int
  | 0 => -2
  | 1 => -1
  | 2 => 0
  | 3 => 1
  | _ => 3

/-- Integer power `x ^ k`. -/
def chunkIntPow (x : Int) : Nat → Int
  | 0 => 1
  | k + 1 => x * chunkIntPow x k

/-- Proposition certified in isolated subprocess `Chunk23`. -/
abbrev Chunk23Stmt : Prop :=
  chunkIntDet 5 (fun i j => chunkIntPow (vdm5Node i) j) = 1440 ∧
  ((-1 : Int) - (-2)) * (0 - (-2)) * (1 - (-2)) * (3 - (-2)) *
    (0 - (-1)) * (1 - (-1)) * (3 - (-1)) *
    (1 - 0) * (3 - 0) * (3 - 1) = 1440

/-- Zero-axiom (`[]`) kernel-reduced certificate for `Chunk23Stmt`. -/
theorem chunk23_cert : Chunk23Stmt :=
  ⟨rfl, rfl⟩

end DiophantineParanoid.Chunks
