import DiophantineParanoid.Cert.IntervalTrans

/-!
# Hot-Loaded Isolated Certificate Module `Chunk38`

Process-isolated kernel certificate row `38` (`0` axioms):
Sprint 16 `4 × 4` Matrix Determinant Lemma `det(B + u w^T) = det(B) + w^T adj(B) u = -1`.
-/

namespace DiophantineParanoid.Chunks

/-- Structural finite integer sum `∑_{c=0}^{n-1} f(c)` (`rfl`-reducible). -/
def c38_finSum : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => c38_finSum n f + f n

/-- Structural integer Laplace determinant of order `L` (`rfl`-reducible). -/
def c38_det : Nat → (Nat → Nat → Int) → Int
  | 0, _ => 1
  | n + 1, M =>
    c38_finSum (n + 1) (fun c =>
      let sign : Int := if c % 2 == 0 then 1 else -1
      sign * M 0 c * c38_det n (fun i j => M (i + 1) (if j < c then j else j + 1)))


/-- Non-symmetric `4 × 4` base matrix `B`. -/
def c38_B (i j : Nat) : Int :=
  match i, j with
  | 0, 0 => 2
  | 0, 1 => 1
  | 0, 2 => 0
  | 0, 3 => (-1)
  | 1, 0 => 1
  | 1, 1 => 3
  | 1, 2 => (-1)
  | 1, 3 => 2
  | 2, 0 => (-1)
  | 2, 1 => 0
  | 2, 2 => 2
  | 2, 3 => 1
  | 3, 0 => 1
  | 3, 1 => (-2)
  | 3, 2 => 1
  | _, _ => 3

/-- Column update vector `u = [1, -1, 2, 1]`. -/
def c38_u : Nat → Int
  | 0 => 1
  | 1 => (-1)
  | 2 => 2
  | _ => 1

/-- Row update vector `w = [2, 0, -1, 3]`. -/
def c38_w : Nat → Int
  | 0 => 2
  | 1 => 0
  | 2 => (-1)
  | _ => 3

/-- `(i, j)` entry of `adj(B)`. -/
def c38_adj (i j : Nat) : Int :=
  let sign : Int := if (i + j) % 2 == 0 then 1 else -1
  sign * c38_det 3 (fun r c =>
    c38_B (if r < j then r else r + 1) (if c < i then c else c + 1))

/-- Proposition certified in isolated subprocess `Chunk38`. -/
abbrev Chunk38Stmt : Prop :=
  c38_det 4 (fun i j => c38_B i j + c38_u i * c38_w j) = -1 ∧
  c38_det 4 c38_B + c38_finSum 4 (fun i => c38_finSum 4 (fun j => c38_w i * c38_adj i j * c38_u j)) = -1

/-- Zero-axiom (`[]`) kernel-reduced certificate for `Chunk38Stmt`. -/
theorem chunk38_cert : Chunk38Stmt :=
  ⟨rfl, rfl⟩

end DiophantineParanoid.Chunks
