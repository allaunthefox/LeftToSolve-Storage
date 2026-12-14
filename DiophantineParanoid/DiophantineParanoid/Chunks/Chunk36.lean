import DiophantineParanoid.Cert.IntervalTrans

/-!
# Hot-Loaded Isolated Certificate Module `Chunk36`

Process-isolated kernel certificate row `36` (`0` axioms):
Sprint 16 `3 × 3` Matrix Determinant Lemma `det(B + u w^T) = det(B) + w^T adj(B) u = 48`,
paired with the unsigned-cofactor negative control (`det(B) + w^T unsigned_cof(B) u = 0 ≠ 48`).
-/

namespace DiophantineParanoid.Chunks

/-- Structural finite integer sum `∑_{c=0}^{n-1} f(c)` (`rfl`-reducible). -/
def c36_finSum : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => c36_finSum n f + f n

/-- Structural integer Laplace determinant of order `L` (`rfl`-reducible). -/
def c36_det : Nat → (Nat → Nat → Int) → Int
  | 0, _ => 1
  | n + 1, M =>
    c36_finSum (n + 1) (fun c =>
      let sign : Int := if c % 2 == 0 then 1 else -1
      sign * M 0 c * c36_det n (fun i j => M (i + 1) (if j < c then j else j + 1)))


/-- `3 × 3` base matrix `B`. -/
def c36_B (i j : Nat) : Int :=
  match i, j with
  | 0, 0 => 2
  | 0, 1 => (-1)
  | 0, 2 => 1
  | 1, 0 => 1
  | 1, 1 => 3
  | 1, 2 => (-2)
  | 2, 0 => 0
  | 2, 1 => 2
  | _, _ => 1

/-- Column update vector `u = [1, 2, 1]`. -/
def c36_u : Nat → Int
  | 0 => 1
  | 1 => 2
  | _ => 1

/-- Row update vector `w = [2, 1, -1]`. -/
def c36_w : Nat → Int
  | 0 => 2
  | 1 => 1
  | _ => (-1)

/-- `(i, j)` entry of `adj(B)` (transpose of signed cofactors). -/
def c36_adj (i j : Nat) : Int :=
  let sign : Int := if (i + j) % 2 == 0 then 1 else -1
  sign * c36_det 2 (fun r c =>
    c36_B (if r < j then r else r + 1) (if c < i then c else c + 1))

/-- Corrupted unsigned cofactor transpose entry (omits `(-1)^(i+j)`). -/
def c36_unsignedAdj (i j : Nat) : Int :=
  c36_det 2 (fun r c =>
    c36_B (if r < j then r else r + 1) (if c < i then c else c + 1))

/-- Proposition certified in isolated subprocess `Chunk36`. -/
abbrev Chunk36Stmt : Prop :=
  c36_det 3 (fun i j => c36_B i j + c36_u i * c36_w j) = 48 ∧
  c36_det 3 c36_B + c36_finSum 3 (fun i => c36_finSum 3 (fun j => c36_w i * c36_adj i j * c36_u j)) = 48 ∧
  c36_det 3 c36_B + c36_finSum 3 (fun i => c36_finSum 3 (fun j => c36_w i * c36_unsignedAdj i j * c36_u j)) = 0

/-- Zero-axiom (`[]`) kernel-reduced certificate for `Chunk36Stmt`. -/
theorem chunk36_cert : Chunk36Stmt :=
  ⟨rfl, rfl, rfl⟩

end DiophantineParanoid.Chunks
