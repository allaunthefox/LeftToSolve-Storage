import DiophantineParanoid.Cert.IntervalTrans

/-!
# Hot-Loaded Isolated Certificate Module `Chunk37`

Process-isolated kernel certificate row `37` (`0` axioms):
Sprint 16 two-sided `4 × 4` integer adjugate identity `B · adj(B) = det(B) I_4` and
`adj(B) · B = det(B) I_4` (`det(B) = 66`, all `32` matrix entries checked simultaneously).
-/

namespace DiophantineParanoid.Chunks

/-- Structural finite integer sum `∑_{c=0}^{n-1} f(c)` (`rfl`-reducible). -/
def c37_finSum : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => c37_finSum n f + f n

/-- Structural integer Laplace determinant of order `L` (`rfl`-reducible). -/
def c37_det : Nat → (Nat → Nat → Int) → Int
  | 0, _ => 1
  | n + 1, M =>
    c37_finSum (n + 1) (fun c =>
      let sign : Int := if c % 2 == 0 then 1 else -1
      sign * M 0 c * c37_det n (fun i j => M (i + 1) (if j < c then j else j + 1)))


/-- Non-symmetric `4 × 4` integer matrix `B` (`det = 66`). -/
def c37_B (i j : Nat) : Int :=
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

/-- `(i, j)` entry of `4 × 4` adjugate `adj(B)`. -/
def c37_adj (i j : Nat) : Int :=
  let sign : Int := if (i + j) % 2 == 0 then 1 else -1
  sign * c37_det 3 (fun r c =>
    c37_B (if r < j then r else r + 1) (if c < i then c else c + 1))

/-- Inner column check for row `r` of `B · adj(B) = d I_4` and `adj(B) · B = d I_4`. -/
def c37_colLoop (d : Int) (r : Nat) : Nat → Bool
  | 0 => true
  | c + 1 =>
    let target : Int := if r == c then d else 0
    let rhs1 := c37_finSum 4 (fun k => c37_B r k * c37_adj k c)
    let rhs2 := c37_finSum 4 (fun k => c37_adj r k * c37_B k c)
    decide (rhs1 = target) && decide (rhs2 = target) && c37_colLoop d r c

/-- Outer row check across all `4` rows. -/
def c37_rowLoop (d : Int) : Nat → Bool
  | 0 => true
  | r + 1 => c37_colLoop d r 4 && c37_rowLoop d r

/-- Boolean check of all `32` entries of `B · adj(B) = det(B) I_4` and `adj(B) · B = det(B) I_4`. -/
def c37_all32EntriesOk : Bool :=
  c37_rowLoop (c37_det 4 c37_B) 4

/-- Proposition certified in isolated subprocess `Chunk37`. -/
abbrev Chunk37Stmt : Prop :=
  c37_det 4 c37_B = 66 ∧
  c37_all32EntriesOk = true

/-- Zero-axiom (`[]`) kernel-reduced certificate for `Chunk37Stmt`. -/
theorem chunk37_cert : Chunk37Stmt :=
  ⟨rfl, rfl⟩

end DiophantineParanoid.Chunks
