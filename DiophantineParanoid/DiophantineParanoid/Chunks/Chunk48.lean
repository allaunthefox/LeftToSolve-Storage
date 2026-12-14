import DiophantineParanoid.Cert.IntervalTrans

/-!
# Hot-Loaded Isolated Certificate Module `Chunk48`

Process-isolated kernel certificate row `48` (`0` axioms):
Sprint 18 Apéry `ζ(3)` exact WZ/Casorati row at `n = 1`:
`b_1 = 5`, `b_2 = 73`, `a_1 = 6 / 1`,
`a_2 = 351 / 4`, Casorati determinant
`b_1 a_2 - b_2 a_1 = 6 / 2^3`, and integer clearing
`2 · lcm(1..1)^3 · a_1 = 12 ∈ ℤ`.
-/

namespace DiophantineParanoid.Chunks

open DiophantineParanoid.Cert

/-- Structural loop for `b_n`. -/
def c48_aperyBLoop (n : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 =>
    let c1 := certBinom n (k + 1)
    let c2 := certBinom (n + k + 1) (k + 1)
    c48_aperyBLoop n k + c1 * c1 * c2 * c2

/-- Apéry primary sum `b_n = ∑_{k=0}^n C(n, k)^2 C(n + k, k)^2`. -/
def c48_aperyB (n : Nat) : Nat :=
  c48_aperyBLoop n n

/-- Harmonic cubic partial sum `∑_{m=1}^n 1 / m^3` on `QPair`. -/
def c48_harmLoop : Nat → QPair
  | 0 => ⟨0, 1⟩
  | m + 1 => qpAdd (c48_harmLoop m) ⟨1, (m + 1) * (m + 1) * (m + 1)⟩

/-- Alternating Apéry tail `∑_{m=1}^k (-1)^(m-1) / (2 m^3 C(n, m) C(n + m, m))` on `QPair`. -/
def c48_corrLoop (n : Nat) : Nat → QPair
  | 0 => ⟨0, 1⟩
  | m + 1 =>
    let mm := m + 1
    let sgn : Int := if mm % 2 == 1 then 1 else (-1)
    let den := 2 * mm * mm * mm * certBinom n mm * certBinom (n + mm) mm
    qpAdd (c48_corrLoop n m) ⟨sgn, den⟩

/-- Secondary Apéry inner rational coefficient `c_{n, k}` on `QPair`. -/
def c48_aperyC (n k : Nat) : QPair :=
  qpAdd (c48_harmLoop n) (c48_corrLoop n k)

/-- Structural loop for `a_n`. -/
def c48_aperyALoop (n : Nat) : Nat → QPair
  | 0 => c48_aperyC n 0
  | k + 1 =>
    let c1 := certBinom n (k + 1)
    let c2 := certBinom (n + k + 1) (k + 1)
    let w : Int := ((c1 * c1 * c2 * c2 : Nat) : Int)
    qpAdd (c48_aperyALoop n k) (qpScaleInt w (c48_aperyC n (k + 1)))

/-- Secondary Apéry rational sequence `a_n` on `QPair`. -/
def c48_aperyA (n : Nat) : QPair :=
  c48_aperyALoop n n

/-- Proposition certified in isolated subprocess `Chunk48`. -/
abbrev Chunk48Stmt : Prop :=
  c48_aperyB 1 = 5 ∧
  c48_aperyB 2 = 73 ∧
  qpEqBool (c48_aperyA 1) ⟨6, 1⟩ = true ∧
  qpEqBool (c48_aperyA 2) ⟨351, 4⟩ = true ∧
  (5 : Int) * 351 * 1 - (73 : Int) * 6 * 4
    = 6 * 1 * 4 / (8) ∧
  ((5 : Int) * 351 * 1 - (73 : Int) * 6 * 4) * 8
    = 6 * 1 * 4 ∧
  2 * (1 ^ 3) * (6 : Int) = (12 : Int) * 1

/-- Zero-axiom (`[]`) kernel-reduced certificate for `Chunk48Stmt`. -/
theorem chunk48_cert : Chunk48Stmt :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end DiophantineParanoid.Chunks
