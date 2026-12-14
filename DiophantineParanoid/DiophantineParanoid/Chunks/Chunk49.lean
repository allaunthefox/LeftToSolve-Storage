import DiophantineParanoid.Cert.IntervalTrans

/-!
# Hot-Loaded Isolated Certificate Module `Chunk49`

Process-isolated kernel certificate row `49` (`0` axioms):
Sprint 18 Apéry `ζ(3)` exact WZ/Casorati row at `n = 2`:
`b_2 = 73`, `b_3 = 1445`, `a_2 = 351 / 4`,
`a_3 = 62531 / 36`, Casorati determinant
`b_2 a_3 - b_3 a_2 = 6 / 3^3`, and integer clearing
`2 · lcm(1..2)^3 · a_2 = 1404 ∈ ℤ`.
-/

namespace DiophantineParanoid.Chunks

open DiophantineParanoid.Cert

/-- Structural loop for `b_n`. -/
def c49_aperyBLoop (n : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 =>
    let c1 := certBinom n (k + 1)
    let c2 := certBinom (n + k + 1) (k + 1)
    c49_aperyBLoop n k + c1 * c1 * c2 * c2

/-- Apéry primary sum `b_n = ∑_{k=0}^n C(n, k)^2 C(n + k, k)^2`. -/
def c49_aperyB (n : Nat) : Nat :=
  c49_aperyBLoop n n

/-- Harmonic cubic partial sum `∑_{m=1}^n 1 / m^3` on `QPair`. -/
def c49_harmLoop : Nat → QPair
  | 0 => ⟨0, 1⟩
  | m + 1 => qpAdd (c49_harmLoop m) ⟨1, (m + 1) * (m + 1) * (m + 1)⟩

/-- Alternating Apéry tail `∑_{m=1}^k (-1)^(m-1) / (2 m^3 C(n, m) C(n + m, m))` on `QPair`. -/
def c49_corrLoop (n : Nat) : Nat → QPair
  | 0 => ⟨0, 1⟩
  | m + 1 =>
    let mm := m + 1
    let sgn : Int := if mm % 2 == 1 then 1 else (-1)
    let den := 2 * mm * mm * mm * certBinom n mm * certBinom (n + mm) mm
    qpAdd (c49_corrLoop n m) ⟨sgn, den⟩

/-- Secondary Apéry inner rational coefficient `c_{n, k}` on `QPair`. -/
def c49_aperyC (n k : Nat) : QPair :=
  qpAdd (c49_harmLoop n) (c49_corrLoop n k)

/-- Structural loop for `a_n`. -/
def c49_aperyALoop (n : Nat) : Nat → QPair
  | 0 => c49_aperyC n 0
  | k + 1 =>
    let c1 := certBinom n (k + 1)
    let c2 := certBinom (n + k + 1) (k + 1)
    let w : Int := ((c1 * c1 * c2 * c2 : Nat) : Int)
    qpAdd (c49_aperyALoop n k) (qpScaleInt w (c49_aperyC n (k + 1)))

/-- Secondary Apéry rational sequence `a_n` on `QPair`. -/
def c49_aperyA (n : Nat) : QPair :=
  c49_aperyALoop n n

/-- Proposition certified in isolated subprocess `Chunk49`. -/
abbrev Chunk49Stmt : Prop :=
  c49_aperyB 2 = 73 ∧
  c49_aperyB 3 = 1445 ∧
  qpEqBool (c49_aperyA 2) ⟨351, 4⟩ = true ∧
  qpEqBool (c49_aperyA 3) ⟨62531, 36⟩ = true ∧
  (73 : Int) * 62531 * 4 - (1445 : Int) * 351 * 36
    = 6 * 4 * 36 / (27) ∧
  ((73 : Int) * 62531 * 4 - (1445 : Int) * 351 * 36) * 27
    = 6 * 4 * 36 ∧
  2 * (2 ^ 3) * (351 : Int) = (1404 : Int) * 4

/-- Zero-axiom (`[]`) kernel-reduced certificate for `Chunk49Stmt`. -/
theorem chunk49_cert : Chunk49Stmt :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end DiophantineParanoid.Chunks
