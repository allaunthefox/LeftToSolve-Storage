import DiophantineParanoid.Cert.IntervalTrans

/-!
# Hot-Loaded Isolated Certificate Module `Chunk50`

Process-isolated kernel certificate row `50` (`0` axioms):
Sprint 18 Apéry `ζ(3)` exact WZ/Casorati row at `n = 3`:
`b_3 = 1445`, `b_4 = 33001`, `a_3 = 62531 / 36`,
`a_4 = 11424695 / 288`, Casorati determinant
`b_3 a_4 - b_4 a_3 = 6 / 4^3`, and integer clearing
`2 · lcm(1..3)^3 · a_3 = 750372 ∈ ℤ`.
-/

namespace DiophantineParanoid.Chunks

open DiophantineParanoid.Cert

/-- Structural loop for `b_n`. -/
def c50_aperyBLoop (n : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 =>
    let c1 := certBinom n (k + 1)
    let c2 := certBinom (n + k + 1) (k + 1)
    c50_aperyBLoop n k + c1 * c1 * c2 * c2

/-- Apéry primary sum `b_n = ∑_{k=0}^n C(n, k)^2 C(n + k, k)^2`. -/
def c50_aperyB (n : Nat) : Nat :=
  c50_aperyBLoop n n

/-- Harmonic cubic partial sum `∑_{m=1}^n 1 / m^3` on `QPair`. -/
def c50_harmLoop : Nat → QPair
  | 0 => ⟨0, 1⟩
  | m + 1 => qpAdd (c50_harmLoop m) ⟨1, (m + 1) * (m + 1) * (m + 1)⟩

/-- Alternating Apéry tail `∑_{m=1}^k (-1)^(m-1) / (2 m^3 C(n, m) C(n + m, m))` on `QPair`. -/
def c50_corrLoop (n : Nat) : Nat → QPair
  | 0 => ⟨0, 1⟩
  | m + 1 =>
    let mm := m + 1
    let sgn : Int := if mm % 2 == 1 then 1 else (-1)
    let den := 2 * mm * mm * mm * certBinom n mm * certBinom (n + mm) mm
    qpAdd (c50_corrLoop n m) ⟨sgn, den⟩

/-- Secondary Apéry inner rational coefficient `c_{n, k}` on `QPair`. -/
def c50_aperyC (n k : Nat) : QPair :=
  qpAdd (c50_harmLoop n) (c50_corrLoop n k)

/-- Structural loop for `a_n`. -/
def c50_aperyALoop (n : Nat) : Nat → QPair
  | 0 => c50_aperyC n 0
  | k + 1 =>
    let c1 := certBinom n (k + 1)
    let c2 := certBinom (n + k + 1) (k + 1)
    let w : Int := ((c1 * c1 * c2 * c2 : Nat) : Int)
    qpAdd (c50_aperyALoop n k) (qpScaleInt w (c50_aperyC n (k + 1)))

/-- Secondary Apéry rational sequence `a_n` on `QPair`. -/
def c50_aperyA (n : Nat) : QPair :=
  c50_aperyALoop n n

/-- Proposition certified in isolated subprocess `Chunk50`. -/
abbrev Chunk50Stmt : Prop :=
  c50_aperyB 3 = 1445 ∧
  c50_aperyB 4 = 33001 ∧
  qpEqBool (c50_aperyA 3) ⟨62531, 36⟩ = true ∧
  qpEqBool (c50_aperyA 4) ⟨11424695, 288⟩ = true ∧
  (1445 : Int) * 11424695 * 36 - (33001 : Int) * 62531 * 288
    = 6 * 36 * 288 / (64) ∧
  ((1445 : Int) * 11424695 * 36 - (33001 : Int) * 62531 * 288) * 64
    = 6 * 36 * 288 ∧
  2 * (6 ^ 3) * (62531 : Int) = (750372 : Int) * 36

/-- Zero-axiom (`[]`) kernel-reduced certificate for `Chunk50Stmt`. -/
theorem chunk50_cert : Chunk50Stmt :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end DiophantineParanoid.Chunks
