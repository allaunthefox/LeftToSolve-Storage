import DiophantineParanoid.Cert.IntervalTrans

/-!
# Hot-Loaded Isolated Certificate Module `Chunk51`

Process-isolated kernel certificate row `51` (`0` axioms):
Sprint 18 Apéry `ζ(3)` exact WZ/Casorati row at `n = 4`:
`b_4 = 33001`, `b_5 = 819005`, `a_4 = 11424695 / 288`,
`a_5 = 35441662103 / 36000`, Casorati determinant
`b_4 a_5 - b_5 a_4 = 6 / 5^3`, and integer clearing
`2 · lcm(1..4)^3 · a_4 = 137096340 ∈ ℤ`. Includes the Sprint 18 quadratic-LCM negative control (`L_4^2 a_4 = 11424695 / 2 ∉ ℤ`).
-/

namespace DiophantineParanoid.Chunks

open DiophantineParanoid.Cert

/-- Structural loop for `b_n`. -/
def c51_aperyBLoop (n : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 =>
    let c1 := certBinom n (k + 1)
    let c2 := certBinom (n + k + 1) (k + 1)
    c51_aperyBLoop n k + c1 * c1 * c2 * c2

/-- Apéry primary sum `b_n = ∑_{k=0}^n C(n, k)^2 C(n + k, k)^2`. -/
def c51_aperyB (n : Nat) : Nat :=
  c51_aperyBLoop n n

/-- Harmonic cubic partial sum `∑_{m=1}^n 1 / m^3` on `QPair`. -/
def c51_harmLoop : Nat → QPair
  | 0 => ⟨0, 1⟩
  | m + 1 => qpAdd (c51_harmLoop m) ⟨1, (m + 1) * (m + 1) * (m + 1)⟩

/-- Alternating Apéry tail `∑_{m=1}^k (-1)^(m-1) / (2 m^3 C(n, m) C(n + m, m))` on `QPair`. -/
def c51_corrLoop (n : Nat) : Nat → QPair
  | 0 => ⟨0, 1⟩
  | m + 1 =>
    let mm := m + 1
    let sgn : Int := if mm % 2 == 1 then 1 else (-1)
    let den := 2 * mm * mm * mm * certBinom n mm * certBinom (n + mm) mm
    qpAdd (c51_corrLoop n m) ⟨sgn, den⟩

/-- Secondary Apéry inner rational coefficient `c_{n, k}` on `QPair`. -/
def c51_aperyC (n k : Nat) : QPair :=
  qpAdd (c51_harmLoop n) (c51_corrLoop n k)

/-- Structural loop for `a_n`. -/
def c51_aperyALoop (n : Nat) : Nat → QPair
  | 0 => c51_aperyC n 0
  | k + 1 =>
    let c1 := certBinom n (k + 1)
    let c2 := certBinom (n + k + 1) (k + 1)
    let w : Int := ((c1 * c1 * c2 * c2 : Nat) : Int)
    qpAdd (c51_aperyALoop n k) (qpScaleInt w (c51_aperyC n (k + 1)))

/-- Secondary Apéry rational sequence `a_n` on `QPair`. -/
def c51_aperyA (n : Nat) : QPair :=
  c51_aperyALoop n n

/-- Proposition certified in isolated subprocess `Chunk51`. -/
abbrev Chunk51Stmt : Prop :=
  c51_aperyB 4 = 33001 ∧
  c51_aperyB 5 = 819005 ∧
  qpEqBool (c51_aperyA 4) ⟨11424695, 288⟩ = true ∧
  qpEqBool (c51_aperyA 5) ⟨35441662103, 36000⟩ = true ∧
  (33001 : Int) * 35441662103 * 288 - (819005 : Int) * 11424695 * 36000
    = 6 * 288 * 36000 / (125) ∧
  ((33001 : Int) * 35441662103 * 288 - (819005 : Int) * 11424695 * 36000) * 125
    = 6 * 288 * 36000 ∧
  2 * (12 ^ 3) * (11424695 : Int) = (137096340 : Int) * 288 ∧
  ((11424695 : Int) * 2 * (12 ^ 2)) % (288 : Int) = 0 ∧
  (!decide (((11424695 : Int) * (12 ^ 2)) % (288 : Int) = 0)) = true

/-- Zero-axiom (`[]`) kernel-reduced certificate for `Chunk51Stmt`. -/
theorem chunk51_cert : Chunk51Stmt :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end DiophantineParanoid.Chunks
