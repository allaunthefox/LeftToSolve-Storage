import DiophantineParanoid.Cert.IntervalTrans

/-!
# Hot-Loaded Isolated Certificate Module `Chunk53`

Process-isolated kernel certificate row `53` (`0` axioms):
Sprint 18 Apéry `ζ(3)` asymptotic dominance & Beta-binomial divisibility row at `k = 15`:
1. Exact 3-term WZ recurrence `(16)^3 b_16 - (34·15^3 + 51·15^2 + 27·15 + 5) b_15 + 15^3 b_14 = 0`,
2. Exponential growth threshold `b_16 > 30 · b_15` (`b_15 = 341034504521827105445`, `b_16 = 10534522198396293262825`),
3. Sylvester–Hanson cubic LCM bound `lcm(1..15)^3 < 29^15` (`lcm(1..15) = 360360`),
4. Beta-binomial divisibility `∀ m ∈ [1..15], m · C(15, m) ∣ lcm(1..15)`.
-/

namespace DiophantineParanoid.Chunks

open DiophantineParanoid.Cert

/-- Structural loop for `b_n`. -/
def c53_aperyBLoop (n : Nat) : Nat → Nat
  | 0 => 1
  | j + 1 =>
    let c1 := certBinom n (j + 1)
    let c2 := certBinom (n + j + 1) (j + 1)
    c53_aperyBLoop n j + c1 * c1 * c2 * c2

/-- Apéry primary sequence `b_n = ∑_{j=0}^n C(n, j)^2 C(n + j, j)^2`. -/
def c53_aperyB (n : Nat) : Nat :=
  c53_aperyBLoop n n

/-- Exact `L_15 = lcm(1..15) = 360360` divisibility verifier `∑_{j=1}^15 (360360 % j) = 0`. -/
def c53_allDivRemSum (L : Nat) : Nat → Nat
  | 0 => 0
  | j + 1 => c53_allDivRemSum L j + (L % (j + 1))

/-- Sum of Beta-binomial remainders `∑_{m=1}^15 (L % (m · C(k, m)))`. -/
def c53_betaRemLoop (L k : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => c53_betaRemLoop L k m + (L % ((m + 1) * certBinom k (m + 1)))

/-- Proposition certified in isolated subprocess `Chunk53`. -/
abbrev Chunk53Stmt : Prop :=
  ((16 : Int) ^ 3) * (c53_aperyB 16 : Int)
    - (126635 : Int) * (c53_aperyB 15 : Int)
    + ((15 : Int) ^ 3) * (c53_aperyB 14 : Int) = 0 ∧
  decide (30 * c53_aperyB 15 < c53_aperyB 16) = true ∧
  c53_allDivRemSum 360360 15 = 0 ∧
  decide ((360360 : Nat) ^ 3 < 29 ^ 15) = true ∧
  c53_betaRemLoop 360360 15 15 = 0

/-- Zero-axiom (`[]`) kernel-reduced certificate for `Chunk53Stmt`. -/
theorem chunk53_cert : Chunk53Stmt :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

end DiophantineParanoid.Chunks
