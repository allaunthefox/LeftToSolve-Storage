import DiophantineParanoid.Cert.IntervalTrans

/-!
# Hot-Loaded Isolated Certificate Module `Chunk52`

Process-isolated kernel certificate row `52` (`0` axioms):
Sprint 18 Apéry `ζ(3)` asymptotic dominance & Beta-binomial divisibility row at `k = 14`:
1. Exact 3-term WZ recurrence `(15)^3 b_15 - (34·14^3 + 51·14^2 + 27·14 + 5) b_14 + 14^3 b_13 = 0`,
2. Exponential growth threshold `b_15 > 30 · b_14` (`b_14 = 11111571997143198073`, `b_15 = 341034504521827105445`),
3. Sylvester–Hanson cubic LCM bound `lcm(1..14)^3 < 29^14` (`lcm(1..14) = 360360`),
4. Beta-binomial divisibility `∀ m ∈ [1..14], m · C(14, m) ∣ lcm(1..14)`.
-/

namespace DiophantineParanoid.Chunks

open DiophantineParanoid.Cert

/-- Structural loop for `b_n`. -/
def c52_aperyBLoop (n : Nat) : Nat → Nat
  | 0 => 1
  | j + 1 =>
    let c1 := certBinom n (j + 1)
    let c2 := certBinom (n + j + 1) (j + 1)
    c52_aperyBLoop n j + c1 * c1 * c2 * c2

/-- Apéry primary sequence `b_n = ∑_{j=0}^n C(n, j)^2 C(n + j, j)^2`. -/
def c52_aperyB (n : Nat) : Nat :=
  c52_aperyBLoop n n

/-- Exact `L_14 = lcm(1..14) = 360360` divisibility verifier `∑_{j=1}^14 (360360 % j) = 0`. -/
def c52_allDivRemSum (L : Nat) : Nat → Nat
  | 0 => 0
  | j + 1 => c52_allDivRemSum L j + (L % (j + 1))

/-- Sum of Beta-binomial remainders `∑_{m=1}^14 (L % (m · C(k, m)))`. -/
def c52_betaRemLoop (L k : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => c52_betaRemLoop L k m + (L % ((m + 1) * certBinom k (m + 1)))

/-- Proposition certified in isolated subprocess `Chunk52`. -/
abbrev Chunk52Stmt : Prop :=
  ((15 : Int) ^ 3) * (c52_aperyB 15 : Int)
    - (103675 : Int) * (c52_aperyB 14 : Int)
    + ((14 : Int) ^ 3) * (c52_aperyB 13 : Int) = 0 ∧
  decide (30 * c52_aperyB 14 < c52_aperyB 15) = true ∧
  c52_allDivRemSum 360360 14 = 0 ∧
  decide ((360360 : Nat) ^ 3 < 29 ^ 14) = true ∧
  c52_betaRemLoop 360360 14 14 = 0

/-- Zero-axiom (`[]`) kernel-reduced certificate for `Chunk52Stmt`. -/
theorem chunk52_cert : Chunk52Stmt :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

end DiophantineParanoid.Chunks
