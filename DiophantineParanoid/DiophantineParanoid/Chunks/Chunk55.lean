import DiophantineParanoid.Cert.IntervalTrans

/-!
# Hot-Loaded Isolated Certificate Module `Chunk55`

Process-isolated kernel certificate row `55` (`0` axioms):
Sprint 18 Apéry `ζ(3)` asymptotic dominance & Beta-binomial divisibility row at `k = 17`:
1. Exact 3-term WZ recurrence `(18)^3 b_18 - (34·17^3 + 51·17^2 + 27·17 + 5) b_17 + 17^3 b_16 = 0`,
2. Exponential growth threshold `b_18 > 30 · b_17` (`b_17 = 327259338516161442321485`, `b_18 = 10217699252454924737153425`),
3. Sylvester–Hanson cubic LCM bound `lcm(1..17)^3 < 29^17` (`lcm(1..17) = 12252240`),
4. Beta-binomial divisibility `∀ m ∈ [1..17], m · C(17, m) ∣ lcm(1..17)`.
-/

namespace DiophantineParanoid.Chunks

open DiophantineParanoid.Cert

/-- Structural loop for `b_n`. -/
def c55_aperyBLoop (n : Nat) : Nat → Nat
  | 0 => 1
  | j + 1 =>
    let c1 := certBinom n (j + 1)
    let c2 := certBinom (n + j + 1) (j + 1)
    c55_aperyBLoop n j + c1 * c1 * c2 * c2

/-- Apéry primary sequence `b_n = ∑_{j=0}^n C(n, j)^2 C(n + j, j)^2`. -/
def c55_aperyB (n : Nat) : Nat :=
  c55_aperyBLoop n n

/-- Exact `L_17 = lcm(1..17) = 12252240` divisibility verifier `∑_{j=1}^17 (12252240 % j) = 0`. -/
def c55_allDivRemSum (L : Nat) : Nat → Nat
  | 0 => 0
  | j + 1 => c55_allDivRemSum L j + (L % (j + 1))

/-- Sum of Beta-binomial remainders `∑_{m=1}^17 (L % (m · C(k, m)))`. -/
def c55_betaRemLoop (L k : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => c55_betaRemLoop L k m + (L % ((m + 1) * certBinom k (m + 1)))

/-- Proposition certified in isolated subprocess `Chunk55`. -/
abbrev Chunk55Stmt : Prop :=
  ((18 : Int) ^ 3) * (c55_aperyB 18 : Int)
    - (182245 : Int) * (c55_aperyB 17 : Int)
    + ((17 : Int) ^ 3) * (c55_aperyB 16 : Int) = 0 ∧
  decide (30 * c55_aperyB 17 < c55_aperyB 18) = true ∧
  c55_allDivRemSum 12252240 17 = 0 ∧
  decide ((12252240 : Nat) ^ 3 < 29 ^ 17) = true ∧
  c55_betaRemLoop 12252240 17 17 = 0

/-- Zero-axiom (`[]`) kernel-reduced certificate for `Chunk55Stmt`. -/
theorem chunk55_cert : Chunk55Stmt :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

end DiophantineParanoid.Chunks
