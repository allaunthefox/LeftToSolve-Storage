import DiophantineParanoid.Cert.IntervalTrans

/-!
# Hot-Loaded Isolated Certificate Module `Chunk54`

Process-isolated kernel certificate row `54` (`0` axioms):
Sprint 18 Apéry `ζ(3)` asymptotic dominance & Beta-binomial divisibility row at `k = 16`:
1. Exact 3-term WZ recurrence `(17)^3 b_17 - (34·16^3 + 51·16^2 + 27·16 + 5) b_16 + 16^3 b_15 = 0`,
2. Exponential growth threshold `b_17 > 30 · b_16` (`b_16 = 10534522198396293262825`, `b_17 = 327259338516161442321485`),
3. Sylvester–Hanson cubic LCM bound `lcm(1..16)^3 < 29^16` (`lcm(1..16) = 720720`),
4. Beta-binomial divisibility `∀ m ∈ [1..16], m · C(16, m) ∣ lcm(1..16)`.
-/

namespace DiophantineParanoid.Chunks

open DiophantineParanoid.Cert

/-- Structural loop for `b_n`. -/
def c54_aperyBLoop (n : Nat) : Nat → Nat
  | 0 => 1
  | j + 1 =>
    let c1 := certBinom n (j + 1)
    let c2 := certBinom (n + j + 1) (j + 1)
    c54_aperyBLoop n j + c1 * c1 * c2 * c2

/-- Apéry primary sequence `b_n = ∑_{j=0}^n C(n, j)^2 C(n + j, j)^2`. -/
def c54_aperyB (n : Nat) : Nat :=
  c54_aperyBLoop n n

/-- Exact `L_16 = lcm(1..16) = 720720` divisibility verifier `∑_{j=1}^16 (720720 % j) = 0`. -/
def c54_allDivRemSum (L : Nat) : Nat → Nat
  | 0 => 0
  | j + 1 => c54_allDivRemSum L j + (L % (j + 1))

/-- Sum of Beta-binomial remainders `∑_{m=1}^16 (L % (m · C(k, m)))`. -/
def c54_betaRemLoop (L k : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => c54_betaRemLoop L k m + (L % ((m + 1) * certBinom k (m + 1)))

/-- Proposition certified in isolated subprocess `Chunk54`. -/
abbrev Chunk54Stmt : Prop :=
  ((17 : Int) ^ 3) * (c54_aperyB 17 : Int)
    - (152757 : Int) * (c54_aperyB 16 : Int)
    + ((16 : Int) ^ 3) * (c54_aperyB 15 : Int) = 0 ∧
  decide (30 * c54_aperyB 16 < c54_aperyB 17) = true ∧
  c54_allDivRemSum 720720 16 = 0 ∧
  decide ((720720 : Nat) ^ 3 < 29 ^ 16) = true ∧
  c54_betaRemLoop 720720 16 16 = 0

/-- Zero-axiom (`[]`) kernel-reduced certificate for `Chunk54Stmt`. -/
theorem chunk54_cert : Chunk54Stmt :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

end DiophantineParanoid.Chunks
