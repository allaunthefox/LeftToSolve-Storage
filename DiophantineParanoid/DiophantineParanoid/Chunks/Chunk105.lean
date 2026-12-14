/-!
# Hot-Loaded Isolated Certificate Module `Chunk105`

Process-isolated kernel certificate row `105` (`0` axioms):
Sprint 25 Selberg `Λ²` exact cleared quadratic diagonalization `∑ λ_{d₁}λ_{d₂}/[d₁,d₂] = ∑ φ(r) ξ_r²` at `R = 8` (`L = 840`) and `R = 10` (`L = 2520`).
-/

namespace DiophantineParanoid.Chunks

/-- Pure zero-axiom (`[]`) integer equality test via `Int.decEq`. -/
def c105_intEq (a b : Int) : Bool :=
  decide (a = b)

/-- Pure zero-axiom (`[]`) strict integer positivity test (`z > 0`) via disjoint constructors. -/
def c105_intPos (z : Int) : Bool :=
  match z with
  | Int.ofNat 0 => false
  | Int.ofNat (_ + 1) => true
  | Int.negSucc _ => false

/-- Pure zero-axiom (`[]`) integer non-zero test (`z ≠ 0`) via disjoint constructors. -/
def c105_intNonZero (z : Int) : Bool :=
  match z with
  | Int.ofNat 0 => false
  | Int.ofNat (_ + 1) => true
  | Int.negSucc _ => true

/-- Bounded-fuel GCD (`[]` axioms). -/
def c105_gcd : Nat → Nat → Nat → Nat
  | 0, a, _ => a
  | _, a, 0 => a
  | f + 1, a, b => c105_gcd f b (a % b)

/-- Exact LCM `(a * b) / gcd(a, b)`. -/
def c105_lcm (a b : Nat) : Nat :=
  (a * b) / (c105_gcd (a + b + 2) a b)

/-- Euler totient loop. -/
def c105_phiLoop (n : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => (if Nat.beq (c105_gcd (n + k + 2) (k + 1) n) 1 then 1 else 0) + c105_phiLoop n k

/-- Test integer-scaled sieve weights `L * λ_d` (`λ_1 = 1` => `L`). -/
def c105_scaledLam (L d : Nat) : Int :=
  if Nat.beq d 1 then (L : Int)
  else if Nat.beq (d % 2) 0 then -((L / d : Nat) : Int)
  else ((2 * (L / d) : Nat) : Int)

/-- Cleared Selberg double sum `L^2 * ∑_{1 ≤ d1, d2 ≤ R} λ_{d1} λ_{d2} / [d1, d2]` (multiplied by `L` more so `/ [d1, d2]` is exact!). -/
def c105_lhsInner (R L d1 : Nat) : Nat → Int
  | 0 => 0
  | d2 + 1 =>
    (c105_scaledLam L d1) * (c105_scaledLam L (d2 + 1)) *
      (((L / c105_lcm d1 (d2 + 1)) : Nat) : Int) +
    c105_lhsInner R L d1 d2

/-- Outer sum over `d1 ≤ R` (`= L^3 * ∑ λ_{d1} λ_{d2} / [d1, d2]`). -/
def c105_selbergLHS (R L : Nat) : Nat → Int
  | 0 => 0
  | d1 + 1 => c105_lhsInner R L (d1 + 1) R + c105_selbergLHS R L d1

/-- Cleared diagonal coordinate `L^2 * ξ_r = ∑_{r | d, d ≤ R} (L * λ_d) * (L / d)`. -/
def c105_scaledXi (L r : Nat) : Nat → Int
  | 0 => 0
  | d + 1 =>
    (if Nat.beq ((d + 1) % r) 0 then (c105_scaledLam L (d + 1)) * (((L / (d + 1)) : Nat) : Int) else 0) +
    c105_scaledXi L r d

/-- Cleared diagonalized sum `L * ∑_{r=1}^R φ(r) * (L^2 ξ_r)^2` vs `L^2 * selbergLHS`! -/
def c105_selbergRHS (R L : Nat) : Nat → Int
  | 0 => 0
  | r + 1 =>
    let xi := c105_scaledXi L (r + 1) R
    ((c105_phiLoop (r + 1) (r + 1) : Nat) : Int) * xi * xi + c105_selbergRHS R L r

/-- Proposition certified in isolated subprocess `Chunk105`. -/
abbrev Chunk105Stmt : Prop :=
  c105_intEq ((840 : Int) * c105_selbergLHS 8 840 8) (c105_selbergRHS 8 840 8) = true ∧
  c105_intEq ((2520 : Int) * c105_selbergLHS 10 2520 10) (c105_selbergRHS 10 2520 10) = true

/-- Zero-axiom (`[]`) kernel-reduced certificate for `Chunk105Stmt`. -/
theorem chunk105_cert : Chunk105Stmt :=
  ⟨rfl, rfl⟩

end DiophantineParanoid.Chunks
