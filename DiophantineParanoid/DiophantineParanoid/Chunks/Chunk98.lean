/-!
# Hot-Loaded Isolated Certificate Module `Chunk98`

Process-isolated kernel certificate row `98` (`0` axioms):
Sprint 24 ultrametric `p`-adic Lifting-the-Exponent `v_p(α^b - 1) = v_p(α - 1) + v_p(b)` exact range certificate.
-/

namespace DiophantineParanoid.Chunks

/-- Pure zero-axiom (`[]`) integer equality test via `Int.decEq`. -/
def c98_intEq (a b : Int) : Bool :=
  decide (a = b)

/-- Pure zero-axiom (`[]`) strict integer positivity test (`z > 0`) via disjoint constructors. -/
def c98_intPos (z : Int) : Bool :=
  match z with
  | Int.ofNat 0 => false
  | Int.ofNat (_ + 1) => true
  | Int.negSucc _ => false

/-- Pure zero-axiom (`[]`) integer non-zero test (`z ≠ 0`) via disjoint constructors. -/
def c98_intNonZero (z : Int) : Bool :=
  match z with
  | Int.ofNat 0 => false
  | Int.ofNat (_ + 1) => true
  | Int.negSucc _ => true

/-- Bounded `p`-adic valuation `v_p(n)` on `Nat` (`n ≥ 1`) with fuel. -/
def c98_vpNatFuel (prime : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n =>
    if Nat.beq (n % prime) 0 then 1 + c98_vpNatFuel prime fuel (n / prime) else 0

/-- Exact `p`-adic valuation `v_p(|z|)` for non-zero `z : Int`. -/
def c98_vpInt (prime : Nat) (z : Int) : Nat :=
  let a := Int.natAbs z
  c98_vpNatFuel prime a a

/-- Verify `v_p(α^b - 1) = v_p(α - 1) + v_p(b)` for all `1 ≤ b ≤ maxB`. -/
def c98_checkLteRange (prime : Nat) (alpha : Int) : Nat → Bool
  | 0 => true
  | b + 1 =>
    let lhs := c98_vpInt prime ((alpha ^ (b + 1)) - 1)
    let rhs := (c98_vpInt prime (alpha - 1)) + (c98_vpNatFuel prime (b + 1) (b + 1))
    Nat.beq lhs rhs && c98_checkLteRange prime alpha b

/-- Proposition certified in isolated subprocess `Chunk98`. -/
abbrev Chunk98Stmt : Prop :=
  c98_checkLteRange 2 5 20 = true ∧
  c98_checkLteRange 2 9 20 = true ∧
  c98_checkLteRange 2 (-3) 20 = true ∧
  c98_checkLteRange 2 13 20 = true ∧
  Nat.beq (c98_vpInt 2 (3 ^ 2 - 1)) ((c98_vpInt 2 (3 - 1)) + (c98_vpInt 2 2)) = false

/-- Zero-axiom (`[]`) kernel-reduced certificate for `Chunk98Stmt`. -/
theorem chunk98_cert : Chunk98Stmt :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

end DiophantineParanoid.Chunks
