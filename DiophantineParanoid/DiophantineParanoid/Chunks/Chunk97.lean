/-!
# Hot-Loaded Isolated Certificate Module `Chunk97`

Process-isolated kernel certificate row `97` (`0` axioms):
Sprint 24 ultrametric `p`-adic Lifting-the-Exponent `v_p(α^b - 1) = v_p(α - 1) + v_p(b)` exact range certificate.
-/

namespace DiophantineParanoid.Chunks

/-- Pure zero-axiom (`[]`) integer equality test via `Int.decEq`. -/
def c97_intEq (a b : Int) : Bool :=
  decide (a = b)

/-- Pure zero-axiom (`[]`) strict integer positivity test (`z > 0`) via disjoint constructors. -/
def c97_intPos (z : Int) : Bool :=
  match z with
  | Int.ofNat 0 => false
  | Int.ofNat (_ + 1) => true
  | Int.negSucc _ => false

/-- Pure zero-axiom (`[]`) integer non-zero test (`z ≠ 0`) via disjoint constructors. -/
def c97_intNonZero (z : Int) : Bool :=
  match z with
  | Int.ofNat 0 => false
  | Int.ofNat (_ + 1) => true
  | Int.negSucc _ => true

/-- Bounded `p`-adic valuation `v_p(n)` on `Nat` (`n ≥ 1`) with fuel. -/
def c97_vpNatFuel (prime : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n =>
    if Nat.beq (n % prime) 0 then 1 + c97_vpNatFuel prime fuel (n / prime) else 0

/-- Exact `p`-adic valuation `v_p(|z|)` for non-zero `z : Int`. -/
def c97_vpInt (prime : Nat) (z : Int) : Nat :=
  let a := Int.natAbs z
  c97_vpNatFuel prime a a

/-- Verify `v_p(α^b - 1) = v_p(α - 1) + v_p(b)` for all `1 ≤ b ≤ maxB`. -/
def c97_checkLteRange (prime : Nat) (alpha : Int) : Nat → Bool
  | 0 => true
  | b + 1 =>
    let lhs := c97_vpInt prime ((alpha ^ (b + 1)) - 1)
    let rhs := (c97_vpInt prime (alpha - 1)) + (c97_vpNatFuel prime (b + 1) (b + 1))
    Nat.beq lhs rhs && c97_checkLteRange prime alpha b

/-- Proposition certified in isolated subprocess `Chunk97`. -/
abbrev Chunk97Stmt : Prop :=
  c97_checkLteRange 13 14 16 = true ∧
  c97_checkLteRange 13 (-12) 16 = true ∧
  c97_checkLteRange 17 18 16 = true ∧
  c97_checkLteRange 17 (-16) 16 = true

/-- Zero-axiom (`[]`) kernel-reduced certificate for `Chunk97Stmt`. -/
theorem chunk97_cert : Chunk97Stmt :=
  ⟨rfl, rfl, rfl, rfl⟩

end DiophantineParanoid.Chunks
