/-!
# Hot-Loaded Isolated Certificate Module `Chunk99`

Process-isolated kernel certificate row `99` (`0` axioms):
Sprint 24 linear-in-`B⁻¹` `p`-adic power-unit lower bound `|α^b - 1|_p ≥ |α - 1|_p / B` across `p ∈ {3, 5, 7}`, `1 ≤ b ≤ 27`.
-/

namespace DiophantineParanoid.Chunks

/-- Pure zero-axiom (`[]`) integer equality test via `Int.decEq`. -/
def c99_intEq (a b : Int) : Bool :=
  decide (a = b)

/-- Pure zero-axiom (`[]`) strict integer positivity test (`z > 0`) via disjoint constructors. -/
def c99_intPos (z : Int) : Bool :=
  match z with
  | Int.ofNat 0 => false
  | Int.ofNat (_ + 1) => true
  | Int.negSucc _ => false

/-- Pure zero-axiom (`[]`) integer non-zero test (`z ≠ 0`) via disjoint constructors. -/
def c99_intNonZero (z : Int) : Bool :=
  match z with
  | Int.ofNat 0 => false
  | Int.ofNat (_ + 1) => true
  | Int.negSucc _ => true

/-- Bounded `p`-adic valuation `v_p(n)` on `Nat` (`n ≥ 1`) with fuel. -/
def c99_vpNatFuel (prime : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n =>
    if Nat.beq (n % prime) 0 then 1 + c99_vpNatFuel prime fuel (n / prime) else 0

/-- Exact `p`-adic valuation `v_p(|z|)` for non-zero `z : Int`. -/
def c99_vpInt (prime : Nat) (z : Int) : Nat :=
  let a := Int.natAbs z
  c99_vpNatFuel prime a a

/-- Verify `v_p(α^b - 1) = v_p(α - 1) + v_p(b)` for all `1 ≤ b ≤ maxB`. -/
def c99_checkLteRange (prime : Nat) (alpha : Int) : Nat → Bool
  | 0 => true
  | b + 1 =>
    let lhs := c99_vpInt prime ((alpha ^ (b + 1)) - 1)
    let rhs := (c99_vpInt prime (alpha - 1)) + (c99_vpNatFuel prime (b + 1) (b + 1))
    Nat.beq lhs rhs && c99_checkLteRange prime alpha b

/-- Verify `p^{v_p(α^b - 1)} ≤ p^{v_p(α - 1)} * B` (i.e. `|α^b - 1|_p ≥ |α - 1|_p / B`) for all `1 ≤ b ≤ B`. -/
def c99_checkUnitLower (prime : Nat) (alpha : Int) (B : Nat) : Nat → Bool
  | 0 => true
  | b + 1 =>
    let v_pow := c99_vpInt prime ((alpha ^ (b + 1)) - 1)
    let v_base := c99_vpInt prime (alpha - 1)
    Nat.ble (prime ^ v_pow) ((prime ^ v_base) * B) && c99_checkUnitLower prime alpha B b

/-- Proposition certified in isolated subprocess `Chunk99`. -/
abbrev Chunk99Stmt : Prop :=
  c99_checkUnitLower 3 4 27 27 = true ∧
  c99_checkUnitLower 5 6 27 27 = true ∧
  c99_checkUnitLower 7 8 27 27 = true

/-- Zero-axiom (`[]`) kernel-reduced certificate for `Chunk99Stmt`. -/
theorem chunk99_cert : Chunk99Stmt :=
  ⟨rfl, rfl, rfl⟩

end DiophantineParanoid.Chunks
