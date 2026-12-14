/-!
# Hot-Loaded Isolated Certificate Module `Chunk104`

Process-isolated kernel certificate row `104` (`0` axioms):
Sprint 25 Möbius `∑_{d ∣ n} μ(d) = δ_{n,1}` & Euler `∑_{d ∣ n} φ(d) = n` exact verification across `1 ≤ n ≤ 60`.
-/

namespace DiophantineParanoid.Chunks

/-- Pure zero-axiom (`[]`) integer equality test via `Int.decEq`. -/
def c104_intEq (a b : Int) : Bool :=
  decide (a = b)

/-- Pure zero-axiom (`[]`) strict integer positivity test (`z > 0`) via disjoint constructors. -/
def c104_intPos (z : Int) : Bool :=
  match z with
  | Int.ofNat 0 => false
  | Int.ofNat (_ + 1) => true
  | Int.negSucc _ => false

/-- Pure zero-axiom (`[]`) integer non-zero test (`z ≠ 0`) via disjoint constructors. -/
def c104_intNonZero (z : Int) : Bool :=
  match z with
  | Int.ofNat 0 => false
  | Int.ofNat (_ + 1) => true
  | Int.negSucc _ => true

/-- Bounded-fuel Euclidean GCD on `Nat` (`[]` axioms, avoids `WellFounded.fix`). -/
def c104_gcdFuel : Nat → Nat → Nat → Nat
  | 0, a, _ => a
  | _, a, 0 => a
  | fuel + 1, a, b => c104_gcdFuel fuel b (a % b)

/-- Count `1 ≤ k ≤ u` with `gcd(k, n) = 1`. -/
def c104_phiLoop (n : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    (if Nat.beq (c104_gcdFuel (n + k + 2) (k + 1) n) 1 then 1 else 0) + c104_phiLoop n k

/-- Euler totient `φ(n)`. -/
def c104_phi (n : Nat) : Nat := c104_phiLoop n n

/-- Trial-factor Möbius `μ(n)` with explicit divisor `d` and `fuel`. -/
def c104_muLoop : Nat → Nat → Nat → Int → Int
  | 0, x, _, acc => if Nat.blt 1 x then -acc else acc
  | fuel + 1, x, d, acc =>
    if Nat.blt x (d * d) then
      if Nat.blt 1 x then -acc else acc
    else if Nat.beq (x % d) 0 then
      let x1 := x / d
      if Nat.beq (x1 % d) 0 then 0 else c104_muLoop fuel x1 (d + 1) (-acc)
    else
      c104_muLoop fuel x (d + 1) acc

/-- Möbius `μ(n)`. -/
def c104_mu (n : Nat) : Int := c104_muLoop n n 2 1

/-- Divisor sum `∑_{d | n, d ≤ u} φ(d)`. -/
def c104_sumPhiDiv (n : Nat) : Nat → Nat
  | 0 => 0
  | d + 1 => (if Nat.beq (n % (d + 1)) 0 then c104_phi (d + 1) else 0) + c104_sumPhiDiv n d

/-- Divisor sum `∑_{d | n, d ≤ u} μ(d)`. -/
def c104_sumMuDiv (n : Nat) : Nat → Int
  | 0 => 0
  | d + 1 => (if Nat.beq (n % (d + 1)) 0 then c104_mu (d + 1) else 0) + c104_sumMuDiv n d

/-- Check `∑_{d | n} φ(d) = n` and `∑_{d | n} μ(d) = δ_{n, 1}` for `1 ≤ n ≤ M`. -/
def c104_checkRange : Nat → Bool
  | 0 => true
  | m + 1 =>
    let n := m + 1
    Nat.beq (c104_sumPhiDiv n n) n &&
    c104_intEq (c104_sumMuDiv n n) (if Nat.beq n 1 then 1 else 0) &&
    c104_checkRange m

/-- Proposition certified in isolated subprocess `Chunk104`. -/
abbrev Chunk104Stmt : Prop :=
  c104_checkRange 60 = true

/-- Zero-axiom (`[]`) kernel-reduced certificate for `Chunk104Stmt`. -/
theorem chunk104_cert : Chunk104Stmt :=
  rfl

end DiophantineParanoid.Chunks
