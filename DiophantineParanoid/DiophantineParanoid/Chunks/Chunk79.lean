/-!
# Hot-Loaded Isolated Certificate Module `Chunk79`

Process-isolated kernel certificate row `79` (`0` axioms):
Sprint 22 Beukers–Ball–Rivoal rising partial-fraction exact cleared identity for `n ∈ [4, 5]` across `8` test points.
-/

namespace DiophantineParanoid.Chunks

/-- Pure zero-axiom (`[]`) integer equality test via `Int.decEq`. -/
def c79_intEq (a b : Int) : Bool :=
  decide (a = b)

/-- Pure zero-axiom (`[]`) strict integer positivity test (`z > 0`) via disjoint constructors. -/
def c79_intPos (z : Int) : Bool :=
  match z with
  | Int.ofNat 0 => false
  | Int.ofNat (_ + 1) => true
  | Int.negSucc _ => false

/-- Pure zero-axiom (`[]`) integer non-zero test (`z ≠ 0`) via disjoint constructors. -/
def c79_intNonZero (z : Int) : Bool :=
  match z with
  | Int.ofNat 0 => false
  | Int.ofNat (_ + 1) => true
  | Int.negSucc _ => true

/-- Binomial coefficient `C(n, k)`. -/
def c79_binom : Nat → Nat → Int
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => c79_binom n k + c79_binom n (k + 1)

/-- Alternating sign `(-1)^e`. -/
def c79_altSign (e : Nat) : Int :=
  if Nat.beq (e % 2) 0 then 1 else -1

/-- Numerator `∏_{j=1}^n (t - j)`. -/
def c79_lhsProd (t : Int) : Nat → Int
  | 0 => 1
  | j + 1 => (c79_lhsProd t j) * (t - ((j + 1 : Nat) : Int))

/-- Partial denominator `∏_{m=0, m ≠ k}^u (t + m)`. -/
def c79_omitDen (t : Int) (k : Nat) : Nat → Int
  | 0 => if Nat.beq 0 k then 1 else t
  | u + 1 =>
    (c79_omitDen t k u) * (if Nat.beq (u + 1) k then 1 else (t + ((u + 1 : Nat) : Int)))

/-- Cleared partial-fraction sum `∑_{k=0}^u (-1)^{n+k} C(n+k, k) C(n, k) ∏_{m ≠ k} (t + m)`. -/
def c79_rhsSum (n : Nat) (t : Int) : Nat → Int
  | 0 => (c79_altSign n) * (c79_binom n 0) * (c79_binom n 0) * (c79_omitDen t 0 n)
  | u + 1 =>
    (c79_rhsSum n t u) +
      (c79_altSign (n + u + 1)) * (c79_binom (n + u + 1) (u + 1)) *
        (c79_binom n (u + 1)) * (c79_omitDen t (u + 1) n)

/-- Check `lhsProd t n = rhsSum n t n` across a list of integer evaluation points `ts`. -/
def c79_checkAll (n : Nat) : List Int → Bool
  | [] => true
  | t :: ts => (c79_intEq (c79_lhsProd t n) (c79_rhsSum n t n)) && (c79_checkAll n ts)

/-- Proposition certified in isolated subprocess `Chunk79`. -/
abbrev Chunk79Stmt : Prop :=
  c79_checkAll 4 [-7, 1, 2, 3, 4, 5, 6, 11] = true ∧
  c79_checkAll 5 [-7, 1, 2, 3, 4, 5, 6, 11] = true

/-- Zero-axiom (`[]`) kernel-reduced certificate for `Chunk79Stmt`. -/
theorem chunk79_cert : Chunk79Stmt :=
  ⟨rfl, rfl⟩

end DiophantineParanoid.Chunks
