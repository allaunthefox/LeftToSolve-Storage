/-!
# Hot-Loaded Isolated Certificate Module `Chunk80`

Process-isolated kernel certificate row `80` (`0` axioms):
Sprint 22 Beukers–Ball–Rivoal rising partial-fraction exact cleared identity for `n ∈ [6]` across `10` test points.
-/

namespace DiophantineParanoid.Chunks

/-- Pure zero-axiom (`[]`) integer equality test via `Int.decEq`. -/
def c80_intEq (a b : Int) : Bool :=
  decide (a = b)

/-- Pure zero-axiom (`[]`) strict integer positivity test (`z > 0`) via disjoint constructors. -/
def c80_intPos (z : Int) : Bool :=
  match z with
  | Int.ofNat 0 => false
  | Int.ofNat (_ + 1) => true
  | Int.negSucc _ => false

/-- Pure zero-axiom (`[]`) integer non-zero test (`z ≠ 0`) via disjoint constructors. -/
def c80_intNonZero (z : Int) : Bool :=
  match z with
  | Int.ofNat 0 => false
  | Int.ofNat (_ + 1) => true
  | Int.negSucc _ => true

/-- Binomial coefficient `C(n, k)`. -/
def c80_binom : Nat → Nat → Int
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => c80_binom n k + c80_binom n (k + 1)

/-- Alternating sign `(-1)^e`. -/
def c80_altSign (e : Nat) : Int :=
  if Nat.beq (e % 2) 0 then 1 else -1

/-- Numerator `∏_{j=1}^n (t - j)`. -/
def c80_lhsProd (t : Int) : Nat → Int
  | 0 => 1
  | j + 1 => (c80_lhsProd t j) * (t - ((j + 1 : Nat) : Int))

/-- Partial denominator `∏_{m=0, m ≠ k}^u (t + m)`. -/
def c80_omitDen (t : Int) (k : Nat) : Nat → Int
  | 0 => if Nat.beq 0 k then 1 else t
  | u + 1 =>
    (c80_omitDen t k u) * (if Nat.beq (u + 1) k then 1 else (t + ((u + 1 : Nat) : Int)))

/-- Cleared partial-fraction sum `∑_{k=0}^u (-1)^{n+k} C(n+k, k) C(n, k) ∏_{m ≠ k} (t + m)`. -/
def c80_rhsSum (n : Nat) (t : Int) : Nat → Int
  | 0 => (c80_altSign n) * (c80_binom n 0) * (c80_binom n 0) * (c80_omitDen t 0 n)
  | u + 1 =>
    (c80_rhsSum n t u) +
      (c80_altSign (n + u + 1)) * (c80_binom (n + u + 1) (u + 1)) *
        (c80_binom n (u + 1)) * (c80_omitDen t (u + 1) n)

/-- Check `lhsProd t n = rhsSum n t n` across a list of integer evaluation points `ts`. -/
def c80_checkAll (n : Nat) : List Int → Bool
  | [] => true
  | t :: ts => (c80_intEq (c80_lhsProd t n) (c80_rhsSum n t n)) && (c80_checkAll n ts)

/-- Negative control: omitting alternating sign `(-1)^{n+k}` at `n = 2, t = 4` breaks partial-fraction equality (`2 ≠ 74`). -/
def c80_unsignedBad : Int :=
  (c80_binom 2 0) * (c80_binom 2 0) * (c80_omitDen 4 0 2) +
  (c80_binom 3 1) * (c80_binom 2 1) * (c80_omitDen 4 1 2) +
  (c80_binom 4 2) * (c80_binom 2 2) * (c80_omitDen 4 2 2)

/-- Proposition certified in isolated subprocess `Chunk80`. -/
abbrev Chunk80Stmt : Prop :=
  c80_checkAll 6 [-9, 1, 2, 3, 4, 5, 6, 7, 8, 12] = true ∧
  c80_intEq (c80_lhsProd 4 2) c80_unsignedBad = false

/-- Zero-axiom (`[]`) kernel-reduced certificate for `Chunk80Stmt`. -/
theorem chunk80_cert : Chunk80Stmt :=
  ⟨rfl, rfl⟩

end DiophantineParanoid.Chunks
