/-!
# Hot-Loaded Isolated Certificate Module `Chunk78`

Process-isolated kernel certificate row `78` (`0` axioms):
Sprint 22 Beukers–Ball–Rivoal rising partial-fraction exact cleared identity for `n ∈ [2, 3]` across `8` test points.
-/

namespace DiophantineParanoid.Chunks

/-- Pure zero-axiom (`[]`) integer equality test via `Int.decEq`. -/
def c78_intEq (a b : Int) : Bool :=
  decide (a = b)

/-- Pure zero-axiom (`[]`) strict integer positivity test (`z > 0`) via disjoint constructors. -/
def c78_intPos (z : Int) : Bool :=
  match z with
  | Int.ofNat 0 => false
  | Int.ofNat (_ + 1) => true
  | Int.negSucc _ => false

/-- Pure zero-axiom (`[]`) integer non-zero test (`z ≠ 0`) via disjoint constructors. -/
def c78_intNonZero (z : Int) : Bool :=
  match z with
  | Int.ofNat 0 => false
  | Int.ofNat (_ + 1) => true
  | Int.negSucc _ => true

/-- Binomial coefficient `C(n, k)`. -/
def c78_binom : Nat → Nat → Int
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => c78_binom n k + c78_binom n (k + 1)

/-- Alternating sign `(-1)^e`. -/
def c78_altSign (e : Nat) : Int :=
  if Nat.beq (e % 2) 0 then 1 else -1

/-- Numerator `∏_{j=1}^n (t - j)`. -/
def c78_lhsProd (t : Int) : Nat → Int
  | 0 => 1
  | j + 1 => (c78_lhsProd t j) * (t - ((j + 1 : Nat) : Int))

/-- Partial denominator `∏_{m=0, m ≠ k}^u (t + m)`. -/
def c78_omitDen (t : Int) (k : Nat) : Nat → Int
  | 0 => if Nat.beq 0 k then 1 else t
  | u + 1 =>
    (c78_omitDen t k u) * (if Nat.beq (u + 1) k then 1 else (t + ((u + 1 : Nat) : Int)))

/-- Cleared partial-fraction sum `∑_{k=0}^u (-1)^{n+k} C(n+k, k) C(n, k) ∏_{m ≠ k} (t + m)`. -/
def c78_rhsSum (n : Nat) (t : Int) : Nat → Int
  | 0 => (c78_altSign n) * (c78_binom n 0) * (c78_binom n 0) * (c78_omitDen t 0 n)
  | u + 1 =>
    (c78_rhsSum n t u) +
      (c78_altSign (n + u + 1)) * (c78_binom (n + u + 1) (u + 1)) *
        (c78_binom n (u + 1)) * (c78_omitDen t (u + 1) n)

/-- Check `lhsProd t n = rhsSum n t n` across a list of integer evaluation points `ts`. -/
def c78_checkAll (n : Nat) : List Int → Bool
  | [] => true
  | t :: ts => (c78_intEq (c78_lhsProd t n) (c78_rhsSum n t n)) && (c78_checkAll n ts)

/-- Proposition certified in isolated subprocess `Chunk78`. -/
abbrev Chunk78Stmt : Prop :=
  c78_checkAll 2 [-5, 1, 2, 3, 4, 5, 6, 9] = true ∧
  c78_checkAll 3 [-5, 1, 2, 3, 4, 5, 6, 9] = true

/-- Zero-axiom (`[]`) kernel-reduced certificate for `Chunk78Stmt`. -/
theorem chunk78_cert : Chunk78Stmt :=
  ⟨rfl, rfl⟩

end DiophantineParanoid.Chunks
