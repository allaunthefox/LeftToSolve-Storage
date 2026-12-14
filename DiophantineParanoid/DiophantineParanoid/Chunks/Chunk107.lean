/-!
# Hot-Loaded Isolated Certificate Module `Chunk107`

Process-isolated kernel certificate row `107` (`0` axioms):
Sprint 25 Barban–Davenport–Halberstam mod-`q` prime-counting variance identity across `q ∈ {5, 7, 11, 12}` up to `X = 50`.
-/

namespace DiophantineParanoid.Chunks
set_option maxRecDepth 65536

/-- Pure zero-axiom (`[]`) integer equality test via `Int.decEq`. -/
def c107_intEq (a b : Int) : Bool :=
  decide (a = b)

/-- Pure zero-axiom (`[]`) strict integer positivity test (`z > 0`) via disjoint constructors. -/
def c107_intPos (z : Int) : Bool :=
  match z with
  | Int.ofNat 0 => false
  | Int.ofNat (_ + 1) => true
  | Int.negSucc _ => false

/-- Pure zero-axiom (`[]`) integer non-zero test (`z ≠ 0`) via disjoint constructors. -/
def c107_intNonZero (z : Int) : Bool :=
  match z with
  | Int.ofNat 0 => false
  | Int.ofNat (_ + 1) => true
  | Int.negSucc _ => true

/-- Trial primality indicator for `n ≥ 2`. -/
def c107_isPrimeLoop : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | f + 1, n, d =>
    if Nat.blt n (d * d) then true
    else if Nat.beq (n % d) 0 then false
    else c107_isPrimeLoop f n (d + 1)

/-- Prime indicator `1` if `n` prime else `0`. -/
def c107_primeInd (n : Nat) : Int :=
  if Nat.blt n 2 then 0 else if c107_isPrimeLoop n n 2 then 1 else 0

/-- Count primes `≤ X` in residue class `a (mod q)`. -/
def c107_classSum (q a : Nat) : Nat → Int
  | 0 => 0
  | n + 1 =>
    (if Nat.beq ((n + 1) % q) a then c107_primeInd (n + 1) else 0) + c107_classSum q a n

/-- Total primes `≤ X`. -/
def c107_totSum : Nat → Int
  | 0 => 0
  | n + 1 => c107_primeInd (n + 1) + c107_totSum n

/-- Cleared centered variance `∑_{a < u} (q * S(a) - Tot)^2`. -/
def c107_varLHS (q X : Nat) (tot : Int) : Nat → Int
  | 0 => 0
  | a + 1 =>
    let d := ((q : Int) * c107_classSum q a X) - tot
    d * d + c107_varLHS q X tot a

/-- Uncentered second moment `∑_{a < u} S(a)^2`. -/
def c107_sumSq (q X : Nat) : Nat → Int
  | 0 => 0
  | a + 1 =>
    let s := c107_classSum q a X
    s * s + c107_sumSq q X a

/-- Verify `varLHS q X Tot q = q^2 * sumSq q X q - q * Tot^2`. -/
def c107_checkBDH (q X : Nat) : Bool :=
  let tot := c107_totSum X
  let lhs := c107_varLHS q X tot q
  let rhs := ((q * q : Nat) : Int) * (c107_sumSq q X q) - (q : Int) * tot * tot
  c107_intEq lhs rhs && c107_intPos lhs

/-- Proposition certified in isolated subprocess `Chunk107`. -/
abbrev Chunk107Stmt : Prop :=
  c107_checkBDH 5 50 = true ∧
  c107_checkBDH 7 50 = true ∧
  c107_checkBDH 11 50 = true ∧
  c107_checkBDH 12 50 = true

/-- Zero-axiom (`[]`) kernel-reduced certificate for `Chunk107Stmt`. -/
theorem chunk107_cert : Chunk107Stmt :=
  ⟨rfl, rfl, rfl, rfl⟩

end DiophantineParanoid.Chunks
