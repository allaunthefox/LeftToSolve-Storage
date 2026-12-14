/-!
# Hot-Loaded Isolated Certificate Module `Chunk106`

Process-isolated kernel certificate row `106` (`0` axioms):
Sprint 25 Selberg sieve volume `V_R = ∑_{r ≤ R} μ(r)²/φ(r)` exact cleared certificates at `R ∈ {6, 10, 12}` (`720 · V_12 = 2712`).
-/

namespace DiophantineParanoid.Chunks

/-- Pure zero-axiom (`[]`) integer equality test via `Int.decEq`. -/
def c106_intEq (a b : Int) : Bool :=
  decide (a = b)

/-- Pure zero-axiom (`[]`) strict integer positivity test (`z > 0`) via disjoint constructors. -/
def c106_intPos (z : Int) : Bool :=
  match z with
  | Int.ofNat 0 => false
  | Int.ofNat (_ + 1) => true
  | Int.negSucc _ => false

/-- Pure zero-axiom (`[]`) integer non-zero test (`z ≠ 0`) via disjoint constructors. -/
def c106_intNonZero (z : Int) : Bool :=
  match z with
  | Int.ofNat 0 => false
  | Int.ofNat (_ + 1) => true
  | Int.negSucc _ => true

/-- Bounded-fuel GCD (`[]` axioms). -/
def c106_gcd : Nat → Nat → Nat → Nat
  | 0, a, _ => a
  | _, a, 0 => a
  | f + 1, a, b => c106_gcd f b (a % b)

/-- Euler totient `φ(n)`. -/
def c106_phiLoop (n : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => (if Nat.beq (c106_gcd (n + k + 2) (k + 1) n) 1 then 1 else 0) + c106_phiLoop n k

/-- Squarefree indicator `μ(n)^2 ∈ {0, 1}`. -/
def c106_muSqLoop : Nat → Nat → Nat → Nat
  | 0, _, _ => 1
  | f + 1, x, d =>
    if Nat.blt x (d * d) then 1
    else if Nat.beq (x % (d * d)) 0 then 0
    else c106_muSqLoop f x (d + 1)

/-- Cleared `L * V_R = ∑_{r=1}^R μ(r)^2 * (L / φ(r))`. -/
def c106_clearedVR (L : Nat) : Nat → Nat
  | 0 => 0
  | r + 1 =>
    (c106_muSqLoop (r + 1) (r + 1) 2) * (L / (c106_phiLoop (r + 1) (r + 1))) + c106_clearedVR L r

/-- Proposition certified in isolated subprocess `Chunk106`. -/
abbrev Chunk106Stmt : Prop :=
  Nat.beq (c106_clearedVR 720 6) 2340 = true ∧
  Nat.beq (c106_clearedVR 720 10) 2640 = true ∧
  Nat.beq (c106_clearedVR 720 12) 2712 = true ∧
  Nat.blt (c106_clearedVR 720 6) (c106_clearedVR 720 12) = true

/-- Zero-axiom (`[]`) kernel-reduced certificate for `Chunk106Stmt`. -/
theorem chunk106_cert : Chunk106Stmt :=
  ⟨rfl, rfl, rfl, rfl⟩

end DiophantineParanoid.Chunks
