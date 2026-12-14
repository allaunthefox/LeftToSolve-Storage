/-!
# Hot-Loaded Isolated Certificate Module `Chunk77`

Process-isolated kernel certificate row `77` (`0` axioms):
Sprint 22 Nesterenko 3D independence matrix `M_{2,3}^{(1)}` non-singularity `det = -64 ≠ 0`.
-/

namespace DiophantineParanoid.Chunks

/-- Pure zero-axiom (`[]`) integer equality test via `Int.decEq`. -/
def c77_intEq (a b : Int) : Bool :=
  decide (a = b)

/-- Pure zero-axiom (`[]`) strict integer positivity test (`z > 0`) via disjoint constructors. -/
def c77_intPos (z : Int) : Bool :=
  match z with
  | Int.ofNat 0 => false
  | Int.ofNat (_ + 1) => true
  | Int.negSucc _ => false

/-- Pure zero-axiom (`[]`) integer non-zero test (`z ≠ 0`) via disjoint constructors. -/
def c77_intNonZero (z : Int) : Bool :=
  match z with
  | Int.ofNat 0 => false
  | Int.ofNat (_ + 1) => true
  | Int.negSucc _ => true

/-- Exact `M_{2,3}^{(1)}` row 0 `[Q_{0,0}, P_{0,1}, P_{0,2}]` approximating `(1, e, e^2)`. -/
def c77_r0 : List Int := [6272, 17049, 46344]

/-- Exact `M_{2,3}^{(1)}` row 1. -/
def c77_r1 : List Int := [7032, 19115, 51960]

/-- Exact `M_{2,3}^{(1)}` row 2. -/
def c77_r2 : List Int := [8040, 21855, 59408]

/-- Structural `List Int` indexing (`[]` axioms). -/
def c77_nthInt : List Int → Nat → Int
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, k + 1 => c77_nthInt xs k

/-- `3 × 3` determinant of `M_{2,3}^{(1)}` (`-64 ≠ 0`). -/
def c77_detM23 : Int :=
  let a0 := c77_nthInt c77_r0 0; let a1 := c77_nthInt c77_r0 1; let a2 := c77_nthInt c77_r0 2
  let b0 := c77_nthInt c77_r1 0; let b1 := c77_nthInt c77_r1 1; let b2 := c77_nthInt c77_r1 2
  let d0 := c77_nthInt c77_r2 0; let d1 := c77_nthInt c77_r2 1; let d2 := c77_nthInt c77_r2 2
  a0 * (b1 * d2 - b2 * d1) - a1 * (b0 * d2 - b2 * d0) + a2 * (b0 * d1 - b1 * d0)

/-- Proposition certified in isolated subprocess `Chunk77`. -/
abbrev Chunk77Stmt : Prop :=
  c77_intEq c77_detM23 (-64) = true ∧
  c77_intNonZero c77_detM23 = true

/-- Zero-axiom (`[]`) kernel-reduced certificate for `Chunk77Stmt`. -/
theorem chunk77_cert : Chunk77Stmt :=
  ⟨rfl, rfl⟩

end DiophantineParanoid.Chunks
