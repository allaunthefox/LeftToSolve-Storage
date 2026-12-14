/-!
# Hot-Loaded Isolated Certificate Module `Chunk102`

Process-isolated kernel certificate row `102` (`0` axioms):
Sprint 24 4-logarithm `{0, 1}^4` (`16`-node) frequency distinctness under `(1, 2, 4, 8)` vs bounded-height collision under `(1, 2, 3, 6)`.
-/

namespace DiophantineParanoid.Chunks

/-- Pure zero-axiom (`[]`) integer equality test via `Int.decEq`. -/
def c102_intEq (a b : Int) : Bool :=
  decide (a = b)

/-- Pure zero-axiom (`[]`) strict integer positivity test (`z > 0`) via disjoint constructors. -/
def c102_intPos (z : Int) : Bool :=
  match z with
  | Int.ofNat 0 => false
  | Int.ofNat (_ + 1) => true
  | Int.negSucc _ => false

/-- Pure zero-axiom (`[]`) integer non-zero test (`z ≠ 0`) via disjoint constructors. -/
def c102_intNonZero (z : Int) : Bool :=
  match z with
  | Int.ofNat 0 => false
  | Int.ofNat (_ + 1) => true
  | Int.negSucc _ => true

/-- Check that `x` does not appear in `xs`. -/
def c102_notIn (x : Int) : List Int → Bool
  | [] => true
  | y :: ys => (!(c102_intEq x y)) && c102_notIn x ys

/-- Check pairwise distinctness (`Nodup`) of an integer frequency list. -/
def c102_nodup : List Int → Bool
  | [] => true
  | x :: xs => (c102_notIn x xs) && (c102_nodup xs)

/-- Generate all `16` frequencies `e_0 w_0 + e_1 w_1 + e_2 w_2 + e_3 w_3` over `{0, 1}^4`. -/
def c102_grid4 (w0 w1 w2 w3 : Int) : List Int :=
  let b := [(0 : Int), 1]
  b.flatMap (fun e0 =>
    b.flatMap (fun e1 =>
      b.flatMap (fun e2 =>
        b.map (fun e3 => e0 * w0 + e1 * w1 + e2 * w2 + e3 * w3))))

/-- Proposition certified in isolated subprocess `Chunk102`. -/
abbrev Chunk102Stmt : Prop :=
  Nat.beq (c102_grid4 1 2 4 8).length 16 = true ∧
  c102_nodup (c102_grid4 1 2 4 8) = true ∧
  c102_nodup (c102_grid4 1 2 3 6) = false

/-- Zero-axiom (`[]`) kernel-reduced certificate for `Chunk102Stmt`. -/
theorem chunk102_cert : Chunk102Stmt :=
  ⟨rfl, rfl, rfl⟩

end DiophantineParanoid.Chunks
