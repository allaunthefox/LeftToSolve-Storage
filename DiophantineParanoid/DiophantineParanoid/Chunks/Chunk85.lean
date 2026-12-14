/-!
# Hot-Loaded Isolated Certificate Module `Chunk85`

Process-isolated kernel certificate row `85` (`0` axioms):
Sprint 23 exact 2D Hasse–Taylor shift expansion on bidegree-`(3, 4)` polynomial across `3` lattice shifts.
-/

namespace DiophantineParanoid.Chunks

/-- Pure zero-axiom (`[]`) integer equality test via `Int.decEq`. -/
def c85_intEq (a b : Int) : Bool :=
  decide (a = b)

/-- Pure zero-axiom (`[]`) strict integer positivity test (`z > 0`) via disjoint constructors. -/
def c85_intPos (z : Int) : Bool :=
  match z with
  | Int.ofNat 0 => false
  | Int.ofNat (_ + 1) => true
  | Int.negSucc _ => false

/-- Pure zero-axiom (`[]`) integer non-zero test (`z ≠ 0`) via disjoint constructors. -/
def c85_intNonZero (z : Int) : Bool :=
  match z with
  | Int.ofNat 0 => false
  | Int.ofNat (_ + 1) => true
  | Int.negSucc _ => true

/-- Binomial coefficient `C(n, k)` as `Int`. -/
def c85_binom : Nat → Nat → Int
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => c85_binom n k + c85_binom n (k + 1)

/-- 1D row addition. -/
def c85_rowAdd : List Int → List Int → List Int
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: c85_rowAdd xs ys

/-- 1D row subtraction. -/
def c85_rowSub : List Int → List Int → List Int
  | [], [] => []
  | [], y :: ys => (-y) :: c85_rowSub [] ys
  | x :: xs, [] => x :: xs
  | x :: xs, y :: ys => (x - y) :: c85_rowSub xs ys

/-- 1D row scalar multiplication. -/
def c85_rowScale (c : Int) : List Int → List Int
  | [] => []
  | x :: xs => (c * x) :: c85_rowScale c xs

/-- 1D row convolution (`Y`-polynomial multiplication). -/
def c85_rowMul : List Int → List Int → List Int
  | [], _ => []
  | x :: xs, B => c85_rowAdd (c85_rowScale x B) (0 :: c85_rowMul xs B)

/-- 2D bivariate addition in `ℤ[X, Y]`. -/
def c85_bivAdd : List (List Int) → List (List Int) → List (List Int)
  | [], Q => Q
  | P, [] => P
  | r1 :: P, r2 :: Q => (c85_rowAdd r1 r2) :: c85_bivAdd P Q

/-- 2D bivariate subtraction in `ℤ[X, Y]`. -/
def c85_bivSub : List (List Int) → List (List Int) → List (List Int)
  | [], [] => []
  | [], r2 :: Q => (c85_rowScale (-1) r2) :: c85_bivSub [] Q
  | r1 :: P, [] => r1 :: P
  | r1 :: P, r2 :: Q => (c85_rowSub r1 r2) :: c85_bivSub P Q

/-- Multiply every row of `Q` by a `Y`-row `r`. -/
def c85_bivScaleRow (r : List Int) : List (List Int) → List (List Int)
  | [] => []
  | q :: qs => (c85_rowMul r q) :: c85_bivScaleRow r qs

/-- 2D bivariate multiplication in `ℤ[X, Y]`. -/
def c85_bivMul : List (List Int) → List (List Int) → List (List Int)
  | [], _ => []
  | r :: P, Q => c85_bivAdd (c85_bivScaleRow r Q) ([] :: c85_bivMul P Q)

/-- 1D row evaluation at `y`. -/
def c85_rowEval : List Int → Int → Int
  | [], _ => 0
  | c :: cs, y => c + y * c85_rowEval cs y

/-- 2D bivariate evaluation at `(x, y)`. -/
def c85_bivEval : List (List Int) → Int → Int → Int
  | [], _, _ => 0
  | r :: P, x, y => (c85_rowEval r y) + x * c85_bivEval P x y

/-- Mixed Hasse partial on a single `Y`-row starting at index `j` (`j ≥ v`). -/
def c85_rowHasseAux (cX : Int) (v : Nat) : Nat → List Int → List Int
  | _, [] => []
  | j, c :: cs =>
    if j < v then c85_rowHasseAux cX v (j + 1) cs
    else (c * cX * (c85_binom j v)) :: c85_rowHasseAux cX v (j + 1) cs

/-- Mixed Hasse–Schmidt operator `D^{(u, v)} P` starting at `X`-index `i`. -/
def c85_bivHasseAux (u v : Nat) : Nat → List (List Int) → List (List Int)
  | _, [] => []
  | i, r :: P =>
    if i < u then c85_bivHasseAux u v (i + 1) P
    else (c85_rowHasseAux (c85_binom i u) v 0 r) :: c85_bivHasseAux u v (i + 1) P

/-- Mixed Hasse–Schmidt operator `D^{(u, v)} P` in `ℤ[X, Y]`. -/
def c85_bivHasse (P : List (List Int)) (u v : Nat) : List (List Int) :=
  c85_bivHasseAux u v 0 P

/-- Roth's `2 × 2` Wronskian `W_2(P) = P * D^{(1,1)} P - D^{(1,0)} P * D^{(0,1)} P`. -/
def c85_rothW2 (P : List (List Int)) : List (List Int) :=
  c85_bivSub
    (c85_bivMul P (c85_bivHasse P 1 1))
    (c85_bivMul (c85_bivHasse P 1 0) (c85_bivHasse P 0 1))

/-- Check whether every coefficient of a `Y`-row is `0`. -/
def c85_rowIsZero : List Int → Bool
  | [] => true
  | c :: cs => (c85_intEq c 0) && (c85_rowIsZero cs)

/-- Check whether `P ∈ ℤ[X, Y]` is identically zero. -/
def c85_bivIsZero : List (List Int) → Bool
  | [] => true
  | r :: P => (c85_rowIsZero r) && (c85_bivIsZero P)

/-- Structural 1D row equality modulo trailing zeros (`[]` axioms). -/
def c85_rowEq : List Int → List Int → Bool
  | [], ys => c85_rowIsZero ys
  | a :: as, [] => (c85_intEq a 0) && (c85_rowIsZero as)
  | a :: as, b :: bs => (c85_intEq a b) && (c85_rowEq as bs)

/-- Structural 2D bivariate equality modulo trailing zero rows/columns (`[]` axioms). -/
def c85_bivEq : List (List Int) → List (List Int) → Bool
  | [], Q => c85_bivIsZero Q
  | r :: P, [] => (c85_rowIsZero r) && (c85_bivIsZero P)
  | r1 :: P, r2 :: Q => (c85_rowEq r1 r2) && (c85_bivEq P Q)

/-- Verify cleared weighted index `idx(Q; (0,0); (r1, r2)) ≥ targetNum / (r1 * r2)`:
every non-zero coefficient `(i, j)` of `Q` satisfies `i * r2 + j * r1 ≥ targetNum`. -/
def c85_rowIdxGe (i r1 r2 targetNum : Nat) : Nat → List Int → Bool
  | _, [] => true
  | j, c :: cs =>
    (if c85_intEq c 0 then true else Nat.ble targetNum (i * r2 + j * r1)) &&
      c85_rowIdxGe i r1 r2 targetNum (j + 1) cs

/-- Loop over `X`-rows checking weighted index lower bound `targetNum / (r1 * r2)`. -/
def c85_bivIdxGeAux (r1 r2 targetNum : Nat) : Nat → List (List Int) → Bool
  | _, [] => true
  | i, r :: Q =>
    (c85_rowIdxGe i r1 r2 targetNum 0 r) && (c85_bivIdxGeAux r1 r2 targetNum (i + 1) Q)

/-- Test bivariate polynomial `P ∈ ℤ[X, Y]`. -/
def c85_P : List (List Int) := [[5, 0, 0, 0, -1], [0, 0, 0, -2], [3, 0, 0], [0, 0, 1]]

/-- 2D Hasse–Taylor sum `∑_{u ≤ 3, v ≤ 4} D^{(u,v)} P(x_0, y_0) dU^u dV^v`. -/
def c85_taylorRHS (x0 y0 dU dV : Int) : Int :=
  (c85_bivEval (c85_bivHasse c85_P 0 0) x0 y0) * (dU ^ 0) * (dV ^ 0) + (c85_bivEval (c85_bivHasse c85_P 0 1) x0 y0) * (dU ^ 0) * (dV ^ 1) + (c85_bivEval (c85_bivHasse c85_P 0 2) x0 y0) * (dU ^ 0) * (dV ^ 2) + (c85_bivEval (c85_bivHasse c85_P 0 3) x0 y0) * (dU ^ 0) * (dV ^ 3) + (c85_bivEval (c85_bivHasse c85_P 0 4) x0 y0) * (dU ^ 0) * (dV ^ 4) + (c85_bivEval (c85_bivHasse c85_P 1 0) x0 y0) * (dU ^ 1) * (dV ^ 0) + (c85_bivEval (c85_bivHasse c85_P 1 1) x0 y0) * (dU ^ 1) * (dV ^ 1) + (c85_bivEval (c85_bivHasse c85_P 1 2) x0 y0) * (dU ^ 1) * (dV ^ 2) + (c85_bivEval (c85_bivHasse c85_P 1 3) x0 y0) * (dU ^ 1) * (dV ^ 3) + (c85_bivEval (c85_bivHasse c85_P 1 4) x0 y0) * (dU ^ 1) * (dV ^ 4) + (c85_bivEval (c85_bivHasse c85_P 2 0) x0 y0) * (dU ^ 2) * (dV ^ 0) + (c85_bivEval (c85_bivHasse c85_P 2 1) x0 y0) * (dU ^ 2) * (dV ^ 1) + (c85_bivEval (c85_bivHasse c85_P 2 2) x0 y0) * (dU ^ 2) * (dV ^ 2) + (c85_bivEval (c85_bivHasse c85_P 2 3) x0 y0) * (dU ^ 2) * (dV ^ 3) + (c85_bivEval (c85_bivHasse c85_P 2 4) x0 y0) * (dU ^ 2) * (dV ^ 4) + (c85_bivEval (c85_bivHasse c85_P 3 0) x0 y0) * (dU ^ 3) * (dV ^ 0) + (c85_bivEval (c85_bivHasse c85_P 3 1) x0 y0) * (dU ^ 3) * (dV ^ 1) + (c85_bivEval (c85_bivHasse c85_P 3 2) x0 y0) * (dU ^ 3) * (dV ^ 2) + (c85_bivEval (c85_bivHasse c85_P 3 3) x0 y0) * (dU ^ 3) * (dV ^ 3) + (c85_bivEval (c85_bivHasse c85_P 3 4) x0 y0) * (dU ^ 3) * (dV ^ 4)

/-- Proposition certified in isolated subprocess `Chunk85`. -/
abbrev Chunk85Stmt : Prop :=
  c85_intEq (c85_bivEval c85_P ((1) + (2)) ((-1) + (3))) (c85_taylorRHS (1) (-1) (2) (3)) = true ∧
  c85_intEq (c85_bivEval c85_P ((-2) + (3)) ((2) + (-1))) (c85_taylorRHS (-2) (2) (3) (-1)) = true ∧
  c85_intEq (c85_bivEval c85_P ((3) + (-2)) ((1) + (2))) (c85_taylorRHS (3) (1) (-2) (2)) = true

/-- Zero-axiom (`[]`) kernel-reduced certificate for `Chunk85Stmt`. -/
theorem chunk85_cert : Chunk85Stmt :=
  ⟨rfl, rfl, rfl⟩

end DiophantineParanoid.Chunks
