/-!
# Hot-Loaded Isolated Certificate Module `Chunk84`

Process-isolated kernel certificate row `84` (`0` axioms):
Sprint 23 exact 2D Hasse–Taylor shift expansion on bidegree-`(2, 2)` polynomial across `3` lattice shifts.
-/

namespace DiophantineParanoid.Chunks

/-- Pure zero-axiom (`[]`) integer equality test via `Int.decEq`. -/
def c84_intEq (a b : Int) : Bool :=
  decide (a = b)

/-- Pure zero-axiom (`[]`) strict integer positivity test (`z > 0`) via disjoint constructors. -/
def c84_intPos (z : Int) : Bool :=
  match z with
  | Int.ofNat 0 => false
  | Int.ofNat (_ + 1) => true
  | Int.negSucc _ => false

/-- Pure zero-axiom (`[]`) integer non-zero test (`z ≠ 0`) via disjoint constructors. -/
def c84_intNonZero (z : Int) : Bool :=
  match z with
  | Int.ofNat 0 => false
  | Int.ofNat (_ + 1) => true
  | Int.negSucc _ => true

/-- Binomial coefficient `C(n, k)` as `Int`. -/
def c84_binom : Nat → Nat → Int
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => c84_binom n k + c84_binom n (k + 1)

/-- 1D row addition. -/
def c84_rowAdd : List Int → List Int → List Int
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: c84_rowAdd xs ys

/-- 1D row subtraction. -/
def c84_rowSub : List Int → List Int → List Int
  | [], [] => []
  | [], y :: ys => (-y) :: c84_rowSub [] ys
  | x :: xs, [] => x :: xs
  | x :: xs, y :: ys => (x - y) :: c84_rowSub xs ys

/-- 1D row scalar multiplication. -/
def c84_rowScale (c : Int) : List Int → List Int
  | [] => []
  | x :: xs => (c * x) :: c84_rowScale c xs

/-- 1D row convolution (`Y`-polynomial multiplication). -/
def c84_rowMul : List Int → List Int → List Int
  | [], _ => []
  | x :: xs, B => c84_rowAdd (c84_rowScale x B) (0 :: c84_rowMul xs B)

/-- 2D bivariate addition in `ℤ[X, Y]`. -/
def c84_bivAdd : List (List Int) → List (List Int) → List (List Int)
  | [], Q => Q
  | P, [] => P
  | r1 :: P, r2 :: Q => (c84_rowAdd r1 r2) :: c84_bivAdd P Q

/-- 2D bivariate subtraction in `ℤ[X, Y]`. -/
def c84_bivSub : List (List Int) → List (List Int) → List (List Int)
  | [], [] => []
  | [], r2 :: Q => (c84_rowScale (-1) r2) :: c84_bivSub [] Q
  | r1 :: P, [] => r1 :: P
  | r1 :: P, r2 :: Q => (c84_rowSub r1 r2) :: c84_bivSub P Q

/-- Multiply every row of `Q` by a `Y`-row `r`. -/
def c84_bivScaleRow (r : List Int) : List (List Int) → List (List Int)
  | [] => []
  | q :: qs => (c84_rowMul r q) :: c84_bivScaleRow r qs

/-- 2D bivariate multiplication in `ℤ[X, Y]`. -/
def c84_bivMul : List (List Int) → List (List Int) → List (List Int)
  | [], _ => []
  | r :: P, Q => c84_bivAdd (c84_bivScaleRow r Q) ([] :: c84_bivMul P Q)

/-- 1D row evaluation at `y`. -/
def c84_rowEval : List Int → Int → Int
  | [], _ => 0
  | c :: cs, y => c + y * c84_rowEval cs y

/-- 2D bivariate evaluation at `(x, y)`. -/
def c84_bivEval : List (List Int) → Int → Int → Int
  | [], _, _ => 0
  | r :: P, x, y => (c84_rowEval r y) + x * c84_bivEval P x y

/-- Mixed Hasse partial on a single `Y`-row starting at index `j` (`j ≥ v`). -/
def c84_rowHasseAux (cX : Int) (v : Nat) : Nat → List Int → List Int
  | _, [] => []
  | j, c :: cs =>
    if j < v then c84_rowHasseAux cX v (j + 1) cs
    else (c * cX * (c84_binom j v)) :: c84_rowHasseAux cX v (j + 1) cs

/-- Mixed Hasse–Schmidt operator `D^{(u, v)} P` starting at `X`-index `i`. -/
def c84_bivHasseAux (u v : Nat) : Nat → List (List Int) → List (List Int)
  | _, [] => []
  | i, r :: P =>
    if i < u then c84_bivHasseAux u v (i + 1) P
    else (c84_rowHasseAux (c84_binom i u) v 0 r) :: c84_bivHasseAux u v (i + 1) P

/-- Mixed Hasse–Schmidt operator `D^{(u, v)} P` in `ℤ[X, Y]`. -/
def c84_bivHasse (P : List (List Int)) (u v : Nat) : List (List Int) :=
  c84_bivHasseAux u v 0 P

/-- Roth's `2 × 2` Wronskian `W_2(P) = P * D^{(1,1)} P - D^{(1,0)} P * D^{(0,1)} P`. -/
def c84_rothW2 (P : List (List Int)) : List (List Int) :=
  c84_bivSub
    (c84_bivMul P (c84_bivHasse P 1 1))
    (c84_bivMul (c84_bivHasse P 1 0) (c84_bivHasse P 0 1))

/-- Check whether every coefficient of a `Y`-row is `0`. -/
def c84_rowIsZero : List Int → Bool
  | [] => true
  | c :: cs => (c84_intEq c 0) && (c84_rowIsZero cs)

/-- Check whether `P ∈ ℤ[X, Y]` is identically zero. -/
def c84_bivIsZero : List (List Int) → Bool
  | [] => true
  | r :: P => (c84_rowIsZero r) && (c84_bivIsZero P)

/-- Structural 1D row equality modulo trailing zeros (`[]` axioms). -/
def c84_rowEq : List Int → List Int → Bool
  | [], ys => c84_rowIsZero ys
  | a :: as, [] => (c84_intEq a 0) && (c84_rowIsZero as)
  | a :: as, b :: bs => (c84_intEq a b) && (c84_rowEq as bs)

/-- Structural 2D bivariate equality modulo trailing zero rows/columns (`[]` axioms). -/
def c84_bivEq : List (List Int) → List (List Int) → Bool
  | [], Q => c84_bivIsZero Q
  | r :: P, [] => (c84_rowIsZero r) && (c84_bivIsZero P)
  | r1 :: P, r2 :: Q => (c84_rowEq r1 r2) && (c84_bivEq P Q)

/-- Verify cleared weighted index `idx(Q; (0,0); (r1, r2)) ≥ targetNum / (r1 * r2)`:
every non-zero coefficient `(i, j)` of `Q` satisfies `i * r2 + j * r1 ≥ targetNum`. -/
def c84_rowIdxGe (i r1 r2 targetNum : Nat) : Nat → List Int → Bool
  | _, [] => true
  | j, c :: cs =>
    (if c84_intEq c 0 then true else Nat.ble targetNum (i * r2 + j * r1)) &&
      c84_rowIdxGe i r1 r2 targetNum (j + 1) cs

/-- Loop over `X`-rows checking weighted index lower bound `targetNum / (r1 * r2)`. -/
def c84_bivIdxGeAux (r1 r2 targetNum : Nat) : Nat → List (List Int) → Bool
  | _, [] => true
  | i, r :: Q =>
    (c84_rowIdxGe i r1 r2 targetNum 0 r) && (c84_bivIdxGeAux r1 r2 targetNum (i + 1) Q)

/-- Test bivariate polynomial `P ∈ ℤ[X, Y]`. -/
def c84_P : List (List Int) := [[-2, 0, 1], [0, 1, 1], [1, -1, 0]]

/-- 2D Hasse–Taylor sum `∑_{u ≤ 2, v ≤ 2} D^{(u,v)} P(x_0, y_0) dU^u dV^v`. -/
def c84_taylorRHS (x0 y0 dU dV : Int) : Int :=
  (c84_bivEval (c84_bivHasse c84_P 0 0) x0 y0) * (dU ^ 0) * (dV ^ 0) + (c84_bivEval (c84_bivHasse c84_P 0 1) x0 y0) * (dU ^ 0) * (dV ^ 1) + (c84_bivEval (c84_bivHasse c84_P 0 2) x0 y0) * (dU ^ 0) * (dV ^ 2) + (c84_bivEval (c84_bivHasse c84_P 1 0) x0 y0) * (dU ^ 1) * (dV ^ 0) + (c84_bivEval (c84_bivHasse c84_P 1 1) x0 y0) * (dU ^ 1) * (dV ^ 1) + (c84_bivEval (c84_bivHasse c84_P 1 2) x0 y0) * (dU ^ 1) * (dV ^ 2) + (c84_bivEval (c84_bivHasse c84_P 2 0) x0 y0) * (dU ^ 2) * (dV ^ 0) + (c84_bivEval (c84_bivHasse c84_P 2 1) x0 y0) * (dU ^ 2) * (dV ^ 1) + (c84_bivEval (c84_bivHasse c84_P 2 2) x0 y0) * (dU ^ 2) * (dV ^ 2)

/-- Proposition certified in isolated subprocess `Chunk84`. -/
abbrev Chunk84Stmt : Prop :=
  c84_intEq (c84_bivEval c84_P ((-1) + (3)) ((2) + (-1))) (c84_taylorRHS (-1) (2) (3) (-1)) = true ∧
  c84_intEq (c84_bivEval c84_P ((2) + (-2)) ((-3) + (5))) (c84_taylorRHS (2) (-3) (-2) (5)) = true ∧
  c84_intEq (c84_bivEval c84_P ((4) + (-3)) ((1) + (2))) (c84_taylorRHS (4) (1) (-3) (2)) = true

/-- Zero-axiom (`[]`) kernel-reduced certificate for `Chunk84Stmt`. -/
theorem chunk84_cert : Chunk84Stmt :=
  ⟨rfl, rfl, rfl⟩

end DiophantineParanoid.Chunks
