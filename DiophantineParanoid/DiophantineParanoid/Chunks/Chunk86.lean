/-!
# Hot-Loaded Isolated Certificate Module `Chunk86`

Process-isolated kernel certificate row `86` (`0` axioms):
Sprint 23 Roth `2 × 2` Wronskian non-vanishing `W_2(P) ≠ 0` across 3 non-split bivariate polynomials.
-/

namespace DiophantineParanoid.Chunks

/-- Pure zero-axiom (`[]`) integer equality test via `Int.decEq`. -/
def c86_intEq (a b : Int) : Bool :=
  decide (a = b)

/-- Pure zero-axiom (`[]`) strict integer positivity test (`z > 0`) via disjoint constructors. -/
def c86_intPos (z : Int) : Bool :=
  match z with
  | Int.ofNat 0 => false
  | Int.ofNat (_ + 1) => true
  | Int.negSucc _ => false

/-- Pure zero-axiom (`[]`) integer non-zero test (`z ≠ 0`) via disjoint constructors. -/
def c86_intNonZero (z : Int) : Bool :=
  match z with
  | Int.ofNat 0 => false
  | Int.ofNat (_ + 1) => true
  | Int.negSucc _ => true

/-- Binomial coefficient `C(n, k)` as `Int`. -/
def c86_binom : Nat → Nat → Int
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => c86_binom n k + c86_binom n (k + 1)

/-- 1D row addition. -/
def c86_rowAdd : List Int → List Int → List Int
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: c86_rowAdd xs ys

/-- 1D row subtraction. -/
def c86_rowSub : List Int → List Int → List Int
  | [], [] => []
  | [], y :: ys => (-y) :: c86_rowSub [] ys
  | x :: xs, [] => x :: xs
  | x :: xs, y :: ys => (x - y) :: c86_rowSub xs ys

/-- 1D row scalar multiplication. -/
def c86_rowScale (c : Int) : List Int → List Int
  | [] => []
  | x :: xs => (c * x) :: c86_rowScale c xs

/-- 1D row convolution (`Y`-polynomial multiplication). -/
def c86_rowMul : List Int → List Int → List Int
  | [], _ => []
  | x :: xs, B => c86_rowAdd (c86_rowScale x B) (0 :: c86_rowMul xs B)

/-- 2D bivariate addition in `ℤ[X, Y]`. -/
def c86_bivAdd : List (List Int) → List (List Int) → List (List Int)
  | [], Q => Q
  | P, [] => P
  | r1 :: P, r2 :: Q => (c86_rowAdd r1 r2) :: c86_bivAdd P Q

/-- 2D bivariate subtraction in `ℤ[X, Y]`. -/
def c86_bivSub : List (List Int) → List (List Int) → List (List Int)
  | [], [] => []
  | [], r2 :: Q => (c86_rowScale (-1) r2) :: c86_bivSub [] Q
  | r1 :: P, [] => r1 :: P
  | r1 :: P, r2 :: Q => (c86_rowSub r1 r2) :: c86_bivSub P Q

/-- Multiply every row of `Q` by a `Y`-row `r`. -/
def c86_bivScaleRow (r : List Int) : List (List Int) → List (List Int)
  | [] => []
  | q :: qs => (c86_rowMul r q) :: c86_bivScaleRow r qs

/-- 2D bivariate multiplication in `ℤ[X, Y]`. -/
def c86_bivMul : List (List Int) → List (List Int) → List (List Int)
  | [], _ => []
  | r :: P, Q => c86_bivAdd (c86_bivScaleRow r Q) ([] :: c86_bivMul P Q)

/-- 1D row evaluation at `y`. -/
def c86_rowEval : List Int → Int → Int
  | [], _ => 0
  | c :: cs, y => c + y * c86_rowEval cs y

/-- 2D bivariate evaluation at `(x, y)`. -/
def c86_bivEval : List (List Int) → Int → Int → Int
  | [], _, _ => 0
  | r :: P, x, y => (c86_rowEval r y) + x * c86_bivEval P x y

/-- Mixed Hasse partial on a single `Y`-row starting at index `j` (`j ≥ v`). -/
def c86_rowHasseAux (cX : Int) (v : Nat) : Nat → List Int → List Int
  | _, [] => []
  | j, c :: cs =>
    if j < v then c86_rowHasseAux cX v (j + 1) cs
    else (c * cX * (c86_binom j v)) :: c86_rowHasseAux cX v (j + 1) cs

/-- Mixed Hasse–Schmidt operator `D^{(u, v)} P` starting at `X`-index `i`. -/
def c86_bivHasseAux (u v : Nat) : Nat → List (List Int) → List (List Int)
  | _, [] => []
  | i, r :: P =>
    if i < u then c86_bivHasseAux u v (i + 1) P
    else (c86_rowHasseAux (c86_binom i u) v 0 r) :: c86_bivHasseAux u v (i + 1) P

/-- Mixed Hasse–Schmidt operator `D^{(u, v)} P` in `ℤ[X, Y]`. -/
def c86_bivHasse (P : List (List Int)) (u v : Nat) : List (List Int) :=
  c86_bivHasseAux u v 0 P

/-- Roth's `2 × 2` Wronskian `W_2(P) = P * D^{(1,1)} P - D^{(1,0)} P * D^{(0,1)} P`. -/
def c86_rothW2 (P : List (List Int)) : List (List Int) :=
  c86_bivSub
    (c86_bivMul P (c86_bivHasse P 1 1))
    (c86_bivMul (c86_bivHasse P 1 0) (c86_bivHasse P 0 1))

/-- Check whether every coefficient of a `Y`-row is `0`. -/
def c86_rowIsZero : List Int → Bool
  | [] => true
  | c :: cs => (c86_intEq c 0) && (c86_rowIsZero cs)

/-- Check whether `P ∈ ℤ[X, Y]` is identically zero. -/
def c86_bivIsZero : List (List Int) → Bool
  | [] => true
  | r :: P => (c86_rowIsZero r) && (c86_bivIsZero P)

/-- Structural 1D row equality modulo trailing zeros (`[]` axioms). -/
def c86_rowEq : List Int → List Int → Bool
  | [], ys => c86_rowIsZero ys
  | a :: as, [] => (c86_intEq a 0) && (c86_rowIsZero as)
  | a :: as, b :: bs => (c86_intEq a b) && (c86_rowEq as bs)

/-- Structural 2D bivariate equality modulo trailing zero rows/columns (`[]` axioms). -/
def c86_bivEq : List (List Int) → List (List Int) → Bool
  | [], Q => c86_bivIsZero Q
  | r :: P, [] => (c86_rowIsZero r) && (c86_bivIsZero P)
  | r1 :: P, r2 :: Q => (c86_rowEq r1 r2) && (c86_bivEq P Q)

/-- Verify cleared weighted index `idx(Q; (0,0); (r1, r2)) ≥ targetNum / (r1 * r2)`:
every non-zero coefficient `(i, j)` of `Q` satisfies `i * r2 + j * r1 ≥ targetNum`. -/
def c86_rowIdxGe (i r1 r2 targetNum : Nat) : Nat → List Int → Bool
  | _, [] => true
  | j, c :: cs =>
    (if c86_intEq c 0 then true else Nat.ble targetNum (i * r2 + j * r1)) &&
      c86_rowIdxGe i r1 r2 targetNum (j + 1) cs

/-- Loop over `X`-rows checking weighted index lower bound `targetNum / (r1 * r2)`. -/
def c86_bivIdxGeAux (r1 r2 targetNum : Nat) : Nat → List (List Int) → Bool
  | _, [] => true
  | i, r :: Q =>
    (c86_rowIdxGe i r1 r2 targetNum 0 r) && (c86_bivIdxGeAux r1 r2 targetNum (i + 1) Q)

/-- Irreducible `X^2 + Y^2 - 3`. -/
def c86_P1 : List (List Int) := [[-3, 0, 1], [0], [1]]

/-- Irreducible `X^3 - 2 Y^3 + X Y`. -/
def c86_P2 : List (List Int) := [[0, 0, 0, -2], [0, 1], [0], [1]]

/-- Irreducible `X^2 Y + X Y^2 - 2`. -/
def c86_P3 : List (List Int) := [[-2], [0, 0, 1], [0, 1]]

/-- Proposition certified in isolated subprocess `Chunk86`. -/
abbrev Chunk86Stmt : Prop :=
  c86_bivIsZero (c86_rothW2 c86_P1) = false ∧
  c86_bivIsZero (c86_rothW2 c86_P2) = false ∧
  c86_bivIsZero (c86_rothW2 c86_P3) = false

/-- Zero-axiom (`[]`) kernel-reduced certificate for `Chunk86Stmt`. -/
theorem chunk86_cert : Chunk86Stmt :=
  ⟨rfl, rfl, rfl⟩

end DiophantineParanoid.Chunks
