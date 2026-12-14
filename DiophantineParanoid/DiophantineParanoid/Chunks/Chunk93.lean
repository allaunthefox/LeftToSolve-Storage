/-!
# Hot-Loaded Isolated Certificate Module `Chunk93`

Process-isolated kernel certificate row `93` (`0` axioms):
Sprint 23 Roth rank-2 Cauchy–Wronskian factorization `W_2(f_1(X)g_1(Y) + f_2(X)g_2(Y)) = W_X(f_1, f_2) · W_Y(g_1, g_2)`.
-/

namespace DiophantineParanoid.Chunks

/-- Pure zero-axiom (`[]`) integer equality test via `Int.decEq`. -/
def c93_intEq (a b : Int) : Bool :=
  decide (a = b)

/-- Pure zero-axiom (`[]`) strict integer positivity test (`z > 0`) via disjoint constructors. -/
def c93_intPos (z : Int) : Bool :=
  match z with
  | Int.ofNat 0 => false
  | Int.ofNat (_ + 1) => true
  | Int.negSucc _ => false

/-- Pure zero-axiom (`[]`) integer non-zero test (`z ≠ 0`) via disjoint constructors. -/
def c93_intNonZero (z : Int) : Bool :=
  match z with
  | Int.ofNat 0 => false
  | Int.ofNat (_ + 1) => true
  | Int.negSucc _ => true

/-- Binomial coefficient `C(n, k)` as `Int`. -/
def c93_binom : Nat → Nat → Int
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => c93_binom n k + c93_binom n (k + 1)

/-- 1D row addition. -/
def c93_rowAdd : List Int → List Int → List Int
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: c93_rowAdd xs ys

/-- 1D row subtraction. -/
def c93_rowSub : List Int → List Int → List Int
  | [], [] => []
  | [], y :: ys => (-y) :: c93_rowSub [] ys
  | x :: xs, [] => x :: xs
  | x :: xs, y :: ys => (x - y) :: c93_rowSub xs ys

/-- 1D row scalar multiplication. -/
def c93_rowScale (c : Int) : List Int → List Int
  | [] => []
  | x :: xs => (c * x) :: c93_rowScale c xs

/-- 1D row convolution (`Y`-polynomial multiplication). -/
def c93_rowMul : List Int → List Int → List Int
  | [], _ => []
  | x :: xs, B => c93_rowAdd (c93_rowScale x B) (0 :: c93_rowMul xs B)

/-- 2D bivariate addition in `ℤ[X, Y]`. -/
def c93_bivAdd : List (List Int) → List (List Int) → List (List Int)
  | [], Q => Q
  | P, [] => P
  | r1 :: P, r2 :: Q => (c93_rowAdd r1 r2) :: c93_bivAdd P Q

/-- 2D bivariate subtraction in `ℤ[X, Y]`. -/
def c93_bivSub : List (List Int) → List (List Int) → List (List Int)
  | [], [] => []
  | [], r2 :: Q => (c93_rowScale (-1) r2) :: c93_bivSub [] Q
  | r1 :: P, [] => r1 :: P
  | r1 :: P, r2 :: Q => (c93_rowSub r1 r2) :: c93_bivSub P Q

/-- Multiply every row of `Q` by a `Y`-row `r`. -/
def c93_bivScaleRow (r : List Int) : List (List Int) → List (List Int)
  | [] => []
  | q :: qs => (c93_rowMul r q) :: c93_bivScaleRow r qs

/-- 2D bivariate multiplication in `ℤ[X, Y]`. -/
def c93_bivMul : List (List Int) → List (List Int) → List (List Int)
  | [], _ => []
  | r :: P, Q => c93_bivAdd (c93_bivScaleRow r Q) ([] :: c93_bivMul P Q)

/-- 1D row evaluation at `y`. -/
def c93_rowEval : List Int → Int → Int
  | [], _ => 0
  | c :: cs, y => c + y * c93_rowEval cs y

/-- 2D bivariate evaluation at `(x, y)`. -/
def c93_bivEval : List (List Int) → Int → Int → Int
  | [], _, _ => 0
  | r :: P, x, y => (c93_rowEval r y) + x * c93_bivEval P x y

/-- Mixed Hasse partial on a single `Y`-row starting at index `j` (`j ≥ v`). -/
def c93_rowHasseAux (cX : Int) (v : Nat) : Nat → List Int → List Int
  | _, [] => []
  | j, c :: cs =>
    if j < v then c93_rowHasseAux cX v (j + 1) cs
    else (c * cX * (c93_binom j v)) :: c93_rowHasseAux cX v (j + 1) cs

/-- Mixed Hasse–Schmidt operator `D^{(u, v)} P` starting at `X`-index `i`. -/
def c93_bivHasseAux (u v : Nat) : Nat → List (List Int) → List (List Int)
  | _, [] => []
  | i, r :: P =>
    if i < u then c93_bivHasseAux u v (i + 1) P
    else (c93_rowHasseAux (c93_binom i u) v 0 r) :: c93_bivHasseAux u v (i + 1) P

/-- Mixed Hasse–Schmidt operator `D^{(u, v)} P` in `ℤ[X, Y]`. -/
def c93_bivHasse (P : List (List Int)) (u v : Nat) : List (List Int) :=
  c93_bivHasseAux u v 0 P

/-- Roth's `2 × 2` Wronskian `W_2(P) = P * D^{(1,1)} P - D^{(1,0)} P * D^{(0,1)} P`. -/
def c93_rothW2 (P : List (List Int)) : List (List Int) :=
  c93_bivSub
    (c93_bivMul P (c93_bivHasse P 1 1))
    (c93_bivMul (c93_bivHasse P 1 0) (c93_bivHasse P 0 1))

/-- Check whether every coefficient of a `Y`-row is `0`. -/
def c93_rowIsZero : List Int → Bool
  | [] => true
  | c :: cs => (c93_intEq c 0) && (c93_rowIsZero cs)

/-- Check whether `P ∈ ℤ[X, Y]` is identically zero. -/
def c93_bivIsZero : List (List Int) → Bool
  | [] => true
  | r :: P => (c93_rowIsZero r) && (c93_bivIsZero P)

/-- Structural 1D row equality modulo trailing zeros (`[]` axioms). -/
def c93_rowEq : List Int → List Int → Bool
  | [], ys => c93_rowIsZero ys
  | a :: as, [] => (c93_intEq a 0) && (c93_rowIsZero as)
  | a :: as, b :: bs => (c93_intEq a b) && (c93_rowEq as bs)

/-- Structural 2D bivariate equality modulo trailing zero rows/columns (`[]` axioms). -/
def c93_bivEq : List (List Int) → List (List Int) → Bool
  | [], Q => c93_bivIsZero Q
  | r :: P, [] => (c93_rowIsZero r) && (c93_bivIsZero P)
  | r1 :: P, r2 :: Q => (c93_rowEq r1 r2) && (c93_bivEq P Q)

/-- Verify cleared weighted index `idx(Q; (0,0); (r1, r2)) ≥ targetNum / (r1 * r2)`:
every non-zero coefficient `(i, j)` of `Q` satisfies `i * r2 + j * r1 ≥ targetNum`. -/
def c93_rowIdxGe (i r1 r2 targetNum : Nat) : Nat → List Int → Bool
  | _, [] => true
  | j, c :: cs =>
    (if c93_intEq c 0 then true else Nat.ble targetNum (i * r2 + j * r1)) &&
      c93_rowIdxGe i r1 r2 targetNum (j + 1) cs

/-- Loop over `X`-rows checking weighted index lower bound `targetNum / (r1 * r2)`. -/
def c93_bivIdxGeAux (r1 r2 targetNum : Nat) : Nat → List (List Int) → Bool
  | _, [] => true
  | i, r :: Q =>
    (c93_rowIdxGe i r1 r2 targetNum 0 r) && (c93_bivIdxGeAux r1 r2 targetNum (i + 1) Q)

/-- `f_1(X) = X - 1`, `f_2(X) = X^2 + 2` as `X`-only bivariate polynomials. -/
def c93_f1 : List (List Int) := [[-1], [1]]

/-- `f_2(X) = X^2 + 2`. -/
def c93_f2 : List (List Int) := [[2], [0], [1]]

/-- `g_1(Y) = Y + 1`, `g_2(Y) = Y^2 - 3` as `Y`-only bivariate polynomials. -/
def c93_g1 : List (List Int) := [[1, 1]]

/-- `g_2(Y) = Y^2 - 3`. -/
def c93_g2 : List (List Int) := [[-3, 0, 1]]

/-- Rank-2 sum `P(X, Y) = f_1(X) g_1(Y) + f_2(X) g_2(Y)`. -/
def c93_P : List (List Int) :=
  c93_bivAdd (c93_bivMul c93_f1 c93_g1) (c93_bivMul c93_f2 c93_g2)

/-- 1D `X`-Wronskian `f_1 f_2' - f_1' f_2`. -/
def c93_WX : List (List Int) :=
  c93_bivSub (c93_bivMul c93_f1 (c93_bivHasse c93_f2 1 0)) (c93_bivMul (c93_bivHasse c93_f1 1 0) c93_f2)

/-- 1D `Y`-Wronskian `g_1 g_2' - g_1' g_2`. -/
def c93_WY : List (List Int) :=
  c93_bivSub (c93_bivMul c93_g1 (c93_bivHasse c93_g2 0 1)) (c93_bivMul (c93_bivHasse c93_g1 0 1) c93_g2)

/-- Proposition certified in isolated subprocess `Chunk93`. -/
abbrev Chunk93Stmt : Prop :=
  c93_bivEq (c93_rothW2 c93_P) (c93_bivMul c93_WX c93_WY) = true ∧
  c93_bivIsZero (c93_rothW2 c93_P) = false

/-- Zero-axiom (`[]`) kernel-reduced certificate for `Chunk93Stmt`. -/
theorem chunk93_cert : Chunk93Stmt :=
  ⟨rfl, rfl⟩

end DiophantineParanoid.Chunks
