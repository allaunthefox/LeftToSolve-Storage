/-!
# Hot-Loaded Isolated Certificate Module `Chunk92`

Process-isolated kernel certificate row `92` (`0` axioms):
Sprint 23 Siegel–Roth high-index auxiliary integer polynomial vanishing to order `3` at `(1, 1)` with non-zero Wronskian.
-/

namespace DiophantineParanoid.Chunks

/-- Pure zero-axiom (`[]`) integer equality test via `Int.decEq`. -/
def c92_intEq (a b : Int) : Bool :=
  decide (a = b)

/-- Pure zero-axiom (`[]`) strict integer positivity test (`z > 0`) via disjoint constructors. -/
def c92_intPos (z : Int) : Bool :=
  match z with
  | Int.ofNat 0 => false
  | Int.ofNat (_ + 1) => true
  | Int.negSucc _ => false

/-- Pure zero-axiom (`[]`) integer non-zero test (`z ≠ 0`) via disjoint constructors. -/
def c92_intNonZero (z : Int) : Bool :=
  match z with
  | Int.ofNat 0 => false
  | Int.ofNat (_ + 1) => true
  | Int.negSucc _ => true

/-- Binomial coefficient `C(n, k)` as `Int`. -/
def c92_binom : Nat → Nat → Int
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => c92_binom n k + c92_binom n (k + 1)

/-- 1D row addition. -/
def c92_rowAdd : List Int → List Int → List Int
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: c92_rowAdd xs ys

/-- 1D row subtraction. -/
def c92_rowSub : List Int → List Int → List Int
  | [], [] => []
  | [], y :: ys => (-y) :: c92_rowSub [] ys
  | x :: xs, [] => x :: xs
  | x :: xs, y :: ys => (x - y) :: c92_rowSub xs ys

/-- 1D row scalar multiplication. -/
def c92_rowScale (c : Int) : List Int → List Int
  | [] => []
  | x :: xs => (c * x) :: c92_rowScale c xs

/-- 1D row convolution (`Y`-polynomial multiplication). -/
def c92_rowMul : List Int → List Int → List Int
  | [], _ => []
  | x :: xs, B => c92_rowAdd (c92_rowScale x B) (0 :: c92_rowMul xs B)

/-- 2D bivariate addition in `ℤ[X, Y]`. -/
def c92_bivAdd : List (List Int) → List (List Int) → List (List Int)
  | [], Q => Q
  | P, [] => P
  | r1 :: P, r2 :: Q => (c92_rowAdd r1 r2) :: c92_bivAdd P Q

/-- 2D bivariate subtraction in `ℤ[X, Y]`. -/
def c92_bivSub : List (List Int) → List (List Int) → List (List Int)
  | [], [] => []
  | [], r2 :: Q => (c92_rowScale (-1) r2) :: c92_bivSub [] Q
  | r1 :: P, [] => r1 :: P
  | r1 :: P, r2 :: Q => (c92_rowSub r1 r2) :: c92_bivSub P Q

/-- Multiply every row of `Q` by a `Y`-row `r`. -/
def c92_bivScaleRow (r : List Int) : List (List Int) → List (List Int)
  | [] => []
  | q :: qs => (c92_rowMul r q) :: c92_bivScaleRow r qs

/-- 2D bivariate multiplication in `ℤ[X, Y]`. -/
def c92_bivMul : List (List Int) → List (List Int) → List (List Int)
  | [], _ => []
  | r :: P, Q => c92_bivAdd (c92_bivScaleRow r Q) ([] :: c92_bivMul P Q)

/-- 1D row evaluation at `y`. -/
def c92_rowEval : List Int → Int → Int
  | [], _ => 0
  | c :: cs, y => c + y * c92_rowEval cs y

/-- 2D bivariate evaluation at `(x, y)`. -/
def c92_bivEval : List (List Int) → Int → Int → Int
  | [], _, _ => 0
  | r :: P, x, y => (c92_rowEval r y) + x * c92_bivEval P x y

/-- Mixed Hasse partial on a single `Y`-row starting at index `j` (`j ≥ v`). -/
def c92_rowHasseAux (cX : Int) (v : Nat) : Nat → List Int → List Int
  | _, [] => []
  | j, c :: cs =>
    if j < v then c92_rowHasseAux cX v (j + 1) cs
    else (c * cX * (c92_binom j v)) :: c92_rowHasseAux cX v (j + 1) cs

/-- Mixed Hasse–Schmidt operator `D^{(u, v)} P` starting at `X`-index `i`. -/
def c92_bivHasseAux (u v : Nat) : Nat → List (List Int) → List (List Int)
  | _, [] => []
  | i, r :: P =>
    if i < u then c92_bivHasseAux u v (i + 1) P
    else (c92_rowHasseAux (c92_binom i u) v 0 r) :: c92_bivHasseAux u v (i + 1) P

/-- Mixed Hasse–Schmidt operator `D^{(u, v)} P` in `ℤ[X, Y]`. -/
def c92_bivHasse (P : List (List Int)) (u v : Nat) : List (List Int) :=
  c92_bivHasseAux u v 0 P

/-- Roth's `2 × 2` Wronskian `W_2(P) = P * D^{(1,1)} P - D^{(1,0)} P * D^{(0,1)} P`. -/
def c92_rothW2 (P : List (List Int)) : List (List Int) :=
  c92_bivSub
    (c92_bivMul P (c92_bivHasse P 1 1))
    (c92_bivMul (c92_bivHasse P 1 0) (c92_bivHasse P 0 1))

/-- Check whether every coefficient of a `Y`-row is `0`. -/
def c92_rowIsZero : List Int → Bool
  | [] => true
  | c :: cs => (c92_intEq c 0) && (c92_rowIsZero cs)

/-- Check whether `P ∈ ℤ[X, Y]` is identically zero. -/
def c92_bivIsZero : List (List Int) → Bool
  | [] => true
  | r :: P => (c92_rowIsZero r) && (c92_bivIsZero P)

/-- Structural 1D row equality modulo trailing zeros (`[]` axioms). -/
def c92_rowEq : List Int → List Int → Bool
  | [], ys => c92_rowIsZero ys
  | a :: as, [] => (c92_intEq a 0) && (c92_rowIsZero as)
  | a :: as, b :: bs => (c92_intEq a b) && (c92_rowEq as bs)

/-- Structural 2D bivariate equality modulo trailing zero rows/columns (`[]` axioms). -/
def c92_bivEq : List (List Int) → List (List Int) → Bool
  | [], Q => c92_bivIsZero Q
  | r :: P, [] => (c92_rowIsZero r) && (c92_bivIsZero P)
  | r1 :: P, r2 :: Q => (c92_rowEq r1 r2) && (c92_bivEq P Q)

/-- Verify cleared weighted index `idx(Q; (0,0); (r1, r2)) ≥ targetNum / (r1 * r2)`:
every non-zero coefficient `(i, j)` of `Q` satisfies `i * r2 + j * r1 ≥ targetNum`. -/
def c92_rowIdxGe (i r1 r2 targetNum : Nat) : Nat → List Int → Bool
  | _, [] => true
  | j, c :: cs =>
    (if c92_intEq c 0 then true else Nat.ble targetNum (i * r2 + j * r1)) &&
      c92_rowIdxGe i r1 r2 targetNum (j + 1) cs

/-- Loop over `X`-rows checking weighted index lower bound `targetNum / (r1 * r2)`. -/
def c92_bivIdxGeAux (r1 r2 targetNum : Nat) : Nat → List (List Int) → Bool
  | _, [] => true
  | i, r :: Q =>
    (c92_rowIdxGe i r1 r2 targetNum 0 r) && (c92_bivIdxGeAux r1 r2 targetNum (i + 1) Q)

/-- Auxiliary integer polynomial `P(X, Y)` built around `(1, 1)` of order `3`:
`(X - 1)^2 (Y - 1) + (X - 1)(Y - 1)^2 + (X - 1)^3 (Y - 1)^2`. -/
def c92_P : List (List Int) :=
  let xm1 : List (List Int) := [[-1], [1]]
  let ym1 : List (List Int) := [[-1, 1]]
  let xm1_2 := c92_bivMul xm1 xm1
  let xm1_3 := c92_bivMul xm1_2 xm1
  let ym1_2 := c92_bivMul ym1 ym1
  c92_bivAdd (c92_bivAdd (c92_bivMul xm1_2 ym1) (c92_bivMul xm1 ym1_2)) (c92_bivMul xm1_3 ym1_2)

/-- Verify all mixed Hasse jets `D^{(u, v)} P(1, 1) = 0` for `u + v < 3`. -/
def c92_jetsVanishOrder3 : Bool :=
  c92_intEq (c92_bivEval (c92_bivHasse c92_P 0 0) 1 1) 0 &&
  c92_intEq (c92_bivEval (c92_bivHasse c92_P 1 0) 1 1) 0 &&
  c92_intEq (c92_bivEval (c92_bivHasse c92_P 0 1) 1 1) 0 &&
  c92_intEq (c92_bivEval (c92_bivHasse c92_P 2 0) 1 1) 0 &&
  c92_intEq (c92_bivEval (c92_bivHasse c92_P 1 1) 1 1) 0 &&
  c92_intEq (c92_bivEval (c92_bivHasse c92_P 0 2) 1 1) 0

/-- Proposition certified in isolated subprocess `Chunk92`. -/
abbrev Chunk92Stmt : Prop :=
  c92_jetsVanishOrder3 = true ∧
  c92_bivIsZero (c92_rothW2 c92_P) = false ∧
  c92_intNonZero (c92_bivEval (c92_rothW2 c92_P) 3 2) = true

/-- Zero-axiom (`[]`) kernel-reduced certificate for `Chunk92Stmt`. -/
theorem chunk92_cert : Chunk92Stmt :=
  ⟨rfl, rfl, rfl⟩

end DiophantineParanoid.Chunks
