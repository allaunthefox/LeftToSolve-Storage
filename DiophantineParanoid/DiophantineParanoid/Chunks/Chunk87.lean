/-!
# Hot-Loaded Isolated Certificate Module `Chunk87`

Process-isolated kernel certificate row `87` (`0` axioms):
Sprint 23 Negative Control: rank-1 tensor product `(X^2 - 2)(Y^3 - 2)` collapses `W_2 ≡ 0`, whereas rank-2 `1 + X^2 Y^3` has `W_2 = 6 X Y^2 ≠ 0`.
-/

namespace DiophantineParanoid.Chunks

/-- Pure zero-axiom (`[]`) integer equality test via `Int.decEq`. -/
def c87_intEq (a b : Int) : Bool :=
  decide (a = b)

/-- Pure zero-axiom (`[]`) strict integer positivity test (`z > 0`) via disjoint constructors. -/
def c87_intPos (z : Int) : Bool :=
  match z with
  | Int.ofNat 0 => false
  | Int.ofNat (_ + 1) => true
  | Int.negSucc _ => false

/-- Pure zero-axiom (`[]`) integer non-zero test (`z ≠ 0`) via disjoint constructors. -/
def c87_intNonZero (z : Int) : Bool :=
  match z with
  | Int.ofNat 0 => false
  | Int.ofNat (_ + 1) => true
  | Int.negSucc _ => true

/-- Binomial coefficient `C(n, k)` as `Int`. -/
def c87_binom : Nat → Nat → Int
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => c87_binom n k + c87_binom n (k + 1)

/-- 1D row addition. -/
def c87_rowAdd : List Int → List Int → List Int
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: c87_rowAdd xs ys

/-- 1D row subtraction. -/
def c87_rowSub : List Int → List Int → List Int
  | [], [] => []
  | [], y :: ys => (-y) :: c87_rowSub [] ys
  | x :: xs, [] => x :: xs
  | x :: xs, y :: ys => (x - y) :: c87_rowSub xs ys

/-- 1D row scalar multiplication. -/
def c87_rowScale (c : Int) : List Int → List Int
  | [] => []
  | x :: xs => (c * x) :: c87_rowScale c xs

/-- 1D row convolution (`Y`-polynomial multiplication). -/
def c87_rowMul : List Int → List Int → List Int
  | [], _ => []
  | x :: xs, B => c87_rowAdd (c87_rowScale x B) (0 :: c87_rowMul xs B)

/-- 2D bivariate addition in `ℤ[X, Y]`. -/
def c87_bivAdd : List (List Int) → List (List Int) → List (List Int)
  | [], Q => Q
  | P, [] => P
  | r1 :: P, r2 :: Q => (c87_rowAdd r1 r2) :: c87_bivAdd P Q

/-- 2D bivariate subtraction in `ℤ[X, Y]`. -/
def c87_bivSub : List (List Int) → List (List Int) → List (List Int)
  | [], [] => []
  | [], r2 :: Q => (c87_rowScale (-1) r2) :: c87_bivSub [] Q
  | r1 :: P, [] => r1 :: P
  | r1 :: P, r2 :: Q => (c87_rowSub r1 r2) :: c87_bivSub P Q

/-- Multiply every row of `Q` by a `Y`-row `r`. -/
def c87_bivScaleRow (r : List Int) : List (List Int) → List (List Int)
  | [] => []
  | q :: qs => (c87_rowMul r q) :: c87_bivScaleRow r qs

/-- 2D bivariate multiplication in `ℤ[X, Y]`. -/
def c87_bivMul : List (List Int) → List (List Int) → List (List Int)
  | [], _ => []
  | r :: P, Q => c87_bivAdd (c87_bivScaleRow r Q) ([] :: c87_bivMul P Q)

/-- 1D row evaluation at `y`. -/
def c87_rowEval : List Int → Int → Int
  | [], _ => 0
  | c :: cs, y => c + y * c87_rowEval cs y

/-- 2D bivariate evaluation at `(x, y)`. -/
def c87_bivEval : List (List Int) → Int → Int → Int
  | [], _, _ => 0
  | r :: P, x, y => (c87_rowEval r y) + x * c87_bivEval P x y

/-- Mixed Hasse partial on a single `Y`-row starting at index `j` (`j ≥ v`). -/
def c87_rowHasseAux (cX : Int) (v : Nat) : Nat → List Int → List Int
  | _, [] => []
  | j, c :: cs =>
    if j < v then c87_rowHasseAux cX v (j + 1) cs
    else (c * cX * (c87_binom j v)) :: c87_rowHasseAux cX v (j + 1) cs

/-- Mixed Hasse–Schmidt operator `D^{(u, v)} P` starting at `X`-index `i`. -/
def c87_bivHasseAux (u v : Nat) : Nat → List (List Int) → List (List Int)
  | _, [] => []
  | i, r :: P =>
    if i < u then c87_bivHasseAux u v (i + 1) P
    else (c87_rowHasseAux (c87_binom i u) v 0 r) :: c87_bivHasseAux u v (i + 1) P

/-- Mixed Hasse–Schmidt operator `D^{(u, v)} P` in `ℤ[X, Y]`. -/
def c87_bivHasse (P : List (List Int)) (u v : Nat) : List (List Int) :=
  c87_bivHasseAux u v 0 P

/-- Roth's `2 × 2` Wronskian `W_2(P) = P * D^{(1,1)} P - D^{(1,0)} P * D^{(0,1)} P`. -/
def c87_rothW2 (P : List (List Int)) : List (List Int) :=
  c87_bivSub
    (c87_bivMul P (c87_bivHasse P 1 1))
    (c87_bivMul (c87_bivHasse P 1 0) (c87_bivHasse P 0 1))

/-- Check whether every coefficient of a `Y`-row is `0`. -/
def c87_rowIsZero : List Int → Bool
  | [] => true
  | c :: cs => (c87_intEq c 0) && (c87_rowIsZero cs)

/-- Check whether `P ∈ ℤ[X, Y]` is identically zero. -/
def c87_bivIsZero : List (List Int) → Bool
  | [] => true
  | r :: P => (c87_rowIsZero r) && (c87_bivIsZero P)

/-- Structural 1D row equality modulo trailing zeros (`[]` axioms). -/
def c87_rowEq : List Int → List Int → Bool
  | [], ys => c87_rowIsZero ys
  | a :: as, [] => (c87_intEq a 0) && (c87_rowIsZero as)
  | a :: as, b :: bs => (c87_intEq a b) && (c87_rowEq as bs)

/-- Structural 2D bivariate equality modulo trailing zero rows/columns (`[]` axioms). -/
def c87_bivEq : List (List Int) → List (List Int) → Bool
  | [], Q => c87_bivIsZero Q
  | r :: P, [] => (c87_rowIsZero r) && (c87_bivIsZero P)
  | r1 :: P, r2 :: Q => (c87_rowEq r1 r2) && (c87_bivEq P Q)

/-- Verify cleared weighted index `idx(Q; (0,0); (r1, r2)) ≥ targetNum / (r1 * r2)`:
every non-zero coefficient `(i, j)` of `Q` satisfies `i * r2 + j * r1 ≥ targetNum`. -/
def c87_rowIdxGe (i r1 r2 targetNum : Nat) : Nat → List Int → Bool
  | _, [] => true
  | j, c :: cs =>
    (if c87_intEq c 0 then true else Nat.ble targetNum (i * r2 + j * r1)) &&
      c87_rowIdxGe i r1 r2 targetNum (j + 1) cs

/-- Loop over `X`-rows checking weighted index lower bound `targetNum / (r1 * r2)`. -/
def c87_bivIdxGeAux (r1 r2 targetNum : Nat) : Nat → List (List Int) → Bool
  | _, [] => true
  | i, r :: Q =>
    (c87_rowIdxGe i r1 r2 targetNum 0 r) && (c87_bivIdxGeAux r1 r2 targetNum (i + 1) Q)

/-- Rank-1 tensor product `P_tensor(X, Y) = (X^2 - 2)(Y^3 - 2)`. -/
def c87_Ptensor : List (List Int) :=
  c87_bivMul [[-2], [0], [1]] [[-2, 0, 0, 1]]

/-- Rank-2 sum `P_rank2(X, Y) = 1 + X^2 Y^3` (`W_2 = 6 X Y^2 ≠ 0`). -/
def c87_Prank2 : List (List Int) :=
  [[1], [], [0, 0, 0, 1]]

/-- Proposition certified in isolated subprocess `Chunk87`. -/
abbrev Chunk87Stmt : Prop :=
  c87_bivIsZero (c87_rothW2 c87_Ptensor) = true ∧
  c87_bivEq (c87_rothW2 c87_Prank2) [[], [0, 0, 6]] = true

/-- Zero-axiom (`[]`) kernel-reduced certificate for `Chunk87Stmt`. -/
theorem chunk87_cert : Chunk87Stmt :=
  ⟨rfl, rfl⟩

end DiophantineParanoid.Chunks
