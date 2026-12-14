/-!
# Hot-Loaded Isolated Certificate Module `Chunk90`

Process-isolated kernel certificate row `90` (`0` axioms):
Sprint 23 Roth Wronskian weighted index inheritance `(r_1=5, r_2=3)`: `idx(P) ≥ 17/15 ⟹ idx(W_2(P)) ≥ 26/15` & `W_2(P) ≠ 0`.
-/

namespace DiophantineParanoid.Chunks

/-- Pure zero-axiom (`[]`) integer equality test via `Int.decEq`. -/
def c90_intEq (a b : Int) : Bool :=
  decide (a = b)

/-- Pure zero-axiom (`[]`) strict integer positivity test (`z > 0`) via disjoint constructors. -/
def c90_intPos (z : Int) : Bool :=
  match z with
  | Int.ofNat 0 => false
  | Int.ofNat (_ + 1) => true
  | Int.negSucc _ => false

/-- Pure zero-axiom (`[]`) integer non-zero test (`z ≠ 0`) via disjoint constructors. -/
def c90_intNonZero (z : Int) : Bool :=
  match z with
  | Int.ofNat 0 => false
  | Int.ofNat (_ + 1) => true
  | Int.negSucc _ => true

/-- Binomial coefficient `C(n, k)` as `Int`. -/
def c90_binom : Nat → Nat → Int
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => c90_binom n k + c90_binom n (k + 1)

/-- 1D row addition. -/
def c90_rowAdd : List Int → List Int → List Int
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: c90_rowAdd xs ys

/-- 1D row subtraction. -/
def c90_rowSub : List Int → List Int → List Int
  | [], [] => []
  | [], y :: ys => (-y) :: c90_rowSub [] ys
  | x :: xs, [] => x :: xs
  | x :: xs, y :: ys => (x - y) :: c90_rowSub xs ys

/-- 1D row scalar multiplication. -/
def c90_rowScale (c : Int) : List Int → List Int
  | [] => []
  | x :: xs => (c * x) :: c90_rowScale c xs

/-- 1D row convolution (`Y`-polynomial multiplication). -/
def c90_rowMul : List Int → List Int → List Int
  | [], _ => []
  | x :: xs, B => c90_rowAdd (c90_rowScale x B) (0 :: c90_rowMul xs B)

/-- 2D bivariate addition in `ℤ[X, Y]`. -/
def c90_bivAdd : List (List Int) → List (List Int) → List (List Int)
  | [], Q => Q
  | P, [] => P
  | r1 :: P, r2 :: Q => (c90_rowAdd r1 r2) :: c90_bivAdd P Q

/-- 2D bivariate subtraction in `ℤ[X, Y]`. -/
def c90_bivSub : List (List Int) → List (List Int) → List (List Int)
  | [], [] => []
  | [], r2 :: Q => (c90_rowScale (-1) r2) :: c90_bivSub [] Q
  | r1 :: P, [] => r1 :: P
  | r1 :: P, r2 :: Q => (c90_rowSub r1 r2) :: c90_bivSub P Q

/-- Multiply every row of `Q` by a `Y`-row `r`. -/
def c90_bivScaleRow (r : List Int) : List (List Int) → List (List Int)
  | [] => []
  | q :: qs => (c90_rowMul r q) :: c90_bivScaleRow r qs

/-- 2D bivariate multiplication in `ℤ[X, Y]`. -/
def c90_bivMul : List (List Int) → List (List Int) → List (List Int)
  | [], _ => []
  | r :: P, Q => c90_bivAdd (c90_bivScaleRow r Q) ([] :: c90_bivMul P Q)

/-- 1D row evaluation at `y`. -/
def c90_rowEval : List Int → Int → Int
  | [], _ => 0
  | c :: cs, y => c + y * c90_rowEval cs y

/-- 2D bivariate evaluation at `(x, y)`. -/
def c90_bivEval : List (List Int) → Int → Int → Int
  | [], _, _ => 0
  | r :: P, x, y => (c90_rowEval r y) + x * c90_bivEval P x y

/-- Mixed Hasse partial on a single `Y`-row starting at index `j` (`j ≥ v`). -/
def c90_rowHasseAux (cX : Int) (v : Nat) : Nat → List Int → List Int
  | _, [] => []
  | j, c :: cs =>
    if j < v then c90_rowHasseAux cX v (j + 1) cs
    else (c * cX * (c90_binom j v)) :: c90_rowHasseAux cX v (j + 1) cs

/-- Mixed Hasse–Schmidt operator `D^{(u, v)} P` starting at `X`-index `i`. -/
def c90_bivHasseAux (u v : Nat) : Nat → List (List Int) → List (List Int)
  | _, [] => []
  | i, r :: P =>
    if i < u then c90_bivHasseAux u v (i + 1) P
    else (c90_rowHasseAux (c90_binom i u) v 0 r) :: c90_bivHasseAux u v (i + 1) P

/-- Mixed Hasse–Schmidt operator `D^{(u, v)} P` in `ℤ[X, Y]`. -/
def c90_bivHasse (P : List (List Int)) (u v : Nat) : List (List Int) :=
  c90_bivHasseAux u v 0 P

/-- Roth's `2 × 2` Wronskian `W_2(P) = P * D^{(1,1)} P - D^{(1,0)} P * D^{(0,1)} P`. -/
def c90_rothW2 (P : List (List Int)) : List (List Int) :=
  c90_bivSub
    (c90_bivMul P (c90_bivHasse P 1 1))
    (c90_bivMul (c90_bivHasse P 1 0) (c90_bivHasse P 0 1))

/-- Check whether every coefficient of a `Y`-row is `0`. -/
def c90_rowIsZero : List Int → Bool
  | [] => true
  | c :: cs => (c90_intEq c 0) && (c90_rowIsZero cs)

/-- Check whether `P ∈ ℤ[X, Y]` is identically zero. -/
def c90_bivIsZero : List (List Int) → Bool
  | [] => true
  | r :: P => (c90_rowIsZero r) && (c90_bivIsZero P)

/-- Structural 1D row equality modulo trailing zeros (`[]` axioms). -/
def c90_rowEq : List Int → List Int → Bool
  | [], ys => c90_rowIsZero ys
  | a :: as, [] => (c90_intEq a 0) && (c90_rowIsZero as)
  | a :: as, b :: bs => (c90_intEq a b) && (c90_rowEq as bs)

/-- Structural 2D bivariate equality modulo trailing zero rows/columns (`[]` axioms). -/
def c90_bivEq : List (List Int) → List (List Int) → Bool
  | [], Q => c90_bivIsZero Q
  | r :: P, [] => (c90_rowIsZero r) && (c90_bivIsZero P)
  | r1 :: P, r2 :: Q => (c90_rowEq r1 r2) && (c90_bivEq P Q)

/-- Verify cleared weighted index `idx(Q; (0,0); (r1, r2)) ≥ targetNum / (r1 * r2)`:
every non-zero coefficient `(i, j)` of `Q` satisfies `i * r2 + j * r1 ≥ targetNum`. -/
def c90_rowIdxGe (i r1 r2 targetNum : Nat) : Nat → List Int → Bool
  | _, [] => true
  | j, c :: cs =>
    (if c90_intEq c 0 then true else Nat.ble targetNum (i * r2 + j * r1)) &&
      c90_rowIdxGe i r1 r2 targetNum (j + 1) cs

/-- Loop over `X`-rows checking weighted index lower bound `targetNum / (r1 * r2)`. -/
def c90_bivIdxGeAux (r1 r2 targetNum : Nat) : Nat → List (List Int) → Bool
  | _, [] => true
  | i, r :: Q =>
    (c90_rowIdxGe i r1 r2 targetNum 0 r) && (c90_bivIdxGeAux r1 r2 targetNum (i + 1) Q)

/-- High-index bivariate polynomial `P ∈ ℤ[X, Y]` with cleared `(r_1=5, r_2=3)`-index `≥ 17/15`. -/
def c90_P : List (List Int) := [[], [], [0, 0, 0, 1], [0, 0, 1], [0, 1]]

/-- Roth `2 × 2` Wronskian `W_2(P)`. -/
def c90_W : List (List Int) := c90_rothW2 c90_P

/-- Proposition certified in isolated subprocess `Chunk90`. -/
abbrev Chunk90Stmt : Prop :=
  c90_bivIdxGeAux 5 3 17 0 c90_P = true ∧
  c90_bivIsZero c90_W = false ∧
  c90_bivIdxGeAux 5 3 26 0 c90_W = true

/-- Zero-axiom (`[]`) kernel-reduced certificate for `Chunk90Stmt`. -/
theorem chunk90_cert : Chunk90Stmt :=
  ⟨rfl, rfl, rfl⟩

end DiophantineParanoid.Chunks
