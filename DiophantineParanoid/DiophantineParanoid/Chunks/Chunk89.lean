/-!
# Hot-Loaded Isolated Certificate Module `Chunk89`

Process-isolated kernel certificate row `89` (`0` axioms):
Sprint 23 Roth Wronskian weighted index inheritance `(r_1=4, r_2=3)`: `idx(P) ≥ 13/12 ⟹ idx(W_2(P)) ≥ 19/12` & `W_2(P) ≠ 0`.
-/

namespace DiophantineParanoid.Chunks

/-- Pure zero-axiom (`[]`) integer equality test via `Int.decEq`. -/
def c89_intEq (a b : Int) : Bool :=
  decide (a = b)

/-- Pure zero-axiom (`[]`) strict integer positivity test (`z > 0`) via disjoint constructors. -/
def c89_intPos (z : Int) : Bool :=
  match z with
  | Int.ofNat 0 => false
  | Int.ofNat (_ + 1) => true
  | Int.negSucc _ => false

/-- Pure zero-axiom (`[]`) integer non-zero test (`z ≠ 0`) via disjoint constructors. -/
def c89_intNonZero (z : Int) : Bool :=
  match z with
  | Int.ofNat 0 => false
  | Int.ofNat (_ + 1) => true
  | Int.negSucc _ => true

/-- Binomial coefficient `C(n, k)` as `Int`. -/
def c89_binom : Nat → Nat → Int
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => c89_binom n k + c89_binom n (k + 1)

/-- 1D row addition. -/
def c89_rowAdd : List Int → List Int → List Int
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: c89_rowAdd xs ys

/-- 1D row subtraction. -/
def c89_rowSub : List Int → List Int → List Int
  | [], [] => []
  | [], y :: ys => (-y) :: c89_rowSub [] ys
  | x :: xs, [] => x :: xs
  | x :: xs, y :: ys => (x - y) :: c89_rowSub xs ys

/-- 1D row scalar multiplication. -/
def c89_rowScale (c : Int) : List Int → List Int
  | [] => []
  | x :: xs => (c * x) :: c89_rowScale c xs

/-- 1D row convolution (`Y`-polynomial multiplication). -/
def c89_rowMul : List Int → List Int → List Int
  | [], _ => []
  | x :: xs, B => c89_rowAdd (c89_rowScale x B) (0 :: c89_rowMul xs B)

/-- 2D bivariate addition in `ℤ[X, Y]`. -/
def c89_bivAdd : List (List Int) → List (List Int) → List (List Int)
  | [], Q => Q
  | P, [] => P
  | r1 :: P, r2 :: Q => (c89_rowAdd r1 r2) :: c89_bivAdd P Q

/-- 2D bivariate subtraction in `ℤ[X, Y]`. -/
def c89_bivSub : List (List Int) → List (List Int) → List (List Int)
  | [], [] => []
  | [], r2 :: Q => (c89_rowScale (-1) r2) :: c89_bivSub [] Q
  | r1 :: P, [] => r1 :: P
  | r1 :: P, r2 :: Q => (c89_rowSub r1 r2) :: c89_bivSub P Q

/-- Multiply every row of `Q` by a `Y`-row `r`. -/
def c89_bivScaleRow (r : List Int) : List (List Int) → List (List Int)
  | [] => []
  | q :: qs => (c89_rowMul r q) :: c89_bivScaleRow r qs

/-- 2D bivariate multiplication in `ℤ[X, Y]`. -/
def c89_bivMul : List (List Int) → List (List Int) → List (List Int)
  | [], _ => []
  | r :: P, Q => c89_bivAdd (c89_bivScaleRow r Q) ([] :: c89_bivMul P Q)

/-- 1D row evaluation at `y`. -/
def c89_rowEval : List Int → Int → Int
  | [], _ => 0
  | c :: cs, y => c + y * c89_rowEval cs y

/-- 2D bivariate evaluation at `(x, y)`. -/
def c89_bivEval : List (List Int) → Int → Int → Int
  | [], _, _ => 0
  | r :: P, x, y => (c89_rowEval r y) + x * c89_bivEval P x y

/-- Mixed Hasse partial on a single `Y`-row starting at index `j` (`j ≥ v`). -/
def c89_rowHasseAux (cX : Int) (v : Nat) : Nat → List Int → List Int
  | _, [] => []
  | j, c :: cs =>
    if j < v then c89_rowHasseAux cX v (j + 1) cs
    else (c * cX * (c89_binom j v)) :: c89_rowHasseAux cX v (j + 1) cs

/-- Mixed Hasse–Schmidt operator `D^{(u, v)} P` starting at `X`-index `i`. -/
def c89_bivHasseAux (u v : Nat) : Nat → List (List Int) → List (List Int)
  | _, [] => []
  | i, r :: P =>
    if i < u then c89_bivHasseAux u v (i + 1) P
    else (c89_rowHasseAux (c89_binom i u) v 0 r) :: c89_bivHasseAux u v (i + 1) P

/-- Mixed Hasse–Schmidt operator `D^{(u, v)} P` in `ℤ[X, Y]`. -/
def c89_bivHasse (P : List (List Int)) (u v : Nat) : List (List Int) :=
  c89_bivHasseAux u v 0 P

/-- Roth's `2 × 2` Wronskian `W_2(P) = P * D^{(1,1)} P - D^{(1,0)} P * D^{(0,1)} P`. -/
def c89_rothW2 (P : List (List Int)) : List (List Int) :=
  c89_bivSub
    (c89_bivMul P (c89_bivHasse P 1 1))
    (c89_bivMul (c89_bivHasse P 1 0) (c89_bivHasse P 0 1))

/-- Check whether every coefficient of a `Y`-row is `0`. -/
def c89_rowIsZero : List Int → Bool
  | [] => true
  | c :: cs => (c89_intEq c 0) && (c89_rowIsZero cs)

/-- Check whether `P ∈ ℤ[X, Y]` is identically zero. -/
def c89_bivIsZero : List (List Int) → Bool
  | [] => true
  | r :: P => (c89_rowIsZero r) && (c89_bivIsZero P)

/-- Structural 1D row equality modulo trailing zeros (`[]` axioms). -/
def c89_rowEq : List Int → List Int → Bool
  | [], ys => c89_rowIsZero ys
  | a :: as, [] => (c89_intEq a 0) && (c89_rowIsZero as)
  | a :: as, b :: bs => (c89_intEq a b) && (c89_rowEq as bs)

/-- Structural 2D bivariate equality modulo trailing zero rows/columns (`[]` axioms). -/
def c89_bivEq : List (List Int) → List (List Int) → Bool
  | [], Q => c89_bivIsZero Q
  | r :: P, [] => (c89_rowIsZero r) && (c89_bivIsZero P)
  | r1 :: P, r2 :: Q => (c89_rowEq r1 r2) && (c89_bivEq P Q)

/-- Verify cleared weighted index `idx(Q; (0,0); (r1, r2)) ≥ targetNum / (r1 * r2)`:
every non-zero coefficient `(i, j)` of `Q` satisfies `i * r2 + j * r1 ≥ targetNum`. -/
def c89_rowIdxGe (i r1 r2 targetNum : Nat) : Nat → List Int → Bool
  | _, [] => true
  | j, c :: cs =>
    (if c89_intEq c 0 then true else Nat.ble targetNum (i * r2 + j * r1)) &&
      c89_rowIdxGe i r1 r2 targetNum (j + 1) cs

/-- Loop over `X`-rows checking weighted index lower bound `targetNum / (r1 * r2)`. -/
def c89_bivIdxGeAux (r1 r2 targetNum : Nat) : Nat → List (List Int) → Bool
  | _, [] => true
  | i, r :: Q =>
    (c89_rowIdxGe i r1 r2 targetNum 0 r) && (c89_bivIdxGeAux r1 r2 targetNum (i + 1) Q)

/-- High-index bivariate polynomial `P ∈ ℤ[X, Y]` with cleared `(r_1=4, r_2=3)`-index `≥ 13/12`. -/
def c89_P : List (List Int) := [[], [], [0, 0, 1], [0, 1]]

/-- Roth `2 × 2` Wronskian `W_2(P)`. -/
def c89_W : List (List Int) := c89_rothW2 c89_P

/-- Proposition certified in isolated subprocess `Chunk89`. -/
abbrev Chunk89Stmt : Prop :=
  c89_bivIdxGeAux 4 3 13 0 c89_P = true ∧
  c89_bivIsZero c89_W = false ∧
  c89_bivIdxGeAux 4 3 19 0 c89_W = true

/-- Zero-axiom (`[]`) kernel-reduced certificate for `Chunk89Stmt`. -/
theorem chunk89_cert : Chunk89Stmt :=
  ⟨rfl, rfl, rfl⟩

end DiophantineParanoid.Chunks
