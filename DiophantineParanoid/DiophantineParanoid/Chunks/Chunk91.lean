/-!
# Hot-Loaded Isolated Certificate Module `Chunk91`

Process-isolated kernel certificate row `91` (`0` axioms):
Sprint 23 Roth Wronskian weighted index inheritance `(r_1=6, r_2=4)`: `idx(P) ≥ 26/24 ⟹ idx(W_2(P)) ≥ 42/24` & `W_2(P) ≠ 0`.
-/

namespace DiophantineParanoid.Chunks

/-- Pure zero-axiom (`[]`) integer equality test via `Int.decEq`. -/
def c91_intEq (a b : Int) : Bool :=
  decide (a = b)

/-- Pure zero-axiom (`[]`) strict integer positivity test (`z > 0`) via disjoint constructors. -/
def c91_intPos (z : Int) : Bool :=
  match z with
  | Int.ofNat 0 => false
  | Int.ofNat (_ + 1) => true
  | Int.negSucc _ => false

/-- Pure zero-axiom (`[]`) integer non-zero test (`z ≠ 0`) via disjoint constructors. -/
def c91_intNonZero (z : Int) : Bool :=
  match z with
  | Int.ofNat 0 => false
  | Int.ofNat (_ + 1) => true
  | Int.negSucc _ => true

/-- Binomial coefficient `C(n, k)` as `Int`. -/
def c91_binom : Nat → Nat → Int
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => c91_binom n k + c91_binom n (k + 1)

/-- 1D row addition. -/
def c91_rowAdd : List Int → List Int → List Int
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: c91_rowAdd xs ys

/-- 1D row subtraction. -/
def c91_rowSub : List Int → List Int → List Int
  | [], [] => []
  | [], y :: ys => (-y) :: c91_rowSub [] ys
  | x :: xs, [] => x :: xs
  | x :: xs, y :: ys => (x - y) :: c91_rowSub xs ys

/-- 1D row scalar multiplication. -/
def c91_rowScale (c : Int) : List Int → List Int
  | [] => []
  | x :: xs => (c * x) :: c91_rowScale c xs

/-- 1D row convolution (`Y`-polynomial multiplication). -/
def c91_rowMul : List Int → List Int → List Int
  | [], _ => []
  | x :: xs, B => c91_rowAdd (c91_rowScale x B) (0 :: c91_rowMul xs B)

/-- 2D bivariate addition in `ℤ[X, Y]`. -/
def c91_bivAdd : List (List Int) → List (List Int) → List (List Int)
  | [], Q => Q
  | P, [] => P
  | r1 :: P, r2 :: Q => (c91_rowAdd r1 r2) :: c91_bivAdd P Q

/-- 2D bivariate subtraction in `ℤ[X, Y]`. -/
def c91_bivSub : List (List Int) → List (List Int) → List (List Int)
  | [], [] => []
  | [], r2 :: Q => (c91_rowScale (-1) r2) :: c91_bivSub [] Q
  | r1 :: P, [] => r1 :: P
  | r1 :: P, r2 :: Q => (c91_rowSub r1 r2) :: c91_bivSub P Q

/-- Multiply every row of `Q` by a `Y`-row `r`. -/
def c91_bivScaleRow (r : List Int) : List (List Int) → List (List Int)
  | [] => []
  | q :: qs => (c91_rowMul r q) :: c91_bivScaleRow r qs

/-- 2D bivariate multiplication in `ℤ[X, Y]`. -/
def c91_bivMul : List (List Int) → List (List Int) → List (List Int)
  | [], _ => []
  | r :: P, Q => c91_bivAdd (c91_bivScaleRow r Q) ([] :: c91_bivMul P Q)

/-- 1D row evaluation at `y`. -/
def c91_rowEval : List Int → Int → Int
  | [], _ => 0
  | c :: cs, y => c + y * c91_rowEval cs y

/-- 2D bivariate evaluation at `(x, y)`. -/
def c91_bivEval : List (List Int) → Int → Int → Int
  | [], _, _ => 0
  | r :: P, x, y => (c91_rowEval r y) + x * c91_bivEval P x y

/-- Mixed Hasse partial on a single `Y`-row starting at index `j` (`j ≥ v`). -/
def c91_rowHasseAux (cX : Int) (v : Nat) : Nat → List Int → List Int
  | _, [] => []
  | j, c :: cs =>
    if j < v then c91_rowHasseAux cX v (j + 1) cs
    else (c * cX * (c91_binom j v)) :: c91_rowHasseAux cX v (j + 1) cs

/-- Mixed Hasse–Schmidt operator `D^{(u, v)} P` starting at `X`-index `i`. -/
def c91_bivHasseAux (u v : Nat) : Nat → List (List Int) → List (List Int)
  | _, [] => []
  | i, r :: P =>
    if i < u then c91_bivHasseAux u v (i + 1) P
    else (c91_rowHasseAux (c91_binom i u) v 0 r) :: c91_bivHasseAux u v (i + 1) P

/-- Mixed Hasse–Schmidt operator `D^{(u, v)} P` in `ℤ[X, Y]`. -/
def c91_bivHasse (P : List (List Int)) (u v : Nat) : List (List Int) :=
  c91_bivHasseAux u v 0 P

/-- Roth's `2 × 2` Wronskian `W_2(P) = P * D^{(1,1)} P - D^{(1,0)} P * D^{(0,1)} P`. -/
def c91_rothW2 (P : List (List Int)) : List (List Int) :=
  c91_bivSub
    (c91_bivMul P (c91_bivHasse P 1 1))
    (c91_bivMul (c91_bivHasse P 1 0) (c91_bivHasse P 0 1))

/-- Check whether every coefficient of a `Y`-row is `0`. -/
def c91_rowIsZero : List Int → Bool
  | [] => true
  | c :: cs => (c91_intEq c 0) && (c91_rowIsZero cs)

/-- Check whether `P ∈ ℤ[X, Y]` is identically zero. -/
def c91_bivIsZero : List (List Int) → Bool
  | [] => true
  | r :: P => (c91_rowIsZero r) && (c91_bivIsZero P)

/-- Structural 1D row equality modulo trailing zeros (`[]` axioms). -/
def c91_rowEq : List Int → List Int → Bool
  | [], ys => c91_rowIsZero ys
  | a :: as, [] => (c91_intEq a 0) && (c91_rowIsZero as)
  | a :: as, b :: bs => (c91_intEq a b) && (c91_rowEq as bs)

/-- Structural 2D bivariate equality modulo trailing zero rows/columns (`[]` axioms). -/
def c91_bivEq : List (List Int) → List (List Int) → Bool
  | [], Q => c91_bivIsZero Q
  | r :: P, [] => (c91_rowIsZero r) && (c91_bivIsZero P)
  | r1 :: P, r2 :: Q => (c91_rowEq r1 r2) && (c91_bivEq P Q)

/-- Verify cleared weighted index `idx(Q; (0,0); (r1, r2)) ≥ targetNum / (r1 * r2)`:
every non-zero coefficient `(i, j)` of `Q` satisfies `i * r2 + j * r1 ≥ targetNum`. -/
def c91_rowIdxGe (i r1 r2 targetNum : Nat) : Nat → List Int → Bool
  | _, [] => true
  | j, c :: cs =>
    (if c91_intEq c 0 then true else Nat.ble targetNum (i * r2 + j * r1)) &&
      c91_rowIdxGe i r1 r2 targetNum (j + 1) cs

/-- Loop over `X`-rows checking weighted index lower bound `targetNum / (r1 * r2)`. -/
def c91_bivIdxGeAux (r1 r2 targetNum : Nat) : Nat → List (List Int) → Bool
  | _, [] => true
  | i, r :: Q =>
    (c91_rowIdxGe i r1 r2 targetNum 0 r) && (c91_bivIdxGeAux r1 r2 targetNum (i + 1) Q)

/-- High-index bivariate polynomial `P ∈ ℤ[X, Y]` with cleared `(r_1=6, r_2=4)`-index `≥ 26/24`. -/
def c91_P : List (List Int) := [[], [], [], [0, 0, 0, -2], [0, 0, 1], [0, 1]]

/-- Roth `2 × 2` Wronskian `W_2(P)`. -/
def c91_W : List (List Int) := c91_rothW2 c91_P

/-- Proposition certified in isolated subprocess `Chunk91`. -/
abbrev Chunk91Stmt : Prop :=
  c91_bivIdxGeAux 6 4 26 0 c91_P = true ∧
  c91_bivIsZero c91_W = false ∧
  c91_bivIdxGeAux 6 4 42 0 c91_W = true

/-- Zero-axiom (`[]`) kernel-reduced certificate for `Chunk91Stmt`. -/
theorem chunk91_cert : Chunk91Stmt :=
  ⟨rfl, rfl, rfl⟩

end DiophantineParanoid.Chunks
