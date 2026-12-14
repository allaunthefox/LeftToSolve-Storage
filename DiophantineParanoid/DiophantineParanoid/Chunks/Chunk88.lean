/-!
# Hot-Loaded Isolated Certificate Module `Chunk88`

Process-isolated kernel certificate row `88` (`0` axioms):
Sprint 23 Roth Wronskian weighted index inheritance `(r_1=3, r_2=2)`: `idx(P) ≥ 7/6 ⟹ idx(W_2(P)) ≥ 9/6` & `W_2(P) ≠ 0`.
-/

namespace DiophantineParanoid.Chunks

/-- Pure zero-axiom (`[]`) integer equality test via `Int.decEq`. -/
def c88_intEq (a b : Int) : Bool :=
  decide (a = b)

/-- Pure zero-axiom (`[]`) strict integer positivity test (`z > 0`) via disjoint constructors. -/
def c88_intPos (z : Int) : Bool :=
  match z with
  | Int.ofNat 0 => false
  | Int.ofNat (_ + 1) => true
  | Int.negSucc _ => false

/-- Pure zero-axiom (`[]`) integer non-zero test (`z ≠ 0`) via disjoint constructors. -/
def c88_intNonZero (z : Int) : Bool :=
  match z with
  | Int.ofNat 0 => false
  | Int.ofNat (_ + 1) => true
  | Int.negSucc _ => true

/-- Binomial coefficient `C(n, k)` as `Int`. -/
def c88_binom : Nat → Nat → Int
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => c88_binom n k + c88_binom n (k + 1)

/-- 1D row addition. -/
def c88_rowAdd : List Int → List Int → List Int
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: c88_rowAdd xs ys

/-- 1D row subtraction. -/
def c88_rowSub : List Int → List Int → List Int
  | [], [] => []
  | [], y :: ys => (-y) :: c88_rowSub [] ys
  | x :: xs, [] => x :: xs
  | x :: xs, y :: ys => (x - y) :: c88_rowSub xs ys

/-- 1D row scalar multiplication. -/
def c88_rowScale (c : Int) : List Int → List Int
  | [] => []
  | x :: xs => (c * x) :: c88_rowScale c xs

/-- 1D row convolution (`Y`-polynomial multiplication). -/
def c88_rowMul : List Int → List Int → List Int
  | [], _ => []
  | x :: xs, B => c88_rowAdd (c88_rowScale x B) (0 :: c88_rowMul xs B)

/-- 2D bivariate addition in `ℤ[X, Y]`. -/
def c88_bivAdd : List (List Int) → List (List Int) → List (List Int)
  | [], Q => Q
  | P, [] => P
  | r1 :: P, r2 :: Q => (c88_rowAdd r1 r2) :: c88_bivAdd P Q

/-- 2D bivariate subtraction in `ℤ[X, Y]`. -/
def c88_bivSub : List (List Int) → List (List Int) → List (List Int)
  | [], [] => []
  | [], r2 :: Q => (c88_rowScale (-1) r2) :: c88_bivSub [] Q
  | r1 :: P, [] => r1 :: P
  | r1 :: P, r2 :: Q => (c88_rowSub r1 r2) :: c88_bivSub P Q

/-- Multiply every row of `Q` by a `Y`-row `r`. -/
def c88_bivScaleRow (r : List Int) : List (List Int) → List (List Int)
  | [] => []
  | q :: qs => (c88_rowMul r q) :: c88_bivScaleRow r qs

/-- 2D bivariate multiplication in `ℤ[X, Y]`. -/
def c88_bivMul : List (List Int) → List (List Int) → List (List Int)
  | [], _ => []
  | r :: P, Q => c88_bivAdd (c88_bivScaleRow r Q) ([] :: c88_bivMul P Q)

/-- 1D row evaluation at `y`. -/
def c88_rowEval : List Int → Int → Int
  | [], _ => 0
  | c :: cs, y => c + y * c88_rowEval cs y

/-- 2D bivariate evaluation at `(x, y)`. -/
def c88_bivEval : List (List Int) → Int → Int → Int
  | [], _, _ => 0
  | r :: P, x, y => (c88_rowEval r y) + x * c88_bivEval P x y

/-- Mixed Hasse partial on a single `Y`-row starting at index `j` (`j ≥ v`). -/
def c88_rowHasseAux (cX : Int) (v : Nat) : Nat → List Int → List Int
  | _, [] => []
  | j, c :: cs =>
    if j < v then c88_rowHasseAux cX v (j + 1) cs
    else (c * cX * (c88_binom j v)) :: c88_rowHasseAux cX v (j + 1) cs

/-- Mixed Hasse–Schmidt operator `D^{(u, v)} P` starting at `X`-index `i`. -/
def c88_bivHasseAux (u v : Nat) : Nat → List (List Int) → List (List Int)
  | _, [] => []
  | i, r :: P =>
    if i < u then c88_bivHasseAux u v (i + 1) P
    else (c88_rowHasseAux (c88_binom i u) v 0 r) :: c88_bivHasseAux u v (i + 1) P

/-- Mixed Hasse–Schmidt operator `D^{(u, v)} P` in `ℤ[X, Y]`. -/
def c88_bivHasse (P : List (List Int)) (u v : Nat) : List (List Int) :=
  c88_bivHasseAux u v 0 P

/-- Roth's `2 × 2` Wronskian `W_2(P) = P * D^{(1,1)} P - D^{(1,0)} P * D^{(0,1)} P`. -/
def c88_rothW2 (P : List (List Int)) : List (List Int) :=
  c88_bivSub
    (c88_bivMul P (c88_bivHasse P 1 1))
    (c88_bivMul (c88_bivHasse P 1 0) (c88_bivHasse P 0 1))

/-- Check whether every coefficient of a `Y`-row is `0`. -/
def c88_rowIsZero : List Int → Bool
  | [] => true
  | c :: cs => (c88_intEq c 0) && (c88_rowIsZero cs)

/-- Check whether `P ∈ ℤ[X, Y]` is identically zero. -/
def c88_bivIsZero : List (List Int) → Bool
  | [] => true
  | r :: P => (c88_rowIsZero r) && (c88_bivIsZero P)

/-- Structural 1D row equality modulo trailing zeros (`[]` axioms). -/
def c88_rowEq : List Int → List Int → Bool
  | [], ys => c88_rowIsZero ys
  | a :: as, [] => (c88_intEq a 0) && (c88_rowIsZero as)
  | a :: as, b :: bs => (c88_intEq a b) && (c88_rowEq as bs)

/-- Structural 2D bivariate equality modulo trailing zero rows/columns (`[]` axioms). -/
def c88_bivEq : List (List Int) → List (List Int) → Bool
  | [], Q => c88_bivIsZero Q
  | r :: P, [] => (c88_rowIsZero r) && (c88_bivIsZero P)
  | r1 :: P, r2 :: Q => (c88_rowEq r1 r2) && (c88_bivEq P Q)

/-- Verify cleared weighted index `idx(Q; (0,0); (r1, r2)) ≥ targetNum / (r1 * r2)`:
every non-zero coefficient `(i, j)` of `Q` satisfies `i * r2 + j * r1 ≥ targetNum`. -/
def c88_rowIdxGe (i r1 r2 targetNum : Nat) : Nat → List Int → Bool
  | _, [] => true
  | j, c :: cs =>
    (if c88_intEq c 0 then true else Nat.ble targetNum (i * r2 + j * r1)) &&
      c88_rowIdxGe i r1 r2 targetNum (j + 1) cs

/-- Loop over `X`-rows checking weighted index lower bound `targetNum / (r1 * r2)`. -/
def c88_bivIdxGeAux (r1 r2 targetNum : Nat) : Nat → List (List Int) → Bool
  | _, [] => true
  | i, r :: Q =>
    (c88_rowIdxGe i r1 r2 targetNum 0 r) && (c88_bivIdxGeAux r1 r2 targetNum (i + 1) Q)

/-- High-index bivariate polynomial `P ∈ ℤ[X, Y]` with cleared `(r_1=3, r_2=2)`-index `≥ 7/6`. -/
def c88_P : List (List Int) := [[], [], [0, 1], [0, 0, 1]]

/-- Roth `2 × 2` Wronskian `W_2(P)`. -/
def c88_W : List (List Int) := c88_rothW2 c88_P

/-- Proposition certified in isolated subprocess `Chunk88`. -/
abbrev Chunk88Stmt : Prop :=
  c88_bivIdxGeAux 3 2 7 0 c88_P = true ∧
  c88_bivIsZero c88_W = false ∧
  c88_bivIdxGeAux 3 2 9 0 c88_W = true

/-- Zero-axiom (`[]`) kernel-reduced certificate for `Chunk88Stmt`. -/
theorem chunk88_cert : Chunk88Stmt :=
  ⟨rfl, rfl, rfl⟩

end DiophantineParanoid.Chunks
