/-!
# Hot-Loaded Isolated Certificate Module `Chunk69`

Process-isolated kernel certificate row `69` (`0` axioms):
Sprint 21 Hermite–Mahler simultaneous Padé `(n=2, m=3, r=1)` ODE & non-zero determinant `det = -64 ≠ 0`.
-/

namespace DiophantineParanoid.Chunks

/-- Pure zero-axiom (`[]`) integer equality test via `Int.decEq`. -/
def c69_intEq (a b : Int) : Bool :=
  decide (a = b)

/-- Pure zero-axiom (`[]`) strict integer positivity test (`z > 0`) via disjoint constructors. -/
def c69_intPos (z : Int) : Bool :=
  match z with
  | Int.ofNat 0 => false
  | Int.ofNat (_ + 1) => true
  | Int.negSucc _ => false

/-- Pure zero-axiom (`[]`) integer non-zero test (`z ≠ 0`) via disjoint constructors. -/
def c69_intNonZero (z : Int) : Bool :=
  match z with
  | Int.ofNat 0 => false
  | Int.ofNat (_ + 1) => true
  | Int.negSucc _ => true

/-- Check whether all entries of `List Int` are zero (`[]` axioms). -/
def c69_listAllZero : List Int → Bool
  | [] => true
  | x :: xs => (c69_intEq x 0) && (c69_listAllZero xs)

/-- Structural list-of-Int polynomial equality test (`[]` axioms). -/
def c69_polyEq : List Int → List Int → Bool
  | [], ys => c69_listAllZero ys
  | a :: as, [] => (c69_intEq a 0) && (c69_listAllZero as)
  | a :: as, b :: bs => (c69_intEq a b) && (c69_polyEq as bs)

/-- Pointwise integer polynomial addition. -/
def c69_polyAdd : List Int → List Int → List Int
  | [], qs => qs
  | ps, [] => ps
  | a :: as, b :: bs => (a + b) :: c69_polyAdd as bs

/-- Pointwise integer polynomial subtraction. -/
def c69_polySub : List Int → List Int → List Int
  | [], [] => []
  | [], b :: bs => (-b) :: c69_polySub [] bs
  | a :: as, [] => a :: as
  | a :: as, b :: bs => (a - b) :: c69_polySub as bs

/-- Scalar multiplication of an integer polynomial. -/
def c69_polyScale (c : Int) : List Int → List Int
  | [] => []
  | a :: as => (c * a) :: c69_polyScale c as

/-- Convolution product of integer polynomials. -/
def c69_polyMul : List Int → List Int → List Int
  | [], _ => []
  | a :: as, B => c69_polyAdd (c69_polyScale a B) (0 :: c69_polyMul as B)

/-- Power of an integer polynomial. -/
def c69_polyPow (A : List Int) : Nat → List Int
  | 0 => [1]
  | k + 1 => c69_polyMul A (c69_polyPow A k)

/-- Formal derivative helper with explicit index `idx`. -/
def c69_polyDerivAux : Nat → List Int → List Int
  | _, [] => []
  | idx, c :: cs => ((idx : Int) * c) :: c69_polyDerivAux (idx + 1) cs

/-- Formal derivative of an integer polynomial. -/
def c69_polyDeriv : List Int → List Int
  | [] => []
  | _ :: cs => c69_polyDerivAux 1 cs

/-- Bounded Hermite differential sum `I_fuel(G) = G + G' + G'' + ...`. -/
def c69_hermiteI : Nat → List Int → List Int
  | 0, G => G
  | k + 1, G => c69_polyAdd G (c69_hermiteI k (c69_polyDeriv G))

/-- Horner evaluation of an integer polynomial at `x : Int`. -/
def c69_polyEval : List Int → Int → Int
  | [], _ => 0
  | c :: cs, x => c + x * c69_polyEval cs x

/-- Integer factorial. -/
def c69_fact : Nat → Int
  | 0 => 1
  | k + 1 => ((k + 1 : Nat) : Int) * c69_fact k

/-- Remove column `col` from a row list. -/
def c69_dropCol : Nat → List Int → List Int
  | _, [] => []
  | 0, _ :: xs => xs
  | c + 1, x :: xs => x :: c69_dropCol c xs

/-- Cofactor expansion loop along top row `r0` against minor rows `rest`. -/
def c69_detRowLoop (rest : List (List Int)) : Nat → Int → List Int → (List (List Int) → Int) → Int
  | _, _, [], _ => 0
  | col, sgn, x :: xs, recDet =>
    sgn * x * recDet (rest.map (c69_dropCol col)) + c69_detRowLoop rest (col + 1) (-sgn) xs recDet

/-- Structural recursion determinant over `fuel = M.length`. -/
def c69_detFuel : Nat → List (List Int) → Int
  | 0, _ => 1
  | _ + 1, [] => 1
  | fuel + 1, r0 :: rest => c69_detRowLoop rest 0 1 r0 (c69_detFuel fuel)

/-- Square matrix integer determinant. -/
def c69_det (M : List (List Int)) : Int :=
  c69_detFuel M.length M

/-- Build Hermite-Mahler auxiliary polynomial `∏_{l=0}^n (d_r t - l u_r)^{if l=i then m-1 else m}`. -/
def c69_hmAux (m i : Nat) (u_r d_r : Int) : Nat → List Int
  | 0 => c69_polyPow [0, d_r] (if Nat.beq 0 i then m - 1 else m)
  | l + 1 =>
    c69_polyMul (c69_hmAux m i u_r d_r l)
      (c69_polyPow [-(((l + 1 : Nat) : Int) * u_r), d_r] (if Nat.beq (l + 1) i then m - 1 else m))

/-- Concrete `3 × 3` Hermite–Mahler simultaneous Padé integer matrix for `(n=2, m=3, r=1)`. -/
def c69_mat : List (List Int) :=
  [[(c69_polyEval (c69_hermiteI 9 (c69_hmAux 3 0 1 1 2)) 0) / (c69_fact 2), (c69_polyEval (c69_hermiteI 9 (c69_hmAux 3 0 1 1 2)) 1) / (c69_fact 2), (c69_polyEval (c69_hermiteI 9 (c69_hmAux 3 0 1 1 2)) 2) / (c69_fact 2)], [(c69_polyEval (c69_hermiteI 9 (c69_hmAux 3 1 1 1 2)) 0) / (c69_fact 2), (c69_polyEval (c69_hermiteI 9 (c69_hmAux 3 1 1 1 2)) 1) / (c69_fact 2), (c69_polyEval (c69_hermiteI 9 (c69_hmAux 3 1 1 1 2)) 2) / (c69_fact 2)], [(c69_polyEval (c69_hermiteI 9 (c69_hmAux 3 2 1 1 2)) 0) / (c69_fact 2), (c69_polyEval (c69_hermiteI 9 (c69_hmAux 3 2 1 1 2)) 1) / (c69_fact 2), (c69_polyEval (c69_hermiteI 9 (c69_hmAux 3 2 1 1 2)) 2) / (c69_fact 2)]]


/-- Proposition certified in isolated subprocess `Chunk69`. -/
abbrev Chunk69Stmt : Prop :=
  c69_polyEq (c69_polySub (c69_hermiteI 9 (c69_hmAux 3 0 1 1 2)) (c69_polyDeriv (c69_hermiteI 9 (c69_hmAux 3 0 1 1 2)))) (c69_hmAux 3 0 1 1 2) = true ∧
  c69_intEq (c69_det c69_mat) (-64) = true ∧
  c69_intNonZero (c69_det c69_mat) = true

/-- Zero-axiom (`[]`) kernel-reduced certificate for `Chunk69Stmt`. -/
theorem chunk69_cert : Chunk69Stmt :=
  ⟨rfl, rfl, rfl⟩

end DiophantineParanoid.Chunks
