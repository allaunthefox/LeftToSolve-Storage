/-!
# Hot-Loaded Isolated Certificate Module `Chunk72`

Process-isolated kernel certificate row `72` (`0` axioms):
Sprint 21 Hermite–Mahler simultaneous Padé `(n=3, m=2, r=1)` ODE & non-zero determinant `det = 20736 ≠ 0`.
-/

namespace DiophantineParanoid.Chunks

/-- Pure zero-axiom (`[]`) integer equality test via `Int.decEq`. -/
def c72_intEq (a b : Int) : Bool :=
  decide (a = b)

/-- Pure zero-axiom (`[]`) strict integer positivity test (`z > 0`) via disjoint constructors. -/
def c72_intPos (z : Int) : Bool :=
  match z with
  | Int.ofNat 0 => false
  | Int.ofNat (_ + 1) => true
  | Int.negSucc _ => false

/-- Pure zero-axiom (`[]`) integer non-zero test (`z ≠ 0`) via disjoint constructors. -/
def c72_intNonZero (z : Int) : Bool :=
  match z with
  | Int.ofNat 0 => false
  | Int.ofNat (_ + 1) => true
  | Int.negSucc _ => true

/-- Check whether all entries of `List Int` are zero (`[]` axioms). -/
def c72_listAllZero : List Int → Bool
  | [] => true
  | x :: xs => (c72_intEq x 0) && (c72_listAllZero xs)

/-- Structural list-of-Int polynomial equality test (`[]` axioms). -/
def c72_polyEq : List Int → List Int → Bool
  | [], ys => c72_listAllZero ys
  | a :: as, [] => (c72_intEq a 0) && (c72_listAllZero as)
  | a :: as, b :: bs => (c72_intEq a b) && (c72_polyEq as bs)

/-- Pointwise integer polynomial addition. -/
def c72_polyAdd : List Int → List Int → List Int
  | [], qs => qs
  | ps, [] => ps
  | a :: as, b :: bs => (a + b) :: c72_polyAdd as bs

/-- Pointwise integer polynomial subtraction. -/
def c72_polySub : List Int → List Int → List Int
  | [], [] => []
  | [], b :: bs => (-b) :: c72_polySub [] bs
  | a :: as, [] => a :: as
  | a :: as, b :: bs => (a - b) :: c72_polySub as bs

/-- Scalar multiplication of an integer polynomial. -/
def c72_polyScale (c : Int) : List Int → List Int
  | [] => []
  | a :: as => (c * a) :: c72_polyScale c as

/-- Convolution product of integer polynomials. -/
def c72_polyMul : List Int → List Int → List Int
  | [], _ => []
  | a :: as, B => c72_polyAdd (c72_polyScale a B) (0 :: c72_polyMul as B)

/-- Power of an integer polynomial. -/
def c72_polyPow (A : List Int) : Nat → List Int
  | 0 => [1]
  | k + 1 => c72_polyMul A (c72_polyPow A k)

/-- Formal derivative helper with explicit index `idx`. -/
def c72_polyDerivAux : Nat → List Int → List Int
  | _, [] => []
  | idx, c :: cs => ((idx : Int) * c) :: c72_polyDerivAux (idx + 1) cs

/-- Formal derivative of an integer polynomial. -/
def c72_polyDeriv : List Int → List Int
  | [] => []
  | _ :: cs => c72_polyDerivAux 1 cs

/-- Bounded Hermite differential sum `I_fuel(G) = G + G' + G'' + ...`. -/
def c72_hermiteI : Nat → List Int → List Int
  | 0, G => G
  | k + 1, G => c72_polyAdd G (c72_hermiteI k (c72_polyDeriv G))

/-- Horner evaluation of an integer polynomial at `x : Int`. -/
def c72_polyEval : List Int → Int → Int
  | [], _ => 0
  | c :: cs, x => c + x * c72_polyEval cs x

/-- Integer factorial. -/
def c72_fact : Nat → Int
  | 0 => 1
  | k + 1 => ((k + 1 : Nat) : Int) * c72_fact k

/-- Remove column `col` from a row list. -/
def c72_dropCol : Nat → List Int → List Int
  | _, [] => []
  | 0, _ :: xs => xs
  | c + 1, x :: xs => x :: c72_dropCol c xs

/-- Cofactor expansion loop along top row `r0` against minor rows `rest`. -/
def c72_detRowLoop (rest : List (List Int)) : Nat → Int → List Int → (List (List Int) → Int) → Int
  | _, _, [], _ => 0
  | col, sgn, x :: xs, recDet =>
    sgn * x * recDet (rest.map (c72_dropCol col)) + c72_detRowLoop rest (col + 1) (-sgn) xs recDet

/-- Structural recursion determinant over `fuel = M.length`. -/
def c72_detFuel : Nat → List (List Int) → Int
  | 0, _ => 1
  | _ + 1, [] => 1
  | fuel + 1, r0 :: rest => c72_detRowLoop rest 0 1 r0 (c72_detFuel fuel)

/-- Square matrix integer determinant. -/
def c72_det (M : List (List Int)) : Int :=
  c72_detFuel M.length M

/-- Build Hermite-Mahler auxiliary polynomial `∏_{l=0}^n (d_r t - l u_r)^{if l=i then m-1 else m}`. -/
def c72_hmAux (m i : Nat) (u_r d_r : Int) : Nat → List Int
  | 0 => c72_polyPow [0, d_r] (if Nat.beq 0 i then m - 1 else m)
  | l + 1 =>
    c72_polyMul (c72_hmAux m i u_r d_r l)
      (c72_polyPow [-(((l + 1 : Nat) : Int) * u_r), d_r] (if Nat.beq (l + 1) i then m - 1 else m))

/-- Concrete `4 × 4` Hermite–Mahler simultaneous Padé integer matrix for `(n=3, m=2, r=1)`. -/
def c72_mat : List (List Int) :=
  [[(c72_polyEval (c72_hermiteI 8 (c72_hmAux 2 0 1 1 3)) 0) / (c72_fact 1), (c72_polyEval (c72_hermiteI 8 (c72_hmAux 2 0 1 1 3)) 1) / (c72_fact 1), (c72_polyEval (c72_hermiteI 8 (c72_hmAux 2 0 1 1 3)) 2) / (c72_fact 1), (c72_polyEval (c72_hermiteI 8 (c72_hmAux 2 0 1 1 3)) 3) / (c72_fact 1)], [(c72_polyEval (c72_hermiteI 8 (c72_hmAux 2 1 1 1 3)) 0) / (c72_fact 1), (c72_polyEval (c72_hermiteI 8 (c72_hmAux 2 1 1 1 3)) 1) / (c72_fact 1), (c72_polyEval (c72_hermiteI 8 (c72_hmAux 2 1 1 1 3)) 2) / (c72_fact 1), (c72_polyEval (c72_hermiteI 8 (c72_hmAux 2 1 1 1 3)) 3) / (c72_fact 1)], [(c72_polyEval (c72_hermiteI 8 (c72_hmAux 2 2 1 1 3)) 0) / (c72_fact 1), (c72_polyEval (c72_hermiteI 8 (c72_hmAux 2 2 1 1 3)) 1) / (c72_fact 1), (c72_polyEval (c72_hermiteI 8 (c72_hmAux 2 2 1 1 3)) 2) / (c72_fact 1), (c72_polyEval (c72_hermiteI 8 (c72_hmAux 2 2 1 1 3)) 3) / (c72_fact 1)], [(c72_polyEval (c72_hermiteI 8 (c72_hmAux 2 3 1 1 3)) 0) / (c72_fact 1), (c72_polyEval (c72_hermiteI 8 (c72_hmAux 2 3 1 1 3)) 1) / (c72_fact 1), (c72_polyEval (c72_hermiteI 8 (c72_hmAux 2 3 1 1 3)) 2) / (c72_fact 1), (c72_polyEval (c72_hermiteI 8 (c72_hmAux 2 3 1 1 3)) 3) / (c72_fact 1)]]


/-- Proposition certified in isolated subprocess `Chunk72`. -/
abbrev Chunk72Stmt : Prop :=
  c72_polyEq (c72_polySub (c72_hermiteI 8 (c72_hmAux 2 0 1 1 3)) (c72_polyDeriv (c72_hermiteI 8 (c72_hmAux 2 0 1 1 3)))) (c72_hmAux 2 0 1 1 3) = true ∧
  c72_intEq (c72_det c72_mat) (20736) = true ∧
  c72_intNonZero (c72_det c72_mat) = true

/-- Zero-axiom (`[]`) kernel-reduced certificate for `Chunk72Stmt`. -/
theorem chunk72_cert : Chunk72Stmt :=
  ⟨rfl, rfl, rfl⟩

end DiophantineParanoid.Chunks
