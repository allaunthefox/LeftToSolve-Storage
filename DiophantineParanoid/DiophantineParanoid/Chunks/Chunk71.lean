/-!
# Hot-Loaded Isolated Certificate Module `Chunk71`

Process-isolated kernel certificate row `71` (`0` axioms):
Sprint 21 Hermite–Mahler simultaneous Padé `(n=3, m=1, r=1)` ODE & non-zero determinant `det = 144 ≠ 0`.
-/

namespace DiophantineParanoid.Chunks

/-- Pure zero-axiom (`[]`) integer equality test via `Int.decEq`. -/
def c71_intEq (a b : Int) : Bool :=
  decide (a = b)

/-- Pure zero-axiom (`[]`) strict integer positivity test (`z > 0`) via disjoint constructors. -/
def c71_intPos (z : Int) : Bool :=
  match z with
  | Int.ofNat 0 => false
  | Int.ofNat (_ + 1) => true
  | Int.negSucc _ => false

/-- Pure zero-axiom (`[]`) integer non-zero test (`z ≠ 0`) via disjoint constructors. -/
def c71_intNonZero (z : Int) : Bool :=
  match z with
  | Int.ofNat 0 => false
  | Int.ofNat (_ + 1) => true
  | Int.negSucc _ => true

/-- Check whether all entries of `List Int` are zero (`[]` axioms). -/
def c71_listAllZero : List Int → Bool
  | [] => true
  | x :: xs => (c71_intEq x 0) && (c71_listAllZero xs)

/-- Structural list-of-Int polynomial equality test (`[]` axioms). -/
def c71_polyEq : List Int → List Int → Bool
  | [], ys => c71_listAllZero ys
  | a :: as, [] => (c71_intEq a 0) && (c71_listAllZero as)
  | a :: as, b :: bs => (c71_intEq a b) && (c71_polyEq as bs)

/-- Pointwise integer polynomial addition. -/
def c71_polyAdd : List Int → List Int → List Int
  | [], qs => qs
  | ps, [] => ps
  | a :: as, b :: bs => (a + b) :: c71_polyAdd as bs

/-- Pointwise integer polynomial subtraction. -/
def c71_polySub : List Int → List Int → List Int
  | [], [] => []
  | [], b :: bs => (-b) :: c71_polySub [] bs
  | a :: as, [] => a :: as
  | a :: as, b :: bs => (a - b) :: c71_polySub as bs

/-- Scalar multiplication of an integer polynomial. -/
def c71_polyScale (c : Int) : List Int → List Int
  | [] => []
  | a :: as => (c * a) :: c71_polyScale c as

/-- Convolution product of integer polynomials. -/
def c71_polyMul : List Int → List Int → List Int
  | [], _ => []
  | a :: as, B => c71_polyAdd (c71_polyScale a B) (0 :: c71_polyMul as B)

/-- Power of an integer polynomial. -/
def c71_polyPow (A : List Int) : Nat → List Int
  | 0 => [1]
  | k + 1 => c71_polyMul A (c71_polyPow A k)

/-- Formal derivative helper with explicit index `idx`. -/
def c71_polyDerivAux : Nat → List Int → List Int
  | _, [] => []
  | idx, c :: cs => ((idx : Int) * c) :: c71_polyDerivAux (idx + 1) cs

/-- Formal derivative of an integer polynomial. -/
def c71_polyDeriv : List Int → List Int
  | [] => []
  | _ :: cs => c71_polyDerivAux 1 cs

/-- Bounded Hermite differential sum `I_fuel(G) = G + G' + G'' + ...`. -/
def c71_hermiteI : Nat → List Int → List Int
  | 0, G => G
  | k + 1, G => c71_polyAdd G (c71_hermiteI k (c71_polyDeriv G))

/-- Horner evaluation of an integer polynomial at `x : Int`. -/
def c71_polyEval : List Int → Int → Int
  | [], _ => 0
  | c :: cs, x => c + x * c71_polyEval cs x

/-- Integer factorial. -/
def c71_fact : Nat → Int
  | 0 => 1
  | k + 1 => ((k + 1 : Nat) : Int) * c71_fact k

/-- Remove column `col` from a row list. -/
def c71_dropCol : Nat → List Int → List Int
  | _, [] => []
  | 0, _ :: xs => xs
  | c + 1, x :: xs => x :: c71_dropCol c xs

/-- Cofactor expansion loop along top row `r0` against minor rows `rest`. -/
def c71_detRowLoop (rest : List (List Int)) : Nat → Int → List Int → (List (List Int) → Int) → Int
  | _, _, [], _ => 0
  | col, sgn, x :: xs, recDet =>
    sgn * x * recDet (rest.map (c71_dropCol col)) + c71_detRowLoop rest (col + 1) (-sgn) xs recDet

/-- Structural recursion determinant over `fuel = M.length`. -/
def c71_detFuel : Nat → List (List Int) → Int
  | 0, _ => 1
  | _ + 1, [] => 1
  | fuel + 1, r0 :: rest => c71_detRowLoop rest 0 1 r0 (c71_detFuel fuel)

/-- Square matrix integer determinant. -/
def c71_det (M : List (List Int)) : Int :=
  c71_detFuel M.length M

/-- Build Hermite-Mahler auxiliary polynomial `∏_{l=0}^n (d_r t - l u_r)^{if l=i then m-1 else m}`. -/
def c71_hmAux (m i : Nat) (u_r d_r : Int) : Nat → List Int
  | 0 => c71_polyPow [0, d_r] (if Nat.beq 0 i then m - 1 else m)
  | l + 1 =>
    c71_polyMul (c71_hmAux m i u_r d_r l)
      (c71_polyPow [-(((l + 1 : Nat) : Int) * u_r), d_r] (if Nat.beq (l + 1) i then m - 1 else m))

/-- Concrete `4 × 4` Hermite–Mahler simultaneous Padé integer matrix for `(n=3, m=1, r=1)`. -/
def c71_mat : List (List Int) :=
  [[(c71_polyEval (c71_hermiteI 4 (c71_hmAux 1 0 1 1 3)) 0) / (c71_fact 0), (c71_polyEval (c71_hermiteI 4 (c71_hmAux 1 0 1 1 3)) 1) / (c71_fact 0), (c71_polyEval (c71_hermiteI 4 (c71_hmAux 1 0 1 1 3)) 2) / (c71_fact 0), (c71_polyEval (c71_hermiteI 4 (c71_hmAux 1 0 1 1 3)) 3) / (c71_fact 0)], [(c71_polyEval (c71_hermiteI 4 (c71_hmAux 1 1 1 1 3)) 0) / (c71_fact 0), (c71_polyEval (c71_hermiteI 4 (c71_hmAux 1 1 1 1 3)) 1) / (c71_fact 0), (c71_polyEval (c71_hermiteI 4 (c71_hmAux 1 1 1 1 3)) 2) / (c71_fact 0), (c71_polyEval (c71_hermiteI 4 (c71_hmAux 1 1 1 1 3)) 3) / (c71_fact 0)], [(c71_polyEval (c71_hermiteI 4 (c71_hmAux 1 2 1 1 3)) 0) / (c71_fact 0), (c71_polyEval (c71_hermiteI 4 (c71_hmAux 1 2 1 1 3)) 1) / (c71_fact 0), (c71_polyEval (c71_hermiteI 4 (c71_hmAux 1 2 1 1 3)) 2) / (c71_fact 0), (c71_polyEval (c71_hermiteI 4 (c71_hmAux 1 2 1 1 3)) 3) / (c71_fact 0)], [(c71_polyEval (c71_hermiteI 4 (c71_hmAux 1 3 1 1 3)) 0) / (c71_fact 0), (c71_polyEval (c71_hermiteI 4 (c71_hmAux 1 3 1 1 3)) 1) / (c71_fact 0), (c71_polyEval (c71_hermiteI 4 (c71_hmAux 1 3 1 1 3)) 2) / (c71_fact 0), (c71_polyEval (c71_hermiteI 4 (c71_hmAux 1 3 1 1 3)) 3) / (c71_fact 0)]]


/-- Proposition certified in isolated subprocess `Chunk71`. -/
abbrev Chunk71Stmt : Prop :=
  c71_polyEq (c71_polySub (c71_hermiteI 4 (c71_hmAux 1 0 1 1 3)) (c71_polyDeriv (c71_hermiteI 4 (c71_hmAux 1 0 1 1 3)))) (c71_hmAux 1 0 1 1 3) = true ∧
  c71_intEq (c71_det c71_mat) (144) = true ∧
  c71_intNonZero (c71_det c71_mat) = true

/-- Zero-axiom (`[]`) kernel-reduced certificate for `Chunk71Stmt`. -/
theorem chunk71_cert : Chunk71Stmt :=
  ⟨rfl, rfl, rfl⟩

end DiophantineParanoid.Chunks
