/-!
# Hot-Loaded Isolated Certificate Module `Chunk68`

Process-isolated kernel certificate row `68` (`0` axioms):
Sprint 21 Hermite–Mahler simultaneous Padé `(n=2, m=2, r=1)` ODE & non-zero determinant `det = 16 ≠ 0`.
-/

namespace DiophantineParanoid.Chunks

/-- Pure zero-axiom (`[]`) integer equality test via `Int.decEq`. -/
def c68_intEq (a b : Int) : Bool :=
  decide (a = b)

/-- Pure zero-axiom (`[]`) strict integer positivity test (`z > 0`) via disjoint constructors. -/
def c68_intPos (z : Int) : Bool :=
  match z with
  | Int.ofNat 0 => false
  | Int.ofNat (_ + 1) => true
  | Int.negSucc _ => false

/-- Pure zero-axiom (`[]`) integer non-zero test (`z ≠ 0`) via disjoint constructors. -/
def c68_intNonZero (z : Int) : Bool :=
  match z with
  | Int.ofNat 0 => false
  | Int.ofNat (_ + 1) => true
  | Int.negSucc _ => true

/-- Check whether all entries of `List Int` are zero (`[]` axioms). -/
def c68_listAllZero : List Int → Bool
  | [] => true
  | x :: xs => (c68_intEq x 0) && (c68_listAllZero xs)

/-- Structural list-of-Int polynomial equality test (`[]` axioms). -/
def c68_polyEq : List Int → List Int → Bool
  | [], ys => c68_listAllZero ys
  | a :: as, [] => (c68_intEq a 0) && (c68_listAllZero as)
  | a :: as, b :: bs => (c68_intEq a b) && (c68_polyEq as bs)

/-- Pointwise integer polynomial addition. -/
def c68_polyAdd : List Int → List Int → List Int
  | [], qs => qs
  | ps, [] => ps
  | a :: as, b :: bs => (a + b) :: c68_polyAdd as bs

/-- Pointwise integer polynomial subtraction. -/
def c68_polySub : List Int → List Int → List Int
  | [], [] => []
  | [], b :: bs => (-b) :: c68_polySub [] bs
  | a :: as, [] => a :: as
  | a :: as, b :: bs => (a - b) :: c68_polySub as bs

/-- Scalar multiplication of an integer polynomial. -/
def c68_polyScale (c : Int) : List Int → List Int
  | [] => []
  | a :: as => (c * a) :: c68_polyScale c as

/-- Convolution product of integer polynomials. -/
def c68_polyMul : List Int → List Int → List Int
  | [], _ => []
  | a :: as, B => c68_polyAdd (c68_polyScale a B) (0 :: c68_polyMul as B)

/-- Power of an integer polynomial. -/
def c68_polyPow (A : List Int) : Nat → List Int
  | 0 => [1]
  | k + 1 => c68_polyMul A (c68_polyPow A k)

/-- Formal derivative helper with explicit index `idx`. -/
def c68_polyDerivAux : Nat → List Int → List Int
  | _, [] => []
  | idx, c :: cs => ((idx : Int) * c) :: c68_polyDerivAux (idx + 1) cs

/-- Formal derivative of an integer polynomial. -/
def c68_polyDeriv : List Int → List Int
  | [] => []
  | _ :: cs => c68_polyDerivAux 1 cs

/-- Bounded Hermite differential sum `I_fuel(G) = G + G' + G'' + ...`. -/
def c68_hermiteI : Nat → List Int → List Int
  | 0, G => G
  | k + 1, G => c68_polyAdd G (c68_hermiteI k (c68_polyDeriv G))

/-- Horner evaluation of an integer polynomial at `x : Int`. -/
def c68_polyEval : List Int → Int → Int
  | [], _ => 0
  | c :: cs, x => c + x * c68_polyEval cs x

/-- Integer factorial. -/
def c68_fact : Nat → Int
  | 0 => 1
  | k + 1 => ((k + 1 : Nat) : Int) * c68_fact k

/-- Remove column `col` from a row list. -/
def c68_dropCol : Nat → List Int → List Int
  | _, [] => []
  | 0, _ :: xs => xs
  | c + 1, x :: xs => x :: c68_dropCol c xs

/-- Cofactor expansion loop along top row `r0` against minor rows `rest`. -/
def c68_detRowLoop (rest : List (List Int)) : Nat → Int → List Int → (List (List Int) → Int) → Int
  | _, _, [], _ => 0
  | col, sgn, x :: xs, recDet =>
    sgn * x * recDet (rest.map (c68_dropCol col)) + c68_detRowLoop rest (col + 1) (-sgn) xs recDet

/-- Structural recursion determinant over `fuel = M.length`. -/
def c68_detFuel : Nat → List (List Int) → Int
  | 0, _ => 1
  | _ + 1, [] => 1
  | fuel + 1, r0 :: rest => c68_detRowLoop rest 0 1 r0 (c68_detFuel fuel)

/-- Square matrix integer determinant. -/
def c68_det (M : List (List Int)) : Int :=
  c68_detFuel M.length M

/-- Build Hermite-Mahler auxiliary polynomial `∏_{l=0}^n (d_r t - l u_r)^{if l=i then m-1 else m}`. -/
def c68_hmAux (m i : Nat) (u_r d_r : Int) : Nat → List Int
  | 0 => c68_polyPow [0, d_r] (if Nat.beq 0 i then m - 1 else m)
  | l + 1 =>
    c68_polyMul (c68_hmAux m i u_r d_r l)
      (c68_polyPow [-(((l + 1 : Nat) : Int) * u_r), d_r] (if Nat.beq (l + 1) i then m - 1 else m))

/-- Concrete `3 × 3` Hermite–Mahler simultaneous Padé integer matrix for `(n=2, m=2, r=1)`. -/
def c68_mat : List (List Int) :=
  [[(c68_polyEval (c68_hermiteI 6 (c68_hmAux 2 0 1 1 2)) 0) / (c68_fact 1), (c68_polyEval (c68_hermiteI 6 (c68_hmAux 2 0 1 1 2)) 1) / (c68_fact 1), (c68_polyEval (c68_hermiteI 6 (c68_hmAux 2 0 1 1 2)) 2) / (c68_fact 1)], [(c68_polyEval (c68_hermiteI 6 (c68_hmAux 2 1 1 1 2)) 0) / (c68_fact 1), (c68_polyEval (c68_hermiteI 6 (c68_hmAux 2 1 1 1 2)) 1) / (c68_fact 1), (c68_polyEval (c68_hermiteI 6 (c68_hmAux 2 1 1 1 2)) 2) / (c68_fact 1)], [(c68_polyEval (c68_hermiteI 6 (c68_hmAux 2 2 1 1 2)) 0) / (c68_fact 1), (c68_polyEval (c68_hermiteI 6 (c68_hmAux 2 2 1 1 2)) 1) / (c68_fact 1), (c68_polyEval (c68_hermiteI 6 (c68_hmAux 2 2 1 1 2)) 2) / (c68_fact 1)]]


/-- Proposition certified in isolated subprocess `Chunk68`. -/
abbrev Chunk68Stmt : Prop :=
  c68_polyEq (c68_polySub (c68_hermiteI 6 (c68_hmAux 2 0 1 1 2)) (c68_polyDeriv (c68_hermiteI 6 (c68_hmAux 2 0 1 1 2)))) (c68_hmAux 2 0 1 1 2) = true ∧
  c68_intEq (c68_det c68_mat) (16) = true ∧
  c68_intNonZero (c68_det c68_mat) = true

/-- Zero-axiom (`[]`) kernel-reduced certificate for `Chunk68Stmt`. -/
theorem chunk68_cert : Chunk68Stmt :=
  ⟨rfl, rfl, rfl⟩

end DiophantineParanoid.Chunks
