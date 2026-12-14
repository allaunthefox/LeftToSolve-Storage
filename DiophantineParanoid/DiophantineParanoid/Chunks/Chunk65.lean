/-!
# Hot-Loaded Isolated Certificate Module `Chunk65`

Process-isolated kernel certificate row `65` (`0` axioms):
Sprint 21 Hermite–Mahler simultaneous Padé `(n=1, m=3, r=1)` ODE & non-zero determinant `det = -1 ≠ 0`.
-/

namespace DiophantineParanoid.Chunks

/-- Pure zero-axiom (`[]`) integer equality test via `Int.decEq`. -/
def c65_intEq (a b : Int) : Bool :=
  decide (a = b)

/-- Pure zero-axiom (`[]`) strict integer positivity test (`z > 0`) via disjoint constructors. -/
def c65_intPos (z : Int) : Bool :=
  match z with
  | Int.ofNat 0 => false
  | Int.ofNat (_ + 1) => true
  | Int.negSucc _ => false

/-- Pure zero-axiom (`[]`) integer non-zero test (`z ≠ 0`) via disjoint constructors. -/
def c65_intNonZero (z : Int) : Bool :=
  match z with
  | Int.ofNat 0 => false
  | Int.ofNat (_ + 1) => true
  | Int.negSucc _ => true

/-- Check whether all entries of `List Int` are zero (`[]` axioms). -/
def c65_listAllZero : List Int → Bool
  | [] => true
  | x :: xs => (c65_intEq x 0) && (c65_listAllZero xs)

/-- Structural list-of-Int polynomial equality test (`[]` axioms). -/
def c65_polyEq : List Int → List Int → Bool
  | [], ys => c65_listAllZero ys
  | a :: as, [] => (c65_intEq a 0) && (c65_listAllZero as)
  | a :: as, b :: bs => (c65_intEq a b) && (c65_polyEq as bs)

/-- Pointwise integer polynomial addition. -/
def c65_polyAdd : List Int → List Int → List Int
  | [], qs => qs
  | ps, [] => ps
  | a :: as, b :: bs => (a + b) :: c65_polyAdd as bs

/-- Pointwise integer polynomial subtraction. -/
def c65_polySub : List Int → List Int → List Int
  | [], [] => []
  | [], b :: bs => (-b) :: c65_polySub [] bs
  | a :: as, [] => a :: as
  | a :: as, b :: bs => (a - b) :: c65_polySub as bs

/-- Scalar multiplication of an integer polynomial. -/
def c65_polyScale (c : Int) : List Int → List Int
  | [] => []
  | a :: as => (c * a) :: c65_polyScale c as

/-- Convolution product of integer polynomials. -/
def c65_polyMul : List Int → List Int → List Int
  | [], _ => []
  | a :: as, B => c65_polyAdd (c65_polyScale a B) (0 :: c65_polyMul as B)

/-- Power of an integer polynomial. -/
def c65_polyPow (A : List Int) : Nat → List Int
  | 0 => [1]
  | k + 1 => c65_polyMul A (c65_polyPow A k)

/-- Formal derivative helper with explicit index `idx`. -/
def c65_polyDerivAux : Nat → List Int → List Int
  | _, [] => []
  | idx, c :: cs => ((idx : Int) * c) :: c65_polyDerivAux (idx + 1) cs

/-- Formal derivative of an integer polynomial. -/
def c65_polyDeriv : List Int → List Int
  | [] => []
  | _ :: cs => c65_polyDerivAux 1 cs

/-- Bounded Hermite differential sum `I_fuel(G) = G + G' + G'' + ...`. -/
def c65_hermiteI : Nat → List Int → List Int
  | 0, G => G
  | k + 1, G => c65_polyAdd G (c65_hermiteI k (c65_polyDeriv G))

/-- Horner evaluation of an integer polynomial at `x : Int`. -/
def c65_polyEval : List Int → Int → Int
  | [], _ => 0
  | c :: cs, x => c + x * c65_polyEval cs x

/-- Integer factorial. -/
def c65_fact : Nat → Int
  | 0 => 1
  | k + 1 => ((k + 1 : Nat) : Int) * c65_fact k

/-- Remove column `col` from a row list. -/
def c65_dropCol : Nat → List Int → List Int
  | _, [] => []
  | 0, _ :: xs => xs
  | c + 1, x :: xs => x :: c65_dropCol c xs

/-- Cofactor expansion loop along top row `r0` against minor rows `rest`. -/
def c65_detRowLoop (rest : List (List Int)) : Nat → Int → List Int → (List (List Int) → Int) → Int
  | _, _, [], _ => 0
  | col, sgn, x :: xs, recDet =>
    sgn * x * recDet (rest.map (c65_dropCol col)) + c65_detRowLoop rest (col + 1) (-sgn) xs recDet

/-- Structural recursion determinant over `fuel = M.length`. -/
def c65_detFuel : Nat → List (List Int) → Int
  | 0, _ => 1
  | _ + 1, [] => 1
  | fuel + 1, r0 :: rest => c65_detRowLoop rest 0 1 r0 (c65_detFuel fuel)

/-- Square matrix integer determinant. -/
def c65_det (M : List (List Int)) : Int :=
  c65_detFuel M.length M

/-- Build Hermite-Mahler auxiliary polynomial `∏_{l=0}^n (d_r t - l u_r)^{if l=i then m-1 else m}`. -/
def c65_hmAux (m i : Nat) (u_r d_r : Int) : Nat → List Int
  | 0 => c65_polyPow [0, d_r] (if Nat.beq 0 i then m - 1 else m)
  | l + 1 =>
    c65_polyMul (c65_hmAux m i u_r d_r l)
      (c65_polyPow [-(((l + 1 : Nat) : Int) * u_r), d_r] (if Nat.beq (l + 1) i then m - 1 else m))

/-- Concrete `2 × 2` Hermite–Mahler simultaneous Padé integer matrix for `(n=1, m=3, r=1)`. -/
def c65_mat : List (List Int) :=
  [[(c65_polyEval (c65_hermiteI 6 (c65_hmAux 3 0 1 1 1)) 0) / (c65_fact 2), (c65_polyEval (c65_hermiteI 6 (c65_hmAux 3 0 1 1 1)) 1) / (c65_fact 2)], [(c65_polyEval (c65_hermiteI 6 (c65_hmAux 3 1 1 1 1)) 0) / (c65_fact 2), (c65_polyEval (c65_hermiteI 6 (c65_hmAux 3 1 1 1 1)) 1) / (c65_fact 2)]]


/-- Proposition certified in isolated subprocess `Chunk65`. -/
abbrev Chunk65Stmt : Prop :=
  c65_polyEq (c65_polySub (c65_hermiteI 6 (c65_hmAux 3 0 1 1 1)) (c65_polyDeriv (c65_hermiteI 6 (c65_hmAux 3 0 1 1 1)))) (c65_hmAux 3 0 1 1 1) = true ∧
  c65_intEq (c65_det c65_mat) (-1) = true ∧
  c65_intNonZero (c65_det c65_mat) = true

/-- Zero-axiom (`[]`) kernel-reduced certificate for `Chunk65Stmt`. -/
theorem chunk65_cert : Chunk65Stmt :=
  ⟨rfl, rfl, rfl⟩

end DiophantineParanoid.Chunks
