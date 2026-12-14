/-!
# Hot-Loaded Isolated Certificate Module `Chunk67`

Process-isolated kernel certificate row `67` (`0` axioms):
Sprint 21 Hermite–Mahler simultaneous Padé `(n=2, m=1, r=1)` ODE & non-zero determinant `det = -4 ≠ 0`.
-/

namespace DiophantineParanoid.Chunks

/-- Pure zero-axiom (`[]`) integer equality test via `Int.decEq`. -/
def c67_intEq (a b : Int) : Bool :=
  decide (a = b)

/-- Pure zero-axiom (`[]`) strict integer positivity test (`z > 0`) via disjoint constructors. -/
def c67_intPos (z : Int) : Bool :=
  match z with
  | Int.ofNat 0 => false
  | Int.ofNat (_ + 1) => true
  | Int.negSucc _ => false

/-- Pure zero-axiom (`[]`) integer non-zero test (`z ≠ 0`) via disjoint constructors. -/
def c67_intNonZero (z : Int) : Bool :=
  match z with
  | Int.ofNat 0 => false
  | Int.ofNat (_ + 1) => true
  | Int.negSucc _ => true

/-- Check whether all entries of `List Int` are zero (`[]` axioms). -/
def c67_listAllZero : List Int → Bool
  | [] => true
  | x :: xs => (c67_intEq x 0) && (c67_listAllZero xs)

/-- Structural list-of-Int polynomial equality test (`[]` axioms). -/
def c67_polyEq : List Int → List Int → Bool
  | [], ys => c67_listAllZero ys
  | a :: as, [] => (c67_intEq a 0) && (c67_listAllZero as)
  | a :: as, b :: bs => (c67_intEq a b) && (c67_polyEq as bs)

/-- Pointwise integer polynomial addition. -/
def c67_polyAdd : List Int → List Int → List Int
  | [], qs => qs
  | ps, [] => ps
  | a :: as, b :: bs => (a + b) :: c67_polyAdd as bs

/-- Pointwise integer polynomial subtraction. -/
def c67_polySub : List Int → List Int → List Int
  | [], [] => []
  | [], b :: bs => (-b) :: c67_polySub [] bs
  | a :: as, [] => a :: as
  | a :: as, b :: bs => (a - b) :: c67_polySub as bs

/-- Scalar multiplication of an integer polynomial. -/
def c67_polyScale (c : Int) : List Int → List Int
  | [] => []
  | a :: as => (c * a) :: c67_polyScale c as

/-- Convolution product of integer polynomials. -/
def c67_polyMul : List Int → List Int → List Int
  | [], _ => []
  | a :: as, B => c67_polyAdd (c67_polyScale a B) (0 :: c67_polyMul as B)

/-- Power of an integer polynomial. -/
def c67_polyPow (A : List Int) : Nat → List Int
  | 0 => [1]
  | k + 1 => c67_polyMul A (c67_polyPow A k)

/-- Formal derivative helper with explicit index `idx`. -/
def c67_polyDerivAux : Nat → List Int → List Int
  | _, [] => []
  | idx, c :: cs => ((idx : Int) * c) :: c67_polyDerivAux (idx + 1) cs

/-- Formal derivative of an integer polynomial. -/
def c67_polyDeriv : List Int → List Int
  | [] => []
  | _ :: cs => c67_polyDerivAux 1 cs

/-- Bounded Hermite differential sum `I_fuel(G) = G + G' + G'' + ...`. -/
def c67_hermiteI : Nat → List Int → List Int
  | 0, G => G
  | k + 1, G => c67_polyAdd G (c67_hermiteI k (c67_polyDeriv G))

/-- Horner evaluation of an integer polynomial at `x : Int`. -/
def c67_polyEval : List Int → Int → Int
  | [], _ => 0
  | c :: cs, x => c + x * c67_polyEval cs x

/-- Integer factorial. -/
def c67_fact : Nat → Int
  | 0 => 1
  | k + 1 => ((k + 1 : Nat) : Int) * c67_fact k

/-- Remove column `col` from a row list. -/
def c67_dropCol : Nat → List Int → List Int
  | _, [] => []
  | 0, _ :: xs => xs
  | c + 1, x :: xs => x :: c67_dropCol c xs

/-- Cofactor expansion loop along top row `r0` against minor rows `rest`. -/
def c67_detRowLoop (rest : List (List Int)) : Nat → Int → List Int → (List (List Int) → Int) → Int
  | _, _, [], _ => 0
  | col, sgn, x :: xs, recDet =>
    sgn * x * recDet (rest.map (c67_dropCol col)) + c67_detRowLoop rest (col + 1) (-sgn) xs recDet

/-- Structural recursion determinant over `fuel = M.length`. -/
def c67_detFuel : Nat → List (List Int) → Int
  | 0, _ => 1
  | _ + 1, [] => 1
  | fuel + 1, r0 :: rest => c67_detRowLoop rest 0 1 r0 (c67_detFuel fuel)

/-- Square matrix integer determinant. -/
def c67_det (M : List (List Int)) : Int :=
  c67_detFuel M.length M

/-- Build Hermite-Mahler auxiliary polynomial `∏_{l=0}^n (d_r t - l u_r)^{if l=i then m-1 else m}`. -/
def c67_hmAux (m i : Nat) (u_r d_r : Int) : Nat → List Int
  | 0 => c67_polyPow [0, d_r] (if Nat.beq 0 i then m - 1 else m)
  | l + 1 =>
    c67_polyMul (c67_hmAux m i u_r d_r l)
      (c67_polyPow [-(((l + 1 : Nat) : Int) * u_r), d_r] (if Nat.beq (l + 1) i then m - 1 else m))

/-- Concrete `3 × 3` Hermite–Mahler simultaneous Padé integer matrix for `(n=2, m=1, r=1)`. -/
def c67_mat : List (List Int) :=
  [[(c67_polyEval (c67_hermiteI 3 (c67_hmAux 1 0 1 1 2)) 0) / (c67_fact 0), (c67_polyEval (c67_hermiteI 3 (c67_hmAux 1 0 1 1 2)) 1) / (c67_fact 0), (c67_polyEval (c67_hermiteI 3 (c67_hmAux 1 0 1 1 2)) 2) / (c67_fact 0)], [(c67_polyEval (c67_hermiteI 3 (c67_hmAux 1 1 1 1 2)) 0) / (c67_fact 0), (c67_polyEval (c67_hermiteI 3 (c67_hmAux 1 1 1 1 2)) 1) / (c67_fact 0), (c67_polyEval (c67_hermiteI 3 (c67_hmAux 1 1 1 1 2)) 2) / (c67_fact 0)], [(c67_polyEval (c67_hermiteI 3 (c67_hmAux 1 2 1 1 2)) 0) / (c67_fact 0), (c67_polyEval (c67_hermiteI 3 (c67_hmAux 1 2 1 1 2)) 1) / (c67_fact 0), (c67_polyEval (c67_hermiteI 3 (c67_hmAux 1 2 1 1 2)) 2) / (c67_fact 0)]]


/-- Proposition certified in isolated subprocess `Chunk67`. -/
abbrev Chunk67Stmt : Prop :=
  c67_polyEq (c67_polySub (c67_hermiteI 3 (c67_hmAux 1 0 1 1 2)) (c67_polyDeriv (c67_hermiteI 3 (c67_hmAux 1 0 1 1 2)))) (c67_hmAux 1 0 1 1 2) = true ∧
  c67_intEq (c67_det c67_mat) (-4) = true ∧
  c67_intNonZero (c67_det c67_mat) = true

/-- Zero-axiom (`[]`) kernel-reduced certificate for `Chunk67Stmt`. -/
theorem chunk67_cert : Chunk67Stmt :=
  ⟨rfl, rfl, rfl⟩

end DiophantineParanoid.Chunks
