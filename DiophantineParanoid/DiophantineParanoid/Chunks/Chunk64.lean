/-!
# Hot-Loaded Isolated Certificate Module `Chunk64`

Process-isolated kernel certificate row `64` (`0` axioms):
Sprint 21 Hermite–Mahler simultaneous Padé `(n=1, m=2, r=1)` ODE & non-zero determinant `det = 1 ≠ 0`.
-/

namespace DiophantineParanoid.Chunks

/-- Pure zero-axiom (`[]`) integer equality test via `Int.decEq`. -/
def c64_intEq (a b : Int) : Bool :=
  decide (a = b)

/-- Pure zero-axiom (`[]`) strict integer positivity test (`z > 0`) via disjoint constructors. -/
def c64_intPos (z : Int) : Bool :=
  match z with
  | Int.ofNat 0 => false
  | Int.ofNat (_ + 1) => true
  | Int.negSucc _ => false

/-- Pure zero-axiom (`[]`) integer non-zero test (`z ≠ 0`) via disjoint constructors. -/
def c64_intNonZero (z : Int) : Bool :=
  match z with
  | Int.ofNat 0 => false
  | Int.ofNat (_ + 1) => true
  | Int.negSucc _ => true

/-- Check whether all entries of `List Int` are zero (`[]` axioms). -/
def c64_listAllZero : List Int → Bool
  | [] => true
  | x :: xs => (c64_intEq x 0) && (c64_listAllZero xs)

/-- Structural list-of-Int polynomial equality test (`[]` axioms). -/
def c64_polyEq : List Int → List Int → Bool
  | [], ys => c64_listAllZero ys
  | a :: as, [] => (c64_intEq a 0) && (c64_listAllZero as)
  | a :: as, b :: bs => (c64_intEq a b) && (c64_polyEq as bs)

/-- Pointwise integer polynomial addition. -/
def c64_polyAdd : List Int → List Int → List Int
  | [], qs => qs
  | ps, [] => ps
  | a :: as, b :: bs => (a + b) :: c64_polyAdd as bs

/-- Pointwise integer polynomial subtraction. -/
def c64_polySub : List Int → List Int → List Int
  | [], [] => []
  | [], b :: bs => (-b) :: c64_polySub [] bs
  | a :: as, [] => a :: as
  | a :: as, b :: bs => (a - b) :: c64_polySub as bs

/-- Scalar multiplication of an integer polynomial. -/
def c64_polyScale (c : Int) : List Int → List Int
  | [] => []
  | a :: as => (c * a) :: c64_polyScale c as

/-- Convolution product of integer polynomials. -/
def c64_polyMul : List Int → List Int → List Int
  | [], _ => []
  | a :: as, B => c64_polyAdd (c64_polyScale a B) (0 :: c64_polyMul as B)

/-- Power of an integer polynomial. -/
def c64_polyPow (A : List Int) : Nat → List Int
  | 0 => [1]
  | k + 1 => c64_polyMul A (c64_polyPow A k)

/-- Formal derivative helper with explicit index `idx`. -/
def c64_polyDerivAux : Nat → List Int → List Int
  | _, [] => []
  | idx, c :: cs => ((idx : Int) * c) :: c64_polyDerivAux (idx + 1) cs

/-- Formal derivative of an integer polynomial. -/
def c64_polyDeriv : List Int → List Int
  | [] => []
  | _ :: cs => c64_polyDerivAux 1 cs

/-- Bounded Hermite differential sum `I_fuel(G) = G + G' + G'' + ...`. -/
def c64_hermiteI : Nat → List Int → List Int
  | 0, G => G
  | k + 1, G => c64_polyAdd G (c64_hermiteI k (c64_polyDeriv G))

/-- Horner evaluation of an integer polynomial at `x : Int`. -/
def c64_polyEval : List Int → Int → Int
  | [], _ => 0
  | c :: cs, x => c + x * c64_polyEval cs x

/-- Integer factorial. -/
def c64_fact : Nat → Int
  | 0 => 1
  | k + 1 => ((k + 1 : Nat) : Int) * c64_fact k

/-- Remove column `col` from a row list. -/
def c64_dropCol : Nat → List Int → List Int
  | _, [] => []
  | 0, _ :: xs => xs
  | c + 1, x :: xs => x :: c64_dropCol c xs

/-- Cofactor expansion loop along top row `r0` against minor rows `rest`. -/
def c64_detRowLoop (rest : List (List Int)) : Nat → Int → List Int → (List (List Int) → Int) → Int
  | _, _, [], _ => 0
  | col, sgn, x :: xs, recDet =>
    sgn * x * recDet (rest.map (c64_dropCol col)) + c64_detRowLoop rest (col + 1) (-sgn) xs recDet

/-- Structural recursion determinant over `fuel = M.length`. -/
def c64_detFuel : Nat → List (List Int) → Int
  | 0, _ => 1
  | _ + 1, [] => 1
  | fuel + 1, r0 :: rest => c64_detRowLoop rest 0 1 r0 (c64_detFuel fuel)

/-- Square matrix integer determinant. -/
def c64_det (M : List (List Int)) : Int :=
  c64_detFuel M.length M

/-- Build Hermite-Mahler auxiliary polynomial `∏_{l=0}^n (d_r t - l u_r)^{if l=i then m-1 else m}`. -/
def c64_hmAux (m i : Nat) (u_r d_r : Int) : Nat → List Int
  | 0 => c64_polyPow [0, d_r] (if Nat.beq 0 i then m - 1 else m)
  | l + 1 =>
    c64_polyMul (c64_hmAux m i u_r d_r l)
      (c64_polyPow [-(((l + 1 : Nat) : Int) * u_r), d_r] (if Nat.beq (l + 1) i then m - 1 else m))

/-- Concrete `2 × 2` Hermite–Mahler simultaneous Padé integer matrix for `(n=1, m=2, r=1)`. -/
def c64_mat : List (List Int) :=
  [[(c64_polyEval (c64_hermiteI 4 (c64_hmAux 2 0 1 1 1)) 0) / (c64_fact 1), (c64_polyEval (c64_hermiteI 4 (c64_hmAux 2 0 1 1 1)) 1) / (c64_fact 1)], [(c64_polyEval (c64_hermiteI 4 (c64_hmAux 2 1 1 1 1)) 0) / (c64_fact 1), (c64_polyEval (c64_hermiteI 4 (c64_hmAux 2 1 1 1 1)) 1) / (c64_fact 1)]]


/-- Proposition certified in isolated subprocess `Chunk64`. -/
abbrev Chunk64Stmt : Prop :=
  c64_polyEq (c64_polySub (c64_hermiteI 4 (c64_hmAux 2 0 1 1 1)) (c64_polyDeriv (c64_hermiteI 4 (c64_hmAux 2 0 1 1 1)))) (c64_hmAux 2 0 1 1 1) = true ∧
  c64_intEq (c64_det c64_mat) (1) = true ∧
  c64_intNonZero (c64_det c64_mat) = true

/-- Zero-axiom (`[]`) kernel-reduced certificate for `Chunk64Stmt`. -/
theorem chunk64_cert : Chunk64Stmt :=
  ⟨rfl, rfl, rfl⟩

end DiophantineParanoid.Chunks
