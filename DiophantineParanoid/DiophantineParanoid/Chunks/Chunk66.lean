/-!
# Hot-Loaded Isolated Certificate Module `Chunk66`

Process-isolated kernel certificate row `66` (`0` axioms):
Sprint 21 Hermite–Mahler simultaneous Padé `(n=1, m=5, r=1)` ODE & non-zero determinant `det = -1 ≠ 0`.
-/

namespace DiophantineParanoid.Chunks

/-- Pure zero-axiom (`[]`) integer equality test via `Int.decEq`. -/
def c66_intEq (a b : Int) : Bool :=
  decide (a = b)

/-- Pure zero-axiom (`[]`) strict integer positivity test (`z > 0`) via disjoint constructors. -/
def c66_intPos (z : Int) : Bool :=
  match z with
  | Int.ofNat 0 => false
  | Int.ofNat (_ + 1) => true
  | Int.negSucc _ => false

/-- Pure zero-axiom (`[]`) integer non-zero test (`z ≠ 0`) via disjoint constructors. -/
def c66_intNonZero (z : Int) : Bool :=
  match z with
  | Int.ofNat 0 => false
  | Int.ofNat (_ + 1) => true
  | Int.negSucc _ => true

/-- Check whether all entries of `List Int` are zero (`[]` axioms). -/
def c66_listAllZero : List Int → Bool
  | [] => true
  | x :: xs => (c66_intEq x 0) && (c66_listAllZero xs)

/-- Structural list-of-Int polynomial equality test (`[]` axioms). -/
def c66_polyEq : List Int → List Int → Bool
  | [], ys => c66_listAllZero ys
  | a :: as, [] => (c66_intEq a 0) && (c66_listAllZero as)
  | a :: as, b :: bs => (c66_intEq a b) && (c66_polyEq as bs)

/-- Pointwise integer polynomial addition. -/
def c66_polyAdd : List Int → List Int → List Int
  | [], qs => qs
  | ps, [] => ps
  | a :: as, b :: bs => (a + b) :: c66_polyAdd as bs

/-- Pointwise integer polynomial subtraction. -/
def c66_polySub : List Int → List Int → List Int
  | [], [] => []
  | [], b :: bs => (-b) :: c66_polySub [] bs
  | a :: as, [] => a :: as
  | a :: as, b :: bs => (a - b) :: c66_polySub as bs

/-- Scalar multiplication of an integer polynomial. -/
def c66_polyScale (c : Int) : List Int → List Int
  | [] => []
  | a :: as => (c * a) :: c66_polyScale c as

/-- Convolution product of integer polynomials. -/
def c66_polyMul : List Int → List Int → List Int
  | [], _ => []
  | a :: as, B => c66_polyAdd (c66_polyScale a B) (0 :: c66_polyMul as B)

/-- Power of an integer polynomial. -/
def c66_polyPow (A : List Int) : Nat → List Int
  | 0 => [1]
  | k + 1 => c66_polyMul A (c66_polyPow A k)

/-- Formal derivative helper with explicit index `idx`. -/
def c66_polyDerivAux : Nat → List Int → List Int
  | _, [] => []
  | idx, c :: cs => ((idx : Int) * c) :: c66_polyDerivAux (idx + 1) cs

/-- Formal derivative of an integer polynomial. -/
def c66_polyDeriv : List Int → List Int
  | [] => []
  | _ :: cs => c66_polyDerivAux 1 cs

/-- Bounded Hermite differential sum `I_fuel(G) = G + G' + G'' + ...`. -/
def c66_hermiteI : Nat → List Int → List Int
  | 0, G => G
  | k + 1, G => c66_polyAdd G (c66_hermiteI k (c66_polyDeriv G))

/-- Horner evaluation of an integer polynomial at `x : Int`. -/
def c66_polyEval : List Int → Int → Int
  | [], _ => 0
  | c :: cs, x => c + x * c66_polyEval cs x

/-- Integer factorial. -/
def c66_fact : Nat → Int
  | 0 => 1
  | k + 1 => ((k + 1 : Nat) : Int) * c66_fact k

/-- Remove column `col` from a row list. -/
def c66_dropCol : Nat → List Int → List Int
  | _, [] => []
  | 0, _ :: xs => xs
  | c + 1, x :: xs => x :: c66_dropCol c xs

/-- Cofactor expansion loop along top row `r0` against minor rows `rest`. -/
def c66_detRowLoop (rest : List (List Int)) : Nat → Int → List Int → (List (List Int) → Int) → Int
  | _, _, [], _ => 0
  | col, sgn, x :: xs, recDet =>
    sgn * x * recDet (rest.map (c66_dropCol col)) + c66_detRowLoop rest (col + 1) (-sgn) xs recDet

/-- Structural recursion determinant over `fuel = M.length`. -/
def c66_detFuel : Nat → List (List Int) → Int
  | 0, _ => 1
  | _ + 1, [] => 1
  | fuel + 1, r0 :: rest => c66_detRowLoop rest 0 1 r0 (c66_detFuel fuel)

/-- Square matrix integer determinant. -/
def c66_det (M : List (List Int)) : Int :=
  c66_detFuel M.length M

/-- Build Hermite-Mahler auxiliary polynomial `∏_{l=0}^n (d_r t - l u_r)^{if l=i then m-1 else m}`. -/
def c66_hmAux (m i : Nat) (u_r d_r : Int) : Nat → List Int
  | 0 => c66_polyPow [0, d_r] (if Nat.beq 0 i then m - 1 else m)
  | l + 1 =>
    c66_polyMul (c66_hmAux m i u_r d_r l)
      (c66_polyPow [-(((l + 1 : Nat) : Int) * u_r), d_r] (if Nat.beq (l + 1) i then m - 1 else m))

/-- Concrete `2 × 2` Hermite–Mahler simultaneous Padé integer matrix for `(n=1, m=5, r=1)`. -/
def c66_mat : List (List Int) :=
  [[(c66_polyEval (c66_hermiteI 10 (c66_hmAux 5 0 1 1 1)) 0) / (c66_fact 4), (c66_polyEval (c66_hermiteI 10 (c66_hmAux 5 0 1 1 1)) 1) / (c66_fact 4)], [(c66_polyEval (c66_hermiteI 10 (c66_hmAux 5 1 1 1 1)) 0) / (c66_fact 4), (c66_polyEval (c66_hermiteI 10 (c66_hmAux 5 1 1 1 1)) 1) / (c66_fact 4)]]

/-- Structural `List Int` indexing (`[]` axioms). -/
def c66_nthInt : List Int → Nat → Int
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, k + 1 => c66_nthInt xs k

/-- Structural `List (List Int)` row indexing (`[]` axioms). -/
def c66_nthRow : List (List Int) → Nat → List Int
  | [], _ => []
  | r :: _, 0 => r
  | _ :: rs, k + 1 => c66_nthRow rs k

/-- Check off-diagonal mod-5 vanishing on row 0, col 1. -/
def c66_offDiagMod5Zero : Bool :=
  c66_intEq ((c66_nthInt (c66_nthRow c66_mat 0) 1) % 5) 0

/-- Proposition certified in isolated subprocess `Chunk66`. -/
abbrev Chunk66Stmt : Prop :=
  c66_polyEq (c66_polySub (c66_hermiteI 10 (c66_hmAux 5 0 1 1 1)) (c66_polyDeriv (c66_hermiteI 10 (c66_hmAux 5 0 1 1 1)))) (c66_hmAux 5 0 1 1 1) = true ∧
  c66_intEq (c66_det c66_mat) (-1) = true ∧
  c66_intNonZero (c66_det c66_mat) = true ∧
  c66_offDiagMod5Zero = true

/-- Zero-axiom (`[]`) kernel-reduced certificate for `Chunk66Stmt`. -/
theorem chunk66_cert : Chunk66Stmt :=
  ⟨rfl, rfl, rfl, rfl⟩

end DiophantineParanoid.Chunks
