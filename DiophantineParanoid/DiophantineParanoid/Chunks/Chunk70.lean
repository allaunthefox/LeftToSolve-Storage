/-!
# Hot-Loaded Isolated Certificate Module `Chunk70`

Process-isolated kernel certificate row `70` (`0` axioms):
Sprint 21 Hermite–Mahler simultaneous Padé `(n=2, m=5, r=1)` ODE & non-zero determinant `det = -1024 ≠ 0`.
-/

namespace DiophantineParanoid.Chunks

/-- Pure zero-axiom (`[]`) integer equality test via `Int.decEq`. -/
def c70_intEq (a b : Int) : Bool :=
  decide (a = b)

/-- Pure zero-axiom (`[]`) strict integer positivity test (`z > 0`) via disjoint constructors. -/
def c70_intPos (z : Int) : Bool :=
  match z with
  | Int.ofNat 0 => false
  | Int.ofNat (_ + 1) => true
  | Int.negSucc _ => false

/-- Pure zero-axiom (`[]`) integer non-zero test (`z ≠ 0`) via disjoint constructors. -/
def c70_intNonZero (z : Int) : Bool :=
  match z with
  | Int.ofNat 0 => false
  | Int.ofNat (_ + 1) => true
  | Int.negSucc _ => true

/-- Check whether all entries of `List Int` are zero (`[]` axioms). -/
def c70_listAllZero : List Int → Bool
  | [] => true
  | x :: xs => (c70_intEq x 0) && (c70_listAllZero xs)

/-- Structural list-of-Int polynomial equality test (`[]` axioms). -/
def c70_polyEq : List Int → List Int → Bool
  | [], ys => c70_listAllZero ys
  | a :: as, [] => (c70_intEq a 0) && (c70_listAllZero as)
  | a :: as, b :: bs => (c70_intEq a b) && (c70_polyEq as bs)

/-- Pointwise integer polynomial addition. -/
def c70_polyAdd : List Int → List Int → List Int
  | [], qs => qs
  | ps, [] => ps
  | a :: as, b :: bs => (a + b) :: c70_polyAdd as bs

/-- Pointwise integer polynomial subtraction. -/
def c70_polySub : List Int → List Int → List Int
  | [], [] => []
  | [], b :: bs => (-b) :: c70_polySub [] bs
  | a :: as, [] => a :: as
  | a :: as, b :: bs => (a - b) :: c70_polySub as bs

/-- Scalar multiplication of an integer polynomial. -/
def c70_polyScale (c : Int) : List Int → List Int
  | [] => []
  | a :: as => (c * a) :: c70_polyScale c as

/-- Convolution product of integer polynomials. -/
def c70_polyMul : List Int → List Int → List Int
  | [], _ => []
  | a :: as, B => c70_polyAdd (c70_polyScale a B) (0 :: c70_polyMul as B)

/-- Power of an integer polynomial. -/
def c70_polyPow (A : List Int) : Nat → List Int
  | 0 => [1]
  | k + 1 => c70_polyMul A (c70_polyPow A k)

/-- Formal derivative helper with explicit index `idx`. -/
def c70_polyDerivAux : Nat → List Int → List Int
  | _, [] => []
  | idx, c :: cs => ((idx : Int) * c) :: c70_polyDerivAux (idx + 1) cs

/-- Formal derivative of an integer polynomial. -/
def c70_polyDeriv : List Int → List Int
  | [] => []
  | _ :: cs => c70_polyDerivAux 1 cs

/-- Bounded Hermite differential sum `I_fuel(G) = G + G' + G'' + ...`. -/
def c70_hermiteI : Nat → List Int → List Int
  | 0, G => G
  | k + 1, G => c70_polyAdd G (c70_hermiteI k (c70_polyDeriv G))

/-- Horner evaluation of an integer polynomial at `x : Int`. -/
def c70_polyEval : List Int → Int → Int
  | [], _ => 0
  | c :: cs, x => c + x * c70_polyEval cs x

/-- Integer factorial. -/
def c70_fact : Nat → Int
  | 0 => 1
  | k + 1 => ((k + 1 : Nat) : Int) * c70_fact k

/-- Remove column `col` from a row list. -/
def c70_dropCol : Nat → List Int → List Int
  | _, [] => []
  | 0, _ :: xs => xs
  | c + 1, x :: xs => x :: c70_dropCol c xs

/-- Cofactor expansion loop along top row `r0` against minor rows `rest`. -/
def c70_detRowLoop (rest : List (List Int)) : Nat → Int → List Int → (List (List Int) → Int) → Int
  | _, _, [], _ => 0
  | col, sgn, x :: xs, recDet =>
    sgn * x * recDet (rest.map (c70_dropCol col)) + c70_detRowLoop rest (col + 1) (-sgn) xs recDet

/-- Structural recursion determinant over `fuel = M.length`. -/
def c70_detFuel : Nat → List (List Int) → Int
  | 0, _ => 1
  | _ + 1, [] => 1
  | fuel + 1, r0 :: rest => c70_detRowLoop rest 0 1 r0 (c70_detFuel fuel)

/-- Square matrix integer determinant. -/
def c70_det (M : List (List Int)) : Int :=
  c70_detFuel M.length M

/-- Build Hermite-Mahler auxiliary polynomial `∏_{l=0}^n (d_r t - l u_r)^{if l=i then m-1 else m}`. -/
def c70_hmAux (m i : Nat) (u_r d_r : Int) : Nat → List Int
  | 0 => c70_polyPow [0, d_r] (if Nat.beq 0 i then m - 1 else m)
  | l + 1 =>
    c70_polyMul (c70_hmAux m i u_r d_r l)
      (c70_polyPow [-(((l + 1 : Nat) : Int) * u_r), d_r] (if Nat.beq (l + 1) i then m - 1 else m))

/-- Concrete `3 × 3` Hermite–Mahler simultaneous Padé integer matrix for `(n=2, m=5, r=1)`. -/
def c70_mat : List (List Int) :=
  [[(c70_polyEval (c70_hermiteI 15 (c70_hmAux 5 0 1 1 2)) 0) / (c70_fact 4), (c70_polyEval (c70_hermiteI 15 (c70_hmAux 5 0 1 1 2)) 1) / (c70_fact 4), (c70_polyEval (c70_hermiteI 15 (c70_hmAux 5 0 1 1 2)) 2) / (c70_fact 4)], [(c70_polyEval (c70_hermiteI 15 (c70_hmAux 5 1 1 1 2)) 0) / (c70_fact 4), (c70_polyEval (c70_hermiteI 15 (c70_hmAux 5 1 1 1 2)) 1) / (c70_fact 4), (c70_polyEval (c70_hermiteI 15 (c70_hmAux 5 1 1 1 2)) 2) / (c70_fact 4)], [(c70_polyEval (c70_hermiteI 15 (c70_hmAux 5 2 1 1 2)) 0) / (c70_fact 4), (c70_polyEval (c70_hermiteI 15 (c70_hmAux 5 2 1 1 2)) 1) / (c70_fact 4), (c70_polyEval (c70_hermiteI 15 (c70_hmAux 5 2 1 1 2)) 2) / (c70_fact 4)]]

/-- Structural `List Int` indexing (`[]` axioms). -/
def c70_nthInt : List Int → Nat → Int
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, k + 1 => c70_nthInt xs k

/-- Structural `List (List Int)` row indexing (`[]` axioms). -/
def c70_nthRow : List (List Int) → Nat → List Int
  | [], _ => []
  | r :: _, 0 => r
  | _ :: rs, k + 1 => c70_nthRow rs k

/-- Check off-diagonal mod-5 vanishing on row 0, col 1. -/
def c70_offDiagMod5Zero : Bool :=
  c70_intEq ((c70_nthInt (c70_nthRow c70_mat 0) 1) % 5) 0

/-- Proposition certified in isolated subprocess `Chunk70`. -/
abbrev Chunk70Stmt : Prop :=
  c70_polyEq (c70_polySub (c70_hermiteI 15 (c70_hmAux 5 0 1 1 2)) (c70_polyDeriv (c70_hermiteI 15 (c70_hmAux 5 0 1 1 2)))) (c70_hmAux 5 0 1 1 2) = true ∧
  c70_intEq (c70_det c70_mat) (-1024) = true ∧
  c70_intNonZero (c70_det c70_mat) = true ∧
  c70_offDiagMod5Zero = true

/-- Zero-axiom (`[]`) kernel-reduced certificate for `Chunk70Stmt`. -/
theorem chunk70_cert : Chunk70Stmt :=
  ⟨rfl, rfl, rfl, rfl⟩

end DiophantineParanoid.Chunks
