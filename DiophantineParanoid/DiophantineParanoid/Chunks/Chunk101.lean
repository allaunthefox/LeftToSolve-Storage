/-!
# Hot-Loaded Isolated Certificate Module `Chunk101`

Process-isolated kernel certificate row `101` (`0` axioms):
Sprint 24 confluent `6 × 6` Wronskian determinant `det = 8503056 ≠ 0` (`deg = [1, 1, 1]`).
-/

namespace DiophantineParanoid.Chunks

/-- Pure zero-axiom (`[]`) integer equality test via `Int.decEq`. -/
def c101_intEq (a b : Int) : Bool :=
  decide (a = b)

/-- Pure zero-axiom (`[]`) strict integer positivity test (`z > 0`) via disjoint constructors. -/
def c101_intPos (z : Int) : Bool :=
  match z with
  | Int.ofNat 0 => false
  | Int.ofNat (_ + 1) => true
  | Int.negSucc _ => false

/-- Pure zero-axiom (`[]`) integer non-zero test (`z ≠ 0`) via disjoint constructors. -/
def c101_intNonZero (z : Int) : Bool :=
  match z with
  | Int.ofNat 0 => false
  | Int.ofNat (_ + 1) => true
  | Int.negSucc _ => true

/-- Check whether all entries of `List Int` are zero (`[]` axioms). -/
def c101_listAllZero : List Int → Bool
  | [] => true
  | x :: xs => (c101_intEq x 0) && (c101_listAllZero xs)

/-- Structural list-of-Int polynomial equality test (`[]` axioms). -/
def c101_polyEq : List Int → List Int → Bool
  | [], ys => c101_listAllZero ys
  | a :: as, [] => (c101_intEq a 0) && (c101_listAllZero as)
  | a :: as, b :: bs => (c101_intEq a b) && (c101_polyEq as bs)

/-- Pointwise integer polynomial addition. -/
def c101_polyAdd : List Int → List Int → List Int
  | [], qs => qs
  | ps, [] => ps
  | a :: as, b :: bs => (a + b) :: c101_polyAdd as bs

/-- Pointwise integer polynomial subtraction. -/
def c101_polySub : List Int → List Int → List Int
  | [], [] => []
  | [], b :: bs => (-b) :: c101_polySub [] bs
  | a :: as, [] => a :: as
  | a :: as, b :: bs => (a - b) :: c101_polySub as bs

/-- Scalar multiplication of an integer polynomial. -/
def c101_polyScale (c : Int) : List Int → List Int
  | [] => []
  | a :: as => (c * a) :: c101_polyScale c as

/-- Convolution product of integer polynomials. -/
def c101_polyMul : List Int → List Int → List Int
  | [], _ => []
  | a :: as, B => c101_polyAdd (c101_polyScale a B) (0 :: c101_polyMul as B)

/-- Power of an integer polynomial. -/
def c101_polyPow (A : List Int) : Nat → List Int
  | 0 => [1]
  | k + 1 => c101_polyMul A (c101_polyPow A k)

/-- Formal derivative helper with explicit index `idx`. -/
def c101_polyDerivAux : Nat → List Int → List Int
  | _, [] => []
  | idx, c :: cs => ((idx : Int) * c) :: c101_polyDerivAux (idx + 1) cs

/-- Formal derivative of an integer polynomial. -/
def c101_polyDeriv : List Int → List Int
  | [] => []
  | _ :: cs => c101_polyDerivAux 1 cs

/-- Bounded Hermite differential sum `I_fuel(G) = G + G' + G'' + ...`. -/
def c101_hermiteI : Nat → List Int → List Int
  | 0, G => G
  | k + 1, G => c101_polyAdd G (c101_hermiteI k (c101_polyDeriv G))

/-- Horner evaluation of an integer polynomial at `x : Int`. -/
def c101_polyEval : List Int → Int → Int
  | [], _ => 0
  | c :: cs, x => c + x * c101_polyEval cs x

/-- Integer factorial. -/
def c101_fact : Nat → Int
  | 0 => 1
  | k + 1 => ((k + 1 : Nat) : Int) * c101_fact k

/-- Remove column `col` from a row list. -/
def c101_dropCol : Nat → List Int → List Int
  | _, [] => []
  | 0, _ :: xs => xs
  | c + 1, x :: xs => x :: c101_dropCol c xs

/-- Cofactor expansion loop along top row `r0` against minor rows `rest`. -/
def c101_detRowLoop (rest : List (List Int)) : Nat → Int → List Int → (List (List Int) → Int) → Int
  | _, _, [], _ => 0
  | col, sgn, x :: xs, recDet =>
    sgn * x * recDet (rest.map (c101_dropCol col)) + c101_detRowLoop rest (col + 1) (-sgn) xs recDet

/-- Structural recursion determinant over `fuel = M.length`. -/
def c101_detFuel : Nat → List (List Int) → Int
  | 0, _ => 1
  | _ + 1, [] => 1
  | fuel + 1, r0 :: rest => c101_detRowLoop rest 0 1 r0 (c101_detFuel fuel)

/-- Square matrix integer determinant. -/
def c101_det (M : List (List Int)) : Int :=
  c101_detFuel M.length M

/-- Build Hermite-Mahler auxiliary polynomial `∏_{l=0}^n (d_r t - l u_r)^{if l=i then m-1 else m}`. -/
def c101_hmAux (m i : Nat) (u_r d_r : Int) : Nat → List Int
  | 0 => c101_polyPow [0, d_r] (if Nat.beq 0 i then m - 1 else m)
  | l + 1 =>
    c101_polyMul (c101_hmAux m i u_r d_r l)
      (c101_polyPow [-(((l + 1 : Nat) : Int) * u_r), d_r] (if Nat.beq (l + 1) i then m - 1 else m))

/-- Binomial `C(n, k)` as `Int`. -/
def c101_binom : Nat → Nat → Int
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => c101_binom n k + c101_binom n (k + 1)

/-- Confluent Wronskian matrix entry `j! * C(t, j) * β^{t - j}` (`0` if `t < j`). -/
def c101_cwEntry (t : Nat) (beta : Int) (j : Nat) : Int :=
  if t < j then 0
  else (c101_fact j) * (c101_binom t j) * (beta ^ (t - j))

/-- Expand `(β, deg)` pairs into flat `(β, j)` column specs (`0 ≤ j ≤ deg`). -/
def c101_expandCols : List (Int × Nat) → List (Int × Nat)
  | [] => []
  | (b, d) :: rest =>
    (List.range (d + 1)).map (fun j => (b, j)) ++ c101_expandCols rest

/-- Build full `N × N` confluent Wronskian matrix from `(β, deg)` specs. -/
def c101_cwMat (specs : List (Int × Nat)) : List (List Int) :=
  let cols := c101_expandCols specs
  (List.range cols.length).map (fun t => cols.map (fun bj => c101_cwEntry t bj.1 bj.2))

/-- Confluent 3-frequency multiplicity-`2` (`deg = 1`) `6 × 6` Wronskian specs. -/
def c101_specs : List (Int × Nat) := [(-2, 1), (1, 1), (4, 1)]

/-- Proposition certified in isolated subprocess `Chunk101`. -/
abbrev Chunk101Stmt : Prop :=
  c101_intEq (c101_det (c101_cwMat c101_specs)) (8503056) = true ∧
  c101_intNonZero (c101_det (c101_cwMat c101_specs)) = true

/-- Zero-axiom (`[]`) kernel-reduced certificate for `Chunk101Stmt`. -/
theorem chunk101_cert : Chunk101Stmt :=
  ⟨rfl, rfl⟩

end DiophantineParanoid.Chunks
