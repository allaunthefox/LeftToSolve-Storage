/-!
# Hot-Loaded Isolated Certificate Module `Chunk100`

Process-isolated kernel certificate row `100` (`0` axioms):
Sprint 24 3-logarithm Baker–Wüstholz lattice frequency Vandermonde `6 × 6` determinant `= 587865600 ≠ 0`.
-/

namespace DiophantineParanoid.Chunks

/-- Pure zero-axiom (`[]`) integer equality test via `Int.decEq`. -/
def c100_intEq (a b : Int) : Bool :=
  decide (a = b)

/-- Pure zero-axiom (`[]`) strict integer positivity test (`z > 0`) via disjoint constructors. -/
def c100_intPos (z : Int) : Bool :=
  match z with
  | Int.ofNat 0 => false
  | Int.ofNat (_ + 1) => true
  | Int.negSucc _ => false

/-- Pure zero-axiom (`[]`) integer non-zero test (`z ≠ 0`) via disjoint constructors. -/
def c100_intNonZero (z : Int) : Bool :=
  match z with
  | Int.ofNat 0 => false
  | Int.ofNat (_ + 1) => true
  | Int.negSucc _ => true

/-- Check whether all entries of `List Int` are zero (`[]` axioms). -/
def c100_listAllZero : List Int → Bool
  | [] => true
  | x :: xs => (c100_intEq x 0) && (c100_listAllZero xs)

/-- Structural list-of-Int polynomial equality test (`[]` axioms). -/
def c100_polyEq : List Int → List Int → Bool
  | [], ys => c100_listAllZero ys
  | a :: as, [] => (c100_intEq a 0) && (c100_listAllZero as)
  | a :: as, b :: bs => (c100_intEq a b) && (c100_polyEq as bs)

/-- Pointwise integer polynomial addition. -/
def c100_polyAdd : List Int → List Int → List Int
  | [], qs => qs
  | ps, [] => ps
  | a :: as, b :: bs => (a + b) :: c100_polyAdd as bs

/-- Pointwise integer polynomial subtraction. -/
def c100_polySub : List Int → List Int → List Int
  | [], [] => []
  | [], b :: bs => (-b) :: c100_polySub [] bs
  | a :: as, [] => a :: as
  | a :: as, b :: bs => (a - b) :: c100_polySub as bs

/-- Scalar multiplication of an integer polynomial. -/
def c100_polyScale (c : Int) : List Int → List Int
  | [] => []
  | a :: as => (c * a) :: c100_polyScale c as

/-- Convolution product of integer polynomials. -/
def c100_polyMul : List Int → List Int → List Int
  | [], _ => []
  | a :: as, B => c100_polyAdd (c100_polyScale a B) (0 :: c100_polyMul as B)

/-- Power of an integer polynomial. -/
def c100_polyPow (A : List Int) : Nat → List Int
  | 0 => [1]
  | k + 1 => c100_polyMul A (c100_polyPow A k)

/-- Formal derivative helper with explicit index `idx`. -/
def c100_polyDerivAux : Nat → List Int → List Int
  | _, [] => []
  | idx, c :: cs => ((idx : Int) * c) :: c100_polyDerivAux (idx + 1) cs

/-- Formal derivative of an integer polynomial. -/
def c100_polyDeriv : List Int → List Int
  | [] => []
  | _ :: cs => c100_polyDerivAux 1 cs

/-- Bounded Hermite differential sum `I_fuel(G) = G + G' + G'' + ...`. -/
def c100_hermiteI : Nat → List Int → List Int
  | 0, G => G
  | k + 1, G => c100_polyAdd G (c100_hermiteI k (c100_polyDeriv G))

/-- Horner evaluation of an integer polynomial at `x : Int`. -/
def c100_polyEval : List Int → Int → Int
  | [], _ => 0
  | c :: cs, x => c + x * c100_polyEval cs x

/-- Integer factorial. -/
def c100_fact : Nat → Int
  | 0 => 1
  | k + 1 => ((k + 1 : Nat) : Int) * c100_fact k

/-- Remove column `col` from a row list. -/
def c100_dropCol : Nat → List Int → List Int
  | _, [] => []
  | 0, _ :: xs => xs
  | c + 1, x :: xs => x :: c100_dropCol c xs

/-- Cofactor expansion loop along top row `r0` against minor rows `rest`. -/
def c100_detRowLoop (rest : List (List Int)) : Nat → Int → List Int → (List (List Int) → Int) → Int
  | _, _, [], _ => 0
  | col, sgn, x :: xs, recDet =>
    sgn * x * recDet (rest.map (c100_dropCol col)) + c100_detRowLoop rest (col + 1) (-sgn) xs recDet

/-- Structural recursion determinant over `fuel = M.length`. -/
def c100_detFuel : Nat → List (List Int) → Int
  | 0, _ => 1
  | _ + 1, [] => 1
  | fuel + 1, r0 :: rest => c100_detRowLoop rest 0 1 r0 (c100_detFuel fuel)

/-- Square matrix integer determinant. -/
def c100_det (M : List (List Int)) : Int :=
  c100_detFuel M.length M

/-- Build Hermite-Mahler auxiliary polynomial `∏_{l=0}^n (d_r t - l u_r)^{if l=i then m-1 else m}`. -/
def c100_hmAux (m i : Nat) (u_r d_r : Int) : Nat → List Int
  | 0 => c100_polyPow [0, d_r] (if Nat.beq 0 i then m - 1 else m)
  | l + 1 =>
    c100_polyMul (c100_hmAux m i u_r d_r l)
      (c100_polyPow [-(((l + 1 : Nat) : Int) * u_r), d_r] (if Nat.beq (l + 1) i then m - 1 else m))

/-- Binomial `C(n, k)` as `Int`. -/
def c100_binom : Nat → Nat → Int
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => c100_binom n k + c100_binom n (k + 1)

/-- Confluent Wronskian matrix entry `j! * C(t, j) * β^{t - j}` (`0` if `t < j`). -/
def c100_cwEntry (t : Nat) (beta : Int) (j : Nat) : Int :=
  if t < j then 0
  else (c100_fact j) * (c100_binom t j) * (beta ^ (t - j))

/-- Expand `(β, deg)` pairs into flat `(β, j)` column specs (`0 ≤ j ≤ deg`). -/
def c100_expandCols : List (Int × Nat) → List (Int × Nat)
  | [] => []
  | (b, d) :: rest =>
    (List.range (d + 1)).map (fun j => (b, j)) ++ c100_expandCols rest

/-- Build full `N × N` confluent Wronskian matrix from `(β, deg)` specs. -/
def c100_cwMat (specs : List (Int × Nat)) : List (List Int) :=
  let cols := c100_expandCols specs
  (List.range cols.length).map (fun t => cols.map (fun bj => c100_cwEntry t bj.1 bj.2))

/-- 6 distinct 3-logarithm lattice frequencies from `{0, 1} × {0, 1} × {0, 1}` with weights `(1, 3, 9)`. -/
def c100_specs : List (Int × Nat) := [(0, 0), (1, 0), (3, 0), (4, 0), (9, 0), (10, 0)]

/-- Proposition certified in isolated subprocess `Chunk100`. -/
abbrev Chunk100Stmt : Prop :=
  c100_intEq (c100_det (c100_cwMat c100_specs)) (587865600) = true ∧
  c100_intNonZero (c100_det (c100_cwMat c100_specs)) = true

/-- Zero-axiom (`[]`) kernel-reduced certificate for `Chunk100Stmt`. -/
theorem chunk100_cert : Chunk100Stmt :=
  ⟨rfl, rfl⟩

end DiophantineParanoid.Chunks
