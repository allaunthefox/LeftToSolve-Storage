/-!
# Hot-Loaded Isolated Certificate Module `Chunk103`

Process-isolated kernel certificate row `103` (`0` axioms):
Sprint 24 mixed-multiplicity `7 × 7` confluent Wronskian `det = 23328 ≠ 0` paired with colliding-frequency `det = 0` negative control.
-/

namespace DiophantineParanoid.Chunks

/-- Pure zero-axiom (`[]`) integer equality test via `Int.decEq`. -/
def c103_intEq (a b : Int) : Bool :=
  decide (a = b)

/-- Pure zero-axiom (`[]`) strict integer positivity test (`z > 0`) via disjoint constructors. -/
def c103_intPos (z : Int) : Bool :=
  match z with
  | Int.ofNat 0 => false
  | Int.ofNat (_ + 1) => true
  | Int.negSucc _ => false

/-- Pure zero-axiom (`[]`) integer non-zero test (`z ≠ 0`) via disjoint constructors. -/
def c103_intNonZero (z : Int) : Bool :=
  match z with
  | Int.ofNat 0 => false
  | Int.ofNat (_ + 1) => true
  | Int.negSucc _ => true

/-- Check whether all entries of `List Int` are zero (`[]` axioms). -/
def c103_listAllZero : List Int → Bool
  | [] => true
  | x :: xs => (c103_intEq x 0) && (c103_listAllZero xs)

/-- Structural list-of-Int polynomial equality test (`[]` axioms). -/
def c103_polyEq : List Int → List Int → Bool
  | [], ys => c103_listAllZero ys
  | a :: as, [] => (c103_intEq a 0) && (c103_listAllZero as)
  | a :: as, b :: bs => (c103_intEq a b) && (c103_polyEq as bs)

/-- Pointwise integer polynomial addition. -/
def c103_polyAdd : List Int → List Int → List Int
  | [], qs => qs
  | ps, [] => ps
  | a :: as, b :: bs => (a + b) :: c103_polyAdd as bs

/-- Pointwise integer polynomial subtraction. -/
def c103_polySub : List Int → List Int → List Int
  | [], [] => []
  | [], b :: bs => (-b) :: c103_polySub [] bs
  | a :: as, [] => a :: as
  | a :: as, b :: bs => (a - b) :: c103_polySub as bs

/-- Scalar multiplication of an integer polynomial. -/
def c103_polyScale (c : Int) : List Int → List Int
  | [] => []
  | a :: as => (c * a) :: c103_polyScale c as

/-- Convolution product of integer polynomials. -/
def c103_polyMul : List Int → List Int → List Int
  | [], _ => []
  | a :: as, B => c103_polyAdd (c103_polyScale a B) (0 :: c103_polyMul as B)

/-- Power of an integer polynomial. -/
def c103_polyPow (A : List Int) : Nat → List Int
  | 0 => [1]
  | k + 1 => c103_polyMul A (c103_polyPow A k)

/-- Formal derivative helper with explicit index `idx`. -/
def c103_polyDerivAux : Nat → List Int → List Int
  | _, [] => []
  | idx, c :: cs => ((idx : Int) * c) :: c103_polyDerivAux (idx + 1) cs

/-- Formal derivative of an integer polynomial. -/
def c103_polyDeriv : List Int → List Int
  | [] => []
  | _ :: cs => c103_polyDerivAux 1 cs

/-- Bounded Hermite differential sum `I_fuel(G) = G + G' + G'' + ...`. -/
def c103_hermiteI : Nat → List Int → List Int
  | 0, G => G
  | k + 1, G => c103_polyAdd G (c103_hermiteI k (c103_polyDeriv G))

/-- Horner evaluation of an integer polynomial at `x : Int`. -/
def c103_polyEval : List Int → Int → Int
  | [], _ => 0
  | c :: cs, x => c + x * c103_polyEval cs x

/-- Integer factorial. -/
def c103_fact : Nat → Int
  | 0 => 1
  | k + 1 => ((k + 1 : Nat) : Int) * c103_fact k

/-- Remove column `col` from a row list. -/
def c103_dropCol : Nat → List Int → List Int
  | _, [] => []
  | 0, _ :: xs => xs
  | c + 1, x :: xs => x :: c103_dropCol c xs

/-- Cofactor expansion loop along top row `r0` against minor rows `rest`. -/
def c103_detRowLoop (rest : List (List Int)) : Nat → Int → List Int → (List (List Int) → Int) → Int
  | _, _, [], _ => 0
  | col, sgn, x :: xs, recDet =>
    sgn * x * recDet (rest.map (c103_dropCol col)) + c103_detRowLoop rest (col + 1) (-sgn) xs recDet

/-- Structural recursion determinant over `fuel = M.length`. -/
def c103_detFuel : Nat → List (List Int) → Int
  | 0, _ => 1
  | _ + 1, [] => 1
  | fuel + 1, r0 :: rest => c103_detRowLoop rest 0 1 r0 (c103_detFuel fuel)

/-- Square matrix integer determinant. -/
def c103_det (M : List (List Int)) : Int :=
  c103_detFuel M.length M

/-- Build Hermite-Mahler auxiliary polynomial `∏_{l=0}^n (d_r t - l u_r)^{if l=i then m-1 else m}`. -/
def c103_hmAux (m i : Nat) (u_r d_r : Int) : Nat → List Int
  | 0 => c103_polyPow [0, d_r] (if Nat.beq 0 i then m - 1 else m)
  | l + 1 =>
    c103_polyMul (c103_hmAux m i u_r d_r l)
      (c103_polyPow [-(((l + 1 : Nat) : Int) * u_r), d_r] (if Nat.beq (l + 1) i then m - 1 else m))

/-- Binomial `C(n, k)` as `Int`. -/
def c103_binom : Nat → Nat → Int
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => c103_binom n k + c103_binom n (k + 1)

/-- Confluent Wronskian matrix entry `j! * C(t, j) * β^{t - j}` (`0` if `t < j`). -/
def c103_cwEntry (t : Nat) (beta : Int) (j : Nat) : Int :=
  if t < j then 0
  else (c103_fact j) * (c103_binom t j) * (beta ^ (t - j))

/-- Expand `(β, deg)` pairs into flat `(β, j)` column specs (`0 ≤ j ≤ deg`). -/
def c103_expandCols : List (Int × Nat) → List (Int × Nat)
  | [] => []
  | (b, d) :: rest =>
    (List.range (d + 1)).map (fun j => (b, j)) ++ c103_expandCols rest

/-- Build full `N × N` confluent Wronskian matrix from `(β, deg)` specs. -/
def c103_cwMat (specs : List (Int × Nat)) : List (List Int) :=
  let cols := c103_expandCols specs
  (List.range cols.length).map (fun t => cols.map (fun bj => c103_cwEntry t bj.1 bj.2))

/-- Mixed-multiplicity `7 × 7` confluent Wronskian specs `[(0, 2), (1, 1), (3, 1)]`. -/
def c103_specs : List (Int × Nat) := [(0, 2), (1, 1), (3, 1)]

/-- Colliding-frequency `4 × 4` confluent Wronskian negative control `[(2, 1), (2, 1)]`. -/
def c103_collide : List (Int × Nat) := [(2, 1), (2, 1)]

/-- Proposition certified in isolated subprocess `Chunk103`. -/
abbrev Chunk103Stmt : Prop :=
  c103_intEq (c103_det (c103_cwMat c103_specs)) (23328) = true ∧
  c103_intEq (c103_det (c103_cwMat c103_collide)) 0 = true

/-- Zero-axiom (`[]`) kernel-reduced certificate for `Chunk103Stmt`. -/
theorem chunk103_cert : Chunk103Stmt :=
  ⟨rfl, rfl⟩

end DiophantineParanoid.Chunks
