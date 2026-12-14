/-!
# Hot-Loaded Isolated Certificate Module `Chunk73`

Process-isolated kernel certificate row `73` (`0` axioms):
Sprint 21 fractional node `r = 1/2` (`n=2, m=2`) Hermite–Mahler Padé `det = 4194304 ≠ 0` paired with colliding `r = 0` singular negative control `det = 0`.
-/

namespace DiophantineParanoid.Chunks

/-- Pure zero-axiom (`[]`) integer equality test via `Int.decEq`. -/
def c73_intEq (a b : Int) : Bool :=
  decide (a = b)

/-- Pure zero-axiom (`[]`) strict integer positivity test (`z > 0`) via disjoint constructors. -/
def c73_intPos (z : Int) : Bool :=
  match z with
  | Int.ofNat 0 => false
  | Int.ofNat (_ + 1) => true
  | Int.negSucc _ => false

/-- Pure zero-axiom (`[]`) integer non-zero test (`z ≠ 0`) via disjoint constructors. -/
def c73_intNonZero (z : Int) : Bool :=
  match z with
  | Int.ofNat 0 => false
  | Int.ofNat (_ + 1) => true
  | Int.negSucc _ => true

/-- Check whether all entries of `List Int` are zero (`[]` axioms). -/
def c73_listAllZero : List Int → Bool
  | [] => true
  | x :: xs => (c73_intEq x 0) && (c73_listAllZero xs)

/-- Structural list-of-Int polynomial equality test (`[]` axioms). -/
def c73_polyEq : List Int → List Int → Bool
  | [], ys => c73_listAllZero ys
  | a :: as, [] => (c73_intEq a 0) && (c73_listAllZero as)
  | a :: as, b :: bs => (c73_intEq a b) && (c73_polyEq as bs)

/-- Pointwise integer polynomial addition. -/
def c73_polyAdd : List Int → List Int → List Int
  | [], qs => qs
  | ps, [] => ps
  | a :: as, b :: bs => (a + b) :: c73_polyAdd as bs

/-- Pointwise integer polynomial subtraction. -/
def c73_polySub : List Int → List Int → List Int
  | [], [] => []
  | [], b :: bs => (-b) :: c73_polySub [] bs
  | a :: as, [] => a :: as
  | a :: as, b :: bs => (a - b) :: c73_polySub as bs

/-- Scalar multiplication of an integer polynomial. -/
def c73_polyScale (c : Int) : List Int → List Int
  | [] => []
  | a :: as => (c * a) :: c73_polyScale c as

/-- Convolution product of integer polynomials. -/
def c73_polyMul : List Int → List Int → List Int
  | [], _ => []
  | a :: as, B => c73_polyAdd (c73_polyScale a B) (0 :: c73_polyMul as B)

/-- Power of an integer polynomial. -/
def c73_polyPow (A : List Int) : Nat → List Int
  | 0 => [1]
  | k + 1 => c73_polyMul A (c73_polyPow A k)

/-- Formal derivative helper with explicit index `idx`. -/
def c73_polyDerivAux : Nat → List Int → List Int
  | _, [] => []
  | idx, c :: cs => ((idx : Int) * c) :: c73_polyDerivAux (idx + 1) cs

/-- Formal derivative of an integer polynomial. -/
def c73_polyDeriv : List Int → List Int
  | [] => []
  | _ :: cs => c73_polyDerivAux 1 cs

/-- Bounded Hermite differential sum `I_fuel(G) = G + G' + G'' + ...`. -/
def c73_hermiteI : Nat → List Int → List Int
  | 0, G => G
  | k + 1, G => c73_polyAdd G (c73_hermiteI k (c73_polyDeriv G))

/-- Horner evaluation of an integer polynomial at `x : Int`. -/
def c73_polyEval : List Int → Int → Int
  | [], _ => 0
  | c :: cs, x => c + x * c73_polyEval cs x

/-- Integer factorial. -/
def c73_fact : Nat → Int
  | 0 => 1
  | k + 1 => ((k + 1 : Nat) : Int) * c73_fact k

/-- Remove column `col` from a row list. -/
def c73_dropCol : Nat → List Int → List Int
  | _, [] => []
  | 0, _ :: xs => xs
  | c + 1, x :: xs => x :: c73_dropCol c xs

/-- Cofactor expansion loop along top row `r0` against minor rows `rest`. -/
def c73_detRowLoop (rest : List (List Int)) : Nat → Int → List Int → (List (List Int) → Int) → Int
  | _, _, [], _ => 0
  | col, sgn, x :: xs, recDet =>
    sgn * x * recDet (rest.map (c73_dropCol col)) + c73_detRowLoop rest (col + 1) (-sgn) xs recDet

/-- Structural recursion determinant over `fuel = M.length`. -/
def c73_detFuel : Nat → List (List Int) → Int
  | 0, _ => 1
  | _ + 1, [] => 1
  | fuel + 1, r0 :: rest => c73_detRowLoop rest 0 1 r0 (c73_detFuel fuel)

/-- Square matrix integer determinant. -/
def c73_det (M : List (List Int)) : Int :=
  c73_detFuel M.length M

/-- Build Hermite-Mahler auxiliary polynomial `∏_{l=0}^n (d_r t - l u_r)^{if l=i then m-1 else m}`. -/
def c73_hmAux (m i : Nat) (u_r d_r : Int) : Nat → List Int
  | 0 => c73_polyPow [0, d_r] (if Nat.beq 0 i then m - 1 else m)
  | l + 1 =>
    c73_polyMul (c73_hmAux m i u_r d_r l)
      (c73_polyPow [-(((l + 1 : Nat) : Int) * u_r), d_r] (if Nat.beq (l + 1) i then m - 1 else m))

/-- Homogeneous cleared polynomial evaluation `∑_j P_j * num^j * den^(degN - j)`. -/
def c73_evalClearedAux (num den : Int) (degN : Nat) : Nat → List Int → Int
  | _, [] => 0
  | j, c :: cs =>
    c * (num ^ j) * (den ^ (degN - j)) + c73_evalClearedAux num den degN (j + 1) cs

/-- Cleared Hermite–Mahler entry at `r = 1/2` (`n=2, m=2, degN=5`). -/
def c73_entry (i k : Nat) : Int :=
  let G := c73_hmAux 2 i 1 2 2
  let IG := c73_hermiteI 6 G
  (c73_evalClearedAux (k : Int) 2 5 0 IG) / (c73_fact 1)

/-- `3 × 3` Hermite–Mahler Padé matrix for `r = 1/2` (`e^0, e^0.5, e^1`). -/
def c73_matHalf : List (List Int) :=
  [[c73_entry 0 0, c73_entry 0 1, c73_entry 0 2],
   [c73_entry 1 0, c73_entry 1 1, c73_entry 1 2],
   [c73_entry 2 0, c73_entry 2 1, c73_entry 2 2]]

/-- Negative-control colliding `r = 0` (`u_r = 0, d_r = 1`) matrix (identical columns, singular!). -/
def c73_collideEntry (i _k : Nat) : Int :=
  let G := c73_hmAux 2 i 0 1 1
  c73_polyEval (c73_hermiteI 4 G) 0

/-- Singular `2 × 2` colliding matrix at `r = 0`. -/
def c73_matCollide : List (List Int) :=
  [[c73_collideEntry 0 0, c73_collideEntry 0 1],
   [c73_collideEntry 1 0, c73_collideEntry 1 1]]

/-- Proposition certified in isolated subprocess `Chunk73`. -/
abbrev Chunk73Stmt : Prop :=
  c73_intEq (c73_det c73_matHalf) (4194304) = true ∧
  c73_intNonZero (c73_det c73_matHalf) = true ∧
  c73_intEq (c73_det c73_matCollide) 0 = true

/-- Zero-axiom (`[]`) kernel-reduced certificate for `Chunk73Stmt`. -/
theorem chunk73_cert : Chunk73Stmt :=
  ⟨rfl, rfl, rfl⟩

end DiophantineParanoid.Chunks
