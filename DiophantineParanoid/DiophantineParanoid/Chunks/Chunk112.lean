/-!
# Hot-Loaded Isolated Certificate Module `Chunk112`

Process-isolated kernel certificate row `112` (`0` axioms):
Sprint 25 exact polynomial-convolution multinomial simplex moment tables `γ_{105}(0..11)` and `γ_{104}(0..11)`.
-/

namespace DiophantineParanoid.Chunks
set_option maxRecDepth 65536

/-- Pure zero-axiom (`[]`) integer equality test via `Int.decEq`. -/
def c112_intEq (a b : Int) : Bool :=
  decide (a = b)

/-- Pure zero-axiom (`[]`) strict integer positivity test (`z > 0`) via disjoint constructors. -/
def c112_intPos (z : Int) : Bool :=
  match z with
  | Int.ofNat 0 => false
  | Int.ofNat (_ + 1) => true
  | Int.negSucc _ => false

/-- Pure zero-axiom (`[]`) integer non-zero test (`z ≠ 0`) via disjoint constructors. -/
def c112_intNonZero (z : Int) : Bool :=
  match z with
  | Int.ofNat 0 => false
  | Int.ofNat (_ + 1) => true
  | Int.negSucc _ => true

/-- Integer factorial `n!`. -/
def c112_fact : Nat → Int
  | 0 => 1
  | k + 1 => ((k + 1 : Nat) : Int) * c112_fact k

/-- Binomial coefficient `C(n, k)` as `Int`. -/
def c112_binom : Nat → Nat → Int
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => c112_binom n k + c112_binom n (k + 1)

/-- Rising product `∏_{t = lo}^{lo + cnt - 1} t` (`1` when `cnt = 0`). -/
def c112_risingCnt (lo : Nat) : Nat → Int
  | 0 => 1
  | cnt + 1 => (lo : Int) * c112_risingCnt (lo + 1) cnt

/-- Exact rising quotient `hi! / base! = ∏_{t = base + 1}^{hi} t` (`base ≤ hi`). -/
def c112_factQuot (base hi : Nat) : Int :=
  c112_risingCnt (base + 1) (hi - base)

/-- Structural `List Int` indexing (`[]` axioms). -/
def c112_nthInt : List Int → Nat → Int
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, k + 1 => c112_nthInt xs k

/-- Structural `List (Nat × Nat)` indexing (`[]` axioms). -/
def c112_nthPair : List (Nat × Nat) → Nat → (Nat × Nat)
  | [], _ => (0, 0)
  | x :: _, 0 => x
  | _ :: xs, k + 1 => c112_nthPair xs k

/-- Degree-`11` truncated convolution index accumulator `∑_{i=0}^d A_i * B_{d - i}`. -/
def c112_convCoeff (A B : List Int) (d : Nat) : Nat → Int
  | 0 => (c112_nthInt A 0) * (c112_nthInt B d)
  | i + 1 => (c112_nthInt A (i + 1)) * (c112_nthInt B (d - (i + 1))) + c112_convCoeff A B d i

/-- Degree-`11` truncated polynomial multiplication (`12` coefficients `0..11`). -/
def c112_mulTrunc11 (A B : List Int) : List Int :=
  (List.range 12).map (fun d => c112_convCoeff A B d d)

/-- Binary exponentiation of a degree-`11` truncated series with disjoint constructors (`[]` axioms). -/
def c112_powTrunc11 : Nat → List Int → Nat → List Int
  | 0, _, _ => [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | _ + 1, _, 0 => [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | fuel + 1, cur, e + 1 =>
    let half := c112_powTrunc11 fuel (c112_mulTrunc11 cur cur) ((e + 1) / 2)
    if Nat.beq ((e + 1) % 2) 1 then c112_mulTrunc11 cur half else half

/-- Base exponential-moment generating series `∑_{r=0}^{11} ((2r)! / r!) x^r`. -/
def c112_gammaBase : List Int :=
  (List.range 12).map (fun r => (c112_fact (2 * r)) / (c112_fact r))

/-- Multinomial simplex moment table `γ_k(0..11)` where `γ_k(c) = c! [x^c] (γ_base)^k`. -/
def c112_gammaTable (k : Nat) : List Int :=
  let pw := c112_powTrunc11 10 c112_gammaBase k
  (List.range 12).map (fun c => (c112_nthInt pw c) * (c112_fact c))

/-- Maynard's `42`-element degree-`11` symmetric basis `{(a, b) : a + 2b ≤ 11}`. -/
def c112_basis42 : List (Nat × Nat) := [(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (6, 0), (7, 0), (8, 0), (9, 0), (10, 0), (11, 0), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (8, 1), (9, 1), (0, 2), (1, 2), (2, 2), (3, 2), (4, 2), (5, 2), (6, 2), (7, 2), (0, 3), (1, 3), (2, 3), (3, 3), (4, 3), (5, 3), (0, 4), (1, 4), (2, 4), (3, 4), (0, 5), (1, 5)]

/-- Maynard `k = 105` 52-bit exact integer weight vector `w ∈ ℤ^{42}`. -/
def c112_w52 : List Int := [67, 35292, 374666, 2510974, -1115529430, 2955230504, 146398085829, -392232753300, -3016993162501, -13417389689885, 167146203609992, -307968529650797, -16104, -8190453, -113984863, 1469373598, 211158123055, -1000553415672, -20203220665028, 49867340443391, 645121527696430, -1971629945253227, 1579040, 764648161, 11993197705, -310838347336, -13629165603501, 94223505605234, 876957626514433, -4503599627370496, -79920051, -36270860135, -538077905042, 19596885504350, 309821792205846, -3155823725387898, 2110984338, 886250914828, 8931817482147, -415838055238883, -23414792924, -9071728902844]

/-- Exact division-free cleared denominator entry `(12!)^2 * 128! * I_{105}(e_i, e_j) ∈ ℤ`. -/
def c112_clearedI (g105 : List Int) (f12Sq : Int) (ai bi aj bj : Nat) : Int :=
  let A := ai + aj
  let B := bi + bj
  f12Sq * (c112_fact A) * (c112_nthInt g105 B) * (c112_factQuot (105 + A + 2 * B) 128)

/-- Inner `r_2 ≤ u` accumulator for cleared `J_{105}` entry. -/
def c112_jLoopR2 (g104 : List Int) (aj bj A B r1 : Nat) (c1 tail128 : Int) : Nat → Int
  | 0 =>
    let c2 := (c112_binom bj 0) * (c112_fact aj) * (c112_factQuot (aj + 1) 12)
    c1 * c2 * (c112_fact (A + 2 * r1 + 2)) * (c112_nthInt g104 (B - r1)) * tail128
  | u + 1 =>
    let r2 := u + 1
    let c2 := (c112_binom bj r2) * (c112_fact aj) * (c112_fact (2 * r2)) * (c112_factQuot (aj + 2 * r2 + 1) 12)
    c1 * c2 * (c112_fact (A + 2 * r1 + 2 * r2 + 2)) * (c112_nthInt g104 (B - r1 - r2)) * tail128 +
      c112_jLoopR2 g104 aj bj A B r1 c1 tail128 u

/-- Outer `r_1 ≤ u` accumulator for cleared `J_{105}` entry. -/
def c112_jLoopR1 (g104 : List Int) (ai bi aj bj A B : Nat) (tail128 : Int) : Nat → Int
  | 0 =>
    let c1 := (c112_binom bi 0) * (c112_fact ai) * (c112_factQuot (ai + 1) 12)
    c112_jLoopR2 g104 aj bj A B 0 c1 tail128 bj
  | u + 1 =>
    let r1 := u + 1
    let c1 := (c112_binom bi r1) * (c112_fact ai) * (c112_fact (2 * r1)) * (c112_factQuot (ai + 2 * r1 + 1) 12)
    (c112_jLoopR2 g104 aj bj A B r1 c1 tail128 bj) +
      c112_jLoopR1 g104 ai bi aj bj A B tail128 u

/-- Exact division-free cleared numerator entry `(12!)^2 * 128! * ∑_{m=1}^{105} J_{105}^{(m)}(e_i, e_j) ∈ ℤ`. -/
def c112_clearedSumJ (g104 : List Int) (ai bi aj bj : Nat) : Int :=
  let A := ai + aj
  let B := bi + bj
  let tail128 := c112_factQuot (106 + A + 2 * B) 128
  105 * (c112_jLoopR1 g104 ai bi aj bj A B tail128 bi)

/-- Accumulate `(rowJ, rowI)` across columns `0..col` for fixed row `(ai, bi)` and weights `ws`. -/
def c112_rowDotLoop (g105 g104 : List Int) (f12Sq : Int) (ai bi : Nat) (ws : List Int) : Nat → (Int × Int)
  | 0 =>
    let ab0 := c112_nthPair c112_basis42 0
    let w0 := c112_nthInt ws 0
    (w0 * (c112_clearedSumJ g104 ai bi ab0.1 ab0.2),
     w0 * (c112_clearedI g105 f12Sq ai bi ab0.1 ab0.2))
  | col + 1 =>
    let prev := c112_rowDotLoop g105 g104 f12Sq ai bi ws col
    let ab := c112_nthPair c112_basis42 (col + 1)
    let wj := c112_nthInt ws (col + 1)
    (prev.1 + wj * (c112_clearedSumJ g104 ai bi ab.1 ab.2),
     prev.2 + wj * (c112_clearedI g105 f12Sq ai bi ab.1 ab.2))

/-- Evaluate `(∑_{i ∈ rows} w_i (10^6 J_i - 4002069 I_i), ∑_{i ∈ rows} w_i I_i)` over a slice of row indices. -/
def c112_evalRowSlice (ws : List Int) (rows : List Nat) : (Int × Int) :=
  let g105 := c112_gammaTable 105
  let g104 := c112_gammaTable 104
  let f12 := c112_fact 12
  let f12Sq := f12 * f12
  rows.foldl (fun acc rIdx =>
    let ab := c112_nthPair c112_basis42 rIdx
    let wi := c112_nthInt ws rIdx
    let ji := c112_rowDotLoop g105 g104 f12Sq ab.1 ab.2 ws 41
    (acc.1 + wi * (1000000 * ji.1 - 4002069 * ji.2),
     acc.2 + wi * ji.2)) (0, 0)

/-- List equality on `List Int`. -/
def c112_listEq : List Int → List Int → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | a :: as, b :: bs => (c112_intEq a b) && (c112_listEq as bs)

/-- Proposition certified in isolated subprocess `Chunk112`. -/
abbrev Chunk112Stmt : Prop :=
  c112_listEq (c112_gammaTable 105) [1, 210, 46200, 10646160, 2569472640, 649565763840, 172039896806400, 47758733442201600, 13906217329385472000, 4251952625998204108800, 1367542144912926611865600, 463889676547369097625600000] = true ∧
  c112_listEq (c112_gammaTable 104) [1, 208, 45344, 10358400, 2479436544, 621913344000, 163502746767360, 45074911052021760, 13040192296300216320, 3963497946537236889600, 1267924969103825829888000, 428073096561554353029120000] = true

/-- Zero-axiom (`[]`) kernel-reduced certificate for `Chunk112Stmt`. -/
theorem chunk112_cert : Chunk112Stmt :=
  ⟨rfl, rfl⟩

end DiophantineParanoid.Chunks
