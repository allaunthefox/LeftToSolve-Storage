/-!
# Hot-Loaded Isolated Certificate Module `Chunk115`

Process-isolated kernel certificate row `115` (`0` axioms):
Sprint 25 Negative Control: 48-bit quantized monomial weights `w^{(48)} ∈ ℤ^{42}` collapse to `M_{105}(w^{(48)}) ≈ 3.74114 < 4` (`J - 4I < 0`).
-/

namespace DiophantineParanoid.Chunks
set_option maxRecDepth 65536

/-- Pure zero-axiom (`[]`) integer equality test via `Int.decEq`. -/
def c115_intEq (a b : Int) : Bool :=
  decide (a = b)

/-- Pure zero-axiom (`[]`) strict integer positivity test (`z > 0`) via disjoint constructors. -/
def c115_intPos (z : Int) : Bool :=
  match z with
  | Int.ofNat 0 => false
  | Int.ofNat (_ + 1) => true
  | Int.negSucc _ => false

/-- Pure zero-axiom (`[]`) integer non-zero test (`z ≠ 0`) via disjoint constructors. -/
def c115_intNonZero (z : Int) : Bool :=
  match z with
  | Int.ofNat 0 => false
  | Int.ofNat (_ + 1) => true
  | Int.negSucc _ => true

/-- Integer factorial `n!`. -/
def c115_fact : Nat → Int
  | 0 => 1
  | k + 1 => ((k + 1 : Nat) : Int) * c115_fact k

/-- Binomial coefficient `C(n, k)` as `Int`. -/
def c115_binom : Nat → Nat → Int
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => c115_binom n k + c115_binom n (k + 1)

/-- Rising product `∏_{t = lo}^{lo + cnt - 1} t` (`1` when `cnt = 0`). -/
def c115_risingCnt (lo : Nat) : Nat → Int
  | 0 => 1
  | cnt + 1 => (lo : Int) * c115_risingCnt (lo + 1) cnt

/-- Exact rising quotient `hi! / base! = ∏_{t = base + 1}^{hi} t` (`base ≤ hi`). -/
def c115_factQuot (base hi : Nat) : Int :=
  c115_risingCnt (base + 1) (hi - base)

/-- Structural `List Int` indexing (`[]` axioms). -/
def c115_nthInt : List Int → Nat → Int
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, k + 1 => c115_nthInt xs k

/-- Structural `List (Nat × Nat)` indexing (`[]` axioms). -/
def c115_nthPair : List (Nat × Nat) → Nat → (Nat × Nat)
  | [], _ => (0, 0)
  | x :: _, 0 => x
  | _ :: xs, k + 1 => c115_nthPair xs k

/-- Degree-`11` truncated convolution index accumulator `∑_{i=0}^d A_i * B_{d - i}`. -/
def c115_convCoeff (A B : List Int) (d : Nat) : Nat → Int
  | 0 => (c115_nthInt A 0) * (c115_nthInt B d)
  | i + 1 => (c115_nthInt A (i + 1)) * (c115_nthInt B (d - (i + 1))) + c115_convCoeff A B d i

/-- Degree-`11` truncated polynomial multiplication (`12` coefficients `0..11`). -/
def c115_mulTrunc11 (A B : List Int) : List Int :=
  (List.range 12).map (fun d => c115_convCoeff A B d d)

/-- Binary exponentiation of a degree-`11` truncated series with disjoint constructors (`[]` axioms). -/
def c115_powTrunc11 : Nat → List Int → Nat → List Int
  | 0, _, _ => [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | _ + 1, _, 0 => [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | fuel + 1, cur, e + 1 =>
    let half := c115_powTrunc11 fuel (c115_mulTrunc11 cur cur) ((e + 1) / 2)
    if Nat.beq ((e + 1) % 2) 1 then c115_mulTrunc11 cur half else half

/-- Base exponential-moment generating series `∑_{r=0}^{11} ((2r)! / r!) x^r`. -/
def c115_gammaBase : List Int :=
  (List.range 12).map (fun r => (c115_fact (2 * r)) / (c115_fact r))

/-- Multinomial simplex moment table `γ_k(0..11)` where `γ_k(c) = c! [x^c] (γ_base)^k`. -/
def c115_gammaTable (k : Nat) : List Int :=
  let pw := c115_powTrunc11 10 c115_gammaBase k
  (List.range 12).map (fun c => (c115_nthInt pw c) * (c115_fact c))

/-- Maynard's `42`-element degree-`11` symmetric basis `{(a, b) : a + 2b ≤ 11}`. -/
def c115_basis42 : List (Nat × Nat) := [(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (6, 0), (7, 0), (8, 0), (9, 0), (10, 0), (11, 0), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (8, 1), (9, 1), (0, 2), (1, 2), (2, 2), (3, 2), (4, 2), (5, 2), (6, 2), (7, 2), (0, 3), (1, 3), (2, 3), (3, 3), (4, 3), (5, 3), (0, 4), (1, 4), (2, 4), (3, 4), (0, 5), (1, 5)]

/-- Maynard `k = 105` 52-bit exact integer weight vector `w ∈ ℤ^{42}`. -/
def c115_w52 : List Int := [67, 35292, 374666, 2510974, -1115529430, 2955230504, 146398085829, -392232753300, -3016993162501, -13417389689885, 167146203609992, -307968529650797, -16104, -8190453, -113984863, 1469373598, 211158123055, -1000553415672, -20203220665028, 49867340443391, 645121527696430, -1971629945253227, 1579040, 764648161, 11993197705, -310838347336, -13629165603501, 94223505605234, 876957626514433, -4503599627370496, -79920051, -36270860135, -538077905042, 19596885504350, 309821792205846, -3155823725387898, 2110984338, 886250914828, 8931817482147, -415838055238883, -23414792924, -9071728902844]

/-- Exact division-free cleared denominator entry `(12!)^2 * 128! * I_{105}(e_i, e_j) ∈ ℤ`. -/
def c115_clearedI (g105 : List Int) (f12Sq : Int) (ai bi aj bj : Nat) : Int :=
  let A := ai + aj
  let B := bi + bj
  f12Sq * (c115_fact A) * (c115_nthInt g105 B) * (c115_factQuot (105 + A + 2 * B) 128)

/-- Inner `r_2 ≤ u` accumulator for cleared `J_{105}` entry. -/
def c115_jLoopR2 (g104 : List Int) (aj bj A B r1 : Nat) (c1 tail128 : Int) : Nat → Int
  | 0 =>
    let c2 := (c115_binom bj 0) * (c115_fact aj) * (c115_factQuot (aj + 1) 12)
    c1 * c2 * (c115_fact (A + 2 * r1 + 2)) * (c115_nthInt g104 (B - r1)) * tail128
  | u + 1 =>
    let r2 := u + 1
    let c2 := (c115_binom bj r2) * (c115_fact aj) * (c115_fact (2 * r2)) * (c115_factQuot (aj + 2 * r2 + 1) 12)
    c1 * c2 * (c115_fact (A + 2 * r1 + 2 * r2 + 2)) * (c115_nthInt g104 (B - r1 - r2)) * tail128 +
      c115_jLoopR2 g104 aj bj A B r1 c1 tail128 u

/-- Outer `r_1 ≤ u` accumulator for cleared `J_{105}` entry. -/
def c115_jLoopR1 (g104 : List Int) (ai bi aj bj A B : Nat) (tail128 : Int) : Nat → Int
  | 0 =>
    let c1 := (c115_binom bi 0) * (c115_fact ai) * (c115_factQuot (ai + 1) 12)
    c115_jLoopR2 g104 aj bj A B 0 c1 tail128 bj
  | u + 1 =>
    let r1 := u + 1
    let c1 := (c115_binom bi r1) * (c115_fact ai) * (c115_fact (2 * r1)) * (c115_factQuot (ai + 2 * r1 + 1) 12)
    (c115_jLoopR2 g104 aj bj A B r1 c1 tail128 bj) +
      c115_jLoopR1 g104 ai bi aj bj A B tail128 u

/-- Exact division-free cleared numerator entry `(12!)^2 * 128! * ∑_{m=1}^{105} J_{105}^{(m)}(e_i, e_j) ∈ ℤ`. -/
def c115_clearedSumJ (g104 : List Int) (ai bi aj bj : Nat) : Int :=
  let A := ai + aj
  let B := bi + bj
  let tail128 := c115_factQuot (106 + A + 2 * B) 128
  105 * (c115_jLoopR1 g104 ai bi aj bj A B tail128 bi)

/-- Accumulate `(rowJ, rowI)` across columns `0..col` for fixed row `(ai, bi)` and weights `ws`. -/
def c115_rowDotLoop (g105 g104 : List Int) (f12Sq : Int) (ai bi : Nat) (ws : List Int) : Nat → (Int × Int)
  | 0 =>
    let ab0 := c115_nthPair c115_basis42 0
    let w0 := c115_nthInt ws 0
    (w0 * (c115_clearedSumJ g104 ai bi ab0.1 ab0.2),
     w0 * (c115_clearedI g105 f12Sq ai bi ab0.1 ab0.2))
  | col + 1 =>
    let prev := c115_rowDotLoop g105 g104 f12Sq ai bi ws col
    let ab := c115_nthPair c115_basis42 (col + 1)
    let wj := c115_nthInt ws (col + 1)
    (prev.1 + wj * (c115_clearedSumJ g104 ai bi ab.1 ab.2),
     prev.2 + wj * (c115_clearedI g105 f12Sq ai bi ab.1 ab.2))

/-- Evaluate `(∑_{i ∈ rows} w_i (10^6 J_i - 4002069 I_i), ∑_{i ∈ rows} w_i I_i)` over a slice of row indices. -/
def c115_evalRowSlice (ws : List Int) (rows : List Nat) : (Int × Int) :=
  let g105 := c115_gammaTable 105
  let g104 := c115_gammaTable 104
  let f12 := c115_fact 12
  let f12Sq := f12 * f12
  rows.foldl (fun acc rIdx =>
    let ab := c115_nthPair c115_basis42 rIdx
    let wi := c115_nthInt ws rIdx
    let ji := c115_rowDotLoop g105 g104 f12Sq ab.1 ab.2 ws 41
    (acc.1 + wi * (1000000 * ji.1 - 4002069 * ji.2),
     acc.2 + wi * ji.2)) (0, 0)

/-- Coarse 48-bit rounded weight vector `w^{(48)} ∈ ℤ^{42}` (`M_{105}(w^{(48)}) ≈ 3.74114 < 4`). -/
def c115_w48 : List Int := [4, 2206, 23417, 156936, -69720589, 184701906, 9149880364, -24514547081, -188562072656, -838586855618, 10446637725624, -19248033103175, -1006, -511903, -7124054, 91835850, 13197382691, -62534588480, -1262701291564, 3116708777712, 40320095481027, -123226871578327, 98690, 47790510, 749574857, -19427396708, -851822850219, 5888969100327, 54809851657152, -281474976710656, -4995003, -2266928758, -33629869065, 1224805344022, 19363862012865, -197238982836744, 131936521, 55390682177, 558238592634, -25989878452430, -1463424558, -566983056428]

/-- Evaluate `(∑ w_i w_j (J_{i,j} - 4 I_{i,j}), ∑ w_i w_j I_{i,j})` on `c115_w48`. -/
def c115_eval48 : (Int × Int) :=
  let g105 := c115_gammaTable 105
  let g104 := c115_gammaTable 104
  let f12 := c115_fact 12
  let f12Sq := f12 * f12
  (List.range 42).foldl (fun acc rIdx =>
    let ab := c115_nthPair c115_basis42 rIdx
    let wi := c115_nthInt c115_w48 rIdx
    let ji := c115_rowDotLoop g105 g104 f12Sq ab.1 ab.2 c115_w48 41
    (acc.1 + wi * (ji.1 - 4 * ji.2),
     acc.2 + wi * ji.2)) (0, 0)

/-- Proposition certified in isolated subprocess `Chunk115`. -/
abbrev Chunk115Stmt : Prop :=
  c115_intPos c115_eval48.2 = true ∧
  c115_intPos (-(c115_eval48.1)) = true

/-- Zero-axiom (`[]`) kernel-reduced certificate for `Chunk115Stmt`. -/
theorem chunk115_cert : Chunk115Stmt :=
  ⟨rfl, rfl⟩

end DiophantineParanoid.Chunks
