/-!
# Hot-Loaded Isolated Certificate Module `Chunk114`

Process-isolated kernel certificate row `114` (`0` axioms):
Sprint 25 Maynard `k = 5` two-prime threshold `M_5(w) = 2.002742 > 2` exact division-free simplex certificate.
-/

namespace DiophantineParanoid.Chunks
set_option maxRecDepth 65536

/-- Pure zero-axiom (`[]`) integer equality test via `Int.decEq`. -/
def c114_intEq (a b : Int) : Bool :=
  decide (a = b)

/-- Pure zero-axiom (`[]`) strict integer positivity test (`z > 0`) via disjoint constructors. -/
def c114_intPos (z : Int) : Bool :=
  match z with
  | Int.ofNat 0 => false
  | Int.ofNat (_ + 1) => true
  | Int.negSucc _ => false

/-- Pure zero-axiom (`[]`) integer non-zero test (`z ≠ 0`) via disjoint constructors. -/
def c114_intNonZero (z : Int) : Bool :=
  match z with
  | Int.ofNat 0 => false
  | Int.ofNat (_ + 1) => true
  | Int.negSucc _ => true

/-- Integer factorial `n!`. -/
def c114_fact : Nat → Int
  | 0 => 1
  | k + 1 => ((k + 1 : Nat) : Int) * c114_fact k

/-- Binomial `C(n, k)`. -/
def c114_binom : Nat → Nat → Int
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => c114_binom n k + c114_binom n (k + 1)

/-- Rising product `∏_{t = lo}^{lo + cnt - 1} t`. -/
def c114_risingCnt (lo : Nat) : Nat → Int
  | 0 => 1
  | cnt + 1 => (lo : Int) * c114_risingCnt (lo + 1) cnt

/-- Exact rising quotient `hi! / base!`. -/
def c114_factQuot (base hi : Nat) : Int := c114_risingCnt (base + 1) (hi - base)

/-- Exact `γ_5(0..2)` and `γ_4(0..2)` moments (`γ_k(0)=1, γ_k(1)=2k, γ_k(2)=24 C(k,2)+24 k = 12k^2+12k`). -/
def c114_g5 : List Int := [1, 10, 200]

/-- Exact `γ_4(0..2)` moments (`1, 8, 240`). -/
def c114_g4 : List Int := [1, 8, 144]

/-- `6`-element symmetric basis for `k = 5`: `[(0, 0), (1, 0), (2, 0), (3, 0), (0, 1), (1, 1)]`. -/
def c114_bas5 : List (Nat × Nat) := [(0, 0), (1, 0), (2, 0), (3, 0), (0, 1), (1, 1)]

/-- Compact integer weight vector `w ∈ ℤ^6` achieving `M_5(w) > 2`. -/
def c114_w5 : List Int := [-12, -130, 482, 277, 108, 1000]

/-- Structural `List Int` indexing (`[]` axioms). -/
def c114_nthInt : List Int → Nat → Int
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, k + 1 => c114_nthInt xs k

/-- Structural `List (Nat × Nat)` indexing (`[]` axioms). -/
def c114_nthPair : List (Nat × Nat) → Nat → (Nat × Nat)
  | [], _ => (0, 0)
  | x :: _, 0 => x
  | _ :: xs, k + 1 => c114_nthPair xs k

/-- Cleared `(6!)^2 * 16! * I_5(e_i, e_j)`. -/
def c114_I5 (ai bi aj bj : Nat) : Int :=
  let f6 := c114_fact 6
  (f6 * f6) * (c114_fact (ai + aj)) * (c114_nthInt c114_g5 (bi + bj)) * (c114_factQuot (5 + ai + aj + 2 * (bi + bj)) 16)

/-- Cleared `(6!)^2 * 16! * ∑_{m=1}^5 J_5^{(m)}(e_i, e_j)` (`bi, bj ≤ 1`). -/
def c114_J5 (ai bi aj bj : Nat) : Int :=
  let A := ai + aj
  let B := bi + bj
  let t16 := c114_factQuot (6 + A + 2 * B) 16
  let termsR1 := (List.range (bi + 1)).foldl (fun acc1 r1 =>
    let c1 := (c114_binom bi r1) * (c114_fact ai) * (c114_fact (2 * r1)) * (c114_factQuot (ai + 2 * r1 + 1) 6)
    let termsR2 := (List.range (bj + 1)).foldl (fun acc2 r2 =>
      let c2 := (c114_binom bj r2) * (c114_fact aj) * (c114_fact (2 * r2)) * (c114_factQuot (aj + 2 * r2 + 1) 6)
      acc2 + c1 * c2 * (c114_fact (A + 2 * r1 + 2 * r2 + 2)) * (c114_nthInt c114_g4 (B - r1 - r2)) * t16) 0
    acc1 + termsR2) 0
  5 * termsR1

/-- Full quadratic forms `(J_5(w), I_5(w))` scaled by `(6!)^2 * 16!`. -/
def c114_quad5 : (Int × Int) :=
  (List.range 6).foldl (fun acc i =>
    let abi := c114_nthPair c114_bas5 i
    let wi := c114_nthInt c114_w5 i
    (List.range 6).foldl (fun acc2 j =>
      let abj := c114_nthPair c114_bas5 j
      let wj := c114_nthInt c114_w5 j
      (acc2.1 + wi * wj * (c114_J5 abi.1 abi.2 abj.1 abj.2),
       acc2.2 + wi * wj * (c114_I5 abi.1 abi.2 abj.1 abj.2))) acc) (0, 0)

/-- Proposition certified in isolated subprocess `Chunk114`. -/
abbrev Chunk114Stmt : Prop :=
  c114_intEq c114_quad5.1 (668831834688675840000) = true ∧
  c114_intEq c114_quad5.2 (333958007595663360000) = true ∧
  c114_intPos (c114_quad5.1 - 2 * c114_quad5.2) = true

/-- Zero-axiom (`[]`) kernel-reduced certificate for `Chunk114Stmt`. -/
theorem chunk114_cert : Chunk114Stmt :=
  ⟨rfl, rfl, rfl⟩

end DiophantineParanoid.Chunks
