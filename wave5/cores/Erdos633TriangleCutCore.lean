/-
Copyright 2026 Left to Solve Outside-Audit Pipeline (Wave 5 Problem A).
Zero-Mathlib (Init-only) Lean 4.36.0 Formal Core for Erdos Problem 633:
  1. Exact Nat and Int squareness, n = 0 upstream edge-case separation, squeeze
     and modular non-square obstructions, and Beeson-Laczkovich-Zhang [BLZ26,
     Proposition 31] mod-3 infinite-descent non-square theorem.
  2. Exact quadratic ring Z[sqrt 3] planar triangle geometry: universal k^2
     regular barycentric sub-grid dissection, Golomb a^2 + b^2 biquadratic
     right-triangle dissections (n = 2, 13, and Pythagorean n = 25 = 5^2
     square-only phenomenon), equilateral n = 2, 3, 6 dissections, and the
     30-60-90 right-triangle n = 3 reptiling.
  3. Exact Dehn / angle-sum Z-linear-independence obstructions (zero-division
     3x3 Cramer-adjugate rank transfer forcing corner-angle permutation /
     equiangular reptiling), the odd-dimension 3x3 non-negative integer matrix
     involution theorem (P^2 = n * I_3 with n > 0 implies IsSquareNat n, contrasted
     with the 2x2 counterexample P^2 = 2 * I_2), Soifer integral-independence
     sufficiency, and Z-linear angle dependence across all 8 [BLZ26, Theorem 1]
     non-square tiling families.
  4. Exact polynomial birational reductions from [BLZ26, Section 4] (Lemma 18
     and Propositions 19-22) mapping non-squareness of incommensurable tile
     counts to rank-0 elliptic curves LMFDB 24.a4, 96.b1, 144.a1, and 36.a2,
     plus exact torsion-point exclusion.
-/

namespace Erdos633TriangleCutCore

/-! ## Section 1. Exact Squareness, n = 0 Boundary, and [BLZ26] Modular Obstructions -/

/-- Exact perfect-square predicate on natural numbers (matching Mathlib IsSquare on Nat). -/
def IsSquareNat (n : Nat) : Prop :=
  ∃ k : Nat, n = k * k

/-- Exact perfect-square predicate on integers (matching Mathlib IsSquare on Int). -/
def IsSquareInt (z : Int) : Prop :=
  ∃ k : Int, z = k * k

theorem isSquareNat_zero : IsSquareNat 0 :=
  ⟨0, rfl⟩

theorem isSquareNat_one : IsSquareNat 1 :=
  ⟨1, rfl⟩

theorem isSquareNat_four : IsSquareNat 4 :=
  ⟨2, rfl⟩

theorem isSquareNat_nine : IsSquareNat 9 :=
  ⟨3, rfl⟩

theorem isSquareNat_twenty_five : IsSquareNat 25 :=
  ⟨5, rfl⟩

theorem isSquareNat_1225 : IsSquareNat 1225 :=
  ⟨35, rfl⟩

theorem isSquareNat_mul {a b : Nat} (ha : IsSquareNat a) (hb : IsSquareNat b) :
    IsSquareNat (a * b) := by
  obtain ⟨ka, rfl⟩ := ha
  obtain ⟨kb, rfl⟩ := hb
  exact ⟨ka * kb, by grind⟩

/-- Upstream n = 0 asymmetry in Erdos 633: IsSquareNat 0 holds, whereas any area-additive
    dissection of a positive-area triangle into n pieces of area tileArea requires n != 0. -/
theorem area_cut_ne_zero {n tileArea totalArea : Nat}
    (hpos : 0 < totalArea) (hsum : n * tileArea = totalArea) : n ≠ 0 := by
  intro h0
  rw [h0, Nat.zero_mul] at hsum
  omega

/-- Because n = 0 cannot dissect a positive-area triangle, (Cuttable n -> IsSquareNat n)
    holds vacuously at n = 0, whereas (IsSquareNat n -> Cuttable n) fails at n = 0. -/
theorem vacuous_zero_implication {Cuttable : Nat → Prop}
    (hne : ∀ n : Nat, Cuttable n → n ≠ 0) :
    (∀ n : Nat, Cuttable n → IsSquareNat n) ↔
      (∀ n : Nat, n ≠ 0 → Cuttable n → IsSquareNat n) := by
  constructor
  · intro h n _ hcut
    exact h n hcut
  · intro h n hcut
    exact h n (hne n hcut) hcut

theorem converse_fails_at_zero {Cuttable : Nat → Prop}
    (hne : ∀ n : Nat, Cuttable n → n ≠ 0) :
    ¬ (∀ n : Nat, IsSquareNat n → Cuttable n) := by
  intro hall
  exact hne 0 (hall 0 isSquareNat_zero) rfl

theorem nat_mul_self_mono {a b : Nat} (hab : a ≤ b) : a * a ≤ b * b :=
  Nat.mul_le_mul hab hab

/-- General strict-squeeze non-square certificate: no natural number strictly between
    consecutive squares k^2 and (k+1)^2 is a perfect square. -/
theorem not_isSquareNat_of_lt_between (k n : Nat)
    (hlo : k * k < n) (hhi : n < (k + 1) * (k + 1)) : ¬ IsSquareNat n := by
  intro ⟨m, hm⟩
  by_cases hmk : m ≤ k
  · have hle : m * m ≤ k * k := nat_mul_self_mono hmk
    omega
  · have hkm : k + 1 ≤ m := by omega
    have hge : (k + 1) * (k + 1) ≤ m * m := nat_mul_self_mono hkm
    omega

theorem not_isSquareNat_two : ¬ IsSquareNat 2 :=
  not_isSquareNat_of_lt_between 1 2 (by decide) (by decide)

theorem not_isSquareNat_three : ¬ IsSquareNat 3 :=
  not_isSquareNat_of_lt_between 1 3 (by decide) (by decide)

theorem not_isSquareNat_five : ¬ IsSquareNat 5 :=
  not_isSquareNat_of_lt_between 2 5 (by decide) (by decide)

theorem not_isSquareNat_six : ¬ IsSquareNat 6 :=
  not_isSquareNat_of_lt_between 2 6 (by decide) (by decide)

/-- Golomb biquadratic tile count 2^2 + 3^2 = 13 is non-square. -/
theorem not_isSquareNat_thirteen : ¬ IsSquareNat 13 :=
  not_isSquareNat_of_lt_between 3 13 (by decide) (by decide)

/-- Smallest [BLZ26, Case 7] triquadratic tile count 2 * 4^2 - 2^2 = 28 is non-square. -/
theorem not_isSquareNat_twenty_eight : ¬ IsSquareNat 28 :=
  not_isSquareNat_of_lt_between 5 28 (by decide) (by decide)

/-- [BLZ26, Case 6, Figure 13] tile count N = 77 for the (2, 3, 4) Group 1 tile is non-square. -/
theorem not_isSquareNat_seventy_seven : ¬ IsSquareNat 77 :=
  not_isSquareNat_of_lt_between 8 77 (by decide) (by decide)

/-- Herdt [BLZ26, Figure 5] equilateral tiling by (3, 5, 7) uses N = 1215 non-square tiles. -/
theorem not_isSquareNat_1215 : ¬ IsSquareNat 1215 :=
  not_isSquareNat_of_lt_between 34 1215 (by decide) (by decide)

/-- [BLZ26, Example 6.1, Figure 10] Group 2 tiling by (3, 5, 7) uses N = 3575 non-square tiles. -/
theorem not_isSquareNat_3575 : ¬ IsSquareNat 3575 :=
  not_isSquareNat_of_lt_between 59 3575 (by decide) (by decide)

theorem not_isSquareNat_of_mod3_eq_two {n : Nat} (h : n % 3 = 2) : ¬ IsSquareNat n := by
  intro ⟨k, hk⟩
  let q := k / 3
  have hq : k = 3 * q + k % 3 := by omega
  have hr : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  cases hr with
  | inl h0 =>
    have hsq : k * k = 3 * (3 * q * q) := by grind
    omega
  | inr h12 =>
    cases h12 with
    | inl h1 =>
      have hsq : k * k = 3 * (3 * q * q + 2 * q) + 1 := by grind
      omega
    | inr h2 =>
      have hsq : k * k = 3 * (3 * q * q + 4 * q + 1) + 1 := by grind
      omega

theorem not_isSquareNat_of_mod4_eq_two {n : Nat} (h : n % 4 = 2) : ¬ IsSquareNat n := by
  intro ⟨k, hk⟩
  let q := k / 2
  have hq : k = 2 * q + k % 2 := by omega
  have hr : k % 2 = 0 ∨ k % 2 = 1 := by omega
  cases hr with
  | inl h0 =>
    have hsq : k * k = 4 * (q * q) := by grind
    omega
  | inr h1 =>
    have hsq : k * k = 4 * (q * q + q) + 1 := by grind
    omega

theorem not_isSquareNat_of_mod4_eq_three {n : Nat} (h : n % 4 = 3) : ¬ IsSquareNat n := by
  intro ⟨k, hk⟩
  let q := k / 2
  have hq : k = 2 * q + k % 2 := by omega
  have hr : k % 2 = 0 ∨ k % 2 = 1 := by omega
  cases hr with
  | inl h0 =>
    have hsq : k * k = 4 * (q * q) := by grind
    omega
  | inr h1 =>
    have hsq : k * k = 4 * (q * q + q) + 1 := by grind
    omega

/-- Exact mod-3 classification of integer squares and residue classes. -/
theorem int_mod3_decomp (z : Int) :
    (∃ q : Int, z = 3 * q ∧ z * z = 3 * (3 * q * q)) ∨
    (∃ q : Int, (z = 3 * q + 1 ∨ z = 3 * q + 2) ∧ ∃ s : Int, z * z = 3 * s + 1) := by
  let q := z / 3
  have hdiv : 3 * q + z % 3 = z := by omega
  have hmod : z % 3 = 0 ∨ z % 3 = 1 ∨ z % 3 = 2 := by omega
  cases hmod with
  | inl h0 =>
    left
    have hz : z = 3 * q := by omega
    exact ⟨q, hz, by grind⟩
  | inr h12 =>
    right
    cases h12 with
    | inl h1 =>
      have hz : z = 3 * q + 1 := by omega
      exact ⟨q, Or.inl hz, 3 * q * q + 2 * q, by grind⟩
    | inr h2 =>
      have hz : z = 3 * q + 2 := by omega
      exact ⟨q, Or.inr hz, 3 * q * q + 4 * q + 1, by grind⟩

theorem int_fourth_mod3_decomp (z : Int) :
    (∃ q : Int, z = 3 * q) ∨ (∃ s : Int, (z * z) * (z * z) = 3 * s + 1) := by
  cases int_mod3_decomp z with
  | inl h0 =>
    obtain ⟨q, hzq, _⟩ := h0
    exact Or.inl ⟨q, hzq⟩
  | inr h1 =>
    obtain ⟨_, _, s, hs⟩ := h1
    exact Or.inr ⟨3 * s * s + 2 * s, by grind⟩

/-- Helper ring identity for [BLZ26, Proposition 31]. -/
theorem blz26_prop31_mod3_split (a b : Int) :
    2 * (b * b - 3 * a * a) * (b * b + 6 * a * b - 3 * a * a) =
      2 * ((b * b) * (b * b)) +
        3 * (4 * a * (b * (b * b)) - 4 * (a * a) * (b * b) - 12 * (a * (a * a)) * b + 6 * ((a * a) * (a * a))) := by
  grind

/-- Exact descent identity when b = 3 * c in [BLZ26, Proposition 31]. -/
theorem blz26_prop31_descent_factor (a c : Int) :
    2 * ((3 * c) * (3 * c) - 3 * a * a) * ((3 * c) * (3 * c) + 6 * a * (3 * c) - 3 * a * a) =
      9 * (2 * (3 * c * c - a * a) * (3 * c * c + 6 * a * c - a * a)) := by
  grind

/-- Second mod-3 expansion on the descended factor Q(a, c) in [BLZ26, Proposition 31]. -/
theorem blz26_prop31_descended_mod3_split (a c : Int) :
    2 * (3 * c * c - a * a) * (3 * c * c + 6 * a * c - a * a) =
      2 * ((a * a) * (a * a)) +
        3 * (6 * ((c * c) * (c * c)) + 12 * a * (c * (c * c)) - 4 * (a * a) * (c * c) - 4 * (a * (a * a)) * c) := by
  grind

/-- Formal proof of [BLZ26, Proposition 31] non-squareness step:
    For any integers a, b not both divisible by 3,
    P(a, b) = 2 * (b^2 - 3*a^2) * (b^2 + 6*a*b - 3*a^2) is never an integer square. -/
theorem blz26_prop31_mod3_obstruction (a b : Int)
    (hcop3 : ¬ (a % 3 = 0 ∧ b % 3 = 0)) :
    ¬ IsSquareInt (2 * (b * b - 3 * a * a) * (b * b + 6 * a * b - 3 * a * a)) := by
  intro ⟨z, hz⟩
  cases int_fourth_mod3_decomp b with
  | inr hb_not3 =>
    obtain ⟨sb, hsb⟩ := hb_not3
    have hP : ∃ k : Int, 2 * (b * b - 3 * a * a) * (b * b + 6 * a * b - 3 * a * a) = 3 * k + 2 := by
      refine ⟨2 * sb + (4 * a * (b * (b * b)) - 4 * (a * a) * (b * b) - 12 * (a * (a * a)) * b + 6 * ((a * a) * (a * a))), ?_⟩
      rw [blz26_prop31_mod3_split, hsb]
      omega
    obtain ⟨k, hk⟩ := hP
    cases int_mod3_decomp z with
    | inl hz0 =>
      obtain ⟨qz, _, hzz⟩ := hz0
      omega
    | inr hz1 =>
      obtain ⟨_, _, sz, hzz⟩ := hz1
      omega
  | inl hb3 =>
    obtain ⟨c, rfl⟩ := hb3
    have hfac := blz26_prop31_descent_factor a c
    rw [hfac] at hz
    cases int_mod3_decomp z with
    | inr hz_not3 =>
      obtain ⟨_, _, sz, hzz⟩ := hz_not3
      omega
    | inl hz3 =>
      obtain ⟨w, _, hzz⟩ := hz3
      have hQeq : 2 * (3 * c * c - a * a) * (3 * c * c + 6 * a * c - a * a) = w * w := by grind
      cases int_fourth_mod3_decomp a with
      | inl ha3 =>
        obtain ⟨qa, rfl⟩ := ha3
        exact hcop3 ⟨by omega, by omega⟩
      | inr ha_not3 =>
        obtain ⟨sa, hsa⟩ := ha_not3
        have hQ : ∃ k : Int, 2 * (3 * c * c - a * a) * (3 * c * c + 6 * a * c - a * a) = 3 * k + 2 := by
          refine ⟨2 * sa + (6 * ((c * c) * (c * c)) + 12 * a * (c * (c * c)) - 4 * (a * a) * (c * c) - 4 * (a * (a * a)) * c), ?_⟩
          rw [blz26_prop31_descended_mod3_split, hsa]
          omega
        obtain ⟨k, hk⟩ := hQ
        cases int_mod3_decomp w with
        | inl hw0 =>
          obtain ⟨qw, _, hww⟩ := hw0
          omega
        | inr hw1 =>
          obtain ⟨_, _, sw, hww⟩ := hw1
          omega

/-! ## Section 2. Exact Quadratic Ring Z[sqrt 3] Planar Geometry & Constructive Dissections -/

/-- Exact element re + im * sqrt(3) in Z[sqrt 3]. -/
structure ZSqrt3 where
  re : Int
  im : Int
deriving DecidableEq

namespace ZSqrt3

def zero : ZSqrt3 := ⟨0, 0⟩
def one : ZSqrt3 := ⟨1, 0⟩
def ofInt (n : Int) : ZSqrt3 := ⟨n, 0⟩
def sqrt3 : ZSqrt3 := ⟨0, 1⟩

def add (x y : ZSqrt3) : ZSqrt3 :=
  ⟨x.re + y.re, x.im + y.im⟩

def sub (x y : ZSqrt3) : ZSqrt3 :=
  ⟨x.re - y.re, x.im - y.im⟩

def neg (x : ZSqrt3) : ZSqrt3 :=
  ⟨-x.re, -x.im⟩

def mul (x y : ZSqrt3) : ZSqrt3 :=
  ⟨x.re * y.re + 3 * x.im * y.im, x.re * y.im + x.im * y.re⟩

theorem ext {x y : ZSqrt3} (hre : x.re = y.re) (him : x.im = y.im) : x = y := by
  cases x
  cases y
  simp at hre him
  rw [hre, him]

@[simp] theorem add_re (x y : ZSqrt3) : (add x y).re = x.re + y.re := rfl
@[simp] theorem add_im (x y : ZSqrt3) : (add x y).im = x.im + y.im := rfl
@[simp] theorem sub_re (x y : ZSqrt3) : (sub x y).re = x.re - y.re := rfl
@[simp] theorem sub_im (x y : ZSqrt3) : (sub x y).im = x.im - y.im := rfl
@[simp] theorem neg_re (x : ZSqrt3) : (neg x).re = -x.re := rfl
@[simp] theorem neg_im (x : ZSqrt3) : (neg x).im = -x.im := rfl
@[simp] theorem mul_re (x y : ZSqrt3) : (mul x y).re = x.re * y.re + 3 * x.im * y.im := rfl
@[simp] theorem mul_im (x y : ZSqrt3) : (mul x y).im = x.re * y.im + x.im * y.re := rfl
@[simp] theorem ofInt_re (n : Int) : (ofInt n).re = n := rfl
@[simp] theorem ofInt_im (n : Int) : (ofInt n).im = 0 := rfl

end ZSqrt3

/-- Planar point over Z[sqrt 3]. -/
structure Pt2 where
  x : ZSqrt3
  y : ZSqrt3
deriving DecidableEq

namespace Pt2

def origin : Pt2 := ⟨ZSqrt3.zero, ZSqrt3.zero⟩

def add (p q : Pt2) : Pt2 :=
  ⟨ZSqrt3.add p.x q.x, ZSqrt3.add p.y q.y⟩

def sub (p q : Pt2) : Pt2 :=
  ⟨ZSqrt3.sub p.x q.x, ZSqrt3.sub p.y q.y⟩

def smulInt (k : Int) (p : Pt2) : Pt2 :=
  ⟨ZSqrt3.mul (ZSqrt3.ofInt k) p.x, ZSqrt3.mul (ZSqrt3.ofInt k) p.y⟩

def dot (p q : Pt2) : ZSqrt3 :=
  ZSqrt3.add (ZSqrt3.mul p.x q.x) (ZSqrt3.mul p.y q.y)

def sqDist (p q : Pt2) : ZSqrt3 :=
  let dx := ZSqrt3.sub q.x p.x
  let dy := ZSqrt3.sub q.y p.y
  ZSqrt3.add (ZSqrt3.mul dx dx) (ZSqrt3.mul dy dy)

end Pt2

/-- Planar triangle over Z[sqrt 3]^2. -/
structure Tri2 where
  v0 : Pt2
  v1 : Pt2
  v2 : Pt2
deriving DecidableEq

/-- Exact doubled signed area det(v1 - v0, v2 - v0) in Z[sqrt 3]. -/
def twiceSignedArea (T : Tri2) : ZSqrt3 :=
  let dx1 := ZSqrt3.sub T.v1.x T.v0.x
  let dy1 := ZSqrt3.sub T.v1.y T.v0.y
  let dx2 := ZSqrt3.sub T.v2.x T.v0.x
  let dy2 := ZSqrt3.sub T.v2.y T.v0.y
  ZSqrt3.sub (ZSqrt3.mul dx1 dy2) (ZSqrt3.mul dy1 dx2)

/-- Exact squared side-length triple (|v0 v1|^2, |v1 v2|^2, |v2 v0|^2). -/
def sqSides (T : Tri2) : ZSqrt3 × ZSqrt3 × ZSqrt3 :=
  (Pt2.sqDist T.v0 T.v1, Pt2.sqDist T.v1 T.v2, Pt2.sqDist T.v2 T.v0)

/-- Congruence of triangles by SSS (matching squared side-length triples up to S_3 permutation). -/
def SameSqSidesUpToPerm (T1 T2 : Tri2) : Prop :=
  let (a1, b1, c1) := sqSides T1
  let (a2, b2, c2) := sqSides T2
  (a1 = a2 ∧ b1 = b2 ∧ c1 = c2) ∨
  (a1 = a2 ∧ b1 = c2 ∧ c1 = b2) ∨
  (a1 = b2 ∧ b1 = a2 ∧ c1 = c2) ∨
  (a1 = b2 ∧ b1 = c2 ∧ c1 = a2) ∨
  (a1 = c2 ∧ b1 = a2 ∧ c1 = b2) ∨
  (a1 = c2 ∧ b1 = b2 ∧ c1 = a2)

/-! ### 2A. Universal k^2 Regular Quadratic Sub-Grid Dissection -/

def unitBaseTri (u1 u2 : Pt2) : Tri2 :=
  ⟨Pt2.origin, u1, u2⟩

def scaledBaseTri (u1 u2 : Pt2) (k : Int) : Tri2 :=
  ⟨Pt2.origin, Pt2.smulInt k u1, Pt2.smulInt k u2⟩

def gridPoint (u1 u2 : Pt2) (i j : Int) : Pt2 :=
  Pt2.add (Pt2.smulInt i u1) (Pt2.smulInt j u2)

def upGridTile (u1 u2 : Pt2) (i j : Int) : Tri2 :=
  ⟨gridPoint u1 u2 i j, gridPoint u1 u2 (i + 1) j, gridPoint u1 u2 i (j + 1)⟩

def downGridTile (u1 u2 : Pt2) (i j : Int) : Tri2 :=
  ⟨gridPoint u1 u2 (i + 1) (j + 1), gridPoint u1 u2 i (j + 1), gridPoint u1 u2 (i + 1) j⟩

theorem upGridTile_sqSides_eq (u1 u2 : Pt2) (i j : Int) :
    sqSides (upGridTile u1 u2 i j) = sqSides (unitBaseTri u1 u2) := by
  cases u1 with | mk x1 y1 =>
  cases u2 with | mk x2 y2 =>
  cases x1; cases y1; cases x2; cases y2
  dsimp [sqSides, upGridTile, unitBaseTri, gridPoint, Pt2.origin, Pt2.add, Pt2.smulInt, Pt2.sqDist,
    ZSqrt3.zero, ZSqrt3.add, ZSqrt3.sub, ZSqrt3.mul, ZSqrt3.ofInt]
  grind

theorem upGridTile_congruent (u1 u2 : Pt2) (i j : Int) :
    SameSqSidesUpToPerm (upGridTile u1 u2 i j) (unitBaseTri u1 u2) := by
  unfold SameSqSidesUpToPerm
  rw [upGridTile_sqSides_eq]
  exact Or.inl ⟨rfl, rfl, rfl⟩

theorem downGridTile_sqSides_eq (u1 u2 : Pt2) (i j : Int) :
    sqSides (downGridTile u1 u2 i j) = sqSides (unitBaseTri u1 u2) := by
  cases u1 with | mk x1 y1 =>
  cases u2 with | mk x2 y2 =>
  cases x1; cases y1; cases x2; cases y2
  dsimp [sqSides, downGridTile, unitBaseTri, gridPoint, Pt2.origin, Pt2.add, Pt2.smulInt, Pt2.sqDist,
    ZSqrt3.zero, ZSqrt3.add, ZSqrt3.sub, ZSqrt3.mul, ZSqrt3.ofInt]
  grind

theorem downGridTile_congruent (u1 u2 : Pt2) (i j : Int) :
    SameSqSidesUpToPerm (downGridTile u1 u2 i j) (unitBaseTri u1 u2) := by
  unfold SameSqSidesUpToPerm
  rw [downGridTile_sqSides_eq]
  exact Or.inl ⟨rfl, rfl, rfl⟩

theorem upGridTile_area_eq (u1 u2 : Pt2) (i j : Int) :
    twiceSignedArea (upGridTile u1 u2 i j) = twiceSignedArea (unitBaseTri u1 u2) := by
  cases u1 with | mk x1 y1 =>
  cases u2 with | mk x2 y2 =>
  cases x1; cases y1; cases x2; cases y2
  dsimp [twiceSignedArea, upGridTile, unitBaseTri, gridPoint, Pt2.origin, Pt2.add, Pt2.smulInt,
    ZSqrt3.zero, ZSqrt3.add, ZSqrt3.sub, ZSqrt3.mul, ZSqrt3.ofInt]
  grind

theorem downGridTile_area_eq (u1 u2 : Pt2) (i j : Int) :
    twiceSignedArea (downGridTile u1 u2 i j) = twiceSignedArea (unitBaseTri u1 u2) := by
  cases u1 with | mk x1 y1 =>
  cases u2 with | mk x2 y2 =>
  cases x1; cases y1; cases x2; cases y2
  dsimp [twiceSignedArea, downGridTile, unitBaseTri, gridPoint, Pt2.origin, Pt2.add, Pt2.smulInt,
    ZSqrt3.zero, ZSqrt3.add, ZSqrt3.sub, ZSqrt3.mul, ZSqrt3.ofInt]
  grind

theorem scaledBaseTri_area_eq_sq_mul (u1 u2 : Pt2) (k : Int) :
    twiceSignedArea (scaledBaseTri u1 u2 k) =
      ZSqrt3.mul (ZSqrt3.ofInt (k * k)) (twiceSignedArea (unitBaseTri u1 u2)) := by
  cases u1 with | mk x1 y1 =>
  cases u2 with | mk x2 y2 =>
  cases x1; cases y1; cases x2; cases y2
  dsimp [twiceSignedArea, scaledBaseTri, unitBaseTri, Pt2.origin, Pt2.smulInt,
    ZSqrt3.zero, ZSqrt3.sub, ZSqrt3.mul, ZSqrt3.ofInt]
  grind

def upTileCount : Nat → Nat
  | 0 => 0
  | k + 1 => upTileCount k + (k + 1)

def downTileCount : Nat → Nat
  | 0 => 0
  | k + 1 => downTileCount k + k

theorem upTileCount_add_downTileCount_eq_sq (k : Nat) :
    upTileCount k + downTileCount k = k * k := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp [upTileCount, downTileCount]
    grind

/-! ### 2B. Golomb Biquadratic Right-Triangle Dissections (n = a^2 + b^2) -/

def golombBigTri (a b : Int) : Tri2 :=
  let s := a * a + b * b
  ⟨Pt2.origin, ⟨ZSqrt3.ofInt (a * s), ZSqrt3.zero⟩, ⟨ZSqrt3.zero, ZSqrt3.ofInt (b * s)⟩⟩

def golombFoot (a b : Int) : Pt2 :=
  ⟨ZSqrt3.ofInt (a * b * b), ZSqrt3.ofInt (a * a * b)⟩

/-- Unit tile for the a x a quadratic subdivision of the lower altitude right sub-triangle. -/
def golombUnitA (a b : Int) : Tri2 :=
  ⟨Pt2.origin,
   ⟨ZSqrt3.ofInt (a * a + b * b), ZSqrt3.zero⟩,
   ⟨ZSqrt3.ofInt (b * b), ZSqrt3.ofInt (a * b)⟩⟩

/-- Unit tile for the b x b quadratic subdivision of the upper altitude right sub-triangle. -/
def golombUnitB (a b : Int) : Tri2 :=
  ⟨Pt2.origin,
   ⟨ZSqrt3.ofInt (a * b), ZSqrt3.ofInt (a * a)⟩,
   ⟨ZSqrt3.zero, ZSqrt3.ofInt (a * a + b * b)⟩⟩

/-- The altitude foot H = (a*b^2, a^2*b) lies on the hypotenuse b*x + a*y = a*b*(a^2 + b^2). -/
theorem golombFoot_on_hypotenuse (a b : Int) :
    b * (golombFoot a b).x.re + a * (golombFoot a b).y.re = a * b * (a * a + b * b) := by
  dsimp [golombFoot, ZSqrt3.ofInt]
  grind

/-- The altitude vector H is orthogonal to the hypotenuse vector (-a*(a^2+b^2), b*(a^2+b^2)). -/
theorem golombFoot_orthogonal_hypotenuse (a b : Int) :
    Pt2.dot (golombFoot a b)
      (Pt2.sub ⟨ZSqrt3.zero, ZSqrt3.ofInt (b * (a * a + b * b))⟩
               ⟨ZSqrt3.ofInt (a * (a * a + b * b)), ZSqrt3.zero⟩) = ZSqrt3.zero := by
  dsimp [golombFoot, Pt2.dot, Pt2.sub, ZSqrt3.zero, ZSqrt3.ofInt, ZSqrt3.add, ZSqrt3.sub, ZSqrt3.mul]
  grind

/-- All a^2 tiles from Sub-triangle A and all b^2 tiles from Sub-triangle B are congruent,
    sharing squared side-lengths ((a^2+b^2)^2, a^2*(a^2+b^2), b^2*(a^2+b^2)). -/
theorem golombUnits_congruent (a b : Int) :
    SameSqSidesUpToPerm (golombUnitA a b) (golombUnitB a b) := by
  unfold SameSqSidesUpToPerm
  right; right; right; right; left
  dsimp [sqSides, golombUnitA, golombUnitB, Pt2.origin, Pt2.sqDist,
    ZSqrt3.zero, ZSqrt3.ofInt, ZSqrt3.add, ZSqrt3.sub, ZSqrt3.mul]
  grind

/-- Exact area conservation for the Golomb a^2 + b^2 biquadratic right-triangle dissection. -/
theorem golomb_biquadratic_area_eq (a b : Int) :
    ZSqrt3.add
      (ZSqrt3.mul (ZSqrt3.ofInt (a * a)) (twiceSignedArea (golombUnitA a b)))
      (ZSqrt3.mul (ZSqrt3.ofInt (b * b)) (twiceSignedArea (golombUnitB a b))) =
    twiceSignedArea (golombBigTri a b) := by
  dsimp [twiceSignedArea, golombUnitA, golombUnitB, golombBigTri, Pt2.origin,
    ZSqrt3.zero, ZSqrt3.ofInt, ZSqrt3.add, ZSqrt3.sub, ZSqrt3.mul]
  grind

/-- Counterexample decoy formalization: for ANY Pythagorean right triangle (a^2 + b^2 = c^2),
    every Golomb biquadratic reptiling count (d*a)^2 + (d*b)^2 = (d*c)^2 IS a perfect square. -/
theorem pythagorean_biquadratic_always_square {a b c : Nat} (hpyth : a * a + b * b = c * c) (d : Nat) :
    IsSquareNat ((d * a) * (d * a) + (d * b) * (d * b)) :=
  ⟨d * c, by grind⟩

/-! ### 2C. Equilateral (n = 2, 3, 6) and 30-60-90 (n = 3) Exact Z[sqrt 3] Dissections -/

def equilBig : Tri2 :=
  ⟨⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨12, 0⟩, ⟨0, 0⟩⟩, ⟨⟨6, 0⟩, ⟨0, 6⟩⟩⟩

def equilCentroid : Pt2 := ⟨⟨6, 0⟩, ⟨0, 2⟩⟩
def equilMid01 : Pt2 := ⟨⟨6, 0⟩, ⟨0, 0⟩⟩
def equilMid12 : Pt2 := ⟨⟨9, 0⟩, ⟨0, 3⟩⟩
def equilMid20 : Pt2 := ⟨⟨3, 0⟩, ⟨0, 3⟩⟩

theorem equilBig_is_equilateral :
    sqSides equilBig = (⟨144, 0⟩, ⟨144, 0⟩, ⟨144, 0⟩) := by
  decide

/-- Equilateral n = 2 dissection along altitude into two congruent 30-60-90 triangles. -/
theorem equilateral_cut_2_verified :
    let t1 : Tri2 := ⟨equilBig.v0, equilMid01, equilBig.v2⟩
    let t2 : Tri2 := ⟨equilMid01, equilBig.v1, equilBig.v2⟩
    SameSqSidesUpToPerm t1 t2 ∧
      ZSqrt3.add (twiceSignedArea t1) (twiceSignedArea t2) = twiceSignedArea equilBig ∧
      ¬ IsSquareNat 2 := by
  refine ⟨by unfold SameSqSidesUpToPerm; decide, by decide, not_isSquareNat_two⟩

/-- Equilateral n = 3 dissection around centroid into three congruent 30-30-120 triangles. -/
theorem equilateral_cut_3_verified :
    let t1 : Tri2 := ⟨equilBig.v0, equilBig.v1, equilCentroid⟩
    let t2 : Tri2 := ⟨equilBig.v1, equilBig.v2, equilCentroid⟩
    let t3 : Tri2 := ⟨equilBig.v2, equilBig.v0, equilCentroid⟩
    SameSqSidesUpToPerm t1 t2 ∧
      SameSqSidesUpToPerm t2 t3 ∧
      ZSqrt3.add (ZSqrt3.add (twiceSignedArea t1) (twiceSignedArea t2)) (twiceSignedArea t3) =
        twiceSignedArea equilBig ∧
      ¬ IsSquareNat 3 := by
  refine ⟨by unfold SameSqSidesUpToPerm; decide,
          by unfold SameSqSidesUpToPerm; decide,
          by decide,
          not_isSquareNat_three⟩

/-- Equilateral n = 6 barycentric dissection into six congruent 30-60-90 triangles. -/
theorem equilateral_cut_6_verified :
    let b1 : Tri2 := ⟨equilBig.v0, equilMid01, equilCentroid⟩
    let b2 : Tri2 := ⟨equilMid01, equilBig.v1, equilCentroid⟩
    let b3 : Tri2 := ⟨equilBig.v1, equilMid12, equilCentroid⟩
    let b4 : Tri2 := ⟨equilMid12, equilBig.v2, equilCentroid⟩
    let b5 : Tri2 := ⟨equilBig.v2, equilMid20, equilCentroid⟩
    let b6 : Tri2 := ⟨equilMid20, equilBig.v0, equilCentroid⟩
    SameSqSidesUpToPerm b1 b2 ∧
      SameSqSidesUpToPerm b1 b3 ∧
      SameSqSidesUpToPerm b1 b4 ∧
      SameSqSidesUpToPerm b1 b5 ∧
      SameSqSidesUpToPerm b1 b6 ∧
      ZSqrt3.add
        (ZSqrt3.add (ZSqrt3.add (twiceSignedArea b1) (twiceSignedArea b2))
                    (ZSqrt3.add (twiceSignedArea b3) (twiceSignedArea b4)))
        (ZSqrt3.add (twiceSignedArea b5) (twiceSignedArea b6)) = twiceSignedArea equilBig ∧
      ¬ IsSquareNat 6 := by
  refine ⟨by unfold SameSqSidesUpToPerm; decide,
          by unfold SameSqSidesUpToPerm; decide,
          by unfold SameSqSidesUpToPerm; decide,
          by unfold SameSqSidesUpToPerm; decide,
          by unfold SameSqSidesUpToPerm; decide,
          by decide,
          not_isSquareNat_six⟩

/-- Exact n = 3 reptiling of the 30-60-90 right triangle [BLZ26, Case 3, Figure 7]:
    W0 = (0,0), W1 = (6,0), W2 = (0, 2*sqrt 3) cut via E = (2,0) and M = (3, sqrt 3). -/
theorem right_30_60_90_cut_3_verified :
    let W : Tri2 := ⟨⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨6, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 2⟩⟩⟩
    let E : Pt2 := ⟨⟨2, 0⟩, ⟨0, 0⟩⟩
    let M : Pt2 := ⟨⟨3, 0⟩, ⟨0, 1⟩⟩
    let r1 : Tri2 := ⟨W.v0, E, W.v2⟩
    let r2 : Tri2 := ⟨E, W.v1, M⟩
    let r3 : Tri2 := ⟨E, M, W.v2⟩
    SameSqSidesUpToPerm r1 r2 ∧
      SameSqSidesUpToPerm r1 r3 ∧
      ZSqrt3.add (ZSqrt3.add (twiceSignedArea r1) (twiceSignedArea r2)) (twiceSignedArea r3) =
        twiceSignedArea W ∧
      ¬ IsSquareNat 3 := by
  refine ⟨by unfold SameSqSidesUpToPerm; decide,
          by unfold SameSqSidesUpToPerm; decide,
          by decide,
          not_isSquareNat_three⟩

/-! ## Section 3. Dehn / Angle-Sum Z-Linear Independence & Odd-Dimension Monomial Obstructions -/

/-- Minimal Z-module interface for torsion-free / exact linear-independence proofs over Int
    (instantiates cleanly to R, Z[sqrt 3], or any additive group). -/
structure ZModStruct (α : Type) where
  zero : α
  add : α → α → α
  zsmul : Int → α → α
  add_assoc : ∀ x y z : α, add (add x y) z = add x (add y z)
  add_comm : ∀ x y : α, add x y = add y x
  zero_add : ∀ x : α, add zero x = x
  zsmul_zero : ∀ x : α, zsmul 0 x = zero
  one_zsmul : ∀ x : α, zsmul 1 x = x
  add_zsmul : ∀ (a b : Int) (x : α), zsmul (a + b) x = add (zsmul a x) (zsmul b x)
  mul_zsmul : ∀ (a b : Int) (x : α), zsmul (a * b) x = zsmul a (zsmul b x)
  zsmul_add : ∀ (a : Int) (x y : α), zsmul a (add x y) = add (zsmul a x) (zsmul a y)

/-- Linear combination c0*x0 + c1*x1 + c2*x2 in an abstract Z-module. -/
def zComb3 {α : Type} (M : ZModStruct α) (c0 c1 c2 : Int) (x0 x1 x2 : α) : α :=
  M.add (M.add (M.zsmul c0 x0) (M.zsmul c1 x1)) (M.zsmul c2 x2)

/-- Z-linear independence of a triple (x0, x1, x2). -/
def ZLinearIndep3 {α : Type} (M : ZModStruct α) (x0 x1 x2 : α) : Prop :=
  ∀ c0 c1 c2 : Int, zComb3 M c0 c1 c2 x0 x1 x2 = M.zero → c0 = 0 ∧ c1 = 0 ∧ c2 = 0

/-- 3x3 integer matrix represented explicitly by its 9 entries. -/
structure Mat3Z where
  m00 : Int
  m01 : Int
  m02 : Int
  m10 : Int
  m11 : Int
  m12 : Int
  m20 : Int
  m21 : Int
  m22 : Int
deriving DecidableEq

def det3Z (A : Mat3Z) : Int :=
  A.m00 * (A.m11 * A.m22 - A.m12 * A.m21) -
  A.m01 * (A.m10 * A.m22 - A.m12 * A.m20) +
  A.m02 * (A.m10 * A.m21 - A.m11 * A.m20)

def adj3Z (A : Mat3Z) : Mat3Z :=
  { m00 := A.m11 * A.m22 - A.m12 * A.m21
    m01 := A.m02 * A.m21 - A.m01 * A.m22
    m02 := A.m01 * A.m12 - A.m02 * A.m11
    m10 := A.m12 * A.m20 - A.m10 * A.m22
    m11 := A.m00 * A.m22 - A.m02 * A.m20
    m12 := A.m02 * A.m10 - A.m00 * A.m12
    m20 := A.m10 * A.m21 - A.m11 * A.m20
    m21 := A.m01 * A.m20 - A.m00 * A.m21
    m22 := A.m00 * A.m11 - A.m01 * A.m10 }

def mulMat3Z (A B : Mat3Z) : Mat3Z :=
  { m00 := A.m00 * B.m00 + A.m01 * B.m10 + A.m02 * B.m20
    m01 := A.m00 * B.m01 + A.m01 * B.m11 + A.m02 * B.m21
    m02 := A.m00 * B.m02 + A.m01 * B.m12 + A.m02 * B.m22
    m10 := A.m10 * B.m00 + A.m11 * B.m10 + A.m12 * B.m20
    m11 := A.m10 * B.m01 + A.m11 * B.m11 + A.m12 * B.m21
    m12 := A.m10 * B.m02 + A.m11 * B.m12 + A.m12 * B.m22
    m20 := A.m20 * B.m00 + A.m21 * B.m10 + A.m22 * B.m20
    m21 := A.m20 * B.m01 + A.m21 * B.m11 + A.m22 * B.m21
    m22 := A.m20 * B.m02 + A.m21 * B.m12 + A.m22 * B.m22 }

def scalarMat3Z (d : Int) : Mat3Z :=
  { m00 := d, m01 := 0, m02 := 0
    m10 := 0, m11 := d, m12 := 0
    m20 := 0, m21 := 0, m22 := d }

/-- Universal 3x3 integer Cramer-adjugate identity: adj(A) * A = det(A) * I_3. -/
theorem adj3Z_mul_self (A : Mat3Z) :
    mulMat3Z (adj3Z A) A = scalarMat3Z (det3Z A) := by
  cases A
  dsimp [mulMat3Z, adj3Z, scalarMat3Z, det3Z]
  grind

theorem zMod_add_zero {α : Type} (M : ZModStruct α) (x : α) : M.add x M.zero = x := by
  rw [M.add_comm, M.zero_add]

theorem zMod_zsmul_zero_right {α : Type} (M : ZModStruct α) (a : Int) :
    M.zsmul a M.zero = M.zero :=
  calc
    M.zsmul a M.zero = M.zsmul a (M.zsmul 0 M.zero) := by rw [M.zsmul_zero]
    _ = M.zsmul (a * 0) M.zero := (M.mul_zsmul a 0 M.zero).symm
    _ = M.zsmul 0 M.zero := by rw [Int.mul_zero]
    _ = M.zero := M.zsmul_zero M.zero

/-- Reassociation identity: d0*(A0.v) + d1*(A1.v) + d2*(A2.v) = (d^T * A) . v. -/
theorem zComb3_mat_assoc {α : Type} (M : ZModStruct α)
    (d0 d1 d2 : Int) (A : Mat3Z) (x0 x1 x2 : α) :
    zComb3 M d0 d1 d2
      (zComb3 M A.m00 A.m01 A.m02 x0 x1 x2)
      (zComb3 M A.m10 A.m11 A.m12 x0 x1 x2)
      (zComb3 M A.m20 A.m21 A.m22 x0 x1 x2) =
    zComb3 M
      (d0 * A.m00 + d1 * A.m10 + d2 * A.m20)
      (d0 * A.m01 + d1 * A.m11 + d2 * A.m21)
      (d0 * A.m02 + d1 * A.m12 + d2 * A.m22)
      x0 x1 x2 := by
  unfold zComb3
  simp [M.zsmul_add, ← M.mul_zsmul, M.add_zsmul]
  let a0 := M.zsmul (d0 * A.m00) x0
  let b0 := M.zsmul (d0 * A.m01) x1
  let c0 := M.zsmul (d0 * A.m02) x2
  let a1 := M.zsmul (d1 * A.m10) x0
  let b1 := M.zsmul (d1 * A.m11) x1
  let c1 := M.zsmul (d1 * A.m12) x2
  let a2 := M.zsmul (d2 * A.m20) x0
  let b2 := M.zsmul (d2 * A.m21) x1
  let c2 := M.zsmul (d2 * A.m22) x2
  change M.add (M.add (M.add (M.add a0 b0) c0) (M.add (M.add a1 b1) c1)) (M.add (M.add a2 b2) c2) =
    M.add (M.add (M.add (M.add a0 a1) a2) (M.add (M.add b0 b1) b2)) (M.add (M.add c0 c1) c2)
  have step1 : M.add (M.add (M.add a0 b0) c0) (M.add (M.add a1 b1) c1) =
      M.add (M.add (M.add a0 a1) (M.add b0 b1)) (M.add c0 c1) := by
    rw [M.add_assoc (M.add a0 b0) c0,
        ← M.add_assoc c0 (M.add a1 b1) c1,
        M.add_comm c0 (M.add a1 b1),
        M.add_assoc (M.add a1 b1) c0 c1,
        ← M.add_assoc (M.add a0 b0) (M.add a1 b1) (M.add c0 c1)]
    have inner : M.add (M.add a0 b0) (M.add a1 b1) = M.add (M.add a0 a1) (M.add b0 b1) := by
      rw [M.add_assoc a0 b0 (M.add a1 b1),
          ← M.add_assoc b0 a1 b1,
          M.add_comm b0 a1,
          M.add_assoc a1 b0 b1,
          ← M.add_assoc a0 a1 (M.add b0 b1)]
    rw [inner]
  rw [step1]
  rw [M.add_assoc (M.add (M.add a0 a1) (M.add b0 b1)) (M.add c0 c1) (M.add (M.add a2 b2) c2),
      ← M.add_assoc (M.add c0 c1) (M.add a2 b2) c2,
      M.add_comm (M.add c0 c1) (M.add a2 b2),
      M.add_assoc (M.add a2 b2) (M.add c0 c1) c2,
      ← M.add_assoc (M.add (M.add a0 a1) (M.add b0 b1)) (M.add a2 b2) (M.add (M.add c0 c1) c2)]
  have inner2 : M.add (M.add (M.add a0 a1) (M.add b0 b1)) (M.add a2 b2) =
      M.add (M.add (M.add a0 a1) a2) (M.add (M.add b0 b1) b2) := by
    rw [M.add_assoc (M.add a0 a1) (M.add b0 b1) (M.add a2 b2),
        ← M.add_assoc (M.add b0 b1) a2 b2,
        M.add_comm (M.add b0 b1) a2,
        M.add_assoc a2 (M.add b0 b1) b2,
        ← M.add_assoc (M.add a0 a1) a2 (M.add (M.add b0 b1) b2)]
  rw [inner2]

/-- Zero-division proof that every singular 3x3 integer matrix (det A = 0) has a nontrivial
    left integer kernel vector (d0, d1, d2) != (0, 0, 0) with d^T * A = (0, 0, 0). -/
theorem exists_left_kernel_of_det3Z_eq_zero (A : Mat3Z) (hdet : det3Z A = 0) :
    ∃ d0 d1 d2 : Int, (d0 ≠ 0 ∨ d1 ≠ 0 ∨ d2 ≠ 0) ∧
      d0 * A.m00 + d1 * A.m10 + d2 * A.m20 = 0 ∧
      d0 * A.m01 + d1 * A.m11 + d2 * A.m21 = 0 ∧
      d0 * A.m02 + d1 * A.m12 + d2 * A.m22 = 0 := by
  let B := adj3Z A
  have hBA : mulMat3Z B A = scalarMat3Z 0 := by
    rw [← hdet]
    exact adj3Z_mul_self A
  by_cases hB0 : B.m00 ≠ 0 ∨ B.m01 ≠ 0 ∨ B.m02 ≠ 0
  · refine ⟨B.m00, B.m01, B.m02, hB0, ?_, ?_, ?_⟩
    · exact congrArg Mat3Z.m00 hBA
    · exact congrArg Mat3Z.m01 hBA
    · exact congrArg Mat3Z.m02 hBA
  · by_cases hB1 : B.m10 ≠ 0 ∨ B.m11 ≠ 0 ∨ B.m12 ≠ 0
    · refine ⟨B.m10, B.m11, B.m12, hB1, ?_, ?_, ?_⟩
      · exact congrArg Mat3Z.m10 hBA
      · exact congrArg Mat3Z.m11 hBA
      · exact congrArg Mat3Z.m12 hBA
    · by_cases hB2 : B.m20 ≠ 0 ∨ B.m21 ≠ 0 ∨ B.m22 ≠ 0
      · refine ⟨B.m20, B.m21, B.m22, hB2, ?_, ?_, ?_⟩
        · exact congrArg Mat3Z.m20 hBA
        · exact congrArg Mat3Z.m21 hBA
        · exact congrArg Mat3Z.m22 hBA
      · have hm22 : A.m00 * A.m11 - A.m01 * A.m10 = 0 := by
          change ¬ (B.m20 ≠ 0 ∨ B.m21 ≠ 0 ∨ (A.m00 * A.m11 - A.m01 * A.m10) ≠ 0) at hB2
          omega
        have hm12 : A.m02 * A.m10 - A.m00 * A.m12 = 0 := by
          change ¬ (B.m10 ≠ 0 ∨ B.m11 ≠ 0 ∨ (A.m02 * A.m10 - A.m00 * A.m12) ≠ 0) at hB1
          omega
        have hm02 : A.m01 * A.m12 - A.m02 * A.m11 = 0 := by
          change ¬ (B.m00 ≠ 0 ∨ B.m01 ≠ 0 ∨ (A.m01 * A.m12 - A.m02 * A.m11) ≠ 0) at hB0
          omega
        by_cases ha00 : A.m00 ≠ 0
        · exact ⟨A.m10, -A.m00, 0, Or.inr (Or.inl (by omega)), by grind, by grind, by grind⟩
        · by_cases ha01 : A.m01 ≠ 0
          · exact ⟨A.m11, -A.m01, 0, Or.inr (Or.inl (by omega)), by grind, by grind, by grind⟩
          · by_cases ha02 : A.m02 ≠ 0
            · exact ⟨A.m12, -A.m02, 0, Or.inr (Or.inl (by omega)), by grind, by grind, by grind⟩
            · exact ⟨1, 0, 0, Or.inl (by decide), by omega, by omega, by omega⟩

/-- Bilinear left-vector associative helper for (c^T * B) * A = c^T * (B * A). -/
theorem mat3Z_left_vec_assoc (c0 c1 c2 : Int) (B A : Mat3Z) :
    (c0 * B.m00 + c1 * B.m10 + c2 * B.m20) * A.m00 +
    (c0 * B.m01 + c1 * B.m11 + c2 * B.m21) * A.m10 +
    (c0 * B.m02 + c1 * B.m12 + c2 * B.m22) * A.m20 =
      c0 * (B.m00 * A.m00 + B.m01 * A.m10 + B.m02 * A.m20) +
      c1 * (B.m10 * A.m00 + B.m11 * A.m10 + B.m12 * A.m20) +
      c2 * (B.m20 * A.m00 + B.m21 * A.m10 + B.m22 * A.m20) ∧
    (c0 * B.m00 + c1 * B.m10 + c2 * B.m20) * A.m01 +
    (c0 * B.m01 + c1 * B.m11 + c2 * B.m21) * A.m11 +
    (c0 * B.m02 + c1 * B.m12 + c2 * B.m22) * A.m21 =
      c0 * (B.m00 * A.m01 + B.m01 * A.m11 + B.m02 * A.m21) +
      c1 * (B.m10 * A.m01 + B.m11 * A.m11 + B.m12 * A.m21) +
      c2 * (B.m20 * A.m01 + B.m21 * A.m11 + B.m22 * A.m21) ∧
    (c0 * B.m00 + c1 * B.m10 + c2 * B.m20) * A.m02 +
    (c0 * B.m01 + c1 * B.m11 + c2 * B.m21) * A.m12 +
    (c0 * B.m02 + c1 * B.m12 + c2 * B.m22) * A.m22 =
      c0 * (B.m00 * A.m02 + B.m01 * A.m12 + B.m02 * A.m22) +
      c1 * (B.m10 * A.m02 + B.m11 * A.m12 + B.m12 * A.m22) +
      c2 * (B.m20 * A.m02 + B.m21 * A.m12 + B.m22 * A.m22) := by
  grind

/-- Rank-transfer theorem (Laczkovich Lemma 4 / Soifer angle transfer):
    If corner angles (Y0, Y1, Y2) = A * (x0, x1, x2) are Z-linearly independent, then
    det(A) != 0 and the tile angles (x0, x1, x2) are ALSO Z-linearly independent. -/
theorem det_ne_zero_and_tile_indep_of_corner_cover {α : Type} (M : ZModStruct α)
    (A : Mat3Z) (x0 x1 x2 Y0 Y1 Y2 : α)
    (hY0 : Y0 = zComb3 M A.m00 A.m01 A.m02 x0 x1 x2)
    (hY1 : Y1 = zComb3 M A.m10 A.m11 A.m12 x0 x1 x2)
    (hY2 : Y2 = zComb3 M A.m20 A.m21 A.m22 x0 x1 x2)
    (hindY : ZLinearIndep3 M Y0 Y1 Y2) :
    det3Z A ≠ 0 ∧ ZLinearIndep3 M x0 x1 x2 := by
  have hdet : det3Z A ≠ 0 := by
    intro h0
    obtain ⟨d0, d1, d2, hne, hk0, hk1, hk2⟩ := exists_left_kernel_of_det3Z_eq_zero A h0
    have hcomb : zComb3 M d0 d1 d2 Y0 Y1 Y2 = M.zero := by
      rw [hY0, hY1, hY2, zComb3_mat_assoc, hk0, hk1, hk2]
      unfold zComb3
      rw [M.zsmul_zero, M.zsmul_zero, M.zsmul_zero, M.zero_add, M.zero_add]
    rcases hindY d0 d1 d2 hcomb with ⟨rfl, rfl, rfl⟩
    cases hne with
    | inl h => exact h rfl
    | inr h =>
      cases h with
      | inl h => exact h rfl
      | inr h => exact h rfl
  refine ⟨hdet, ?_⟩
  intro c0 c1 c2 hc
  let B := adj3Z A
  let d0 := c0 * B.m00 + c1 * B.m10 + c2 * B.m20
  let d1 := c0 * B.m01 + c1 * B.m11 + c2 * B.m21
  let d2 := c0 * B.m02 + c1 * B.m12 + c2 * B.m22
  have hBA := adj3Z_mul_self A
  obtain ⟨id0, id1, id2⟩ := mat3Z_left_vec_assoc c0 c1 c2 B A
  have col0 : d0 * A.m00 + d1 * A.m10 + d2 * A.m20 = c0 * det3Z A := by
    have e00 : B.m00 * A.m00 + B.m01 * A.m10 + B.m02 * A.m20 = det3Z A := congrArg Mat3Z.m00 hBA
    have e10 : B.m10 * A.m00 + B.m11 * A.m10 + B.m12 * A.m20 = 0 := congrArg Mat3Z.m10 hBA
    have e20 : B.m20 * A.m00 + B.m21 * A.m10 + B.m22 * A.m20 = 0 := congrArg Mat3Z.m20 hBA
    dsimp [d0, d1, d2]
    rw [id0, e00, e10, e20]
    omega
  have col1 : d0 * A.m01 + d1 * A.m11 + d2 * A.m21 = c1 * det3Z A := by
    have e01 : B.m00 * A.m01 + B.m01 * A.m11 + B.m02 * A.m21 = 0 := congrArg Mat3Z.m01 hBA
    have e11 : B.m10 * A.m01 + B.m11 * A.m11 + B.m12 * A.m21 = det3Z A := congrArg Mat3Z.m11 hBA
    have e21 : B.m20 * A.m01 + B.m21 * A.m11 + B.m22 * A.m21 = 0 := congrArg Mat3Z.m21 hBA
    dsimp [d0, d1, d2]
    rw [id1, e01, e11, e21]
    omega
  have col2 : d0 * A.m02 + d1 * A.m12 + d2 * A.m22 = c2 * det3Z A := by
    have e02 : B.m00 * A.m02 + B.m01 * A.m12 + B.m02 * A.m22 = 0 := congrArg Mat3Z.m02 hBA
    have e12 : B.m10 * A.m02 + B.m11 * A.m12 + B.m12 * A.m22 = 0 := congrArg Mat3Z.m12 hBA
    have e22 : B.m20 * A.m02 + B.m21 * A.m12 + B.m22 * A.m22 = det3Z A := congrArg Mat3Z.m22 hBA
    dsimp [d0, d1, d2]
    rw [id2, e02, e12, e22]
    omega
  have hdY : zComb3 M d0 d1 d2 Y0 Y1 Y2 = M.zero := by
    rw [hY0, hY1, hY2, zComb3_mat_assoc, col0, col1, col2]
    unfold zComb3
    rw [Int.mul_comm c0 (det3Z A), Int.mul_comm c1 (det3Z A), Int.mul_comm c2 (det3Z A),
        M.mul_zsmul, M.mul_zsmul, M.mul_zsmul,
        ← M.zsmul_add, ← M.zsmul_add]
    change M.zsmul (det3Z A) (zComb3 M c0 c1 c2 x0 x1 x2) = M.zero
    rw [hc]
    exact zMod_zsmul_zero_right M (det3Z A)
  rcases hindY d0 d1 d2 hdY with ⟨hd0_eq, hd1_eq, hd2_eq⟩
  rw [hd0_eq, hd1_eq, hd2_eq] at col0 col1 col2
  simp at col0 col1 col2
  refine ⟨?_, ?_, ?_⟩
  · cases Int.mul_eq_zero.mp col0.symm with
    | inl h => exact h
    | inr h => exact False.elim (hdet h)
  · cases Int.mul_eq_zero.mp col1.symm with
    | inl h => exact h
    | inr h => exact False.elim (hdet h)
  · cases Int.mul_eq_zero.mp col2.symm with
    | inl h => exact h
    | inr h => exact False.elim (hdet h)

/-- Predicate that a 3x3 non-negative integer matrix is a permutation matrix. -/
def IsPermMat3Z (A : Mat3Z) : Prop :=
  0 ≤ A.m00 ∧ 0 ≤ A.m01 ∧ 0 ≤ A.m02 ∧
  0 ≤ A.m10 ∧ 0 ≤ A.m11 ∧ 0 ≤ A.m12 ∧
  0 ≤ A.m20 ∧ 0 ≤ A.m21 ∧ 0 ≤ A.m22 ∧
  A.m00 + A.m01 + A.m02 = 1 ∧
  A.m10 + A.m11 + A.m12 = 1 ∧
  A.m20 + A.m21 + A.m22 = 1 ∧
  A.m00 + A.m10 + A.m20 = 1 ∧
  A.m01 + A.m11 + A.m21 = 1 ∧
  A.m02 + A.m12 + A.m22 = 1

/-- Soifer Angle-Sum Permutation Theorem:
    When corner angles (Y0, Y1, Y2) = A * (x0, x1, x2) are non-negative integer combinations
    of tile angles (with each corner row non-empty), Y0 + Y1 + Y2 = x0 + x1 + x2 (= pi),
    and (Y0, Y1, Y2) is Z-linearly independent, A MUST be a 3x3 permutation matrix
    (so the tile is equiangular / similar to the dissected triangle: every tiling is a reptiling). -/
theorem corner_cover_is_perm_of_angle_indep {α : Type} (M : ZModStruct α)
    (A : Mat3Z) (x0 x1 x2 Y0 Y1 Y2 : α)
    (hnonneg : 0 ≤ A.m00 ∧ 0 ≤ A.m01 ∧ 0 ≤ A.m02 ∧
               0 ≤ A.m10 ∧ 0 ≤ A.m11 ∧ 0 ≤ A.m12 ∧
               0 ≤ A.m20 ∧ 0 ≤ A.m21 ∧ 0 ≤ A.m22)
    (hrows : 1 ≤ A.m00 + A.m01 + A.m02 ∧
             1 ≤ A.m10 + A.m11 + A.m12 ∧
             1 ≤ A.m20 + A.m21 + A.m22)
    (hY0 : Y0 = zComb3 M A.m00 A.m01 A.m02 x0 x1 x2)
    (hY1 : Y1 = zComb3 M A.m10 A.m11 A.m12 x0 x1 x2)
    (hY2 : Y2 = zComb3 M A.m20 A.m21 A.m22 x0 x1 x2)
    (hsum : zComb3 M 1 1 1 Y0 Y1 Y2 = zComb3 M 1 1 1 x0 x1 x2)
    (hindY : ZLinearIndep3 M Y0 Y1 Y2) :
    IsPermMat3Z A := by
  have hindX : ZLinearIndep3 M x0 x1 x2 :=
    (det_ne_zero_and_tile_indep_of_corner_cover M A x0 x1 x2 Y0 Y1 Y2 hY0 hY1 hY2 hindY).2
  have hcol_comb : zComb3 M
      (A.m00 + A.m10 + A.m20 - 1)
      (A.m01 + A.m11 + A.m21 - 1)
      (A.m02 + A.m12 + A.m22 - 1) x0 x1 x2 = M.zero := by
    have hL : zComb3 M 1 1 1 Y0 Y1 Y2 =
        zComb3 M (A.m00 + A.m10 + A.m20) (A.m01 + A.m11 + A.m21) (A.m02 + A.m12 + A.m22) x0 x1 x2 := by
      rw [hY0, hY1, hY2, zComb3_mat_assoc]
      simp
    rw [hL] at hsum
    have hadd := congrArg (fun u => M.add u (zComb3 M (-1) (-1) (-1) x0 x1 x2)) hsum
    have hneg_pair : ∀ (k : Int) (v : α),
        M.add (M.zsmul k v) (M.zsmul (-1) v) = M.zsmul (k - 1) v := by
      intro k v
      have hk : k - 1 = k + (-1) := by omega
      rw [hk, M.add_zsmul]
    have hrearrange : ∀ (k0 k1 k2 : Int),
        M.add (zComb3 M k0 k1 k2 x0 x1 x2) (zComb3 M (-1) (-1) (-1) x0 x1 x2) =
        zComb3 M (k0 - 1) (k1 - 1) (k2 - 1) x0 x1 x2 := by
      intro k0 k1 k2
      unfold zComb3
      let u0 := M.zsmul k0 x0
      let u1 := M.zsmul k1 x1
      let u2 := M.zsmul k2 x2
      let v0 := M.zsmul (-1) x0
      let v1 := M.zsmul (-1) x1
      let v2 := M.zsmul (-1) x2
      change M.add (M.add (M.add u0 u1) u2) (M.add (M.add v0 v1) v2) =
        M.add (M.add (M.zsmul (k0 - 1) x0) (M.zsmul (k1 - 1) x1)) (M.zsmul (k2 - 1) x2)
      rw [M.add_assoc (M.add u0 u1) u2 (M.add (M.add v0 v1) v2),
          ← M.add_assoc u2 (M.add v0 v1) v2,
          M.add_comm u2 (M.add v0 v1),
          M.add_assoc (M.add v0 v1) u2 v2,
          ← M.add_assoc (M.add u0 u1) (M.add v0 v1) (M.add u2 v2)]
      have inner : M.add (M.add u0 u1) (M.add v0 v1) = M.add (M.add u0 v0) (M.add u1 v1) := by
        rw [M.add_assoc u0 u1 (M.add v0 v1),
            ← M.add_assoc u1 v0 v1,
            M.add_comm u1 v0,
            M.add_assoc v0 u1 v1,
            ← M.add_assoc u0 v0 (M.add u1 v1)]
      rw [inner, hneg_pair k0 x0, hneg_pair k1 x1, hneg_pair k2 x2]
    rw [hrearrange, hrearrange] at hadd
    simp [M.zsmul_zero, M.zero_add, zComb3] at hadd
    exact hadd
  have hcols := hindX
    (A.m00 + A.m10 + A.m20 - 1)
    (A.m01 + A.m11 + A.m21 - 1)
    (A.m02 + A.m12 + A.m22 - 1) hcol_comb
  unfold IsPermMat3Z
  omega

/-! ### 3B. Odd-Dimension 3x3 Non-Negative Integer Matrix Involution Theorem (P^2 = n * I_3) -/

structure Mat3N where
  p00 : Nat
  p01 : Nat
  p02 : Nat
  p10 : Nat
  p11 : Nat
  p12 : Nat
  p20 : Nat
  p21 : Nat
  p22 : Nat
deriving DecidableEq

def mulMat3N (A B : Mat3N) : Mat3N :=
  { p00 := A.p00 * B.p00 + A.p01 * B.p10 + A.p02 * B.p20
    p01 := A.p00 * B.p01 + A.p01 * B.p11 + A.p02 * B.p21
    p02 := A.p00 * B.p02 + A.p01 * B.p12 + A.p02 * B.p22
    p10 := A.p10 * B.p00 + A.p11 * B.p10 + A.p12 * B.p20
    p11 := A.p10 * B.p01 + A.p11 * B.p11 + A.p12 * B.p21
    p12 := A.p10 * B.p02 + A.p11 * B.p12 + A.p12 * B.p22
    p20 := A.p20 * B.p00 + A.p21 * B.p10 + A.p22 * B.p20
    p21 := A.p20 * B.p01 + A.p21 * B.p11 + A.p22 * B.p21
    p22 := A.p20 * B.p02 + A.p21 * B.p12 + A.p22 * B.p22 }

def scalarMat3N (n : Nat) : Mat3N :=
  { p00 := n, p01 := 0, p02 := 0
    p10 := 0, p11 := n, p12 := 0
    p20 := 0, p21 := 0, p22 := n }

/-- Odd-Dimension 3x3 Monomial Involution Theorem:
    For EVERY 3x3 non-negative integer matrix P and n > 0 satisfying P^2 = n * I_3,
    at least one diagonal entry of P equals sqrt(n) and the other entries in its row/column
    are 0, forcing IsSquareNat n. (This relies essentially on dimension 3 being ODD so every
    involution in S_3 has a fixed point!) -/
theorem nat_mat3_sq_eq_scalar_isSquare (P : Mat3N) (n : Nat)
    (hn : 0 < n) (hsq : mulMat3N P P = scalarMat3N n) :
    IsSquareNat n := by
  have d00 : P.p00 * P.p00 + P.p01 * P.p10 + P.p02 * P.p20 = n := congrArg Mat3N.p00 hsq
  have d01 : P.p00 * P.p01 + P.p01 * P.p11 + P.p02 * P.p21 = 0 := congrArg Mat3N.p01 hsq
  have d02 : P.p00 * P.p02 + P.p01 * P.p12 + P.p02 * P.p22 = 0 := congrArg Mat3N.p02 hsq
  have d10 : P.p10 * P.p00 + P.p11 * P.p10 + P.p12 * P.p20 = 0 := congrArg Mat3N.p10 hsq
  have d11 : P.p10 * P.p01 + P.p11 * P.p11 + P.p12 * P.p21 = n := congrArg Mat3N.p11 hsq
  have d12 : P.p10 * P.p02 + P.p11 * P.p12 + P.p12 * P.p22 = 0 := congrArg Mat3N.p12 hsq
  have d20 : P.p20 * P.p00 + P.p21 * P.p10 + P.p22 * P.p20 = 0 := congrArg Mat3N.p20 hsq
  have d21 : P.p20 * P.p01 + P.p21 * P.p11 + P.p22 * P.p21 = 0 := congrArg Mat3N.p21 hsq
  have d22 : P.p20 * P.p02 + P.p21 * P.p12 + P.p22 * P.p22 = n := congrArg Mat3N.p22 hsq
  by_cases hp00 : 0 < P.p00
  · have hp01 : P.p01 = 0 := by
      by_cases h : 0 < P.p01
      · have : 0 < P.p00 * P.p01 := Nat.mul_pos hp00 h
        omega
      · omega
    have hp02 : P.p02 = 0 := by
      by_cases h : 0 < P.p02
      · have : 0 < P.p00 * P.p02 := Nat.mul_pos hp00 h
        omega
      · omega
    rw [hp01, hp02] at d00
    exact ⟨P.p00, by omega⟩
  · have hz00 : P.p00 = 0 := by omega
    by_cases hp11 : 0 < P.p11
    · have hp10 : P.p10 = 0 := by
        by_cases h : 0 < P.p10
        · have : 0 < P.p11 * P.p10 := Nat.mul_pos hp11 h
          omega
        · omega
      have hp12 : P.p12 = 0 := by
        by_cases h : 0 < P.p12
        · have : 0 < P.p11 * P.p12 := Nat.mul_pos hp11 h
          omega
        · omega
      rw [hp10, hp12] at d11
      exact ⟨P.p11, by omega⟩
    · have hz11 : P.p11 = 0 := by omega
      by_cases hp22 : 0 < P.p22
      · have hp20 : P.p20 = 0 := by
          by_cases h : 0 < P.p20
          · have : 0 < P.p22 * P.p20 := Nat.mul_pos hp22 h
            omega
          · omega
        have hp21 : P.p21 = 0 := by
          by_cases h : 0 < P.p21
          · have : 0 < P.p22 * P.p21 := Nat.mul_pos hp22 h
            omega
          · omega
        rw [hp20, hp21] at d22
        exact ⟨P.p22, by omega⟩
      · have hz22 : P.p22 = 0 := by omega
        rw [hz00, hz11] at d01 d10
        rw [hz00, hz22] at d02 d20
        rw [hz11, hz22] at d12 d21
        rw [hz00] at d00
        rw [hz11] at d11
        rw [hz22] at d22
        by_cases h01 : 0 < P.p01 ∧ 0 < P.p10
        · have hz12 : P.p12 = 0 := by
            by_cases h : 0 < P.p12
            · have : 0 < P.p01 * P.p12 := Nat.mul_pos h01.1 h
              omega
            · omega
          have hz20 : P.p20 = 0 := by
            by_cases h : 0 < P.p20
            · have : 0 < P.p20 * P.p01 := Nat.mul_pos h h01.1
              omega
            · omega
          have hz21 : P.p21 = 0 := by
            by_cases h : 0 < P.p21
            · have : 0 < P.p21 * P.p10 := Nat.mul_pos h h01.2
              omega
            · omega
          rw [hz20, hz21] at d22
          omega
        · have hprod01 : P.p01 * P.p10 = 0 := by
            cases Nat.eq_zero_or_pos P.p01 with
            | inl hz => rw [hz, Nat.zero_mul]
            | inr hp1 =>
              cases Nat.eq_zero_or_pos P.p10 with
              | inl hz => rw [hz, Nat.mul_zero]
              | inr hp2 => exact False.elim (h01 ⟨hp1, hp2⟩)
          rw [hprod01] at d00
          have hp02 : 0 < P.p02 := by
            cases Nat.eq_zero_or_pos P.p02 with
            | inl hz => rw [hz] at d00; omega
            | inr hp => exact hp
          have hp20 : 0 < P.p20 := by
            cases Nat.eq_zero_or_pos P.p20 with
            | inl hz => rw [hz, Nat.mul_zero] at d00; omega
            | inr hp => exact hp
          have hz10 : P.p10 = 0 := by
            by_cases h : 0 < P.p10
            · have : 0 < P.p10 * P.p02 := Nat.mul_pos h hp02
              omega
            · omega
          have hz12 : P.p12 = 0 := by
            by_cases h : 0 < P.p12
            · have : 0 < P.p12 * P.p20 := Nat.mul_pos h hp20
              omega
            · omega
          rw [hz10, hz12] at d11
          omega

/-- Dimension-2 contrast (sqrt(2) x 1 rectangle bisection phenomenon):
    In even dimension 2, P = [[0, 1], [2, 0]] satisfies P^2 = 2 * I_2 with n = 2 non-square! -/
structure Mat2N where
  p00 : Nat
  p01 : Nat
  p10 : Nat
  p11 : Nat
deriving DecidableEq

def mulMat2N (A B : Mat2N) : Mat2N :=
  { p00 := A.p00 * B.p00 + A.p01 * B.p10
    p01 := A.p00 * B.p01 + A.p01 * B.p11
    p10 := A.p10 * B.p00 + A.p11 * B.p10
    p11 := A.p10 * B.p01 + A.p11 * B.p11 }

theorem even_dim2_non_square_involution_witness :
    ∃ P : Mat2N, mulMat2N P P = ⟨2, 0, 0, 2⟩ ∧ ¬ IsSquareNat 2 :=
  ⟨⟨0, 1, 2, 0⟩, rfl, not_isSquareNat_two⟩

/-- Soifer Boundary-Side Obstruction Theorem:
    If boundary side-partition counts P : Mat3N satisfy P^2 * (a, b, c)^T = n * (a, b, c)^T
    (from P * w = sqrt(n) * w and area scaling (sqrt n)^2 = n > 0) and (a, b, c) is
    Z-linearly independent, then P^2 = n * I_3 and n is a non-zero perfect square. -/
theorem soifer_side_independence_forces_isSquare {α : Type} (M : ZModStruct α)
    (P : Mat3N) (n : Nat) (a b c : α)
    (hn : 0 < n)
    (hind : ZLinearIndep3 M a b c)
    (hrow0 : zComb3 M
      (Int.ofNat (mulMat3N P P).p00 - Int.ofNat n)
      (Int.ofNat (mulMat3N P P).p01)
      (Int.ofNat (mulMat3N P P).p02) a b c = M.zero)
    (hrow1 : zComb3 M
      (Int.ofNat (mulMat3N P P).p10)
      (Int.ofNat (mulMat3N P P).p11 - Int.ofNat n)
      (Int.ofNat (mulMat3N P P).p12) a b c = M.zero)
    (hrow2 : zComb3 M
      (Int.ofNat (mulMat3N P P).p20)
      (Int.ofNat (mulMat3N P P).p21)
      (Int.ofNat (mulMat3N P P).p22 - Int.ofNat n) a b c = M.zero) :
    n ≠ 0 ∧ IsSquareNat n := by
  have r0 := hind _ _ _ hrow0
  have r1 := hind _ _ _ hrow1
  have r2 := hind _ _ _ hrow2
  have hP2 : mulMat3N P P = scalarMat3N n := by
    cases hPP : mulMat3N P P with
    | mk q00 q01 q02 q10 q11 q12 q20 q21 q22 =>
      rw [hPP] at r0 r1 r2
      unfold scalarMat3N
      simp at r0 r1 r2
      have e00 : q00 = n := by omega
      have e01 : q01 = 0 := by omega
      have e02 : q02 = 0 := by omega
      have e10 : q10 = 0 := by omega
      have e11 : q11 = n := by omega
      have e12 : q12 = 0 := by omega
      have e20 : q20 = 0 := by omega
      have e21 : q21 = 0 := by omega
      have e22 : q22 = n := by omega
      rw [e00, e01, e02, e10, e11, e12, e20, e21, e22]
  exact ⟨by omega, nat_mat3_sq_eq_scalar_isSquare P n hn hP2⟩

/-! ### 3C. Formal Proof That All 8 [BLZ26, Theorem 1] Families Have Z-Dependent Angles -/

/-- Exact twice-angle relation predicate capturing the angle equations of all 8 families
    (1)-(8) in Beeson-Laczkovich-Zhang [BLZ26, Theorem 1] (scaled by 2 to avoid division,
    given A + B + C = pi):
      - Family (1): A = B
      - Family (2): 2*C = A + B + C  (i.e. C = pi/2)
      - Family (3): 6*A = A + B + C  (e.g. A = pi/6, B = pi/2, C = pi/3)
      - Family (4): 3*C = A + B + C  (i.e. C = pi/3)
      - Family (5) & (6): B = 2*A
      - Family (7): 2*C = A + 2*B    (i.e. C = A/2 + B)
      - Family (8): 2*C = 4*A + B    (i.e. C = 2*A + B/2) -/
def SatisfiesBLZ26AngleFamily {α : Type} (M : ZModStruct α) (A B C : α) : Prop :=
  let piVal := zComb3 M 1 1 1 A B C
  (M.zsmul 1 A = M.zsmul 1 B) ∨
  (M.zsmul 2 C = piVal) ∨
  (M.zsmul 6 A = piVal) ∨
  (M.zsmul 3 C = piVal) ∨
  (M.zsmul 1 B = M.zsmul 2 A) ∨
  (M.zsmul 2 C = M.add (M.zsmul 1 A) (M.zsmul 2 B)) ∨
  (M.zsmul 2 C = M.add (M.zsmul 4 A) (M.zsmul 1 B))

theorem zMod_sub_comb_eq_zero {α : Type} (M : ZModStruct α)
    (p0 p1 p2 q0 q1 q2 : Int) (A B C : α)
    (heq : zComb3 M p0 p1 p2 A B C = zComb3 M q0 q1 q2 A B C) :
    zComb3 M (p0 - q0) (p1 - q1) (p2 - q2) A B C = M.zero := by
  have hadd := congrArg (fun u => M.add u (zComb3 M (-q0) (-q1) (-q2) A B C)) heq
  have hpair : ∀ (k q : Int) (v : α),
      M.add (M.zsmul k v) (M.zsmul (-q) v) = M.zsmul (k - q) v := by
    intro k q v
    have hk : k - q = k + (-q) := by omega
    rw [hk, M.add_zsmul]
  have hrearr : ∀ (k0 k1 k2 : Int),
      M.add (zComb3 M k0 k1 k2 A B C) (zComb3 M (-q0) (-q1) (-q2) A B C) =
      zComb3 M (k0 - q0) (k1 - q1) (k2 - q2) A B C := by
    intro k0 k1 k2
    unfold zComb3
    let u0 := M.zsmul k0 A
    let u1 := M.zsmul k1 B
    let u2 := M.zsmul k2 C
    let v0 := M.zsmul (-q0) A
    let v1 := M.zsmul (-q1) B
    let v2 := M.zsmul (-q2) C
    change M.add (M.add (M.add u0 u1) u2) (M.add (M.add v0 v1) v2) =
      M.add (M.add (M.zsmul (k0 - q0) A) (M.zsmul (k1 - q1) B)) (M.zsmul (k2 - q2) C)
    rw [M.add_assoc (M.add u0 u1) u2 (M.add (M.add v0 v1) v2),
        ← M.add_assoc u2 (M.add v0 v1) v2,
        M.add_comm u2 (M.add v0 v1),
        M.add_assoc (M.add v0 v1) u2 v2,
        ← M.add_assoc (M.add u0 u1) (M.add v0 v1) (M.add u2 v2)]
    have inner : M.add (M.add u0 u1) (M.add v0 v1) = M.add (M.add u0 v0) (M.add u1 v1) := by
      rw [M.add_assoc u0 u1 (M.add v0 v1),
          ← M.add_assoc u1 v0 v1,
          M.add_comm u1 v0,
          M.add_assoc v0 u1 v1,
          ← M.add_assoc u0 v0 (M.add u1 v1)]
    rw [inner, hpair k0 q0 A, hpair k1 q1 B, hpair k2 q2 C]
  rw [hrearr p0 p1 p2, hrearr q0 q1 q2] at hadd
  simp [Int.sub_self, M.zsmul_zero, M.zero_add, zComb3] at hadd
  exact hadd

/-- Strengthened [BLZ26] Angle-Independence Theorem:
    Z-linear independence of (A, B, C) ALONE (without any side-length independence assumption!)
    excludes ALL 8 non-square tiling families of Beeson-Laczkovich-Zhang [BLZ26, Theorem 1]. -/
theorem not_satisfiesBLZ26AngleFamily_of_zLinearIndep3 {α : Type} (M : ZModStruct α)
    (A B C : α) (hind : ZLinearIndep3 M A B C) :
    ¬ SatisfiesBLZ26AngleFamily M A B C := by
  intro hfam
  have z0 : ∀ (k : Int), zComb3 M k 0 0 A B C = M.zsmul k A := by
    intro k
    unfold zComb3
    rw [M.zsmul_zero, M.zsmul_zero, zMod_add_zero, zMod_add_zero]
  have z1 : ∀ (k : Int), zComb3 M 0 k 0 A B C = M.zsmul k B := by
    intro k
    unfold zComb3
    rw [M.zsmul_zero, M.zero_add, M.zsmul_zero, zMod_add_zero]
  have z2 : ∀ (k : Int), zComb3 M 0 0 k A B C = M.zsmul k C := by
    intro k
    unfold zComb3
    rw [M.zsmul_zero, M.zsmul_zero, M.zero_add, M.zero_add]
  rcases hfam with h1 | h2 | h3 | h4 | h56 | h7 | h8
  · have hc : zComb3 M 1 0 0 A B C = zComb3 M 0 1 0 A B C := by rw [z0 1, z1 1, h1]
    have h0 := hind _ _ _ (zMod_sub_comb_eq_zero M 1 0 0 0 1 0 A B C hc)
    omega
  · have hc : zComb3 M 0 0 2 A B C = zComb3 M 1 1 1 A B C := by rw [z2 2, h2]
    have h0 := hind _ _ _ (zMod_sub_comb_eq_zero M 0 0 2 1 1 1 A B C hc)
    omega
  · have hc : zComb3 M 6 0 0 A B C = zComb3 M 1 1 1 A B C := by rw [z0 6, h3]
    have h0 := hind _ _ _ (zMod_sub_comb_eq_zero M 6 0 0 1 1 1 A B C hc)
    omega
  · have hc : zComb3 M 0 0 3 A B C = zComb3 M 1 1 1 A B C := by rw [z2 3, h4]
    have h0 := hind _ _ _ (zMod_sub_comb_eq_zero M 0 0 3 1 1 1 A B C hc)
    omega
  · have hc : zComb3 M 0 1 0 A B C = zComb3 M 2 0 0 A B C := by rw [z1 1, z0 2, h56]
    have h0 := hind _ _ _ (zMod_sub_comb_eq_zero M 0 1 0 2 0 0 A B C hc)
    omega
  · have hc : zComb3 M 0 0 2 A B C = zComb3 M 1 2 0 A B C := by
      rw [z2 2, h7]
      unfold zComb3
      rw [M.zsmul_zero, zMod_add_zero]
    have h0 := hind _ _ _ (zMod_sub_comb_eq_zero M 0 0 2 1 2 0 A B C hc)
    omega
  · have hc : zComb3 M 0 0 2 A B C = zComb3 M 4 1 0 A B C := by
      rw [z2 2, h8]
      unfold zComb3
      rw [M.zsmul_zero, zMod_add_zero]
    have h0 := hind _ _ _ (zMod_sub_comb_eq_zero M 0 0 2 4 1 0 A B C hc)
    omega

/-! ## Section 4. [BLZ26, Section 4] Quartic-to-Elliptic Birational Maps & Torsion Exclusion -/

/-- Homogeneous integer form of [BLZ26, Lemma 18] (Cohen Corollary 7.2.2):
    For any integers (u, v, s, a, b) satisfying s^2 = u^4 + a*u^2*v^2 + b*v^4
    (where t = u/v and s_rat = s/v^2), setting x = 2*u^2 - 2*s + a*v^2 and y = 2*u*x
    yields y^2 = x^3 - 2*a*v^2*x^2 + (a^2 - 4*b)*v^4*x. -/
theorem blz26_lemma18_quartic_to_weierstrass (u v s a b : Int)
    (hquartic : s * s = (u * u) * (u * u) + a * (u * u) * (v * v) + b * ((v * v) * (v * v))) :
    let x := 2 * (u * u) - 2 * s + a * (v * v)
    let y := 2 * u * x
    y * y = x * x * x - 2 * a * (v * v) * (x * x) + (a * a - 4 * b) * ((v * v) * (v * v)) * x := by
  dsimp
  grind

/-- [BLZ26, Proposition 19] Reduction to rank-0 elliptic curve LMFDB 24.a4:
    If c^2 = n^4 - m^2*n^2 + m^4, then x = 2*n^2 - 2*c - m^2 and y = 2*n*x satisfy
    y^2 = x * (x - m^2) * (x + 3*m^2). -/
theorem blz26_prop19_lmfdb_24a4_map (n m c : Int)
    (h : c * c = (n * n) * (n * n) - (m * m) * (n * n) + (m * m) * (m * m)) :
    let x := 2 * (n * n) - 2 * c - m * m
    let y := 2 * n * x
    y * y = x * (x - m * m) * (x + 3 * (m * m)) := by
  dsimp
  grind

/-- [BLZ26, Proposition 20] Reduction of (t^2 - 2)*(t^2 - 3) = s^2 (homogeneous:
    (u^2 - 2*v^2)*(u^2 - 3*v^2) = s^2) to rank-0 elliptic curve LMFDB 96.b1
    (y^2 = x^3 + 10*v^2*x^2 + v^4*x), AND proof that its unique finite torsion point x = 0
    is impossible for any v != 0 (forcing 25*v^4 = 24*v^4, contradiction!). -/
theorem blz26_prop20_lmfdb_96b1_map_and_torsion_exclusion (u v s : Int)
    (hv : v ≠ 0)
    (h : (u * u - 2 * (v * v)) * (u * u - 3 * (v * v)) = s * s) :
    let x := 2 * (u * u) - 2 * s - 5 * (v * v)
    let y := 2 * u * x
    y * y = x * (x * x + 10 * (v * v) * x + (v * v) * (v * v)) ∧ x ≠ 0 := by
  dsimp
  refine ⟨by grind, ?_⟩
  intro hx0
  have hv4_zero : (v * v) * (v * v) = 0 := by grind
  have hv2_zero : v * v = 0 := by
    cases Int.mul_eq_zero.mp hv4_zero with
    | inl h0 => exact h0
    | inr h0 => exact h0
  cases Int.mul_eq_zero.mp hv2_zero with
  | inl h0 => exact hv h0
  | inr h0 => exact hv h0

/-- [BLZ26, Proposition 21] Exact polynomial identity mapping N = (2/3)*(3*t^2 - 1)/((3*t + 1)*(t - 1))
    via x = (9*t + 3)/(t - 1) (homogeneously t = p/q, X = 9*p + 3*q, D = p - q) to LMFDB 144.a1:
    X^2 + 18*X*D - 27*D^2 = 72 * (3*p^2 - q^2) and 36*X*D = 108*(3*p + q)*(p - q), so
    (X^2 + 18*X*D - 27*D^2) * (36 * X * D) = 36^2 * 2 * (3*p^2 - q^2) * 3 * (3*p + q) * (p - q). -/
theorem blz26_prop21_lmfdb_144a1_identity (p q : Int) :
    let X := 9 * p + 3 * q
    let D := p - q
    (X * X + 18 * X * D - 27 * (D * D)) * (36 * X * D) =
      (36 * 36) * (2 * (3 * (p * p) - q * q) * (3 * (3 * p + q) * (p - q))) := by
  dsimp
  grind

/-- [BLZ26, Proposition 22] Exact polynomial identity mapping N = (3*t^2 - 6*t - 1)/((t - 1)*(3*t + 1))
    via x = (3*t + 1)/(1 - t) (homogeneously t = p/q, X = 3*p + q, D = q - p) to LMFDB 36.a2:
    (X^2 + 6*X*D - 3*D^2) * (4 * X * D) = 4^2 * (3*p^2 - 6*p*q - q^2) * (p - q) * (3*p + q). -/
theorem blz26_prop22_lmfdb_36a2_identity (p q : Int) :
    let X := 3 * p + q
    let D := q - p
    (X * X + 6 * X * D - 3 * (D * D)) * (4 * X * D) =
      (4 * 4) * ((3 * (p * p) - 6 * p * q - q * q) * (p - q) * (3 * p + q)) := by
  dsimp
  grind

end Erdos633TriangleCutCore
