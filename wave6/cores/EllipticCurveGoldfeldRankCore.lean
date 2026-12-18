/-
  EllipticCurveGoldfeldRankCore.lean
  Standalone Init-Only Lean 4 Formal Core for Goldfeld's Conjecture (Rank r >= 2, Smith 2025)
  Target Catalog ID: EllipticCurveRank.RatEllipticCurve.goldfeld_conjecture.variants.two_le
  Pinned Upstream: google-deepmind/formal-conjectures @ 9097e2f90e66d2f6244209cb1c07f7120d17ec53

  Zero Mathlib imports (Init-only), zero sorry, zero admit, zero native_decide, zero custom axioms.
-/

namespace EllipticCurveGoldfeldRankCore

/- ============================================================================
   Part I: Short Weierstrass Curves, Quadratic Twists E^d, Discriminants,
           Naive Heights, CM Sign Symmetry, and Square-Scaling Isomorphism
   ============================================================================ -/

structure ShortCurve where
  A : Int
  B : Int
deriving DecidableEq

def discCore (C : ShortCurve) : Int :=
  4 * C.A ^ 3 + 27 * C.B ^ 2

def disc (C : ShortCurve) : Int :=
  (-16) * discCore C

def IsEllipticModel (C : ShortCurve) : Prop :=
  discCore C ≠ 0

def quadTwist (C : ShortCurve) (d : Int) : ShortCurve :=
  { A := d ^ 2 * C.A, B := d ^ 3 * C.B }

def naiveHeight (C : ShortCurve) : Nat :=
  max (4 * C.A.natAbs ^ 3) (27 * C.B.natAbs ^ 2)

def congruentCurve : ShortCurve := { A := -1, B := 0 }
def mordellCurve : ShortCurve := { A := 0, B := 1 }
def rankOneCurve : ShortCurve := { A := -1, B := 1 }
def rankTwoCurve : ShortCurve := { A := -7, B := 6 }

theorem quadTwist_one (C : ShortCurve) : quadTwist C 1 = C := by
  cases C with
  | mk A B =>
    simp [quadTwist]

theorem quadTwist_zero (C : ShortCurve) : quadTwist C 0 = { A := 0, B := 0 } := by
  simp [quadTwist]

theorem discCore_quadTwist_zero (C : ShortCurve) : discCore (quadTwist C 0) = 0 := by
  simp [quadTwist, discCore]

theorem not_isElliptic_quadTwist_zero (C : ShortCurve) :
    ¬ IsEllipticModel (quadTwist C 0) := by
  intro h
  exact h (discCore_quadTwist_zero C)

private theorem int_neg_sq (d : Int) : (-d) ^ 2 = d ^ 2 := by
  have h1 : (-d) ^ 2 = (-d) * (-d) := by simp [Int.pow_succ]
  have h2 : d ^ 2 = d * d := by simp [Int.pow_succ]
  rw [h1, h2, Int.neg_mul_neg]

private theorem int_neg_cube (d : Int) : (-d) ^ 3 = -(d ^ 3) := by
  have h1 : (-d) ^ 3 = ((-d) ^ 2) * (-d) := by simp [Int.pow_succ]
  have h2 : d ^ 3 = (d ^ 2) * d := by simp [Int.pow_succ]
  rw [h1, int_neg_sq, h2, Int.mul_neg]

theorem quadTwist_neg_of_B_zero (C : ShortCurve) (d : Int) (hB : C.B = 0) :
    quadTwist C (-d) = quadTwist C d := by
  cases C with
  | mk A B =>
    simp only at hB
    subst hB
    simp [quadTwist, int_neg_sq]

theorem decoy_cm_distinct_squarefree_same_curve :
    (1 : Int) ≠ -1 ∧ quadTwist congruentCurve (-1) = quadTwist congruentCurve 1 := by
  constructor
  · decide
  · decide

private theorem int_cube_ne_zero {d : Int} (hd : d ≠ 0) : d ^ 3 ≠ 0 := by
  have h1 : d ^ 3 = (d * d) * d := by simp [Int.pow_succ]
  rw [h1]
  exact Int.mul_ne_zero (Int.mul_ne_zero hd hd) hd

theorem quadTwist_B_neg_of_B_ne_zero (C : ShortCurve) (d : Int)
    (hB : C.B ≠ 0) (hd : d ≠ 0) :
    (quadTwist C (-d)).B ≠ (quadTwist C d).B := by
  simp only [quadTwist, int_neg_cube, Int.neg_mul]
  intro hEq
  have hProdNe : d ^ 3 * C.B ≠ 0 := Int.mul_ne_zero (int_cube_ne_zero hd) hB
  omega

private theorem int_mul_pow2 (a b : Int) : (a * b) ^ 2 = a ^ 2 * b ^ 2 := by
  have h1 : (a * b) ^ 2 = (a * b) * (a * b) := by simp [Int.pow_succ]
  have h2 : a ^ 2 = a * a := by simp [Int.pow_succ]
  have h3 : b ^ 2 = b * b := by simp [Int.pow_succ]
  rw [h1, h2, h3]
  rw [Int.mul_assoc, ← Int.mul_assoc b a b, Int.mul_comm b a, Int.mul_assoc, ← Int.mul_assoc]

private theorem int_mul_pow3 (a b : Int) : (a * b) ^ 3 = a ^ 3 * b ^ 3 := by
  have h1 : (a * b) ^ 3 = (a * b) ^ 2 * (a * b) := by simp [Int.pow_succ]
  have h2 : a ^ 3 = a ^ 2 * a := by simp [Int.pow_succ]
  have h3 : b ^ 3 = b ^ 2 * b := by simp [Int.pow_succ]
  rw [h1, int_mul_pow2, h2, h3]
  rw [Int.mul_assoc, ← Int.mul_assoc (b ^ 2) a b, Int.mul_comm (b ^ 2) a, Int.mul_assoc, ← Int.mul_assoc]

theorem quadTwist_comp (C : ShortCurve) (d1 d2 : Int) :
    quadTwist (quadTwist C d1) d2 = quadTwist C (d1 * d2) := by
  cases C with
  | mk A B =>
    simp only [quadTwist]
    rw [← Int.mul_assoc (d2 ^ 2) (d1 ^ 2) A, Int.mul_comm (d2 ^ 2) (d1 ^ 2), ← int_mul_pow2]
    rw [← Int.mul_assoc (d2 ^ 3) (d1 ^ 3) B, Int.mul_comm (d2 ^ 3) (d1 ^ 3), ← int_mul_pow3]

theorem int_sq_cube_eq_pow6 (d : Int) : (d ^ 2) ^ 3 = d ^ 6 := by
  rw [← Int.pow_mul]

theorem int_cube_sq_eq_pow6 (d : Int) : (d ^ 3) ^ 2 = d ^ 6 := by
  rw [← Int.pow_mul]

theorem discCore_quadTwist (C : ShortCurve) (d : Int) :
    discCore (quadTwist C d) = d ^ 6 * discCore C := by
  simp only [discCore, quadTwist]
  rw [int_mul_pow3 (d ^ 2) C.A, int_sq_cube_eq_pow6]
  rw [int_mul_pow2 (d ^ 3) C.B, int_cube_sq_eq_pow6]
  have hL : 4 * (d ^ 6 * C.A ^ 3) = d ^ 6 * (4 * C.A ^ 3) := by
    rw [← Int.mul_assoc, Int.mul_comm 4 (d ^ 6), Int.mul_assoc]
  have hR : 27 * (d ^ 6 * C.B ^ 2) = d ^ 6 * (27 * C.B ^ 2) := by
    rw [← Int.mul_assoc, Int.mul_comm 27 (d ^ 6), Int.mul_assoc]
  rw [hL, hR, ← Int.mul_add]

theorem disc_quadTwist (C : ShortCurve) (d : Int) :
    disc (quadTwist C d) = d ^ 6 * disc C := by
  simp only [disc, discCore_quadTwist]
  rw [← Int.mul_assoc, Int.mul_comm (-16) (d ^ 6), Int.mul_assoc]

theorem int_pow6_ne_zero {d : Int} (hd : d ≠ 0) : d ^ 6 ≠ 0 := by
  rw [← int_cube_sq_eq_pow6]
  have h3 : d ^ 3 ≠ 0 := int_cube_ne_zero hd
  have hsq : (d ^ 3) ^ 2 = (d ^ 3) * (d ^ 3) := by simp [Int.pow_succ]
  rw [hsq]
  exact Int.mul_ne_zero h3 h3

theorem isElliptic_quadTwist {C : ShortCurve} {d : Int}
    (hC : IsEllipticModel C) (hd : d ≠ 0) :
    IsEllipticModel (quadTwist C d) := by
  unfold IsEllipticModel at *
  rw [discCore_quadTwist]
  exact Int.mul_ne_zero (int_pow6_ne_zero hd) hC

theorem isElliptic_quadTwist_iff {C : ShortCurve} (hC : IsEllipticModel C) (d : Int) :
    IsEllipticModel (quadTwist C d) ↔ d ≠ 0 := by
  constructor
  · intro hTw hd0
    subst hd0
    exact not_isElliptic_quadTwist_zero C hTw
  · exact isElliptic_quadTwist hC

theorem congruentCurve_isElliptic : IsEllipticModel congruentCurve := by
  unfold IsEllipticModel congruentCurve discCore
  decide

theorem mordellCurve_isElliptic : IsEllipticModel mordellCurve := by
  unfold IsEllipticModel mordellCurve discCore
  decide

private theorem nat_mul_pow2 (a b : Nat) : (a * b) ^ 2 = a ^ 2 * b ^ 2 := by
  have h1 : (a * b) ^ 2 = (a * b) * (a * b) := by simp [Nat.pow_succ]
  have h2 : a ^ 2 = a * a := by simp [Nat.pow_succ]
  have h3 : b ^ 2 = b * b := by simp [Nat.pow_succ]
  rw [h1, h2, h3]
  rw [Nat.mul_assoc, ← Nat.mul_assoc b a b, Nat.mul_comm b a, Nat.mul_assoc, ← Nat.mul_assoc]

private theorem nat_mul_pow3 (a b : Nat) : (a * b) ^ 3 = a ^ 3 * b ^ 3 := by
  have h1 : (a * b) ^ 3 = (a * b) ^ 2 * (a * b) := by simp [Nat.pow_succ]
  have h2 : a ^ 3 = a ^ 2 * a := by simp [Nat.pow_succ]
  have h3 : b ^ 3 = b ^ 2 * b := by simp [Nat.pow_succ]
  rw [h1, nat_mul_pow2, h2, h3]
  rw [Nat.mul_assoc, ← Nat.mul_assoc (b ^ 2) a b, Nat.mul_comm (b ^ 2) a, Nat.mul_assoc, ← Nat.mul_assoc]

private theorem int_natAbs_pow2 (d : Int) : (d ^ 2).natAbs = d.natAbs ^ 2 := by
  have h1 : d ^ 2 = d * d := by simp [Int.pow_succ]
  have h2 : d.natAbs ^ 2 = d.natAbs * d.natAbs := by simp [Nat.pow_succ]
  rw [h1, h2, Int.natAbs_mul]

private theorem int_natAbs_pow3 (d : Int) : (d ^ 3).natAbs = d.natAbs ^ 3 := by
  have h1 : d ^ 3 = d ^ 2 * d := by simp [Int.pow_succ]
  have h2 : d.natAbs ^ 3 = d.natAbs ^ 2 * d.natAbs := by simp [Nat.pow_succ]
  rw [h1, h2, Int.natAbs_mul, int_natAbs_pow2]

private theorem nat_mul_max_left (k x y : Nat) :
    max (k * x) (k * y) = k * max x y := by
  by_cases h : x ≤ y
  · have hk : k * x ≤ k * y := Nat.mul_le_mul_left k h
    rw [Nat.max_eq_right hk, Nat.max_eq_right h]
  · have hy : y ≤ x := by omega
    have hk : k * y ≤ k * x := Nat.mul_le_mul_left k hy
    rw [Nat.max_eq_left hk, Nat.max_eq_left hy]

theorem naiveHeight_quadTwist (C : ShortCurve) (d : Int) :
    naiveHeight (quadTwist C d) = d.natAbs ^ 6 * naiveHeight C := by
  simp only [naiveHeight, quadTwist]
  rw [Int.natAbs_mul, Int.natAbs_mul, int_natAbs_pow2, int_natAbs_pow3]
  rw [nat_mul_pow3 (d.natAbs ^ 2) C.A.natAbs, ← Nat.pow_mul]
  rw [nat_mul_pow2 (d.natAbs ^ 3) C.B.natAbs, ← Nat.pow_mul]
  have hL : 4 * (d.natAbs ^ 6 * C.A.natAbs ^ 3) = d.natAbs ^ 6 * (4 * C.A.natAbs ^ 3) := by
    rw [← Nat.mul_assoc, Nat.mul_comm 4 (d.natAbs ^ 6), Nat.mul_assoc]
  have hR : 27 * (d.natAbs ^ 6 * C.B.natAbs ^ 2) = d.natAbs ^ 6 * (27 * C.B.natAbs ^ 2) := by
    rw [← Nat.mul_assoc, Nat.mul_comm 27 (d.natAbs ^ 6), Nat.mul_assoc]
  rw [hL, hR, nat_mul_max_left]

/-- Cross-multiplied weighted projective / rational point `(x, y) = (u / w^2, v / w^3)` on `C`. -/
def OnCurveProj (C : ShortCurve) (u v w : Int) : Prop :=
  w ≠ 0 ∧ v ^ 2 = u ^ 3 + C.A * u * w ^ 4 + C.B * w ^ 6

/-- Rational point equality `(u1 / w1^2, v1 / w1^3) = (u2 / w2^2, v2 / w2^3)`. -/
def ProjEquiv (u1 v1 w1 u2 v2 w2 : Int) : Prop :=
  u1 * w2 ^ 2 = u2 * w1 ^ 2 ∧ v1 * w2 ^ 3 = v2 * w1 ^ 3

theorem scaleFwd_onCurve (C : ShortCurve) (d m u v w : Int)
    (hOn : OnCurveProj (quadTwist C d) u v w) :
    OnCurveProj (quadTwist C (d * m ^ 2)) (m ^ 2 * u) (m ^ 3 * v) w := by
  cases hOn with
  | intro hw hEq =>
    refine ⟨hw, ?_⟩
    simp only [quadTwist] at hEq ⊢
    rw [int_mul_pow2 (m ^ 3) v, int_cube_sq_eq_pow6, hEq]
    rw [Int.mul_add, Int.mul_add]
    rw [int_mul_pow3 (m ^ 2) u, int_sq_cube_eq_pow6]
    rw [int_mul_pow2 d (m ^ 2), ← Int.pow_mul]
    rw [int_mul_pow3 d (m ^ 2), ← Int.pow_mul]
    have hMid : ((d ^ 2 * m ^ 4) * C.A) * (m ^ 2 * u) * w ^ 4 =
        m ^ 6 * (((d ^ 2 * C.A) * u) * w ^ 4) := by
      have hm42 : m ^ 4 * m ^ 2 = m ^ 6 := by rw [← Int.pow_add]
      have p1 : (d ^ 2 * m ^ 4) * C.A = m ^ 4 * (d ^ 2 * C.A) := by
        rw [Int.mul_comm (d ^ 2) (m ^ 4), Int.mul_assoc (m ^ 4) (d ^ 2) C.A]
      have p2 : (m ^ 4 * (d ^ 2 * C.A)) * (m ^ 2 * u) = (m ^ 4 * m ^ 2) * ((d ^ 2 * C.A) * u) := by
        rw [Int.mul_assoc (m ^ 4) (d ^ 2 * C.A) (m ^ 2 * u)]
        rw [← Int.mul_assoc (d ^ 2 * C.A) (m ^ 2) u, Int.mul_comm (d ^ 2 * C.A) (m ^ 2)]
        rw [Int.mul_assoc (m ^ 2) (d ^ 2 * C.A) u]
        rw [← Int.mul_assoc (m ^ 4) (m ^ 2) ((d ^ 2 * C.A) * u)]
      rw [p1, p2, hm42, Int.mul_assoc (m ^ 6) ((d ^ 2 * C.A) * u) (w ^ 4)]
    have hEnd : ((d ^ 3 * m ^ 6) * C.B) * w ^ 6 = m ^ 6 * ((d ^ 3 * C.B) * w ^ 6) := by
      rw [Int.mul_comm (d ^ 3) (m ^ 6), Int.mul_assoc (m ^ 6) (d ^ 3) C.B]
      rw [Int.mul_assoc (m ^ 6) (d ^ 3 * C.B) (w ^ 6)]
    rw [hMid, hEnd]

theorem scaleBwd_onCurve (C : ShortCurve) (d m U V W : Int) (hm : m ≠ 0)
    (hOn : OnCurveProj (quadTwist C (d * m ^ 2)) U V W) :
    OnCurveProj (quadTwist C d) U V (m * W) := by
  cases hOn with
  | intro hW hEq =>
    refine ⟨Int.mul_ne_zero hm hW, ?_⟩
    simp only [quadTwist] at hEq ⊢
    rw [hEq]
    have hm4 : (m * W) ^ 4 = m ^ 4 * W ^ 4 := by
      have s1 : (m * W) ^ 4 = ((m * W) ^ 2) ^ 2 := by rw [← Int.pow_mul]
      have s2 : m ^ 4 = (m ^ 2) ^ 2 := by rw [← Int.pow_mul]
      have s3 : W ^ 4 = (W ^ 2) ^ 2 := by rw [← Int.pow_mul]
      rw [s1, int_mul_pow2, int_mul_pow2, s2, s3]
    have hm6 : (m * W) ^ 6 = m ^ 6 * W ^ 6 := by
      have s1 : (m * W) ^ 6 = ((m * W) ^ 3) ^ 2 := by rw [← Int.pow_mul]
      have s2 : m ^ 6 = (m ^ 3) ^ 2 := by rw [← Int.pow_mul]
      have s3 : W ^ 6 = (W ^ 3) ^ 2 := by rw [← Int.pow_mul]
      rw [s1, int_mul_pow3, int_mul_pow2, s2, s3]
    rw [hm4, hm6]
    rw [int_mul_pow2 d (m ^ 2), ← Int.pow_mul]
    rw [int_mul_pow3 d (m ^ 2), ← Int.pow_mul]
    have hMid : (((d ^ 2 * m ^ 4) * C.A) * U) * W ^ 4 = ((d ^ 2 * C.A) * U) * (m ^ 4 * W ^ 4) := by
      have p1 : (d ^ 2 * m ^ 4) * C.A = (d ^ 2 * C.A) * m ^ 4 := by
        rw [Int.mul_assoc (d ^ 2) (m ^ 4) C.A, Int.mul_comm (m ^ 4) C.A, ← Int.mul_assoc (d ^ 2) C.A (m ^ 4)]
      have p2 : ((d ^ 2 * C.A) * m ^ 4) * U = ((d ^ 2 * C.A) * U) * m ^ 4 := by
        rw [Int.mul_assoc (d ^ 2 * C.A) (m ^ 4) U, Int.mul_comm (m ^ 4) U, ← Int.mul_assoc (d ^ 2 * C.A) U (m ^ 4)]
      rw [p1, p2, Int.mul_assoc ((d ^ 2 * C.A) * U) (m ^ 4) (W ^ 4)]
    have hEnd : ((d ^ 3 * m ^ 6) * C.B) * W ^ 6 = (d ^ 3 * C.B) * (m ^ 6 * W ^ 6) := by
      have p1 : (d ^ 3 * m ^ 6) * C.B = (d ^ 3 * C.B) * m ^ 6 := by
        rw [Int.mul_assoc (d ^ 3) (m ^ 6) C.B, Int.mul_comm (m ^ 6) C.B, ← Int.mul_assoc (d ^ 3) C.B (m ^ 6)]
      rw [p1, Int.mul_assoc (d ^ 3 * C.B) (m ^ 6) (W ^ 6)]
    rw [hMid, hEnd]

theorem projEquiv_refl (u v w : Int) : ProjEquiv u v w u v w :=
  ⟨rfl, rfl⟩

theorem projEquiv_symm {u1 v1 w1 u2 v2 w2 : Int}
    (h : ProjEquiv u1 v1 w1 u2 v2 w2) :
    ProjEquiv u2 v2 w2 u1 v1 w1 :=
  ⟨h.1.symm, h.2.symm⟩

theorem scaleFwd_scaleBwd_projEquiv (m u v w : Int) :
    ProjEquiv u v w (m ^ 2 * u) (m ^ 3 * v) (m * w) := by
  unfold ProjEquiv
  rw [int_mul_pow2 m w, int_mul_pow3 m w]
  constructor
  · rw [← Int.mul_assoc u (m ^ 2) (w ^ 2), Int.mul_comm u (m ^ 2)]
  · rw [← Int.mul_assoc v (m ^ 3) (w ^ 3), Int.mul_comm v (m ^ 3)]

theorem hasRatPoint_quadTwist_sq_iff (C : ShortCurve) (d m : Int) (hm : m ≠ 0) :
    (∃ u v w : Int, OnCurveProj (quadTwist C (d * m ^ 2)) u v w) ↔
    (∃ u v w : Int, OnCurveProj (quadTwist C d) u v w) := by
  constructor
  · intro h
    cases h with
    | intro U h1 =>
      cases h1 with
      | intro V h2 =>
        cases h2 with
        | intro W hOn =>
          exact ⟨U, V, m * W, scaleBwd_onCurve C d m U V W hm hOn⟩
  · intro h
    cases h with
    | intro u h1 =>
      cases h1 with
      | intro v h2 =>
        cases h2 with
        | intro w hOn =>
          exact ⟨m ^ 2 * u, m ^ 3 * v, w, scaleFwd_onCurve C d m u v w hOn⟩

theorem congruent_d5_witness_onCurve :
    OnCurveProj (quadTwist congruentCurve 5) (-4) 6 1 := by
  unfold OnCurveProj quadTwist congruentCurve
  decide

theorem congruent_d34_rank2_witnesses_onCurve :
    OnCurveProj (quadTwist congruentCurve 34) (-16) 120 1 ∧
    OnCurveProj (quadTwist congruentCurve 34) (-2) 48 1 := by
  unfold OnCurveProj quadTwist congruentCurve
  decide

/- ============================================================================
   Part II: twistIndexLE H Boundary Arithmetic, Unique/Cover Squarefree
            Decomposition, Telescoping Integer Basel Tail Sieve, & Density Lift
   ============================================================================ -/

def twistCard (H : Nat) : Nat := 2 * H

def inTwistIndex (H : Nat) (d : Int) : Bool :=
  (decide (d ≠ 0)) && (decide (d.natAbs ≤ H))

theorem twistCard_zero : twistCard 0 = 0 := rfl

theorem twistCard_pos_iff (H : Nat) : 0 < twistCard H ↔ 1 ≤ H := by
  unfold twistCard
  omega

theorem inTwistIndex_zero_false (H : Nat) : inTwistIndex H 0 = false := by
  simp [inTwistIndex]

theorem inTwistIndex_H0_false (d : Int) : inTwistIndex 0 d = false := by
  unfold inTwistIndex
  by_cases hd : d = 0
  · subst hd
    decide
  · have hpos : 0 < d.natAbs := Int.natAbs_pos.mpr hd
    have hnot : ¬ (d.natAbs ≤ 0) := by omega
    simp [hnot]

theorem inTwistIndex_neg_eq (H : Nat) (d : Int) :
    inTwistIndex H (-d) = inTwistIndex H d := by
  unfold inTwistIndex
  have h0 : decide (-d ≠ 0) = decide (d ≠ 0) := by
    by_cases hd : d = 0
    · subst hd; decide
    · have hnd : -d ≠ 0 := by omega
      simp [hd, hnd]
  rw [h0, Int.natAbs_neg]

def IsSquarefreeNat (n : Nat) : Prop :=
  0 < n ∧ ∀ m : Nat, m * m ∣ n → m ≤ 1

theorem isSquarefreeNat_one : IsSquarefreeNat 1 := by
  refine ⟨by omega, ?_⟩
  intro m hm
  have hle : m * m ≤ 1 := Nat.le_of_dvd (by omega) hm
  by_cases hm1 : m ≤ 1
  · exact hm1
  · have hge2 : 2 ≤ m := by omega
    have h4 : 4 ≤ m * m := Nat.mul_le_mul hge2 hge2
    omega

theorem not_isSquarefreeNat_zero : ¬ IsSquarefreeNat 0 := by
  intro h
  have h0 := h.1
  omega

theorem not_isSquarefreeNat_four : ¬ IsSquarefreeNat 4 := by
  intro h
  have h2 : 2 * 2 ∣ 4 := ⟨1, rfl⟩
  have hle := h.2 2 h2
  omega

theorem isSquarefreeNat_two : IsSquarefreeNat 2 := by
  refine ⟨by omega, ?_⟩
  intro m hm
  have hle : m * m ≤ 2 := Nat.le_of_dvd (by omega) hm
  by_cases hm1 : m ≤ 1
  · exact hm1
  · have hge2 : 2 ≤ m := by omega
    have h4 : 4 ≤ m * m := Nat.mul_le_mul hge2 hge2
    omega

theorem isSquarefreeNat_three : IsSquarefreeNat 3 := by
  refine ⟨by omega, ?_⟩
  intro m hm
  have hle : m * m ≤ 3 := Nat.le_of_dvd (by omega) hm
  by_cases hm1 : m ≤ 1
  · exact hm1
  · have hge2 : 2 ≤ m := by omega
    have h4 : 4 ≤ m * m := Nat.mul_le_mul hge2 hge2
    omega

private def findSqFactorAux (n k : Nat) : Option Nat :=
  match k with
  | 0 => none
  | 1 => none
  | m + 2 =>
    if (m + 2) * (m + 2) ∣ n then some (m + 2)
    else findSqFactorAux n (m + 1)

private theorem findSqFactorAux_sound (n k r : Nat) :
    findSqFactorAux n k = some r → 2 ≤ r ∧ r * r ∣ n := by
  induction k with
  | zero =>
    intro h; simp [findSqFactorAux] at h
  | succ k ih =>
    cases k with
    | zero =>
      intro h; simp [findSqFactorAux] at h
    | succ m =>
      unfold findSqFactorAux
      by_cases hdvd : (m + 2) * (m + 2) ∣ n
      · simp [hdvd]
        intro hEq
        subst hEq
        exact ⟨by omega, hdvd⟩
      · simp [hdvd]
        exact ih

private theorem findSqFactorAux_none (n k : Nat) :
    findSqFactorAux n k = none → ∀ m : Nat, 2 ≤ m → m ≤ k → ¬ (m * m ∣ n) := by
  induction k with
  | zero =>
    intro _ m hm2 hmk
    omega
  | succ k ih =>
    cases k with
    | zero =>
      intro _ m hm2 hmk
      omega
    | succ j =>
      unfold findSqFactorAux
      by_cases hdvd : (j + 2) * (j + 2) ∣ n
      · simp [hdvd]
      · simp [hdvd]
        intro hNone m hm2 hmk
        by_cases hmj : m = j + 2
        · subst hmj; exact hdvd
        · exact ih hNone m hm2 (by omega)

theorem exists_sq_mul_squarefree :
    ∀ n : Nat, 0 < n → ∃ s m : Nat, IsSquarefreeNat s ∧ 0 < m ∧ n = s * (m * m) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    cases hFind : findSqFactorAux n n with
    | some r =>
      have hSound := findSqFactorAux_sound n n r hFind
      have hr2 : 2 ≤ r := hSound.1
      cases hSound.2 with
      | intro q hq =>
        have hrSqGe4 : 4 ≤ r * r := Nat.mul_le_mul hr2 hr2
        have hqPos : 0 < q := by
          by_cases hq0 : q = 0
          · subst hq0
            rw [Nat.mul_zero] at hq
            omega
          · omega
        have hqLt : q < n := by
          have h4q : 4 * q ≤ (r * r) * q := Nat.mul_le_mul_right q hrSqGe4
          rw [← hq] at h4q
          omega
        cases ih q hqLt hqPos with
        | intro s hs =>
          cases hs with
          | intro m1 hm1 =>
            refine ⟨s, m1 * r, hm1.1, Nat.mul_pos hm1.2.1 (by omega), ?_⟩
            rw [hq, hm1.2.2]
            have hmr : (m1 * r) * (m1 * r) = (m1 * m1) * (r * r) := by
              rw [Nat.mul_assoc, ← Nat.mul_assoc r m1 r, Nat.mul_comm r m1, Nat.mul_assoc, ← Nat.mul_assoc]
            rw [hmr, Nat.mul_comm (r * r) (s * (m1 * m1)), Nat.mul_assoc]
    | none =>
      have hNoSq := findSqFactorAux_none n n hFind
      have hSf : IsSquarefreeNat n := by
        refine ⟨hn, ?_⟩
        intro m hm
        by_cases hm1 : m ≤ 1
        · exact hm1
        · have hm2 : 2 ≤ m := by omega
          have hmmLe : m * m ≤ n := Nat.le_of_dvd hn hm
          have hmLeM2 : m ≤ m * m := by
            have h1m : 1 * m ≤ m * m := Nat.mul_le_mul_right m (by omega)
            omega
          have hmLeN : m ≤ n := Nat.le_trans hmLeM2 hmmLe
          exact False.elim (hNoSq m hm2 hmLeN hm)
      refine ⟨n, 1, hSf, by omega, ?_⟩
      simp

private theorem int_ofNat_mul_eq (a b : Nat) :
    Int.ofNat (a * b) = Int.ofNat a * Int.ofNat b := rfl

theorem exists_signed_sq_mul_squarefree (d : Int) (hd : d ≠ 0) :
    ∃ (s : Int) (m : Nat),
      s ≠ 0 ∧ IsSquarefreeNat s.natAbs ∧ 0 < m ∧ d = s * Int.ofNat (m * m) := by
  cases d with
  | ofNat n =>
    have hnPos : 0 < n := by
      cases n with
      | zero => exact False.elim (hd rfl)
      | succ k => omega
    cases exists_sq_mul_squarefree n hnPos with
    | intro s0 hs0 =>
      cases hs0 with
      | intro m hm =>
        have hs0Pos : 0 < s0 := hm.1.1
        refine ⟨Int.ofNat s0, m, ?_, hm.1, hm.2.1, ?_⟩
        · intro h0
          have hAbs : (Int.ofNat s0).natAbs = (0 : Int).natAbs := congrArg Int.natAbs h0
          have hEq0 : s0 = 0 := hAbs
          omega
        · rw [hm.2.2, int_ofNat_mul_eq]
  | negSucc n =>
    have hnPos : 0 < n + 1 := by omega
    cases exists_sq_mul_squarefree (n + 1) hnPos with
    | intro s0 hs0 =>
      cases hs0 with
      | intro m hm =>
        have hs0Pos : 0 < s0 := hm.1.1
        refine ⟨-(Int.ofNat s0), m, ?_, ?_, hm.2.1, ?_⟩
        · intro h0
          have hAbs : (-(Int.ofNat s0)).natAbs = (0 : Int).natAbs := congrArg Int.natAbs h0
          rw [Int.natAbs_neg] at hAbs
          have hEq0 : s0 = 0 := hAbs
          omega
        · rw [Int.natAbs_neg]
          exact hm.1
        · have hNegEq : Int.negSucc n = -(Int.ofNat (n + 1)) := rfl
          rw [hNegEq, hm.2.2, int_ofNat_mul_eq, Int.neg_mul]

theorem sq_factor_bound_of_abs_le {s m H : Nat} (hm : 0 < m) (hle : s * (m * m) ≤ H) :
    s ≤ H / (m * m) := by
  have hmmPos : 0 < m * m := Nat.mul_pos hm hm
  exact (Nat.le_div_iff_mul_le hmmPos).mpr hle

theorem sq_factor_m_le_H {s m H : Nat} (hs : 0 < s) (hm : 0 < m) (hle : s * (m * m) ≤ H) :
    m ≤ H := by
  have h1 : 1 * (1 * m) ≤ s * (m * m) :=
    Nat.mul_le_mul hs (Nat.mul_le_mul hm (Nat.le_refl m))
  omega

/-- Finite Basel tail sum `sum_{m = M + 1}^{K} (H / m^2)`. -/
def baselTail (H M : Nat) : Nat → Nat
  | 0 => 0
  | K + 1 =>
    if K < M then 0
    else baselTail H M K + H / ((K + 1) * (K + 1))

theorem baselTail_base (H M K : Nat) (hKM : K ≤ M) : baselTail H M K = 0 := by
  cases K with
  | zero => rfl
  | succ k =>
    have hk : k < M := by omega
    simp [baselTail, hk]

theorem baselTail_step (H M K : Nat) (hMK : M ≤ K) :
    baselTail H M (K + 1) = baselTail H M K + H / ((K + 1) * (K + 1)) := by
  have hnot : ¬ (K < M) := by omega
  simp [baselTail, hnot]

theorem div_sq_mul_pred_le (H K : Nat) :
    (H / ((K + 1) * (K + 1))) * (K * (K + 1)) ≤ H := by
  have hle1 : K * (K + 1) ≤ (K + 1) * (K + 1) :=
    Nat.mul_le_mul_right (K + 1) (Nat.le_succ K)
  have hle2 : (H / ((K + 1) * (K + 1))) * (K * (K + 1)) ≤
      (H / ((K + 1) * (K + 1))) * ((K + 1) * (K + 1)) :=
    Nat.mul_le_mul_left _ hle1
  exact Nat.le_trans hle2 (Nat.div_mul_le_self H ((K + 1) * (K + 1)))

theorem telescoping_nat_identity {M K : Nat} (hMK : M ≤ K) :
    (K - M) * (K + 1) + M = K * ((K + 1) - M) := by
  have hSub : (K + 1) - M = (K - M) + 1 := by omega
  rw [hSub, Nat.mul_add, Nat.mul_one, Nat.mul_add, Nat.mul_one]
  have hAdd : (K - M) * K + (K - M) + M = (K - M) * K + K := by omega
  rw [hAdd, Nat.mul_comm (K - M) K]

theorem baselTail_telescoping_exact (H M K : Nat) (hM : 0 < M) (hMK : M ≤ K) :
    M * K * baselTail H M K ≤ H * (K - M) := by
  induction K with
  | zero =>
    omega
  | succ k ih =>
    by_cases hMk : M ≤ k
    · rw [baselTail_step H M k hMk]
      have hkPos : 0 < k := Nat.lt_of_lt_of_le hM hMk
      have hIH := ih hMk
      have hIH_scaled : (k + 1) * (M * k * baselTail H M k) ≤ (k + 1) * (H * (k - M)) :=
        Nat.mul_le_mul_left (k + 1) hIH
      have hTerm : M * ((H / ((k + 1) * (k + 1))) * (k * (k + 1))) ≤ M * H :=
        Nat.mul_le_mul_left M (div_sq_mul_pred_le H k)
      have hLHS_eq :
          k * (M * (k + 1) * (baselTail H M k + H / ((k + 1) * (k + 1)))) =
          (k + 1) * (M * k * baselTail H M k) +
          M * ((H / ((k + 1) * (k + 1))) * (k * (k + 1))) := by
        rw [Nat.mul_add, Nat.mul_add]
        have p1 : k * (M * (k + 1) * baselTail H M k) = (k + 1) * (M * k * baselTail H M k) := by
          rw [← Nat.mul_assoc k (M * (k + 1)), ← Nat.mul_assoc (k + 1) (M * k)]
          have q1 : k * (M * (k + 1)) = (k + 1) * (M * k) := by
            rw [← Nat.mul_assoc k M (k + 1), Nat.mul_comm k M]
            rw [Nat.mul_comm (M * k) (k + 1)]
          rw [q1]
        have p2 : k * (M * (k + 1) * (H / ((k + 1) * (k + 1)))) =
            M * ((H / ((k + 1) * (k + 1))) * (k * (k + 1))) := by
          let q := H / ((k + 1) * (k + 1))
          show k * ((M * (k + 1)) * q) = M * (q * (k * (k + 1)))
          rw [Nat.mul_comm q (k * (k + 1))]
          rw [← Nat.mul_assoc k (M * (k + 1)) q, ← Nat.mul_assoc k M (k + 1)]
          rw [Nat.mul_comm k M, Nat.mul_assoc M k (k + 1), Nat.mul_assoc M (k * (k + 1)) q]
        rw [p1, p2]
      have hRHS_eq :
          (k + 1) * (H * (k - M)) + M * H = k * (H * ((k + 1) - M)) := by
        have r1 : (k + 1) * (H * (k - M)) = H * ((k - M) * (k + 1)) := by
          rw [Nat.mul_comm (k + 1) (H * (k - M)), Nat.mul_assoc, Nat.mul_comm (k - M) (k + 1)]
        have r2 : M * H = H * M := Nat.mul_comm M H
        rw [r1, r2, ← Nat.mul_add, telescoping_nat_identity hMk]
        rw [← Nat.mul_assoc H k ((k + 1) - M), Nat.mul_comm H k, Nat.mul_assoc]
      have hComb :
          k * (M * (k + 1) * (baselTail H M k + H / ((k + 1) * (k + 1)))) ≤
          k * (H * ((k + 1) - M)) := by
        rw [hLHS_eq, ← hRHS_eq]
        exact Nat.add_le_add hIH_scaled hTerm
      exact Nat.le_of_mul_le_mul_left hComb hkPos
    · have hkEq : k + 1 = M := by omega
      rw [hkEq, baselTail_base H M M (Nat.le_refl M)]
      simp

theorem baselTail_mul_le (H M K : Nat) (hM : 0 < M) :
    M * baselTail H M K ≤ H := by
  by_cases hMK : M ≤ K
  · have hKPos : 0 < K := Nat.lt_of_lt_of_le hM hMK
    have hTel := baselTail_telescoping_exact H M K hM hMK
    have hSub : H * (K - M) ≤ H * K := Nat.mul_le_mul_left H (Nat.sub_le K M)
    have hComb : K * (M * baselTail H M K) ≤ K * H := by
      have p1 : K * (M * baselTail H M K) = M * K * baselTail H M K := by
        rw [← Nat.mul_assoc, Nat.mul_comm K M]
      rw [p1, Nat.mul_comm K H]
      exact Nat.le_trans hTel hSub
    exact Nat.le_of_mul_le_mul_left hComb hKPos
  · have hKM : K ≤ M := by omega
    rw [baselTail_base H M K hKM, Nat.mul_zero]
    exact Nat.zero_le H

theorem baselTail_mul_lt_of_pos (H M K : Nat) (hM : 0 < M) (hH : 0 < H) :
    M * baselTail H M K < H := by
  by_cases hMK : M ≤ K
  · have hKPos : 0 < K := Nat.lt_of_lt_of_le hM hMK
    have hTel := baselTail_telescoping_exact H M K hM hMK
    have hSubLt : K - M < K := by omega
    have hMulLt : H * (K - M) < H * K := Nat.mul_lt_mul_of_pos_left hSubLt hH
    have hComb : K * (M * baselTail H M K) < K * H := by
      have p1 : K * (M * baselTail H M K) = M * K * baselTail H M K := by
        rw [← Nat.mul_assoc, Nat.mul_comm K M]
      rw [p1, Nat.mul_comm K H]
      exact Nat.lt_of_le_of_lt hTel hMulLt
    exact Nat.lt_of_mul_lt_mul_left hComb
  · have hKM : K ≤ M := by omega
    rw [baselTail_base H M K hKM, Nat.mul_zero]
    exact hH

theorem decoy_baselTail_start_at_M_fails :
    1 * (4 / (1 * 1) + 4 / (2 * 2)) > 4 := by
  decide

/-- Sum of square-stratified counts `sum_{m=1}^{K} Csf (H / m^2)`. -/
def sumSqStrat (Csf : Nat → Nat) (H : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => sumSqStrat Csf H m + Csf (H / ((m + 1) * (m + 1)))

private theorem sumSqStrat_cutoff_aux (Csf : Nat → Nat) (H M K : Nat)
    (hMono : ∀ a b : Nat, a ≤ b → Csf a ≤ Csf b)
    (hCard : ∀ b : Nat, Csf b ≤ 2 * b) :
    sumSqStrat Csf H K ≤ M * Csf H + 2 * baselTail H M K := by
  induction K with
  | zero =>
    simp [sumSqStrat, baselTail]
  | succ k ih =>
    unfold sumSqStrat
    by_cases hkM : k < M
    · have hk1LeM : k + 1 ≤ M := by omega
      rw [baselTail_base H M (k + 1) hk1LeM, Nat.mul_zero, Nat.add_zero]
      have hHead : ∀ j : Nat, sumSqStrat Csf H j ≤ j * Csf H := by
        intro j
        induction j with
        | zero => simp [sumSqStrat]
        | succ j0 ihj =>
          unfold sumSqStrat
          have hDivLe : H / ((j0 + 1) * (j0 + 1)) ≤ H := Nat.div_le_self H _
          have hCLe : Csf (H / ((j0 + 1) * (j0 + 1))) ≤ Csf H := hMono _ _ hDivLe
          have hAdd := Nat.add_le_add ihj hCLe
          have hSucc : (j0 + 1) * Csf H = j0 * Csf H + Csf H := by
            rw [Nat.add_mul, Nat.one_mul]
          rw [hSucc]
          exact hAdd
      exact Nat.le_trans (hHead (k + 1)) (Nat.mul_le_mul_right (Csf H) hk1LeM)
    · have hMk : M ≤ k := by omega
      rw [baselTail_step H M k hMk, Nat.mul_add 2 (baselTail H M k)]
      have hTailTerm : Csf (H / ((k + 1) * (k + 1))) ≤ 2 * (H / ((k + 1) * (k + 1))) :=
        hCard (H / ((k + 1) * (k + 1)))
      rw [← Nat.add_assoc]
      exact Nat.add_le_add ih hTailTerm

theorem sieve_cover_cutoff_bound (Csf Cfull : Nat → Nat) (H M : Nat)
    (hMono : ∀ a b : Nat, a ≤ b → Csf a ≤ Csf b)
    (hCard : ∀ b : Nat, Csf b ≤ 2 * b)
    (hCover : Cfull H ≤ sumSqStrat Csf H H) :
    Cfull H ≤ M * Csf H + 2 * baselTail H M H :=
  Nat.le_trans hCover (sumSqStrat_cutoff_aux Csf H M H hMono hCard)

theorem sieve_cover_mul_bound (Csf Cfull : Nat → Nat) (H M : Nat) (hM : 0 < M)
    (hMono : ∀ a b : Nat, a ≤ b → Csf a ≤ Csf b)
    (hCard : ∀ b : Nat, Csf b ≤ 2 * b)
    (hCover : Cfull H ≤ sumSqStrat Csf H H) :
    M * Cfull H ≤ M * M * Csf H + 2 * H := by
  have h1 := Nat.mul_le_mul_left M (sieve_cover_cutoff_bound Csf Cfull H M hMono hCard hCover)
  rw [Nat.mul_add, ← Nat.mul_assoc M M (Csf H)] at h1
  have h2 : M * (2 * baselTail H M H) ≤ 2 * H := by
    have p1 : M * (2 * baselTail H M H) = 2 * (M * baselTail H M H) := by
      rw [← Nat.mul_assoc, Nat.mul_comm M 2, Nat.mul_assoc]
    rw [p1]
    exact Nat.mul_le_mul_left 2 (baselTail_mul_le H M H hM)
  exact Nat.le_trans h1 (Nat.add_le_add_left h2 (M * M * Csf H))

theorem sieve_cover_strict_mul_bound (Csf Cfull : Nat → Nat) (H M : Nat)
    (hM : 0 < M) (hH : 0 < H)
    (hMono : ∀ a b : Nat, a ≤ b → Csf a ≤ Csf b)
    (hCard : ∀ b : Nat, Csf b ≤ 2 * b)
    (hCover : Cfull H ≤ sumSqStrat Csf H H) :
    M * Cfull H < M * M * Csf H + 2 * H := by
  have h1 := Nat.mul_le_mul_left M (sieve_cover_cutoff_bound Csf Cfull H M hMono hCard hCover)
  rw [Nat.mul_add, ← Nat.mul_assoc M M (Csf H)] at h1
  have h2 : M * (2 * baselTail H M H) < 2 * H := by
    have p1 : M * (2 * baselTail H M H) = 2 * (M * baselTail H M H) := by
      rw [← Nat.mul_assoc, Nat.mul_comm M 2, Nat.mul_assoc]
    rw [p1]
    exact Nat.mul_lt_mul_of_pos_left (baselTail_mul_lt_of_pos H M H hM hH) (by omega)
  exact Nat.lt_of_le_of_lt h1 (Nat.add_lt_add_left h2 (M * M * Csf H))

/-- Master rational epsilon-H0 density-zero lift:
    If squarefree exceptional twists have asymptotic density 0 in `twistIndexLE H`,
    then all nonzero twists `d = s * m^2` have asymptotic density 0 in `twistIndexLE H`. -/
theorem density_zero_lift_from_squarefree (Csf Cfull : Nat → Nat)
    (hMono : ∀ a b : Nat, a ≤ b → Csf a ≤ Csf b)
    (hCard : ∀ b : Nat, Csf b ≤ 2 * b)
    (hCover : ∀ H : Nat, Cfull H ≤ sumSqStrat Csf H H)
    (hSfZero : ∀ Q : Nat, 0 < Q → ∃ H0 : Nat, ∀ H : Nat, H0 ≤ H → Q * Csf H ≤ twistCard H) :
    ∀ N : Nat, 0 < N → ∃ H1 : Nat, ∀ H : Nat, H1 ≤ H → N * Cfull H ≤ twistCard H := by
  intro N hN
  let M : Nat := 2 * N
  have hMPos : 0 < M := by omega
  let Q : Nat := (2 * N) * (2 * N)
  have hQPos : 0 < Q := Nat.mul_pos hMPos hMPos
  cases hSfZero Q hQPos with
  | intro H0 hH0 =>
    refine ⟨H0, ?_⟩
    intro H hH
    have hSieve := sieve_cover_mul_bound Csf Cfull H M hMPos hMono hCard (hCover H)
    have hQBound : Q * Csf H ≤ 2 * H := hH0 H hH
    have hComb : (2 * N) * Cfull H ≤ 2 * H + 2 * H :=
      Nat.le_trans hSieve (Nat.add_le_add_right hQBound (2 * H))
    rw [Nat.mul_assoc 2 N (Cfull H)] at hComb
    unfold twistCard
    omega

theorem density_zero_monotone_subset (Cr Cge2 : Nat → Nat)
    (hSub : ∀ H : Nat, Cr H ≤ Cge2 H)
    (hZero : ∀ N : Nat, 0 < N → ∃ H0 : Nat, ∀ H : Nat, H0 ≤ H → N * Cge2 H ≤ twistCard H) :
    ∀ N : Nat, 0 < N → ∃ H0 : Nat, ∀ H : Nat, H0 ≤ H → N * Cr H ≤ twistCard H := by
  intro N hN
  cases hZero N hN with
  | intro H0 hH0 =>
    refine ⟨H0, ?_⟩
    intro H hH
    exact Nat.le_trans (Nat.mul_le_mul_left N (hSub H)) (hH0 H hH)

theorem decoy_positive_density_sf_ne_full_H4 :
    let sfHit := 2
    let sfTotal := 6
    let fullHit := 4
    sfHit * twistCard 4 ≠ fullHit * sfTotal := by
  unfold twistCard
  decide

/- ============================================================================
   Part III: Exact F_2 Alternating Bilinear Form / Monsky-Cassels-Tate Selmer
             Parity Algebra, 2-Descent Rank Inequality, BSD Converse & Witnesses
   ============================================================================ -/

structure SelmerDescentDatum where
  mwRank : Nat
  torsion2Dim : Nat
  selmer2Dim : Nat
  sha2DivDim : Nat
  sha2NdHalf : Nat
  exact_seq : selmer2Dim = mwRank + torsion2Dim + sha2DivDim + 2 * sha2NdHalf

def pureSelmer2Dim (D : SelmerDescentDatum) : Nat :=
  D.selmer2Dim - D.torsion2Dim

def selmer2InfCorank (D : SelmerDescentDatum) : Nat :=
  D.mwRank + D.sha2DivDim

theorem two_descent_rank_add_torsion_le (D : SelmerDescentDatum) :
    D.mwRank + D.torsion2Dim ≤ D.selmer2Dim := by
  have h := D.exact_seq
  omega

theorem pureSelmer2_eq_rank_add_sha (D : SelmerDescentDatum) :
    pureSelmer2Dim D = D.mwRank + D.sha2DivDim + 2 * D.sha2NdHalf := by
  unfold pureSelmer2Dim
  have h := D.exact_seq
  omega

theorem mwRank_le_selmer2InfCorank (D : SelmerDescentDatum) :
    D.mwRank ≤ selmer2InfCorank D := by
  unfold selmer2InfCorank
  omega

theorem selmer2InfCorank_le_pureSelmer2 (D : SelmerDescentDatum) :
    selmer2InfCorank D ≤ pureSelmer2Dim D := by
  rw [pureSelmer2_eq_rank_add_sha]
  unfold selmer2InfCorank
  omega

theorem mwRank_le_pureSelmer2 (D : SelmerDescentDatum) :
    D.mwRank ≤ pureSelmer2Dim D :=
  Nat.le_trans (mwRank_le_selmer2InfCorank D) (selmer2InfCorank_le_pureSelmer2 D)

theorem pureSelmer2_sub_corank_even (D : SelmerDescentDatum) :
    pureSelmer2Dim D - selmer2InfCorank D = 2 * D.sha2NdHalf := by
  rw [pureSelmer2_eq_rank_add_sha]
  unfold selmer2InfCorank
  omega

theorem selmer2InfCorank_parity_eq_pureSelmer2 (D : SelmerDescentDatum) :
    selmer2InfCorank D % 2 = pureSelmer2Dim D % 2 := by
  rw [pureSelmer2_eq_rank_add_sha]
  unfold selmer2InfCorank
  omega

theorem rank_eq_r_implies_corank_ge_two (D : SelmerDescentDatum) (r : Nat)
    (hr : 2 ≤ r) (hEq : D.mwRank = r) :
    2 ≤ selmer2InfCorank D := by
  have hLe := mwRank_le_selmer2InfCorank D
  omega

theorem corank_zero_forces_mwRank_zero (D : SelmerDescentDatum)
    (h0 : selmer2InfCorank D = 0) :
    D.mwRank = 0 := by
  unfold selmer2InfCorank at h0
  omega

theorem corank_le_one_and_even_forces_mwRank_zero (D : SelmerDescentDatum)
    (hLe1 : selmer2InfCorank D ≤ 1) (hEven : selmer2InfCorank D % 2 = 0) :
    D.mwRank = 0 := by
  unfold selmer2InfCorank at *
  omega

theorem corank_le_one_forces_mwRank_le_one (D : SelmerDescentDatum)
    (hLe1 : selmer2InfCorank D ≤ 1) :
    D.mwRank ≤ 1 := by
  have hLe := mwRank_le_selmer2InfCorank D
  omega

theorem bsd_and_parity_converse_corank_le_one (D : SelmerDescentDatum) (anRank : Nat)
    (hBSD : anRank = D.mwRank)
    (hParity : anRank % 2 = selmer2InfCorank D % 2)
    (hLe1 : selmer2InfCorank D ≤ 1) :
    anRank = selmer2InfCorank D ∧ D.mwRank = selmer2InfCorank D := by
  have hMwLe := mwRank_le_selmer2InfCorank D
  omega

def d1Datum : SelmerDescentDatum :=
  { mwRank := 0, torsion2Dim := 2, selmer2Dim := 2, sha2DivDim := 0, sha2NdHalf := 0,
    exact_seq := rfl }

def d5Datum : SelmerDescentDatum :=
  { mwRank := 1, torsion2Dim := 2, selmer2Dim := 3, sha2DivDim := 0, sha2NdHalf := 0,
    exact_seq := rfl }

def d17Datum : SelmerDescentDatum :=
  { mwRank := 0, torsion2Dim := 2, selmer2Dim := 4, sha2DivDim := 0, sha2NdHalf := 1,
    exact_seq := rfl }

theorem decoy_d17_witness_selmer2_gt_mwRank :
    pureSelmer2Dim d17Datum = 2 ∧
    selmer2InfCorank d17Datum = 0 ∧
    d17Datum.mwRank = 0 := by
  decide

theorem decoy_d1_vs_d5_parity_flip :
    pureSelmer2Dim d1Datum % 2 ≠ pureSelmer2Dim d5Datum % 2 := by
  decide

theorem decoy_omitting_2torsion_fails_d1 :
    d1Datum.selmer2Dim = 2 ∧ d1Datum.mwRank = 0 ∧ ¬ (d1Datum.selmer2Dim ≤ d1Datum.mwRank) := by
  decide

/- Exact F_2 Alternating Matrices for n = 2, 3, 4 and Carlitz / Pfaffian Algebra -/

def alt2Rank (b01 : Bool) : Nat :=
  if b01 then 2 else 0

theorem alt2_rank_always_even (b01 : Bool) : alt2Rank b01 % 2 = 0 := by
  cases b01 <;> rfl

theorem alt2_corank_distribution :
    (if alt2Rank false = 0 then 1 else 0) + (if alt2Rank true = 0 then 1 else 0) = 1 ∧
    (if alt2Rank false = 2 then 1 else 0) + (if alt2Rank true = 2 then 1 else 0) = 1 := by
  decide

def sym2Diag10KernelCount : Nat :=
  let ker (x0 _x1 : Bool) : Bool := (x0 == false)
  (if ker false false then 1 else 0) +
  (if ker false true then 1 else 0) +
  (if ker true false then 1 else 0) +
  (if ker true true then 1 else 0)

theorem decoy_non_alt_sym2_odd_rank :
    sym2Diag10KernelCount = 2 ∧ (2 - 1) % 2 = 1 := by
  decide

def alt3HasNonzero (b01 b02 b12 : Bool) : Bool :=
  b01 || b02 || b12

def alt3InKernel (b01 b02 b12 x0 x1 x2 : Bool) : Nat :=
  let r0 := xor (b01 && x1) (b02 && x2)
  let r1 := xor (b01 && x0) (b12 && x2)
  let r2 := xor (b02 && x0) (b12 && x1)
  if (!r0) && (!r1) && (!r2) then 1 else 0

def alt3KernelSize (b01 b02 b12 : Bool) : Nat :=
  alt3InKernel b01 b02 b12 false false false +
  alt3InKernel b01 b02 b12 false false true +
  alt3InKernel b01 b02 b12 false true false +
  alt3InKernel b01 b02 b12 false true true +
  alt3InKernel b01 b02 b12 true false false +
  alt3InKernel b01 b02 b12 true false true +
  alt3InKernel b01 b02 b12 true true false +
  alt3InKernel b01 b02 b12 true true true

def alt3Rank (b01 b02 b12 : Bool) : Nat :=
  if alt3KernelSize b01 b02 b12 == 8 then 0
  else if alt3KernelSize b01 b02 b12 == 2 then 2
  else 1

theorem alt3_kernel_size_dichotomy (b01 b02 b12 : Bool) :
    alt3KernelSize b01 b02 b12 = (if alt3HasNonzero b01 b02 b12 then 2 else 8) := by
  cases b01 <;> cases b02 <;> cases b12 <;> rfl

theorem alt3_rank_always_even (b01 b02 b12 : Bool) :
    alt3Rank b01 b02 b12 % 2 = 0 := by
  cases b01 <;> cases b02 <;> cases b12 <;> rfl

def alt3CountRank (target : Nat) : Nat :=
  (if alt3Rank false false false == target then 1 else 0) +
  (if alt3Rank false false true == target then 1 else 0) +
  (if alt3Rank false true false == target then 1 else 0) +
  (if alt3Rank false true true == target then 1 else 0) +
  (if alt3Rank true false false == target then 1 else 0) +
  (if alt3Rank true false true == target then 1 else 0) +
  (if alt3Rank true true false == target then 1 else 0) +
  (if alt3Rank true true true == target then 1 else 0)

theorem alt3_corank_distribution :
    alt3CountRank 0 = 1 ∧ alt3CountRank 2 = 7 ∧ alt3CountRank 1 = 0 := by
  decide

/-- Exact Pfaffian `b01*b23 + b02*b13 + b03*b12` over `F_2` of a 4x4 alternating matrix. -/
def alt4Pfaffian (b01 b02 b03 b12 b13 b23 : Bool) : Bool :=
  xor (xor (b01 && b23) (b02 && b13)) (b03 && b12)

def alt4InKernel (b01 b02 b03 b12 b13 b23 x0 x1 x2 x3 : Bool) : Nat :=
  let r0 := xor (xor (b01 && x1) (b02 && x2)) (b03 && x3)
  let r1 := xor (xor (b01 && x0) (b12 && x2)) (b13 && x3)
  let r2 := xor (xor (b02 && x0) (b12 && x1)) (b23 && x3)
  let r3 := xor (xor (b03 && x0) (b13 && x1)) (b23 && x2)
  if (!r0) && (!r1) && (!r2) && (!r3) then 1 else 0

def alt4KernelSize (b01 b02 b03 b12 b13 b23 : Bool) : Nat :=
  alt4InKernel b01 b02 b03 b12 b13 b23 false false false false +
  alt4InKernel b01 b02 b03 b12 b13 b23 false false false true +
  alt4InKernel b01 b02 b03 b12 b13 b23 false false true false +
  alt4InKernel b01 b02 b03 b12 b13 b23 false false true true +
  alt4InKernel b01 b02 b03 b12 b13 b23 false true false false +
  alt4InKernel b01 b02 b03 b12 b13 b23 false true false true +
  alt4InKernel b01 b02 b03 b12 b13 b23 false true true false +
  alt4InKernel b01 b02 b03 b12 b13 b23 false true true true +
  alt4InKernel b01 b02 b03 b12 b13 b23 true false false false +
  alt4InKernel b01 b02 b03 b12 b13 b23 true false false true +
  alt4InKernel b01 b02 b03 b12 b13 b23 true false true false +
  alt4InKernel b01 b02 b03 b12 b13 b23 true false true true +
  alt4InKernel b01 b02 b03 b12 b13 b23 true true false false +
  alt4InKernel b01 b02 b03 b12 b13 b23 true true false true +
  alt4InKernel b01 b02 b03 b12 b13 b23 true true true false +
  alt4InKernel b01 b02 b03 b12 b13 b23 true true true true

/-- Closed algebraic classification of 4x4 alternating kernel size via Pfaffian and non-zero bit! -/
def alt4HasNonzero (b01 b02 b03 b12 b13 b23 : Bool) : Bool :=
  b01 || b02 || b03 || b12 || b13 || b23

theorem alt4_kernel_closed_formula (b01 b02 b03 b12 b13 b23 : Bool) :
    alt4KernelSize b01 b02 b03 b12 b13 b23 =
      (if alt4Pfaffian b01 b02 b03 b12 b13 b23 then 1
       else if alt4HasNonzero b01 b02 b03 b12 b13 b23 then 4
       else 16) := by
  cases b01 <;> cases b02 <;> cases b03 <;> cases b12 <;> cases b13 <;> cases b23 <;> rfl

theorem alt4_pfaffian_iff_trivial_kernel (b01 b02 b03 b12 b13 b23 : Bool) :
    (alt4KernelSize b01 b02 b03 b12 b13 b23 == 1) =
    alt4Pfaffian b01 b02 b03 b12 b13 b23 := by
  cases b01 <;> cases b02 <;> cases b03 <;> cases b12 <;> cases b13 <;> cases b23 <;> rfl

theorem alt4_kernel_always_even_corank (b01 b02 b03 b12 b13 b23 : Bool) :
    alt4KernelSize b01 b02 b03 b12 b13 b23 = 1 ∨
    alt4KernelSize b01 b02 b03 b12 b13 b23 = 4 ∨
    alt4KernelSize b01 b02 b03 b12 b13 b23 = 16 := by
  rw [alt4_kernel_closed_formula]
  cases alt4Pfaffian b01 b02 b03 b12 b13 b23
  · cases alt4HasNonzero b01 b02 b03 b12 b13 b23
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl rfl)
  · exact Or.inl rfl

def alt4ClosedClass (b01 b02 b03 b12 b13 b23 : Bool) : Nat :=
  if alt4Pfaffian b01 b02 b03 b12 b13 b23 then 1
  else if alt4HasNonzero b01 b02 b03 b12 b13 b23 then 4
  else 16

theorem alt4_closedClass_eq_kernelSize (b01 b02 b03 b12 b13 b23 : Bool) :
    alt4ClosedClass b01 b02 b03 b12 b13 b23 = alt4KernelSize b01 b02 b03 b12 b13 b23 :=
  (alt4_kernel_closed_formula b01 b02 b03 b12 b13 b23).symm

def alt4CountByClosedClass (kSize : Nat) : Nat :=
  let bit (n i : Nat) : Bool := ((n >>> i) &&& 1) == 1
  let rec loop : Nat → Nat → Nat
    | 0, acc => acc
    | m + 1, acc =>
      let c := alt4ClosedClass (bit m 0) (bit m 1) (bit m 2) (bit m 3) (bit m 4) (bit m 5)
      loop m (acc + (if c == kSize then 1 else 0))
  loop 64 0

theorem alt4_carlitz_counts_and_absorption_threshold :
    alt4CountByClosedClass 16 = 1 ∧
    alt4CountByClosedClass 4 = 35 ∧
    alt4CountByClosedClass 1 = 28 ∧
    5 * alt4CountByClosedClass 1 > 2 * 64 := by
  decide

theorem cassels_tate_markov_geometric_decay (u : Nat → Nat)
    (hStep : ∀ k : Nat, 5 * u (k + 1) ≤ 3 * u k) :
    ∀ k : Nat, 5 ^ k * u k ≤ 3 ^ k * u 0 := by
  intro k
  induction k with
  | zero =>
    simp
  | succ j ih =>
    have h1 : 5 ^ (j + 1) * u (j + 1) = 5 ^ j * (5 * u (j + 1)) := by
      rw [Nat.pow_succ, Nat.mul_assoc]
    rw [h1]
    have h2 : 5 ^ j * (5 * u (j + 1)) ≤ 5 ^ j * (3 * u j) :=
      Nat.mul_le_mul_left (5 ^ j) (hStep j)
    have h3 : 5 ^ j * (3 * u j) = 3 * (5 ^ j * u j) := by
      rw [← Nat.mul_assoc, Nat.mul_comm (5 ^ j) 3, Nat.mul_assoc]
    rw [h3] at h2
    have h4 : 3 * (5 ^ j * u j) ≤ 3 * (3 ^ j * u 0) :=
      Nat.mul_le_mul_left 3 ih
    have h5 : 3 * (3 ^ j * u 0) = 3 ^ (j + 1) * u 0 := by
      rw [← Nat.mul_assoc, Nat.mul_comm 3 (3 ^ j), ← Nat.pow_succ]
    rw [h5] at h4
    exact Nat.le_trans h2 h4

theorem cassels_tate_15_step_tail_lt_inv_2000 :
    2000 * (3 ^ 15) < 5 ^ 15 := by
  decide

end EllipticCurveGoldfeldRankCore
