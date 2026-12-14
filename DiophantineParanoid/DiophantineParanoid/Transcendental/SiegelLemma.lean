import DiophantineParanoid.Core.WeilHeight
import DiophantineParanoid.Diophantine.DirichletKhinchin

/-!
# Sprint 6 (`DP-SPRINT6-SIEGEL-AUX`): Constructive Siegel's Lemma & Thue–Siegel–Baker Auxiliary Jets

Paranoid-grade, zero-`sorry` formalization of:
1. **Sharp Asymmetric Box-Pigeonhole Siegel's Lemma over `ℤ` (`siegel_lemma_product_box`)**:
   For any `M × N` integer matrix `A` and height bound `B : Nat`, if the asymmetric row-image
   box volume satisfies `∏_{i < M} (B * rowL1 A N i + 1) < (B + 1)^N`, there constructively exists
   an integer vector `x : Nat → Int` with:
   - `∃ j < N, x j ≠ 0` (non-triviality),
   - `∀ i < M, ∑_{j < N} A i j * x j = 0` (exact homogeneous kernel solution),
   - `∀ j < N, (x j).natAbs ≤ B` (sharp `ℓ^∞` bound `B`, without a spurious factor of `2`),
   - `∀ j < N, weilHeight ratPlaceSystem (x j : Rat) ≤ Nat.max 1 B` (Sprint 3 Weil height bound).
2. **Closed-Form Thue–Siegel Exponent Bound (`siegel_lemma_thue_exponent`)**:
   Whenever `M < N`, `1 ≤ B`, `∀ i < M, rowL1 A N i ≤ L`, and `L^M ≤ (B + 1)^(N - M)`, the sharp
   box inequality `∏_{i < M} (B * rowL1 A N i + 1) < (B + 1)^N` holds automatically, yielding a
   non-trivial integer kernel solution of Weil height `≤ B`.
3. **Thue–Siegel–Baker Auxiliary Hasse-Jet Polynomial Existence
   (`exists_auxiliary_hasse_jet_int_poly`)**:
   Given `r` integer nodes `nodes : Nat → Int`, multiplicity order `T`, and coefficient count
   `N > r * T`, there exists a non-zero integer polynomial of length `N` (formal degree `< N`)
   with bounded height whose binomial Hasse derivatives of order `k < T` vanish at every node.
4. **Paranoid Negative & Sharpness Controls**:
   - `control_siegel_bound_sharp_1x2`: `5 * x₀ - x₁ = 0` admits `(1, 5)` at height `5`, and admits
     zero non-trivial integer solutions in `[-4, 4]^2`.
   - `control_siegel_square_nonsingular_no_kernel`: `M = N = 2` identity system has no non-zero
     integer kernel vector at any height bound `B`.
-/

namespace DiophantineParanoid.Transcendental

open DiophantineParanoid.Core
open DiophantineParanoid.Diophantine

/-! ### 1. Finite Integer Sums, Natural Products & Asymmetric Row-`L¹` Decomposition -/

/-- Finite integer sum `∑_{j=0}^{n-1} f(j)`. -/
def intFinSum : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => intFinSum n f + f n

/-- Empty integer sum is `0`. -/
@[simp] theorem intFinSum_zero (f : Nat → Int) : intFinSum 0 f = 0 := rfl

/-- Successor step for `intFinSum`. -/
@[simp] theorem intFinSum_succ (n : Nat) (f : Nat → Int) :
    intFinSum (n + 1) f = intFinSum n f + f n := rfl

/-- Congruence of `intFinSum` on indices `< n`. -/
theorem intFinSum_congr (n : Nat) {f g : Nat → Int} (h : ∀ j, j < n → f j = g j) :
    intFinSum n f = intFinSum n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [intFinSum_succ]
    rw [ih (fun j hj => h j (Nat.lt_succ_of_lt hj)), h k (Nat.lt_succ_self k)]

/-- Linearity of `intFinSum` over subtraction: `∑ (f - g) = ∑ f - ∑ g`. -/
theorem intFinSum_sub (n : Nat) (f g : Nat → Int) :
    intFinSum n (fun j => f j - g j) = intFinSum n f - intFinSum n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [intFinSum_succ, ih]
    omega

/-- Finite natural-number sum `∑_{j=0}^{n-1} f(j)`. -/
def natFinSum : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => natFinSum n f + f n

/-- Empty `natFinSum` is `0`. -/
@[simp] theorem natFinSum_zero (f : Nat → Nat) : natFinSum 0 f = 0 := rfl

/-- Successor step for `natFinSum`. -/
@[simp] theorem natFinSum_succ (n : Nat) (f : Nat → Nat) :
    natFinSum (n + 1) f = natFinSum n f + f n := rfl

/-- Finite natural-number product `∏_{i=0}^{m-1} f(i)`. -/
def natFinProd : Nat → (Nat → Nat) → Nat
  | 0, _ => 1
  | m + 1, f => natFinProd m f * f m

/-- Empty `natFinProd` is `1`. -/
@[simp] theorem natFinProd_zero (f : Nat → Nat) : natFinProd 0 f = 1 := rfl

/-- Successor step for `natFinProd`. -/
@[simp] theorem natFinProd_succ (m : Nat) (f : Nat → Nat) :
    natFinProd (m + 1) f = natFinProd m f * f m := rfl

/-- Strict positivity of `natFinProd` when every factor is positive. -/
theorem natFinProd_pos (m : Nat) {f : Nat → Nat} (hf : ∀ i, i < m → 0 < f i) :
    0 < natFinProd m f := by
  induction m with
  | zero => exact Nat.zero_lt_one
  | succ k ih =>
    simp only [natFinProd_succ]
    exact Nat.mul_pos (ih (fun i hi => hf i (Nat.lt_succ_of_lt hi))) (hf k (Nat.lt_succ_self k))

/-- Pointwise monotonicity of `natFinProd`. -/
theorem natFinProd_mono (m : Nat) {f g : Nat → Nat} (h : ∀ i, i < m → f i ≤ g i) :
    natFinProd m f ≤ natFinProd m g := by
  induction m with
  | zero => exact Nat.le_refl 1
  | succ k ih =>
    simp only [natFinProd_succ]
    exact Nat.mul_le_mul (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h k (Nat.lt_succ_self k))

/-- Constant `natFinProd` equals `c ^ m`. -/
theorem natFinProd_const (m c : Nat) : natFinProd m (fun _ => c) = c ^ m := by
  induction m with
  | zero => rfl
  | succ k ih =>
    simp only [natFinProd_succ]
    rw [ih, Nat.pow_succ]

/-- Positive part `max(a, 0)` as a `Nat`. -/
def intPosPart : Int → Nat
  | Int.ofNat m => m
  | Int.negSucc _ => 0

/-- Negative part `max(-a, 0)` as a `Nat`. -/
def intNegPart : Int → Nat
  | Int.ofNat _ => 0
  | Int.negSucc m => m + 1

/-- Pointwise decomposition `intPosPart a + intNegPart a = a.natAbs`. -/
theorem intPosPart_add_intNegPart (a : Int) :
    intPosPart a + intNegPart a = a.natAbs := by
  cases a with
  | ofNat _ => rfl
  | negSucc m => exact Nat.zero_add (m + 1)

/-- Asymmetric interval bound for `a * (u : Int)` when `u ≤ B`. -/
theorem mul_nonneg_box_bounds (a : Int) {u B : Nat} (hu : u ≤ B) :
    -(((B * intNegPart a : Nat) : Int)) ≤ a * (u : Int) ∧
    a * (u : Int) ≤ ((B * intPosPart a : Nat) : Int) := by
  cases a with
  | ofNat m =>
    simp only [intNegPart, intPosPart, Nat.mul_zero]
    have hmul : m * u ≤ B * m := by
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul_right m hu
    have hprod : (Int.ofNat m) * (u : Int) = ((m * u : Nat) : Int) := rfl
    rw [hprod]
    exact ⟨Int.natCast_nonneg (m * u), Int.ofNat_le.mpr hmul⟩
  | negSucc m =>
    simp only [intNegPart, intPosPart, Nat.mul_zero]
    have hmul : (m + 1) * u ≤ B * (m + 1) := by
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul_right (m + 1) hu
    have hprod : (Int.negSucc m) * (u : Int) = -((((m + 1) * u : Nat) : Int)) := by
      change -(((m + 1 : Nat) : Int)) * (u : Int) = -((((m + 1) * u : Nat) : Int))
      simp [Int.natCast_mul, Int.neg_mul]
    rw [hprod]
    have hle : (((m + 1) * u : Nat) : Int) ≤ ((B * (m + 1) : Nat) : Int) :=
      Int.ofNat_le.mpr hmul
    have hnn : (0 : Int) ≤ (((m + 1) * u : Nat) : Int) := Int.natCast_nonneg _
    omega

/-- Sum of positive entries in row `i` across columns `0 .. N - 1`. -/
def rowPosSum (A : Nat → Nat → Int) (N i : Nat) : Nat :=
  natFinSum N (fun j => intPosPart (A i j))

/-- Sum of negative entry magnitudes in row `i` across columns `0 .. N - 1`. -/
def rowNegSum (A : Nat → Nat → Int) (N i : Nat) : Nat :=
  natFinSum N (fun j => intNegPart (A i j))

/-- Exact `ℓ¹` norm `∑_{j < N} |A_{i,j}|` of row `i`. -/
def rowL1 (A : Nat → Nat → Int) (N i : Nat) : Nat :=
  natFinSum N (fun j => (A i j).natAbs)

/-- Exact identity `rowPosSum + rowNegSum = rowL1`. -/
theorem rowPosSum_add_rowNegSum (A : Nat → Nat → Int) (N i : Nat) :
    rowPosSum A N i + rowNegSum A N i = rowL1 A N i := by
  unfold rowPosSum rowNegSum rowL1
  induction N with
  | zero => rfl
  | succ k ih =>
    simp only [natFinSum_succ]
    have hpt := intPosPart_add_intNegPart (A i k)
    omega

/-- Sharp asymmetric box enclosure for a row dot product on `{0, ..., B}^N`. -/
theorem row_dot_asymmetric_bounds (A : Nat → Nat → Int) (N B i : Nat)
    {u : Nat → Nat} (hu : ∀ j, j < N → u j ≤ B) :
    -(((B * rowNegSum A N i : Nat) : Int)) ≤ intFinSum N (fun j => A i j * (u j : Int)) ∧
    intFinSum N (fun j => A i j * (u j : Int)) ≤ ((B * rowPosSum A N i : Nat) : Int) := by
  unfold rowNegSum rowPosSum
  induction N with
  | zero =>
    simp only [natFinSum_zero, intFinSum_zero, Nat.mul_zero]
    omega
  | succ k ih =>
    rcases ih (fun j hj => hu j (Nat.lt_succ_of_lt hj)) with ⟨hlo, hhi⟩
    rcases mul_nonneg_box_bounds (A i k) (hu k (Nat.lt_succ_self k)) with ⟨ht_lo, ht_hi⟩
    simp only [natFinSum_succ, intFinSum_succ]
    have hmul_neg : B * (natFinSum k (fun j => intNegPart (A i j)) + intNegPart (A i k)) =
        B * natFinSum k (fun j => intNegPart (A i j)) + B * intNegPart (A i k) :=
      Nat.mul_add B _ _
    have hmul_pos : B * (natFinSum k (fun j => intPosPart (A i j)) + intPosPart (A i k)) =
        B * natFinSum k (fun j => intPosPart (A i j)) + B * intPosPart (A i k) :=
      Nat.mul_add B _ _
    rw [hmul_neg, hmul_pos, Int.natCast_add, Int.natCast_add]
    omega

/-! ### 2. Base-`(B + 1)` Domain Decoding & Mixed-Radix Codomain Encoding -/

/-- `j`-th base-`(B + 1)` digit of `code : Nat`, yielding a vector in `{0, ..., B}^N`. -/
def decodeBoxVec (B code j : Nat) : Nat :=
  (code / ((B + 1) ^ j)) % (B + 1)

/-- Every decoded coordinate lies in `{0, ..., B}`. -/
theorem decodeBoxVec_le (B code j : Nat) : decodeBoxVec B code j ≤ B := by
  unfold decodeBoxVec
  have hlt : (code / ((B + 1) ^ j)) % (B + 1) < B + 1 :=
    Nat.mod_lt _ (Nat.succ_pos B)
  omega

/-- Injectivity of `decodeBoxVec` on codes `< (B + 1)^N`. -/
theorem decodeBoxVec_inj (B : Nat) :
    ∀ (N c₁ c₂ : Nat),
      c₁ < (B + 1) ^ N →
      c₂ < (B + 1) ^ N →
      (∀ j, j < N → decodeBoxVec B c₁ j = decodeBoxVec B c₂ j) →
      c₁ = c₂
  | 0, c₁, c₂, hc₁, hc₂, _ => by
    have hpow : (B + 1) ^ 0 = 1 := rfl
    rw [hpow] at hc₁ hc₂
    omega
  | k + 1, c₁, c₂, hc₁, hc₂, hdig => by
    have h0 : decodeBoxVec B c₁ 0 = decodeBoxVec B c₂ 0 := hdig 0 (Nat.succ_pos k)
    unfold decodeBoxVec at h0
    simp only [Nat.pow_zero, Nat.div_one] at h0
    have hpow_succ : (B + 1) ^ (k + 1) = (B + 1) ^ k * (B + 1) := Nat.pow_succ (B + 1) k
    have hq₁ : c₁ / (B + 1) < (B + 1) ^ k := by
      apply Nat.div_lt_of_lt_mul
      rw [Nat.mul_comm, ← hpow_succ]
      exact hc₁
    have hq₂ : c₂ / (B + 1) < (B + 1) ^ k := by
      apply Nat.div_lt_of_lt_mul
      rw [Nat.mul_comm, ← hpow_succ]
      exact hc₂
    have htail : ∀ j, j < k → decodeBoxVec B (c₁ / (B + 1)) j = decodeBoxVec B (c₂ / (B + 1)) j := by
      intro j hj
      have hj1 : decodeBoxVec B c₁ (j + 1) = decodeBoxVec B c₂ (j + 1) :=
        hdig (j + 1) (Nat.succ_lt_succ hj)
      unfold decodeBoxVec at hj1 ⊢
      have hp : (B + 1) ^ (j + 1) = (B + 1) * (B + 1) ^ j := by
        rw [Nat.pow_succ, Nat.mul_comm]
      rw [hp, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at hj1
      exact hj1
    have hq_eq : c₁ / (B + 1) = c₂ / (B + 1) := decodeBoxVec_inj B k _ _ hq₁ hq₂ htail
    have hd₁ : (B + 1) * (c₁ / (B + 1)) + c₁ % (B + 1) = c₁ := Nat.div_add_mod c₁ (B + 1)
    have hd₂ : (B + 1) * (c₂ / (B + 1)) + c₂ % (B + 1) = c₂ := Nat.div_add_mod c₂ (B + 1)
    rw [hq_eq, h0] at hd₁
    rw [← hd₁, hd₂]

/-- Mixed-radix encoding of an `M`-tuple `f : Nat → Nat` with radices `rad : Nat → Nat`. -/
def encodeMixedRadix : Nat → (Nat → Nat) → (Nat → Nat) → Nat
  | 0, _, _ => 0
  | m + 1, rad, f => f m + rad m * encodeMixedRadix m rad f

/-- Mixed-radix code is strictly bounded by `natFinProd M rad`. -/
theorem encodeMixedRadix_lt :
    ∀ (M : Nat) (rad f : Nat → Nat),
      (∀ i, i < M → f i < rad i) →
      encodeMixedRadix M rad f < natFinProd M rad
  | 0, _, _, _ => Nat.zero_lt_one
  | k + 1, rad, f, hf => by
    unfold encodeMixedRadix
    simp only [natFinProd_succ]
    have hfk : f k < rad k := hf k (Nat.lt_succ_self k)
    have hrec : encodeMixedRadix k rad f < natFinProd k rad :=
      encodeMixedRadix_lt k rad f (fun i hi => hf i (Nat.lt_succ_of_lt hi))
    have hle : encodeMixedRadix k rad f + 1 ≤ natFinProd k rad := hrec
    have hmul : rad k * (encodeMixedRadix k rad f + 1) ≤ rad k * natFinProd k rad :=
      Nat.mul_le_mul_left (rad k) hle
    have hrw : rad k * natFinProd k rad = natFinProd k rad * rad k := Nat.mul_comm _ _
    rw [Nat.mul_add, Nat.mul_one, hrw] at hmul
    omega

/-- Injectivity of `encodeMixedRadix` on bounded digits `f i < rad i` and `g i < rad i`. -/
theorem encodeMixedRadix_inj :
    ∀ (M : Nat) (rad f g : Nat → Nat),
      (∀ i, i < M → f i < rad i) →
      (∀ i, i < M → g i < rad i) →
      encodeMixedRadix M rad f = encodeMixedRadix M rad g →
      ∀ i, i < M → f i = g i
  | 0, _, _, _, _, _, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | k + 1, rad, f, g, hf, hg, heq, i, hi => by
    unfold encodeMixedRadix at heq
    have hfk : f k < rad k := hf k (Nat.lt_succ_self k)
    have hgk : g k < rad k := hg k (Nat.lt_succ_self k)
    have hrad_pos : 0 < rad k := by omega
    have hmod_f : (f k + rad k * encodeMixedRadix k rad f) % rad k = f k := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hfk]
    have hmod_g : (g k + rad k * encodeMixedRadix k rad g) % rad k = g k := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hgk]
    have hfk_eq : f k = g k := by
      rw [← hmod_f, heq, hmod_g]
    have htail_mul : rad k * encodeMixedRadix k rad f = rad k * encodeMixedRadix k rad g := by
      omega
    have htail_eq : encodeMixedRadix k rad f = encodeMixedRadix k rad g :=
      Nat.eq_of_mul_eq_mul_left hrad_pos htail_mul
    by_cases hik : i = k
    · subst hik
      exact hfk_eq
    · have hilt : i < k := by omega
      exact encodeMixedRadix_inj k rad f g
        (fun j hj => hf j (Nat.lt_succ_of_lt hj))
        (fun j hj => hg j (Nat.lt_succ_of_lt hj))
        htail_eq i hilt

/-! ### 3. Sharp Constructive Siegel's Lemma & Thue–Siegel Exponent Corollary -/

/-- Shifted non-negative row output `y_i(u) + B * R_i^- ∈ {0, ..., B * rowL1 A N i}`. -/
def shiftedRowEval (A : Nat → Nat → Int) (N B code i : Nat) : Nat :=
  (intFinSum N (fun j => A i j * (decodeBoxVec B code j : Int)) +
    ((B * rowNegSum A N i : Nat) : Int)).toNat

/-- `shiftedRowEval` is strictly less than `B * rowL1 A N i + 1`. -/
theorem shiftedRowEval_lt (A : Nat → Nat → Int) (N B code i : Nat) :
    shiftedRowEval A N B code i < B * rowL1 A N i + 1 := by
  unfold shiftedRowEval
  rcases row_dot_asymmetric_bounds A N B i (fun j _ => decodeBoxVec_le B code j) with ⟨hlo, hhi⟩
  have hl1 : B * rowPosSum A N i + B * rowNegSum A N i = B * rowL1 A N i := by
    rw [← Nat.mul_add, rowPosSum_add_rowNegSum]
  omega

/-- Equal `shiftedRowEval` implies equal integer row dot products. -/
theorem eq_dot_of_shiftedRowEval_eq (A : Nat → Nat → Int) (N B c₁ c₂ i : Nat)
    (h : shiftedRowEval A N B c₁ i = shiftedRowEval A N B c₂ i) :
    intFinSum N (fun j => A i j * (decodeBoxVec B c₁ j : Int)) =
      intFinSum N (fun j => A i j * (decodeBoxVec B c₂ j : Int)) := by
  unfold shiftedRowEval at h
  rcases row_dot_asymmetric_bounds A N B i (fun j _ => decodeBoxVec_le B c₁ j) with ⟨hlo₁, _⟩
  rcases row_dot_asymmetric_bounds A N B i (fun j _ => decodeBoxVec_le B c₂ j) with ⟨hlo₂, _⟩
  omega

/-- **Constructive Asymmetric-Box Siegel's Lemma over `ℤ`**:
Whenever `∏_{i < M} (B * rowL1 A N i + 1) < (B + 1)^N`, there exists an integer vector
`x : Nat → Int` that is non-zero on `{0, ..., N - 1}`, lies in `ker(A)`, satisfies `|x_j| ≤ B`,
and satisfies Sprint 3's Weil height bound `weilHeight ratPlaceSystem (x_j : Rat) ≤ max(1, B)`. -/
theorem siegel_lemma_product_box (A : Nat → Nat → Int) (M N B : Nat)
    (hvol : natFinProd M (fun i => B * rowL1 A N i + 1) < (B + 1) ^ N) :
    ∃ x : Nat → Int,
      (∃ j, j < N ∧ x j ≠ 0) ∧
      (∀ i, i < M → intFinSum N (fun j => A i j * x j) = 0) ∧
      (∀ j, j < N → (x j).natAbs ≤ B) ∧
      (∀ j, j < N → weilHeight ratPlaceSystem (x j : Rat) ≤ ((Nat.max 1 B : Nat) : Rat)) := by
  have hI_pos : 0 < natFinProd M (fun i => B * rowL1 A N i + 1) :=
    natFinProd_pos M (fun _ _ => Nat.succ_pos _)
  have hD_ge2 : 2 ≤ (B + 1) ^ N := by omega
  let bucket : Nat → Nat :=
    fun code => encodeMixedRadix M (fun i => B * rowL1 A N i + 1) (shiftedRowEval A N B code)
  have hbucket_lt : ∀ code, code ≤ (B + 1) ^ N - 1 → bucket code < (B + 1) ^ N - 1 := by
    intro code _
    have hlt : bucket code < natFinProd M (fun i => B * rowL1 A N i + 1) :=
      encodeMixedRadix_lt M (fun i => B * rowL1 A N i + 1) (shiftedRowEval A N B code)
        (fun i _ => shiftedRowEval_lt A N B code i)
    omega
  rcases pigeonhole_nat ((B + 1) ^ N - 1) bucket hbucket_lt with ⟨c₁, c₂, hc_lt, hc₂_le, hbeq⟩
  have hc₁_lt_D : c₁ < (B + 1) ^ N := by omega
  have hc₂_lt_D : c₂ < (B + 1) ^ N := by omega
  let x : Nat → Int := fun j =>
    if j < N then (decodeBoxVec B c₂ j : Int) - (decodeBoxVec B c₁ j : Int) else 0
  refine ⟨x, ?_, ?_, ?_, ?_⟩
  · apply Classical.byContradiction
    intro hall
    have hdig : ∀ j, j < N → decodeBoxVec B c₁ j = decodeBoxVec B c₂ j := by
      intro j hj
      apply Classical.byContradiction
      intro hne
      apply hall
      refine ⟨j, hj, ?_⟩
      unfold x
      simp only [hj, ↓reduceIte]
      omega
    have heq : c₁ = c₂ := decodeBoxVec_inj B N c₁ c₂ hc₁_lt_D hc₂_lt_D hdig
    omega
  · intro i hi
    have hshift_eq : shiftedRowEval A N B c₁ i = shiftedRowEval A N B c₂ i :=
      encodeMixedRadix_inj M (fun r => B * rowL1 A N r + 1)
        (shiftedRowEval A N B c₁) (shiftedRowEval A N B c₂)
        (fun r _ => shiftedRowEval_lt A N B c₁ r)
        (fun r _ => shiftedRowEval_lt A N B c₂ r)
        hbeq i hi
    have hdot_eq := eq_dot_of_shiftedRowEval_eq A N B c₁ c₂ i hshift_eq
    have hcongr : intFinSum N (fun j => A i j * x j) =
        intFinSum N (fun j =>
          A i j * (decodeBoxVec B c₂ j : Int) - A i j * (decodeBoxVec B c₁ j : Int)) := by
      refine intFinSum_congr N ?_
      intro j hj
      unfold x
      simp only [hj, ↓reduceIte, Int.mul_sub]
    rw [hcongr, intFinSum_sub, hdot_eq, Int.sub_self]
  · intro j hj
    unfold x
    simp only [hj, ↓reduceIte]
    have h1 := decodeBoxVec_le B c₁ j
    have h2 := decodeBoxVec_le B c₂ j
    omega
  · intro j hj
    rw [rat_weilHeight_eq_max (x j : Rat)]
    have hnum : ((x j : Rat).num) = x j := rfl
    have hden : ((x j : Rat).den) = 1 := rfl
    rw [hnum, hden]
    apply Rat.natCast_le_natCast.mpr
    have habs : (x j).natAbs ≤ B := by
      unfold x
      simp only [hj, ↓reduceIte]
      have h1 := decodeBoxVec_le B c₁ j
      have h2 := decodeBoxVec_le B c₂ j
      omega
    have hdef1 : Nat.max (x j).natAbs 1 = if (x j).natAbs ≤ 1 then 1 else (x j).natAbs := rfl
    have hdef2 : Nat.max 1 B = if 1 ≤ B then B else 1 := rfl
    rw [hdef1, hdef2]
    split <;> split <;> omega

/-- Strict power inequality `a < b → a ^ m < b ^ m` for `1 ≤ m`. -/
theorem nat_pow_lt_pow_of_lt {a b m : Nat} (hlt : a < b) (hm : 1 ≤ m) :
    a ^ m < b ^ m := by
  cases m with
  | zero => omega
  | succ k =>
    induction k with
    | zero =>
      rw [Nat.pow_one, Nat.pow_one]
      exact hlt
    | succ r ih =>
      have hprev : a ^ (r + 1) < b ^ (r + 1) := ih (by omega)
      have hb_pos : 0 < b := by omega
      rw [Nat.pow_succ a (r + 1), Nat.pow_succ b (r + 1)]
      have h1 : a ^ (r + 1) * a ≤ a ^ (r + 1) * b := Nat.mul_le_mul_left _ (by omega)
      have h2 : a ^ (r + 1) * b < b ^ (r + 1) * b :=
        (Nat.mul_lt_mul_right hb_pos).mpr hprev
      omega

/-- Strict exponent monotonicity `1 < b → m < n → b ^ m < b ^ n`. -/
theorem nat_pow_lt_pow_right {b m n : Nat} (hb : 1 < b) (hmn : m < n) :
    b ^ m < b ^ n := by
  have hsplit : n = m + (n - m) := by omega
  rw [hsplit, Nat.pow_add]
  have hd_pos : 1 ≤ n - m := by omega
  have hpow_gt1 : 1 < b ^ (n - m) := by
    have h1 : 1 ^ (n - m) < b ^ (n - m) := nat_pow_lt_pow_of_lt hb hd_pos
    rw [Nat.one_pow] at h1
    exact h1
  have hbm_pos : 0 < b ^ m := Nat.pow_pos (by omega)
  have hmul : b ^ m * 1 < b ^ m * b ^ (n - m) :=
    (Nat.mul_lt_mul_left hbm_pos).mpr hpow_gt1
  rw [Nat.mul_one] at hmul
  exact hmul

/-- **Closed-Form Thue–Siegel Exponent Bound**:
For any `M < N`, `1 ≤ B`, and uniform row-`L¹` bound `∀ i < M, rowL1 A N i ≤ L` satisfying
`L ^ M ≤ (B + 1) ^ (N - M)`, there exists a non-trivial integer solution `x ∈ ker(A)` with
`|x_j| ≤ B` and `weilHeight ratPlaceSystem (x_j : Rat) ≤ B`. -/
theorem siegel_lemma_thue_exponent (A : Nat → Nat → Int) (M N L B : Nat)
    (hMN : M < N) (hB : 1 ≤ B)
    (hL : ∀ i, i < M → rowL1 A N i ≤ L)
    (hexp : L ^ M ≤ (B + 1) ^ (N - M)) :
    ∃ x : Nat → Int,
      (∃ j, j < N ∧ x j ≠ 0) ∧
      (∀ i, i < M → intFinSum N (fun j => A i j * x j) = 0) ∧
      (∀ j, j < N → (x j).natAbs ≤ B) ∧
      (∀ j, j < N → weilHeight ratPlaceSystem (x j : Rat) ≤ ((B : Nat) : Rat)) := by
  have hprod_le : natFinProd M (fun i => B * rowL1 A N i + 1) ≤ (B * L + 1) ^ M := by
    rw [← natFinProd_const M (B * L + 1)]
    refine natFinProd_mono M ?_
    intro i hi
    have hli := hL i hi
    have hm := Nat.mul_le_mul_left B hli
    omega
  have hpow_lt : (B * L + 1) ^ M < (B + 1) ^ N := by
    cases M with
    | zero =>
      have h1 : (B + 1) ^ 0 < (B + 1) ^ N := nat_pow_lt_pow_right (b := B + 1) (by omega) hMN
      rw [Nat.pow_zero]
      rw [Nat.pow_zero] at h1
      exact h1
    | succ m =>
      by_cases hL2 : L ≤ 1
      · have hbase_le : B * L + 1 ≤ B + 1 := by
          have hm : B * L ≤ B * 1 := Nat.mul_le_mul_left B hL2
          omega
        have hp1 : (B * L + 1) ^ (m + 1) ≤ (B + 1) ^ (m + 1) := by
          rw [← natFinProd_const (m + 1) (B * L + 1), ← natFinProd_const (m + 1) (B + 1)]
          exact natFinProd_mono (m + 1) (fun _ _ => hbase_le)
        have hp2 : (B + 1) ^ (m + 1) < (B + 1) ^ N :=
          nat_pow_lt_pow_right (by omega) hMN
        omega
      · have hbase_lt : B * L + 1 < L * (B + 1) := by
          have hrw : L * (B + 1) = B * L + L := by
            rw [Nat.mul_add, Nat.mul_comm L B, Nat.mul_one]
          rw [hrw]
          omega
        have hp1 : (B * L + 1) ^ (m + 1) < (L * (B + 1)) ^ (m + 1) :=
          nat_pow_lt_pow_of_lt hbase_lt (by omega)
        have hmul_pow : (L * (B + 1)) ^ (m + 1) = L ^ (m + 1) * (B + 1) ^ (m + 1) :=
          Nat.mul_pow L (B + 1) (m + 1)
        have hp2 : L ^ (m + 1) * (B + 1) ^ (m + 1) ≤ (B + 1) ^ N := by
          have hmul := Nat.mul_le_mul_right ((B + 1) ^ (m + 1)) hexp
          have hadd : (N - (m + 1)) + (m + 1) = N := by omega
          rw [← Nat.pow_add, hadd] at hmul
          exact hmul
        omega
  have hvol : natFinProd M (fun i => B * rowL1 A N i + 1) < (B + 1) ^ N :=
    Nat.lt_of_le_of_lt hprod_le hpow_lt
  rcases siegel_lemma_product_box A M N B hvol with ⟨x, hnz, hker, habs, hH⟩
  have hmax : Nat.max 1 B = B := by
    have hd : Nat.max 1 B = if 1 ≤ B then B else 1 := rfl
    rw [hd]
    simp [hB]
  rw [hmax] at hH
  exact ⟨x, hnz, hker, habs, hH⟩

/-! ### 4. Thue–Siegel–Baker Auxiliary Hasse-Jet Polynomial Construction -/

/-- Binomial coefficient `C(n, k)` computed recursively on `Nat`. -/
def binomNat : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binomNat n k + binomNat n (k + 1)

/-- `binomNat n k = 0` whenever `n < k`. -/
theorem binomNat_eq_zero_of_lt : ∀ {n k : Nat}, n < k → binomNat n k = 0
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, k + 1, h => by
    unfold binomNat
    have h1 : binomNat n k = 0 := binomNat_eq_zero_of_lt (by omega)
    have h2 : binomNat n (k + 1) = 0 := binomNat_eq_zero_of_lt (by omega)
    omega

/-- Integer Hasse-jet coefficient `C(j, k) * a^(j - k)` (`0` when `j < k`). -/
def hasseMonomialInt (a : Int) (j k : Nat) : Int :=
  if j < k then 0 else (binomNat j k : Int) * (a ^ (j - k))

/-- Auxiliary Hasse-jet matrix for `r` integer nodes and multiplicity `T ≥ 1`. -/
def auxJetMatrix (nodes : Nat → Int) (T : Nat) (row col : Nat) : Int :=
  hasseMonomialInt (nodes (row / T)) col (row % T)

/-- **Thue–Siegel–Baker Auxiliary Hasse-Jet Polynomial Existence**:
For `r` integer nodes `nodes`, multiplicity order `1 ≤ T`, and coefficient budget `N > r * T`,
there constructively exists an integer vector `c : Nat → Int` (`c_0, ..., c_{N-1}`) not all zero,
bounded in absolute value and Weil height by `B = Nat.max 1 (L ^ (r * T))` (where `L` bounds
all row `L¹` norms), such that every binomial Hasse derivative of order `k < T` vanishes at
every node `nodes s` (`s < r`). -/
theorem exists_auxiliary_hasse_jet_int_poly (nodes : Nat → Int) (r T N L : Nat)
    (hT : 1 ≤ T) (hMN : r * T < N)
    (hL : ∀ i, i < r * T → rowL1 (auxJetMatrix nodes T) N i ≤ L) :
    let B := Nat.max 1 (L ^ (r * T))
    ∃ c : Nat → Int,
      (∃ j, j < N ∧ c j ≠ 0) ∧
      (∀ s, s < r → ∀ k, k < T →
        intFinSum N (fun j => hasseMonomialInt (nodes s) j k * c j) = 0) ∧
      (∀ j, j < N → (c j).natAbs ≤ B) ∧
      (∀ j, j < N → weilHeight ratPlaceSystem (c j : Rat) ≤ ((B : Nat) : Rat)) := by
  intro B
  have hB1 : 1 ≤ B := by
    have hd : B = if 1 ≤ L ^ (r * T) then L ^ (r * T) else 1 := rfl
    rw [hd]
    split <;> omega
  have hLM_le_B : L ^ (r * T) ≤ B := by
    have hd : B = if 1 ≤ L ^ (r * T) then L ^ (r * T) else 1 := rfl
    rw [hd]
    split <;> omega
  have hexp : L ^ (r * T) ≤ (B + 1) ^ (N - r * T) := by
    have hpow_ge : B + 1 ≤ (B + 1) ^ (N - r * T) := by
      have hsplit : N - r * T = 1 + (N - r * T - 1) := by omega
      rw [hsplit, Nat.pow_add, Nat.pow_one]
      have hp : 1 ≤ (B + 1) ^ (N - r * T - 1) := Nat.pow_pos (by omega)
      have hm := Nat.mul_le_mul_left (B + 1) hp
      rw [Nat.mul_one] at hm
      exact hm
    omega
  rcases siegel_lemma_thue_exponent (auxJetMatrix nodes T) (r * T) N L B hMN hB1 hL hexp
    with ⟨c, hnz, hker, habs, hH⟩
  refine ⟨c, hnz, ?_, habs, hH⟩
  intro s hs k hk
  let row := k + T * s
  have hrow_lt : row < r * T := by
    have h1 : T * (s + 1) ≤ T * r := Nat.mul_le_mul_left T (by omega)
    have h2 : T * r = r * T := Nat.mul_comm T r
    have h3 : T * (s + 1) = T * s + T := Nat.mul_add_one T s
    omega
  have hdiv : row / T = s := by
    unfold row
    rw [Nat.add_mul_div_left k s hT, Nat.div_eq_zero_iff.mpr (Or.inr hk), Nat.zero_add]
  have hmod : row % T = k := by
    unfold row
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hk]
  have hrow_zero := hker row hrow_lt
  unfold auxJetMatrix at hrow_zero
  rw [hdiv, hmod] at hrow_zero
  exact hrow_zero

/-! ### 5. Paranoid Positive & Negative Sharpness Controls -/

/-- `1 × 2` test matrix `A = [5, -1]` representing `5 * x₀ - x₁ = 0`. -/
def sharpMatrix1x2 (i j : Nat) : Int :=
  if i == 0 then
    if j == 0 then 5 else if j == 1 then -1 else 0
  else 0

/-- **Sharpness / Negative Control 1 (`user:math-conjecture-audit` Witness)**:
For the `1 × 2` system `5 * x₀ - x₁ = 0`, `(1, 5)` is a valid non-trivial solution of height `5`,
while **no** non-trivial integer solution satisfies `|x₀| ≤ 4 ∧ |x₁| ≤ 4`. -/
theorem control_siegel_bound_sharp_1x2 :
    intFinSum 2 (fun j => sharpMatrix1x2 0 j * (if j == 0 then (1 : Int) else 5)) = 0 ∧
    ¬ (∃ x₀ x₁ : Int,
        (x₀ ≠ 0 ∨ x₁ ≠ 0) ∧
        5 * x₀ - x₁ = 0 ∧
        x₀.natAbs ≤ 4 ∧
        x₁.natAbs ≤ 4) := by
  refine ⟨rfl, ?_⟩
  rintro ⟨x₀, x₁, hnz, heq, hx₀, hx₁⟩
  omega

/-- **Negative Control 2 (Square Non-Singular `M = N = 2` Obstruction)**:
Dropping the hypothesis `M < N` falsifies Siegel's Lemma: on the `2 × 2` identity system
(`M = N = 2`), no non-zero integer kernel vector exists for **any** bound `B : Nat`. -/
theorem control_siegel_square_nonsingular_no_kernel (B : Nat) :
    ¬ (∃ x : Nat → Int,
        (∃ j, j < 2 ∧ x j ≠ 0) ∧
        (∀ i, i < 2 → intFinSum 2 (fun j => (if i == j then (1 : Int) else 0) * x j) = 0) ∧
        (∀ j, j < 2 → (x j).natAbs ≤ B)) := by
  rintro ⟨x, ⟨j, hj, hne⟩, hker, _⟩
  have h0 := hker 0 (by decide)
  have h1 := hker 1 (by decide)
  have he0 : intFinSum 2 (fun j => (if (0 : Nat) == j then (1 : Int) else 0) * x j) = x 0 := by
    simp only [intFinSum]
    change ((0 + 1 * x 0) + 0 * x 1) = x 0
    omega
  have he1 : intFinSum 2 (fun j => (if (1 : Nat) == j then (1 : Int) else 0) * x j) = x 1 := by
    simp only [intFinSum]
    change ((0 + 0 * x 0) + 1 * x 1) = x 1
    omega
  rw [he0] at h0
  rw [he1] at h1
  have hj_cases : j = 0 ∨ j = 1 := by omega
  cases hj_cases with
  | inl h => subst h; exact hne h0
  | inr h => subst h; exact hne h1

end DiophantineParanoid.Transcendental
