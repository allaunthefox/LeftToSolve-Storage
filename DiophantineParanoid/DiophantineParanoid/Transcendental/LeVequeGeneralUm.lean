import DiophantineParanoid.Transcendental.ExteriorCauchyBinet
import DiophantineParanoid.Transcendental.LeVequeU2

/-!
# Sprint 17 (`DP-SPRINT17-LEVEQUE-UM`): Eisenstein Criterion & LeVeque's Infinite Mahler `U_m` Hierarchy

Paranoid-grade, zero-`sorry`, zero-Mathlib Lean 4 formalization of William J. LeVeque's (1953)
theorem that **every** Mahler subclass `U_m` (`m ≥ 1`) is non-empty and pairwise disjoint:
1. **Square Determinant Multiplicativity & Cofactor Bounds (`intDet_mul`, `intDet_natAbs_le`)**:
   - Derived from Sprint 16's arbitrary-rank `cauchy_binet_bilinear` + `intDet_transpose`.
2. **Gauss's Mod-`p` Primitive Product Lemma & General Eisenstein Criterion**:
   - `gauss_mod_prime_first_nondiv`, `gauss_monic_int_factorization`, `eisenstein_irreducible_over_Q`.
   - `xmSubTwo_irreducible_over_Q`: `Y^m - 2` is irreducible over `ℚ` for all `m ≥ 1`.
3. **Euclidean Division & Bézout in `ℚ[Y]` `⟹` Norm-Adjugate Anisotropy in `ℚ[Y]/(Y^m - 2)`**:
   - `multModXmSubTwo_det_ne_zero`: `1 ≤ |det_m(M_Q)|` for every non-zero `Q ∈ ℤ[Y]` of degree `< m`.
   - `adjugate_mod_xmSubTwo_eval_id`: Exact integer-adjugate polynomial identity
     `det_m(M_Q) = Q(y) A_Q(y) - (y^m - 2) B_Q(y)` for all `y ∈ ℚ`, with explicit `O(H^(m-1))` bound.
4. **Constructive `m`-th Root `root2Cauchy m`, Horner Norm `umNormPoly` & Transcendence**:
   - `levequeUmCauchy m` (`2^(1/m) + ∑_{j=1}^∞ 2^{-j!}` for `m ≥ 2`, `liouvilleCauchy 2` for `m = 1`).
   - `levequeUm_transcendental`: `¬ IsAlgebraicCauchy (levequeUmCauchy m)` for all `m ≥ 1`.
5. **Sub-Degree Repulsion, Degree-`m` Super-Approximation, Infinite `U_m` Hierarchy & Negative Control**:
   - `mahler_Um_infinite_hierarchy`: `∀ m ≥ 1, ∃ ξ, IsMahlerUm ξ m ∧ IsMahlerU ξ`.
   - `mahler_Um_pairwise_disjoint`: `IsMahlerUm ξ m₁ → IsMahlerUm ξ m₂ → m₁ = m₂`.
   - `control_reducible_xm_sub_one_det_zero`: Reducible `Y^3 - 1` collapses sub-degree norm determinant to `0`.
-/

namespace DiophantineParanoid.Transcendental

open DiophantineParanoid.Core
open DiophantineParanoid.Cert

private theorem um_rat_ne_zero_of_pos {x : Rat} (hx : (0 : Rat) < x) : x ≠ 0 := by
  intro h
  rw [h] at hx
  exact absurd hx (by decide)

/-! ### 1. Square Determinant Multiplicativity (`intDet_mul`) & Cofactor Bounds -/

/-- `m × m` integer matrix product `(A B)_{i, j} = ∑_{k=0}^{m-1} A_{i, k} B_{k, j}`. -/
def intMatMul (m : Nat) (A B : Nat → Nat → Int) : Nat → Nat → Int :=
  fun i j => intFinSum m (fun k => A i k * B k j)

/-- Identity column-index tuple `[0, 1, ..., m - 1]`. -/
def idCols : Nat → List Nat
  | 0 => []
  | m + 1 => idCols m ++ [m]

/-- Length of `idCols m` is `m`. -/
theorem idCols_length : ∀ m : Nat, (idCols m).length = m
  | 0 => rfl
  | m + 1 => by
    simp [idCols, idCols_length m]

/-- `colIdxAt (idCols m) j = j` for all `j < m`. -/
theorem colIdxAt_idCols :
    ∀ (m j : Nat), j < m → colIdxAt (idCols m) j = j
  | 0, _, hj => by omega
  | m + 1, j, hj => by
    unfold idCols
    rw [colIdxAt_append_singleton, idCols_length m]
    by_cases hlt : j < m
    · simp [hlt, colIdxAt_idCols m j hlt]
    · have heq : j = m := by omega
      subst heq
      simp

/-- `strictSubsets M N = []` whenever `N < M`. -/
theorem strictSubsets_of_gt :
    ∀ (M N : Nat), N < M → strictSubsets M N = []
  | 0, _, h => by omega
  | _ + 1, 0, _ => rfl
  | m + 1, n + 1, h => by
    unfold strictSubsets
    rw [strictSubsets_of_gt (m + 1) n (by omega), strictSubsets_of_gt m n (by omega)]
    rfl

/-- `strictSubsets m m` is the singleton `[idCols m]`. -/
theorem strictSubsets_self :
    ∀ m : Nat, strictSubsets m m = [idCols m]
  | 0 => rfl
  | m + 1 => by
    unfold strictSubsets
    rw [strictSubsets_of_gt (m + 1) m (Nat.lt_succ_self m), strictSubsets_self m]
    rfl

/-- `compoundMinor m A (idCols m) = intDet m A`. -/
theorem compoundMinor_idCols (m : Nat) (A : Nat → Nat → Int) :
    compoundMinor m A (idCols m) = intDet m A := by
  unfold compoundMinor
  refine intDet_congr m ?_
  intro i _ j hj
  unfold selectCols
  rw [colIdxAt_idCols m j hj]

/-- **Multiplicativity of Integer Determinants (`intDet_mul`)**:
For every dimension `m : Nat` and all `m × m` integer matrices `A, B`,
`intDet m (intMatMul m A B) = intDet m A * intDet m B`. -/
theorem intDet_mul (m : Nat) (A B : Nat → Nat → Int) :
    intDet m (intMatMul m A B) = intDet m A * intDet m B := by
  have hgram : intMatMul m A B = gramPair m A (transposeInt B) := rfl
  rw [hgram, cauchy_binet_bilinear m m A (transposeInt B), strictSubsets_self m]
  simp only [List.map_cons, List.map_nil, intListSum, Int.add_zero]
  rw [compoundMinor_idCols m A, compoundMinor_idCols m (transposeInt B), intDet_transpose m B]

/-- Determinant of a scalar diagonal `m × m` matrix `c • I_m` equals `c ^ m`. -/
theorem intDet_diag_const :
    ∀ (m : Nat) (c : Int),
      intDet m (fun i j => if i = j then c else 0) = c ^ m
  | 0, _ => by simp [intDet, Int.pow_zero]
  | m + 1, c => by
    change intFinSum (m + 1) (fun k =>
      altSign k * (if 0 = k then c else 0) *
        intDet m (subMatrix (fun i j => if i = j then c else 0) 0 k)) = c ^ (m + 1)
    rw [intFinSum_succ_left m]
    have htail : intFinSum m (fun k =>
        altSign (k + 1) * (if 0 = k + 1 then c else 0) *
          intDet m (subMatrix (fun i j => if i = j then c else 0) 0 (k + 1))) = 0 := by
      have hz : intFinSum m (fun k =>
          altSign (k + 1) * (if 0 = k + 1 then c else 0) *
            intDet m (subMatrix (fun i j => if i = j then c else 0) 0 (k + 1))) =
          intFinSum m (fun _ => 0) := by
        refine intFinSum_congr m ?_
        intro k _
        simp
      rw [hz, intFinSum_const_zero]
    rw [htail, Int.add_zero]
    have hsub : intDet m (subMatrix (fun i j => if i = j then c else 0) 0 0) =
        intDet m (fun i j => if i = j then c else 0) := by
      refine intDet_congr m ?_
      intro i _ j _
      unfold subMatrix skipIdx
      simp
    have ha0 : altSign 0 = 1 := rfl
    rw [ha0, hsub, intDet_diag_const m c]
    simp only [↓reduceIte, Int.one_mul, Int.pow_succ]
    grind

/-- Hadamard/Leibniz `L^∞` determinant bound: if `|B_{i, j}| ≤ L` on `0 ≤ i, j < m`, then
`|intDet m B| ≤ m! * L^m`. -/
theorem intDet_natAbs_le :
    ∀ (m L : Nat) (B : Nat → Nat → Int),
      (∀ i j, i < m → j < m → (B i j).natAbs ≤ L) →
      (intDet m B).natAbs ≤ factNat m * L ^ m
  | 0, _, _, _ => by simp [intDet, factNat]
  | m + 1, L, B, hB => by
    change (intFinSum (m + 1) (fun c => altSign c * B 0 c * intDet m (subMatrix B 0 c))).natAbs ≤
      factNat (m + 1) * L ^ (m + 1)
    have hsum_abs : ∀ (K : Nat) (f : Nat → Int) (M : Nat),
        (∀ k, k < K → (f k).natAbs ≤ M) →
        (intFinSum K f).natAbs ≤ K * M := by
      intro K f M hf
      induction K with
      | zero => simp [intFinSum]
      | succ s ih =>
        rw [intFinSum_succ]
        have htri : (intFinSum s f + f s).natAbs ≤ (intFinSum s f).natAbs + (f s).natAbs :=
          Int.natAbs_add_le _ _
        have h1 := ih (fun k hk => hf k (Nat.lt_succ_of_lt hk))
        have h2 := hf s (Nat.lt_succ_self s)
        have h3 : (intFinSum s f).natAbs + (f s).natAbs ≤ s * M + M := Nat.add_le_add h1 h2
        have h4 : s * M + M = (s + 1) * M := by grind
        omega
    have hterm : ∀ c, c < m + 1 →
        (altSign c * B 0 c * intDet m (subMatrix B 0 c)).natAbs ≤ L * (factNat m * L ^ m) := by
      intro c hc
      rw [Int.natAbs_mul, Int.natAbs_mul]
      have ha1 : (altSign c).natAbs = 1 := by
        unfold altSign
        split <;> rfl
      rw [ha1, Nat.one_mul]
      have hb0 : (B 0 c).natAbs ≤ L := hB 0 c (Nat.succ_pos m) hc
      have hsub_le : (intDet m (subMatrix B 0 c)).natAbs ≤ factNat m * L ^ m := by
        refine intDet_natAbs_le m L (subMatrix B 0 c) ?_
        intro i j hi hj
        unfold subMatrix
        have hsk_r : skipIdx 0 i < m + 1 := by unfold skipIdx; split <;> omega
        have hsk_c : skipIdx c j < m + 1 := by unfold skipIdx; split <;> omega
        exact hB _ _ hsk_r hsk_c
      exact Nat.mul_le_mul hb0 hsub_le
    have h1 := hsum_abs (m + 1) _ (L * (factNat m * L ^ m)) hterm
    have h2 : (m + 1) * (L * (factNat m * L ^ m)) = factNat (m + 1) * L ^ (m + 1) := by
      rw [factNat_succ_eq m, Nat.pow_succ L m]
      grind
    omega

/-- Entrywise cofactor/adjugate bound: for `1 ≤ m`, `i < m`, `j < m`, if `|B_{r, c}| ≤ L`,
then `|intAdjugate m B i j| ≤ (m - 1)! * L^(m - 1)`. -/
theorem intAdjugate_natAbs_le {m L : Nat} (hm : 1 ≤ m) (B : Nat → Nat → Int)
    (hB : ∀ r c, r < m → c < m → (B r c).natAbs ≤ L)
    {i j : Nat} (_hi : i < m) (_hj : j < m) :
    (intAdjugate (m - 1) B i j).natAbs ≤ factNat (m - 1) * L ^ (m - 1) := by
  cases m with
  | zero => omega
  | succ k =>
    have hsub : k + 1 - 1 = k := rfl
    rw [hsub]
    change (altSign (j + i) * intDet k (subMatrix B j i)).natAbs ≤ factNat k * L ^ k
    rw [Int.natAbs_mul]
    have ha1 : (altSign (j + i)).natAbs = 1 := by unfold altSign; split <;> rfl
    rw [ha1, Nat.one_mul]
    refine intDet_natAbs_le k L (subMatrix B j i) ?_
    intro r c hr hc
    unfold subMatrix
    have h1 : skipIdx j r < k + 1 := by unfold skipIdx; split <;> omega
    have h2 : skipIdx i c < k + 1 := by unfold skipIdx; split <;> omega
    exact hB _ _ h1 h2

/-! ### 2. Gauss's Mod-`p` Primitive Product Lemma & General Eisenstein Criterion -/

/-- `k`-th integer coefficient of `A : List Int` (`0` out of bounds). -/
def intPolyCoeff : List Int → Nat → Int
  | [], _ => 0
  | c :: _, 0 => c
  | _ :: cs, k + 1 => intPolyCoeff cs k

/-- Exact cast bridge `(intPolyCoeff A k : Rat) = polyCoeff (intPolyToRat A) k`. -/
theorem intPolyCoeff_cast_rat :
    ∀ (A : List Int) (k : Nat), ((intPolyCoeff A k : Int) : Rat) = polyCoeff (intPolyToRat A) k
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: cs, k + 1 => intPolyCoeff_cast_rat cs k

/-- `intPolyCoeff A k = 0` whenever `A.length ≤ k`. -/
theorem intPolyCoeff_eq_zero_of_length_le :
    ∀ (A : List Int) (k : Nat), A.length ≤ k → intPolyCoeff A k = 0
  | [], _, _ => rfl
  | _ :: _, 0, h => by simp at h
  | _ :: cs, k + 1, h =>
    intPolyCoeff_eq_zero_of_length_le cs k (by simp at h; omega)

/-- `(intPolyCoeff A k).natAbs ≤ intPolyHeight A` for all `k : Nat`. -/
theorem intPolyCoeff_natAbs_le_height :
    ∀ (A : List Int) (k : Nat), (intPolyCoeff A k).natAbs ≤ intPolyHeight A
  | [], _ => by simp [intPolyCoeff, intPolyHeight]
  | c :: cs, 0 => by
    simp only [intPolyCoeff, intPolyHeight]
    exact Nat.le_max_left c.natAbs (intPolyHeight cs)
  | c :: cs, k + 1 => by
    simp only [intPolyCoeff, intPolyHeight]
    exact Nat.le_trans (intPolyCoeff_natAbs_le_height cs k) (Nat.le_max_right c.natAbs _)

/-- `intPolyCoeff (intPolyAdd A B) k = intPolyCoeff A k + intPolyCoeff B k`. -/
theorem intPolyCoeff_add (A B : List Int) (k : Nat) :
    intPolyCoeff (intPolyAdd A B) k = intPolyCoeff A k + intPolyCoeff B k := by
  have hr : ((intPolyCoeff (intPolyAdd A B) k : Int) : Rat) =
      (((intPolyCoeff A k + intPolyCoeff B k : Int) : Rat)) := by
    rw [intPolyCoeff_cast_rat, intPolyToRat_add, polyCoeff_add,
        ← intPolyCoeff_cast_rat A k, ← intPolyCoeff_cast_rat B k, Rat.intCast_add]
  exact congrArg Rat.num hr

/-- `intPolyCoeff (intPolyScale c A) k = c * intPolyCoeff A k`. -/
theorem intPolyCoeff_scale (c : Int) (A : List Int) (k : Nat) :
    intPolyCoeff (intPolyScale c A) k = c * intPolyCoeff A k := by
  have hr : ((intPolyCoeff (intPolyScale c A) k : Int) : Rat) =
      (((c * intPolyCoeff A k : Int) : Rat)) := by
    rw [intPolyCoeff_cast_rat, intPolyToRat_scale, polyCoeff_scale,
        ← intPolyCoeff_cast_rat A k, Rat.intCast_mul]
  exact congrArg Rat.num hr

/-- Convolution formula `intPolyCoeff (intPolyMul A B) k = ∑_{i=0}^k A_i * B_{k - i}`. -/
theorem intPolyCoeff_mul (A B : List Int) (k : Nat) :
    intPolyCoeff (intPolyMul A B) k =
      intFinSum (k + 1) (fun i => intPolyCoeff A i * intPolyCoeff B (k - i)) := by
  have hcast_sum : ∀ (N : Nat) (f : Nat → Int),
      ((intFinSum N f : Int) : Rat) = finSum N (fun i => ((f i : Int) : Rat)) := by
    intro N f
    induction N with
    | zero => rfl
    | succ s ih => rw [intFinSum_succ, finSum_succ, Rat.intCast_add, ih]
  have hr : ((intPolyCoeff (intPolyMul A B) k : Int) : Rat) =
      ((intFinSum (k + 1) (fun i => intPolyCoeff A i * intPolyCoeff B (k - i)) : Int) : Rat) := by
    rw [intPolyCoeff_cast_rat, intPolyToRat_mul, polyCoeff_mul, hcast_sum]
    refine finSum_congr (k + 1) ?_
    intro i _
    rw [Rat.intCast_mul, intPolyCoeff_cast_rat, intPolyCoeff_cast_rat]
  exact congrArg Rat.num hr

/-- Exact degree predicate `HasExactIntDeg A d` on `List Int`. -/
def HasExactIntDeg (A : List Int) (d : Nat) : Prop :=
  intPolyCoeff A d ≠ 0 ∧ ∀ k : Nat, d < k → intPolyCoeff A k = 0

/-- Equivalence `HasExactIntDeg A d ↔ HasExactDeg (intPolyToRat A) d`. -/
theorem hasExactIntDeg_iff_rat (A : List Int) (d : Nat) :
    HasExactIntDeg A d ↔ HasExactDeg (intPolyToRat A) d := by
  constructor
  · rintro ⟨hne, hbd⟩
    refine ⟨?_, ?_⟩
    · intro h0
      rw [← intPolyCoeff_cast_rat] at h0
      exact hne (congrArg Rat.num h0)
    · intro k hk
      rw [← intPolyCoeff_cast_rat, hbd k hk]
      rfl
  · rintro ⟨hne, hbd⟩
    refine ⟨?_, ?_⟩
    · intro h0
      apply hne
      rw [← intPolyCoeff_cast_rat, h0]
      rfl
    · intro k hk
      have h0 := hbd k hk
      rw [← intPolyCoeff_cast_rat] at h0
      exact congrArg Rat.num h0

/-- Euclid's prime divisibility lemma on `Int`: for prime `p`, `(p : Int) ∣ a * b → (p : Int) ∣ a ∨ (p : Int) ∣ b`. -/
theorem int_prime_dvd_mul {p : Nat} (hp : IsPrimeNat p) {a b : Int}
    (hd : (p : Int) ∣ a * b) : (p : Int) ∣ a ∨ (p : Int) ∣ b := by
  rw [int_natCast_dvd_iff, Int.natAbs_mul] at hd
  cases hp.dvd_mul hd with
  | inl ha => exact Or.inl ((int_natCast_dvd_iff p a).mpr ha)
  | inr hb => exact Or.inr ((int_natCast_dvd_iff p b).mpr hb)

/-- Divisibility of `intFinSum` by an integer `m` when every summand is divisible by `m`. -/
theorem dvd_intFinSum (N : Nat) (m : Int) (f : Nat → Int)
    (h : ∀ i, i < N → m ∣ f i) : m ∣ intFinSum N f := by
  induction N with
  | zero => exact ⟨0, by simp [intFinSum]⟩
  | succ s ih =>
    rw [intFinSum_succ]
    rcases ih (fun i hi => h i (Nat.lt_succ_of_lt hi)) with ⟨q₁, hq₁⟩
    rcases h s (Nat.lt_succ_self s) with ⟨q₂, hq₂⟩
    refine ⟨q₁ + q₂, ?_⟩
    rw [hq₁, hq₂, Int.mul_add]

/-- Splitting a single index `i₀ < N` out of `intFinSum N f`. -/
theorem intFinSum_split_at :
    ∀ (N i₀ : Nat) (f : Nat → Int),
      i₀ < N →
      intFinSum N f = f i₀ + intFinSum N (fun i => if i = i₀ then 0 else f i)
  | 0, _, _, h => by omega
  | s + 1, i₀, f, hlt => by
    by_cases heq : i₀ = s
    · subst heq
      rw [intFinSum_succ, intFinSum_succ]
      simp only [↓reduceIte, Int.add_zero]
      have hcong : intFinSum i₀ (fun i => if i = i₀ then 0 else f i) = intFinSum i₀ f := by
        refine intFinSum_congr i₀ ?_
        intro i hi
        have hne : i ≠ i₀ := by omega
        simp [hne]
      rw [hcong]
      omega
    · have hi_lt : i₀ < s := by omega
      rw [intFinSum_succ, intFinSum_succ, intFinSum_split_at s i₀ f hi_lt]
      have hne : s ≠ i₀ := by omega
      simp only [hne, ↓reduceIte]
      omega

/-- **Gauss's Mod-`p` Primitive Product Lemma (`gauss_mod_prime_first_nondiv`)**:
If `i₀` is the least index where `p ∤ A_{i₀}` and `j₀` is the least index where `p ∤ B_{j₀}`,
then `p ∤ (A * B)_{i₀ + j₀}`. -/
theorem gauss_mod_prime_first_nondiv {p : Nat} (hp : IsPrimeNat p)
    {A B : List Int} {i₀ j₀ : Nat}
    (hAi₀ : ¬ ((p : Int) ∣ intPolyCoeff A i₀))
    (hA_lt : ∀ i, i < i₀ → (p : Int) ∣ intPolyCoeff A i)
    (hBj₀ : ¬ ((p : Int) ∣ intPolyCoeff B j₀))
    (hB_lt : ∀ j, j < j₀ → (p : Int) ∣ intPolyCoeff B j) :
    ¬ ((p : Int) ∣ intPolyCoeff (intPolyMul A B) (i₀ + j₀)) := by
  rw [intPolyCoeff_mul]
  rw [intFinSum_split_at (i₀ + j₀ + 1) i₀
    (fun i => intPolyCoeff A i * intPolyCoeff B (i₀ + j₀ - i)) (by omega)]
  have hsub_eq : i₀ + j₀ - i₀ = j₀ := by omega
  rw [hsub_eq]
  have hrest_dvd : (p : Int) ∣ intFinSum (i₀ + j₀ + 1)
      (fun i => if i = i₀ then 0 else intPolyCoeff A i * intPolyCoeff B (i₀ + j₀ - i)) := by
    refine dvd_intFinSum (i₀ + j₀ + 1) (p : Int) _ ?_
    intro i _
    by_cases he : i = i₀
    · simp [he]
    · simp only [he, ↓reduceIte]
      by_cases hlt : i < i₀
      · rcases hA_lt i hlt with ⟨q, hq⟩
        exact ⟨q * intPolyCoeff B (i₀ + j₀ - i), by rw [hq]; grind⟩
      · have hj_lt : i₀ + j₀ - i < j₀ := by omega
        rcases hB_lt (i₀ + j₀ - i) hj_lt with ⟨q, hq⟩
        exact ⟨intPolyCoeff A i * q, by rw [hq]; grind⟩
  intro htot_dvd
  rcases hrest_dvd with ⟨qr, hqr⟩
  rcases htot_dvd with ⟨qt, hqt⟩
  have hterm_dvd : (p : Int) ∣ intPolyCoeff A i₀ * intPolyCoeff B j₀ := by
    refine ⟨qt - qr, ?_⟩
    rw [hqr] at hqt
    grind
  cases int_prime_dvd_mul hp hterm_dvd with
  | inl ha => exact hAi₀ ha
  | inr hb => exact hBj₀ hb

/-- Least index `≤ bound` where `¬ ((p : Int) ∣ intPolyCoeff A k)`. -/
theorem exists_least_nondiv (p : Nat) (A : List Int) :
    ∀ (bound : Nat),
      ¬ ((p : Int) ∣ intPolyCoeff A bound) →
      ∃ i₀ ≤ bound, ¬ ((p : Int) ∣ intPolyCoeff A i₀) ∧
        ∀ i < i₀, (p : Int) ∣ intPolyCoeff A i := by
  intro bound
  induction bound using Nat.strongRecOn with
  | ind k ih =>
    intro hnd
    by_cases hex : ∃ i < k, ¬ ((p : Int) ∣ intPolyCoeff A i)
    · rcases hex with ⟨i, hik, hndi⟩
      rcases ih i hik hndi with ⟨i₀, hi₀_le, h1, h2⟩
      exact ⟨i₀, Nat.le_trans hi₀_le (by omega), h1, h2⟩
    · refine ⟨k, Nat.le_refl k, hnd, ?_⟩
      intro i hik
      by_cases hd : (p : Int) ∣ intPolyCoeff A i
      · exact hd
      · exact absurd ⟨i, hik, hd⟩ hex

/-- Common denominator `∏_{r ∈ U} r.den ≥ 1` of a rational polynomial `U : List Rat`. -/
def ratPolyCommonDen (U : List Rat) : Nat :=
  natListProd (U.map Rat.den)

/-- `1 ≤ ratPolyCommonDen U` for every `U : List Rat`. -/
theorem ratPolyCommonDen_pos : ∀ U : List Rat, 1 ≤ ratPolyCommonDen U
  | [] => Nat.le_refl 1
  | r :: rs => by
    unfold ratPolyCommonDen
    simp only [List.map_cons, natListProd]
    exact Nat.mul_pos (Nat.pos_of_ne_zero r.den_nz) (ratPolyCommonDen_pos rs)

/-- Every element's denominator divides `ratPolyCommonDen U`. -/
theorem den_dvd_ratPolyCommonDen :
    ∀ (U : List Rat) (r : Rat), r ∈ U → r.den ∣ ratPolyCommonDen U
  | [], _, h => by simp at h
  | x :: xs, r, h => by
    unfold ratPolyCommonDen
    simp only [List.map_cons, natListProd]
    cases List.mem_cons.mp h with
    | inl heq =>
      subst heq
      exact Nat.dvd_mul_right r.den _
    | inr hmem =>
      exact Nat.dvd_mul_left_of_dvd (den_dvd_ratPolyCommonDen xs r hmem) x.den

/-- Clear rational denominators of `U : List Rat` by an integer multiplier `D` divisible by all `r.den`. -/
def scaleRatPolyToInt (D : Nat) : List Rat → List Int
  | [] => []
  | r :: rs => (r.num * (((D / r.den : Nat) : Int))) :: scaleRatPolyToInt D rs

/-- Length of `scaleRatPolyToInt D U` equals `U.length`. -/
theorem length_scaleRatPolyToInt (D : Nat) :
    ∀ U : List Rat, (scaleRatPolyToInt D U).length = U.length
  | [] => rfl
  | _ :: rs => by simp [scaleRatPolyToInt, length_scaleRatPolyToInt D rs]

/-- Exact scaling bridge: if `r.den ∣ D` for all `r ∈ U`, then
`intPolyToRat (scaleRatPolyToInt D U) = polyScale (D : Rat) U`. -/
theorem intPolyToRat_scaleRatPolyToInt :
    ∀ (U : List Rat) (D : Nat),
      (∀ r ∈ U, r.den ∣ D) →
      intPolyToRat (scaleRatPolyToInt D U) = polyScale ((D : Nat) : Rat) U
  | [], _, _ => rfl
  | r :: rs, D, hdvd => by
    simp only [scaleRatPolyToInt, intPolyToRat, polyScale, List.map_cons]
    have ihr := intPolyToRat_scaleRatPolyToInt rs D (fun x hx => hdvd x (List.mem_cons_of_mem r hx))
    rw [ihr]
    refine congrArg (· :: _) ?_
    rcases hdvd r List.mem_cons_self with ⟨q, hq⟩
    have hr_pos : 0 < r.den := Nat.pos_of_ne_zero r.den_nz
    have hdiv_eq : D / r.den = q := by rw [hq, Nat.mul_div_right q hr_pos]
    rw [hdiv_eq, Rat.intCast_mul]
    have hD_rat : ((D : Nat) : Rat) = ((r.den : Nat) : Rat) * ((q : Nat) : Rat) := by
      rw [hq, Rat.natCast_mul]
    have hnum := rat_mul_den_eq_num r
    have hqc : (((q : Nat) : Int) : Rat) = ((q : Nat) : Rat) := rfl
    rw [hqc, hD_rat]
    calc (r.num : Rat) * ((q : Nat) : Rat)
        = (r * ((r.den : Nat) : Rat)) * ((q : Nat) : Rat) := by rw [hnum]
      _ = (((r.den : Nat) : Rat) * ((q : Nat) : Rat)) * r := by grind

/-- Dividing every coefficient of `A : List Int` by `(p : Int)` when `(p : Int) ∣ c` for all `c`. -/
def divIntPolyByNat (p : Nat) (A : List Int) : List Int :=
  A.map (fun c => c / (p : Int))

/-- If `(p : Int)` divides every `intPolyCoeff A k`, then `intPolyScale (p : Int) (divIntPolyByNat p A)`
has the exact same coefficients as `A`. -/
theorem intPolyCoeff_scale_divIntPolyByNat {p : Nat} (A : List Int)
    (hdvd : ∀ k : Nat, (p : Int) ∣ intPolyCoeff A k) :
    ∀ k : Nat, intPolyCoeff (intPolyScale (p : Int) (divIntPolyByNat p A)) k = intPolyCoeff A k := by
  induction A with
  | nil =>
    intro k
    simp [divIntPolyByNat, intPolyScale, intPolyCoeff]
  | cons c cs ih =>
    have hc : (p : Int) ∣ c := hdvd 0
    have hcs : ∀ k, (p : Int) ∣ intPolyCoeff cs k := fun k => hdvd (k + 1)
    intro k
    cases k with
    | zero =>
      simp only [divIntPolyByNat, intPolyScale, List.map_cons, intPolyCoeff]
      rcases hc with ⟨q, rfl⟩
      by_cases hp0 : p = 0
      · subst hp0; simp
      · have hp_nz : (p : Int) ≠ 0 := by omega
        rw [Int.mul_ediv_cancel_left q hp_nz]
    | succ j =>
      exact ih hcs j

/-- **Gauss's Lemma for Integer Factorizations (`gauss_monic_int_factorization`)**:
If `F ∈ ℤ[Y]` and `U, V ∈ ℚ[Y]` satisfy `HasExactDeg U d₁`, `HasExactDeg V d₂`, and
`PolyEq (polyMul U V) (intPolyToRat F)`, then there exist `A, B ∈ ℤ[Y]` with
`HasExactIntDeg A d₁`, `HasExactIntDeg B d₂`, and `∀ k, intPolyCoeff (intPolyMul A B) k = intPolyCoeff F k`. -/
theorem gauss_monic_int_factorization {F : List Int} {U V : List Rat} {d₁ d₂ : Nat}
    (hU : HasExactDeg U d₁) (hV : HasExactDeg V d₂)
    (hUV : PolyEq (polyMul U V) (intPolyToRat F)) :
    ∃ A B : List Int,
      HasExactIntDeg A d₁ ∧
      HasExactIntDeg B d₂ ∧
      ∀ k : Nat, intPolyCoeff (intPolyMul A B) k = intPolyCoeff F k := by
  let DU := ratPolyCommonDen U
  let DV := ratPolyCommonDen V
  let A₀ := scaleRatPolyToInt DU U
  let B₀ := scaleRatPolyToInt DV V
  have hDU_pos : 1 ≤ DU := ratPolyCommonDen_pos U
  have hDV_pos : 1 ≤ DV := ratPolyCommonDen_pos V
  have hA₀_rat : intPolyToRat A₀ = polyScale ((DU : Nat) : Rat) U :=
    intPolyToRat_scaleRatPolyToInt U DU (den_dvd_ratPolyCommonDen U)
  have hB₀_rat : intPolyToRat B₀ = polyScale ((DV : Nat) : Rat) V :=
    intPolyToRat_scaleRatPolyToInt V DV (den_dvd_ratPolyCommonDen V)
  have hA₀_deg : HasExactIntDeg A₀ d₁ := by
    rw [hasExactIntDeg_iff_rat, hA₀_rat]
    refine ⟨?_, ?_⟩
    · rw [polyCoeff_scale]
      intro h0
      have hDU_rpos : (0 : Rat) < ((DU : Nat) : Rat) := rat_natCast_pos hDU_pos
      have hm := congrArg (fun z => ((((DU : Nat) : Rat))⁻¹) * z) h0
      simp only [← Rat.mul_assoc, Rat.inv_mul_cancel _ (um_rat_ne_zero_of_pos hDU_rpos),
                 Rat.one_mul, Rat.mul_zero] at hm
      exact hU.1 hm
    · intro k hk
      rw [polyCoeff_scale, hU.2 k hk, Rat.mul_zero]
  have hB₀_deg : HasExactIntDeg B₀ d₂ := by
    rw [hasExactIntDeg_iff_rat, hB₀_rat]
    refine ⟨?_, ?_⟩
    · rw [polyCoeff_scale]
      intro h0
      have hDV_rpos : (0 : Rat) < ((DV : Nat) : Rat) := rat_natCast_pos hDV_pos
      have hm := congrArg (fun z => ((((DV : Nat) : Rat))⁻¹) * z) h0
      simp only [← Rat.mul_assoc, Rat.inv_mul_cancel _ (um_rat_ne_zero_of_pos hDV_rpos),
                 Rat.one_mul, Rat.mul_zero] at hm
      exact hV.1 hm
    · intro k hk
      rw [polyCoeff_scale, hV.2 k hk, Rat.mul_zero]
  have hAB₀ : ∀ k : Nat,
      intPolyCoeff (intPolyMul A₀ B₀) k = ((DU * DV : Nat) : Int) * intPolyCoeff F k := by
    intro k
    have hr : ((intPolyCoeff (intPolyMul A₀ B₀) k : Int) : Rat) =
        (((((DU * DV : Nat) : Int) * intPolyCoeff F k : Int) : Rat)) := by
      rw [intPolyCoeff_cast_rat, intPolyToRat_mul, hA₀_rat, hB₀_rat, polyCoeff_mul]
      have hscale_mul : finSum (k + 1) (fun i =>
            polyCoeff (polyScale ((DU : Nat) : Rat) U) i *
              polyCoeff (polyScale ((DV : Nat) : Rat) V) (k - i)) =
          (((DU : Nat) : Rat) * ((DV : Nat) : Rat)) *
            finSum (k + 1) (fun i => polyCoeff U i * polyCoeff V (k - i)) := by
        rw [← finSum_const_mul]
        refine finSum_congr (k + 1) ?_
        intro i _
        rw [polyCoeff_scale, polyCoeff_scale]
        grind
      rw [hscale_mul, ← polyCoeff_mul, hUV k, ← intPolyCoeff_cast_rat F k, Rat.intCast_mul]
      have hcast_dd : ((((DU * DV : Nat) : Int) : Rat)) =
          ((DU : Nat) : Rat) * ((DV : Nat) : Rat) := by
        change (((DU * DV : Nat) : Rat)) = _
        exact Rat.natCast_mul DU DV
      rw [hcast_dd]
    exact congrArg Rat.num hr
  suffices hdescend : ∀ D : Nat, 1 ≤ D →
      ∀ A B : List Int,
        HasExactIntDeg A d₁ →
        HasExactIntDeg B d₂ →
        (∀ k : Nat, intPolyCoeff (intPolyMul A B) k = (D : Int) * intPolyCoeff F k) →
        ∃ A' B' : List Int,
          HasExactIntDeg A' d₁ ∧
          HasExactIntDeg B' d₂ ∧
          ∀ k : Nat, intPolyCoeff (intPolyMul A' B') k = intPolyCoeff F k by
    exact hdescend (DU * DV) (Nat.mul_pos hDU_pos hDV_pos) A₀ B₀ hA₀_deg hB₀_deg hAB₀
  intro D
  induction D using Nat.strongRecOn with
  | ind D ih =>
    intro hD1 A B hAd hBd hrel
    by_cases hDeq1 : D = 1
    · subst hDeq1
      refine ⟨A, B, hAd, hBd, ?_⟩
      intro k
      rw [hrel k]
      simp
    · have hD2 : 2 ≤ D := by omega
      rcases exists_prime_dvd hD2 with ⟨p, hp, hp_dvd⟩
      rcases hp_dvd with ⟨D', hD_eq⟩
      have hD'_pos : 1 ≤ D' := by cases D' with | zero => omega | succ _ => omega
      have hD'_lt : D' < D := by
        have _ := hp.two_le
        calc D' = 1 * D' := (Nat.one_mul D').symm
          _ < p * D' := (Nat.mul_lt_mul_right hD'_pos).mpr (by omega)
          _ = D := hD_eq.symm
      by_cases hA_all : ∀ k : Nat, (p : Int) ∣ intPolyCoeff A k
      · let A₁ := divIntPolyByNat p A
        have hA₁_scale := intPolyCoeff_scale_divIntPolyByNat A hA_all
        have hA₁_deg : HasExactIntDeg A₁ d₁ := by
          refine ⟨?_, ?_⟩
          · intro h0
            have hs := hA₁_scale d₁
            rw [intPolyCoeff_scale, h0, Int.mul_zero] at hs
            exact hAd.1 hs.symm
          · intro k hk
            have hs := hA₁_scale k
            rw [intPolyCoeff_scale, hAd.2 k hk] at hs
            cases Int.mul_eq_zero.mp hs with
            | inl hp0 => have := hp.pos; omega
            | inr hok => exact hok
        have hrel₁ : ∀ k : Nat, intPolyCoeff (intPolyMul A₁ B) k = (D' : Int) * intPolyCoeff F k := by
          intro k
          have hk_orig := hrel k
          have hmul_p : (p : Int) * intPolyCoeff (intPolyMul A₁ B) k =
              intPolyCoeff (intPolyMul A B) k := by
            rw [intPolyCoeff_mul, intPolyCoeff_mul, ← intFinSum_const_mul]
            refine intFinSum_congr (k + 1) ?_
            intro i _
            have hs := hA₁_scale i
            rw [intPolyCoeff_scale] at hs
            calc (p : Int) * (intPolyCoeff A₁ i * intPolyCoeff B (k - i))
                = ((p : Int) * intPolyCoeff A₁ i) * intPolyCoeff B (k - i) := by grind
              _ = intPolyCoeff A i * intPolyCoeff B (k - i) := by rw [hs]
          rw [← hmul_p, hD_eq, Int.natCast_mul] at hk_orig
          have hsub0 : (p : Int) * (intPolyCoeff (intPolyMul A₁ B) k - (D' : Int) * intPolyCoeff F k) = 0 := by
            grind
          cases Int.mul_eq_zero.mp hsub0 with
          | inl hp0 => have := hp.pos; omega
          | inr hok => omega
        exact ih D' hD'_lt hD'_pos A₁ B hA₁_deg hBd hrel₁
      · have hB_all : ∀ k : Nat, (p : Int) ∣ intPolyCoeff B k := by
          intro kb
          by_cases hBkb : (p : Int) ∣ intPolyCoeff B kb
          · exact hBkb
          · exfalso
            have hexA : ∃ ka : Nat, ¬ ((p : Int) ∣ intPolyCoeff A ka) := by
              apply Classical.byContradiction
              intro hno
              apply hA_all
              intro k
              apply Classical.byContradiction
              intro hnd
              exact hno ⟨k, hnd⟩
            rcases hexA with ⟨ka, hka_nd⟩
            rcases exists_least_nondiv p A ka hka_nd with ⟨i₀, _, hAi₀, hA_lt⟩
            rcases exists_least_nondiv p B kb hBkb with ⟨j₀, _, hBj₀, hB_lt⟩
            have hprod_nd := gauss_mod_prime_first_nondiv hp hAi₀ hA_lt hBj₀ hB_lt
            apply hprod_nd
            rw [hrel (i₀ + j₀), hD_eq, Int.natCast_mul]
            exact ⟨(D' : Int) * intPolyCoeff F (i₀ + j₀), by grind⟩
        let B₁ := divIntPolyByNat p B
        have hB₁_scale := intPolyCoeff_scale_divIntPolyByNat B hB_all
        have hB₁_deg : HasExactIntDeg B₁ d₂ := by
          refine ⟨?_, ?_⟩
          · intro h0
            have hs := hB₁_scale d₂
            rw [intPolyCoeff_scale, h0, Int.mul_zero] at hs
            exact hBd.1 hs.symm
          · intro k hk
            have hs := hB₁_scale k
            rw [intPolyCoeff_scale, hBd.2 k hk] at hs
            cases Int.mul_eq_zero.mp hs with
            | inl hp0 => have := hp.pos; omega
            | inr hok => exact hok
        have hrel₁ : ∀ k : Nat, intPolyCoeff (intPolyMul A B₁) k = (D' : Int) * intPolyCoeff F k := by
          intro k
          have hk_orig := hrel k
          have hmul_p : (p : Int) * intPolyCoeff (intPolyMul A B₁) k =
              intPolyCoeff (intPolyMul A B) k := by
            rw [intPolyCoeff_mul, intPolyCoeff_mul, ← intFinSum_const_mul]
            refine intFinSum_congr (k + 1) ?_
            intro i _
            have hs := hB₁_scale (k - i)
            rw [intPolyCoeff_scale] at hs
            calc (p : Int) * (intPolyCoeff A i * intPolyCoeff B₁ (k - i))
                = intPolyCoeff A i * ((p : Int) * intPolyCoeff B₁ (k - i)) := by grind
              _ = intPolyCoeff A i * intPolyCoeff B (k - i) := by rw [hs]
          rw [← hmul_p, hD_eq, Int.natCast_mul] at hk_orig
          have hsub0 : (p : Int) * (intPolyCoeff (intPolyMul A B₁) k - (D' : Int) * intPolyCoeff F k) = 0 := by
            grind
          cases Int.mul_eq_zero.mp hsub0 with
          | inl hp0 => have := hp.pos; omega
          | inr hok => omega
        exact ih D' hD'_lt hD'_pos A B₁ hAd hB₁_deg hrel₁

/-- **General Eisenstein Irreducibility Criterion over `ℚ` (`eisenstein_irreducible_over_Q`)**:
Let `F ∈ ℤ[Y]` have `HasExactIntDeg F m` (`m ≥ 1`) and `p` be a prime such that:
1. `¬ ((p : Int) ∣ intPolyCoeff F m)`,
2. `∀ k < m, (p : Int) ∣ intPolyCoeff F k`,
3. `¬ (((p * p : Nat) : Int) ∣ intPolyCoeff F 0)`.
Then `F` admits **no** non-trivial factorization `PolyEq (polyMul U V) (intPolyToRat F)` in `ℚ[Y]`
with `HasExactDeg U d₁`, `HasExactDeg V d₂`, `1 ≤ d₁`, `1 ≤ d₂`. -/
theorem eisenstein_irreducible_over_Q {F : List Int} {m p : Nat}
    (hm : 1 ≤ m) (hp : IsPrimeNat p)
    (hF_deg : HasExactIntDeg F m)
    (hlead : ¬ ((p : Int) ∣ intPolyCoeff F m))
    (hlow : ∀ k : Nat, k < m → (p : Int) ∣ intPolyCoeff F k)
    (hconst_sq : ¬ (((p * p : Nat) : Int) ∣ intPolyCoeff F 0)) :
    ∀ {U V : List Rat} {d₁ d₂ : Nat},
      1 ≤ d₁ → 1 ≤ d₂ →
      HasExactDeg U d₁ → HasExactDeg V d₂ →
      ¬ PolyEq (polyMul U V) (intPolyToRat F) := by
  intro U V d₁ d₂ _ _ hU hV hUV
  have hUV_deg : HasExactDeg (polyMul U V) (d₁ + d₂) := hasExactDeg_mul hU hV
  have hF_rdeg : HasExactDeg (intPolyToRat F) m := (hasExactIntDeg_iff_rat F m).mp hF_deg
  have hF_rdeg2 : HasExactDeg (intPolyToRat F) (d₁ + d₂) := hasExactDeg_congr hUV hUV_deg
  have hm_eq : d₁ + d₂ = m := by
    by_cases hlt : d₁ + d₂ < m
    · exact absurd (hF_rdeg2.2 m hlt) hF_rdeg.1
    · by_cases hgt : m < d₁ + d₂
      · exact absurd (hF_rdeg.2 (d₁ + d₂) hgt) hF_rdeg2.1
      · omega
  rcases gauss_monic_int_factorization hU hV hUV with ⟨A, B, hAd, hBd, hAB⟩
  have hF0 : intPolyCoeff F 0 = intPolyCoeff A 0 * intPolyCoeff B 0 := by
    rw [← hAB 0, intPolyCoeff_mul]
    simp [intFinSum]
  have hFm : intPolyCoeff F m = intPolyCoeff A d₁ * intPolyCoeff B d₂ := by
    rw [← hAB m, ← hm_eq, intPolyCoeff_mul]
    rw [intFinSum_split_at (d₁ + d₂ + 1) d₁
      (fun i => intPolyCoeff A i * intPolyCoeff B (d₁ + d₂ - i)) (by omega)]
    have hsub : d₁ + d₂ - d₁ = d₂ := by omega
    rw [hsub]
    have hrest0 : intFinSum (d₁ + d₂ + 1)
        (fun i => if i = d₁ then 0 else intPolyCoeff A i * intPolyCoeff B (d₁ + d₂ - i)) = 0 := by
      have hz : intFinSum (d₁ + d₂ + 1)
          (fun i => if i = d₁ then 0 else intPolyCoeff A i * intPolyCoeff B (d₁ + d₂ - i)) =
          intFinSum (d₁ + d₂ + 1) (fun _ => 0) := by
        refine intFinSum_congr (d₁ + d₂ + 1) ?_
        intro i _
        by_cases he : i = d₁
        · simp [he]
        · simp only [he, ↓reduceIte]
          by_cases hgt : d₁ < i
          · rw [hAd.2 i hgt, Int.zero_mul]
          · rw [hBd.2 (d₁ + d₂ - i) (by omega), Int.mul_zero]
      rw [hz, intFinSum_const_zero]
    rw [hrest0, Int.add_zero]
  have hp_nd_Ad : ¬ ((p : Int) ∣ intPolyCoeff A d₁) := by
    rintro ⟨q, hq⟩
    exact hlead ⟨q * intPolyCoeff B d₂, by rw [hFm, hq]; grind⟩
  have hp_nd_Bd : ¬ ((p : Int) ∣ intPolyCoeff B d₂) := by
    rintro ⟨q, hq⟩
    exact hlead ⟨intPolyCoeff A d₁ * q, by rw [hFm, hq]; grind⟩
  have hp_F0 : (p : Int) ∣ intPolyCoeff A 0 * intPolyCoeff B 0 := by
    rw [← hF0]
    exact hlow 0 hm
  cases int_prime_dvd_mul hp hp_F0 with
  | inl hp_A0 =>
    have hp_nd_B0 : ¬ ((p : Int) ∣ intPolyCoeff B 0) := by
      intro hp_B0
      rcases hp_A0 with ⟨qa, hqa⟩
      rcases hp_B0 with ⟨qb, hqb⟩
      apply hconst_sq
      refine ⟨qa * qb, ?_⟩
      rw [hF0, hqa, hqb, Int.natCast_mul]
      grind
    rcases exists_least_nondiv p A d₁ hp_nd_Ad with ⟨i₀, _, hAi₀, hA_lt⟩
    have hi₀_lt_m : i₀ < m := by omega
    have hnd_prod := gauss_mod_prime_first_nondiv (j₀ := 0) hp hAi₀ hA_lt hp_nd_B0 (fun _ h => by omega)
    rw [Nat.add_zero, hAB i₀] at hnd_prod
    exact hnd_prod (hlow i₀ hi₀_lt_m)
  | inr hp_B0 =>
    have hp_nd_A0 : ¬ ((p : Int) ∣ intPolyCoeff A 0) := by
      intro hp_A0
      rcases hp_A0 with ⟨qa, hqa⟩
      rcases hp_B0 with ⟨qb, hqb⟩
      apply hconst_sq
      refine ⟨qa * qb, ?_⟩
      rw [hF0, hqa, hqb, Int.natCast_mul]
      grind
    rcases exists_least_nondiv p B d₂ hp_nd_Bd with ⟨j₀, _, hBj₀, hB_lt⟩
    have hj₀_lt_m : j₀ < m := by omega
    have hnd_prod := gauss_mod_prime_first_nondiv (i₀ := 0) hp hp_nd_A0 (fun _ h => by omega) hBj₀ hB_lt
    rw [Nat.zero_add, hAB j₀] at hnd_prod
    exact hnd_prod (hlow j₀ hj₀_lt_m)

/-- Monic pure binomial `Y^m - 2 ∈ ℤ[Y]` for `m ≥ 1`. -/
def xmSubTwoPoly (m : Nat) : List Int :=
  match m with
  | 0 => [-1]
  | k + 1 => (-2 : Int) :: (List.replicate k (0 : Int) ++ [1])

/-- Coefficient table of `xmSubTwoPoly m` for `1 ≤ m`:
`-2` at `0`, `0` on `1 ≤ i < m`, `1` at `m`, `0` for `i > m`. -/
theorem intPolyCoeff_xmSubTwoPoly {m : Nat} (hm : 1 ≤ m) (i : Nat) :
    intPolyCoeff (xmSubTwoPoly m) i =
      if i = 0 then -2 else if i = m then 1 else 0 := by
  have hrep : ∀ (k j : Nat),
      intPolyCoeff (List.replicate k (0 : Int) ++ [(1 : Int)]) j =
        if j = k then 1 else 0 := by
    intro k
    induction k with
    | zero =>
      intro j
      cases j with
      | zero => rfl
      | succ s => cases s <;> rfl
    | succ r ih =>
      intro j
      cases j with
      | zero => rfl
      | succ s =>
        change intPolyCoeff (List.replicate r (0 : Int) ++ [(1 : Int)]) s =
          if s + 1 = r + 1 then 1 else 0
        rw [ih s]
        by_cases he : s = r
        · subst he; simp
        · simp [he]
  cases m with
  | zero => omega
  | succ k =>
    cases i with
    | zero => rfl
    | succ j =>
      change intPolyCoeff (List.replicate k (0 : Int) ++ [(1 : Int)]) j =
        if j + 1 = 0 then -2 else if j + 1 = k + 1 then 1 else 0
      rw [hrep k j]
      by_cases he : j = k
      · subst he; simp
      · simp [he]

/-- `HasExactIntDeg (xmSubTwoPoly m) m` for every `m ≥ 1`. -/
theorem xmSubTwoPoly_hasExactIntDeg {m : Nat} (hm : 1 ≤ m) :
    HasExactIntDeg (xmSubTwoPoly m) m := by
  refine ⟨?_, ?_⟩
  · rw [intPolyCoeff_xmSubTwoPoly hm m]
    have hne0 : m ≠ 0 := by omega
    simp [hne0]
  · intro k hk
    rw [intPolyCoeff_xmSubTwoPoly hm k]
    have h1 : k ≠ 0 := by omega
    have h2 : k ≠ m := by omega
    simp [h1, h2]

/-- Primality witness `IsPrimeNat 2`. -/
theorem isPrimeNat_two : IsPrimeNat 2 := by
  refine ⟨Nat.le_refl 2, ?_⟩
  intro d hd
  have hle : d ≤ 2 := Nat.le_of_dvd (by decide) hd
  have hge : 1 ≤ d := Nat.pos_of_ne_zero (by intro h0; subst h0; simp at hd)
  omega

/-- **Eisenstein Irreducibility of `Y^m - 2` over `ℚ` (`xmSubTwo_irreducible_over_Q`)**:
For **every** `m ≥ 1`, `Y^m - 2` admits no factorization in `ℚ[Y]` into factors of degrees `d₁, d₂ ≥ 1`. -/
theorem xmSubTwo_irreducible_over_Q {m : Nat} (hm : 1 ≤ m) :
    ∀ {U V : List Rat} {d₁ d₂ : Nat},
      1 ≤ d₁ → 1 ≤ d₂ →
      HasExactDeg U d₁ → HasExactDeg V d₂ →
      ¬ PolyEq (polyMul U V) (intPolyToRat (xmSubTwoPoly m)) := by
  refine eisenstein_irreducible_over_Q hm isPrimeNat_two (xmSubTwoPoly_hasExactIntDeg hm) ?_ ?_ ?_
  · rw [intPolyCoeff_xmSubTwoPoly hm m]
    have hm0 : m ≠ 0 := by omega
    simp only [hm0, ↓reduceIte]
    rintro ⟨q, hq⟩
    omega
  · intro k hk
    rw [intPolyCoeff_xmSubTwoPoly hm k]
    have hne : k ≠ m := by omega
    by_cases hk0 : k = 0
    · simp only [hk0, ↓reduceIte]
      exact ⟨-1, by omega⟩
    · simp only [hk0, hne, ↓reduceIte]
      exact ⟨0, by omega⟩
  · rw [intPolyCoeff_xmSubTwoPoly hm 0]
    simp only [↓reduceIte]
    rintro ⟨q, hq⟩
    change -2 = (4 : Int) * q at hq
    omega

/-! ### 3. Euclidean Division & Bézout in `ℚ[Y]` `⟹` Norm-Adjugate Anisotropy in `ℚ[Y]/(Y^m - 2)` -/

/-- Monomial `c * Y^k` in `List Rat`. -/
def ratMonomial (c : Rat) : Nat → List Rat
  | 0 => [c]
  | k + 1 => 0 :: ratMonomial c k

/-- Coefficient table of `ratMonomial c k`: `c` at `k`, `0` elsewhere. -/
theorem polyCoeff_ratMonomial (c : Rat) :
    ∀ (k i : Nat), polyCoeff (ratMonomial c k) i = if i = k then c else 0
  | 0, 0 => rfl
  | 0, _ + 1 => by simp [ratMonomial, polyCoeff]
  | k + 1, 0 => rfl
  | k + 1, j + 1 => by
    change polyCoeff (ratMonomial c k) j = if j + 1 = k + 1 then c else 0
    rw [polyCoeff_ratMonomial c k j]
    by_cases he : j = k
    · subst he; simp
    · simp [he]

/-- Multiplying `B : List Rat` by `ratMonomial c s` shifts coefficients by `s` and scales by `c`. -/
theorem polyCoeff_mul_ratMonomial (B : List Rat) (c : Rat) (s i : Nat) :
    polyCoeff (polyMul (ratMonomial c s) B) i =
      if s ≤ i then c * polyCoeff B (i - s) else 0 := by
  rw [polyCoeff_mul]
  by_cases hsi : s ≤ i
  · simp only [hsi, ↓reduceIte]
    have hind : ∀ N : Nat, s < N →
        finSum N (fun r => polyCoeff (ratMonomial c s) r * polyCoeff B (i - r)) =
          c * polyCoeff B (i - s) := by
      intro N hN
      induction N with
      | zero => omega
      | succ t ih =>
        rw [finSum_succ]
        by_cases he : t = s
        · subst he
          have hlow : finSum t (fun r => polyCoeff (ratMonomial c t) r * polyCoeff B (i - r)) = 0 := by
            have hz : finSum t (fun r => polyCoeff (ratMonomial c t) r * polyCoeff B (i - r)) =
                finSum t (fun _ => 0) := by
              refine finSum_congr t ?_
              intro r hr
              rw [polyCoeff_ratMonomial]
              have hne : r ≠ t := by omega
              simp [hne]
            rw [hz, finSum_const_zero]
          rw [hlow, polyCoeff_ratMonomial]
          simp; grind
        · rw [ih (by omega), polyCoeff_ratMonomial]
          have hne : t ≠ s := by omega
          simp [hne]; grind
    exact hind (i + 1) (by omega)
  · simp only [hsi, ↓reduceIte]
    have hz : finSum (i + 1) (fun r => polyCoeff (ratMonomial c s) r * polyCoeff B (i - r)) =
        finSum (i + 1) (fun _ => 0) := by
      refine finSum_congr (i + 1) ?_
      intro r _
      rw [polyCoeff_ratMonomial]
      have hne : r ≠ s := by omega
      simp [hne]
    rw [hz, finSum_const_zero]

/-- Commutativity of `polyMul`: `PolyEq (polyMul U V) (polyMul V U)`. -/
theorem polyMul_comm_eq (U V : List Rat) : PolyEq (polyMul U V) (polyMul V U) := by
  intro r
  rw [polyCoeff_mul, polyCoeff_mul]
  have hrev : ∀ (K : Nat) (g : Nat → Rat),
      finSum (K + 1) g = finSum (K + 1) (fun i => g (K - i)) := by
    intro K
    induction K with
    | zero => intro g; simp [finSum]
    | succ t iht =>
      intro g
      rw [finSum_succ, finSum_succ_left (t + 1)]
      rw [show t + 1 - 0 = t + 1 from rfl, iht g]
      have hc : finSum (t + 1) (fun i => g (t + 1 - (i + 1))) =
          finSum (t + 1) (fun i => g (t - i)) :=
        finSum_congr (t + 1) (fun i _ => congrArg g (by omega))
      rw [hc]; grind
  rw [hrev r]
  refine finSum_congr (r + 1) ?_
  intro i _
  rw [show r - (r - i) = i by omega]
  grind

/-- Left distributivity `PolyEq (polyMul A (polyAdd B C)) (polyAdd (polyMul A B) (polyMul A C))`. -/
theorem polyMul_add_right_eq (A B C : List Rat) :
    PolyEq (polyMul A (polyAdd B C)) (polyAdd (polyMul A B) (polyMul A C)) := by
  intro k
  rw [polyCoeff_add, polyCoeff_mul, polyCoeff_mul, polyCoeff_mul, ← finSum_add]
  refine finSum_congr (k + 1) ?_
  intro i _
  rw [polyCoeff_add]; grind

/-- Right distributivity `PolyEq (polyMul (polyAdd A B) C) (polyAdd (polyMul A C) (polyMul B C))`. -/
theorem polyMul_add_left_eq (A B C : List Rat) :
    PolyEq (polyMul (polyAdd A B) C) (polyAdd (polyMul A C) (polyMul B C)) := by
  intro k
  rw [polyMul_comm_eq, polyCoeff_add, polyMul_comm_eq A C, polyMul_comm_eq B C, ← polyCoeff_add]
  exact polyMul_add_right_eq C A B k

/-- Scale extraction `PolyEq (polyMul (polyScale c A) B) (polyScale c (polyMul A B))`. -/
theorem polyMul_scale_left_eq (c : Rat) (A B : List Rat) :
    PolyEq (polyMul (polyScale c A) B) (polyScale c (polyMul A B)) := by
  intro k
  rw [polyCoeff_scale, polyCoeff_mul, polyCoeff_mul, ← finSum_const_mul]
  refine finSum_congr (k + 1) ?_
  intro i _; rw [polyCoeff_scale]; grind

/-- Scale extraction on the right `PolyEq (polyMul A (polyScale c B)) (polyScale c (polyMul A B))`. -/
theorem polyMul_scale_right_eq (c : Rat) (A B : List Rat) :
    PolyEq (polyMul A (polyScale c B)) (polyScale c (polyMul A B)) := by
  intro k
  rw [polyMul_comm_eq, polyMul_scale_left_eq, polyCoeff_scale, polyMul_comm_eq B A, ← polyCoeff_scale]

/-- Associativity `PolyEq (polyMul (polyMul A B) C) (polyMul A (polyMul B C))`. -/
theorem polyMul_assoc_eq :
    ∀ (A B C : List Rat), PolyEq (polyMul (polyMul A B) C) (polyMul A (polyMul B C))
  | [], _, _ => fun _ => rfl
  | a :: as, B, C => by
    have hcons : ∀ (x : Rat) (X Y : List Rat),
        polyMul (x :: X) Y = polyAdd (polyScale x Y) (0 :: polyMul X Y) := fun _ _ _ => rfl
    have hshift : ∀ (X Y : List Rat) (k : Nat),
        polyCoeff (polyMul (0 :: X) Y) k = polyCoeff (0 :: polyMul X Y) k := by
      intro X Y k
      rw [hcons 0 X Y, polyCoeff_add, polyCoeff_scale]
      cases k <;> simp [polyCoeff] <;> grind
    intro k
    rw [hcons a as B, hcons a as (polyMul B C), polyMul_add_left_eq, polyCoeff_add, polyCoeff_add,
        polyMul_scale_left_eq, polyCoeff_scale, hshift]
    cases k with
    | zero => simp [polyCoeff]
    | succ j =>
      simp only [polyCoeff]
      rw [polyMul_assoc_eq as B C j]

/-- **Euclidean Polynomial Division in `ℚ[Y]` (`ratPoly_divMod`)**:
For any `B ∈ ℚ[Y]` with `HasExactDeg B dB` (`dB ≥ 1`) and any `A ∈ ℚ[Y]` with `PolyBoundedDeg A dA`,
there exist `Q, R ∈ ℚ[Y]` such that `PolyEq A (polyAdd (polyMul B Q) R)` and `PolyBoundedDeg R (dB - 1)`. -/
theorem ratPoly_divMod {B : List Rat} {dB : Nat} (hdB1 : 1 ≤ dB) (hB : HasExactDeg B dB) :
    ∀ (dA : Nat) {A : List Rat},
      PolyBoundedDeg A dA →
      ∃ Q R : List Rat,
        PolyEq A (polyAdd (polyMul B Q) R) ∧ PolyBoundedDeg R (dB - 1) := by
  intro dA
  induction dA with
  | zero =>
    intro A hA
    refine ⟨[], A, ?_, ?_⟩
    · intro k
      rw [polyCoeff_add]
      have hm0 : polyCoeff (polyMul B []) k = 0 := by
        rw [polyCoeff_mul]
        have hz : finSum (k + 1) (fun i => polyCoeff B i * polyCoeff [] (k - i)) =
            finSum (k + 1) (fun _ => 0) :=
          finSum_congr (k + 1) (fun _ _ => by simp [polyCoeff])
        rw [hz, finSum_const_zero]
      rw [hm0]; grind
    · intro k hk
      exact hA k (by omega)
  | succ s ih =>
    intro A hA
    by_cases hlow : s + 1 < dB
    · refine ⟨[], A, ?_, ?_⟩
      · intro k
        rw [polyCoeff_add]
        have hm0 : polyCoeff (polyMul B []) k = 0 := by
          rw [polyCoeff_mul]
          have hz : finSum (k + 1) (fun i => polyCoeff B i * polyCoeff [] (k - i)) =
              finSum (k + 1) (fun _ => 0) :=
            finSum_congr (k + 1) (fun _ _ => by simp [polyCoeff])
          rw [hz, finSum_const_zero]
        rw [hm0]; grind
      · intro k hk
        exact hA k (by omega)
    · let c_lead : Rat := polyCoeff A (s + 1) / polyCoeff B dB
      let M : List Rat := ratMonomial c_lead ((s + 1) - dB)
      let A' : List Rat := polyAdd A (polyScale (-1) (polyMul M B))
      have hA'_bd : PolyBoundedDeg A' s := by
        intro k hk
        unfold A'
        rw [polyCoeff_add, polyCoeff_scale, polyCoeff_mul_ratMonomial]
        by_cases hkeq : k = s + 1
        · subst hkeq
          have hle_d : s + 1 - dB ≤ s + 1 := by omega
          have hsub_d : s + 1 - (s + 1 - dB) = dB := by omega
          simp only [hle_d, ↓reduceIte, hsub_d]
          unfold c_lead
          rw [Rat.div_def]
          have hcan := Rat.inv_mul_cancel (polyCoeff B dB) hB.1
          calc polyCoeff A (s + 1) + -1 * ((polyCoeff A (s + 1) * (polyCoeff B dB)⁻¹) * polyCoeff B dB)
              = polyCoeff A (s + 1) + -1 * (polyCoeff A (s + 1) * ((polyCoeff B dB)⁻¹ * polyCoeff B dB)) := by grind
            _ = 0 := by rw [hcan]; grind
        · have hkgt : s + 1 < k := by omega
          rw [hA k hkgt]
          by_cases hle_d : s + 1 - dB ≤ k
          · simp only [hle_d, ↓reduceIte]
            rw [hB.2 (k - (s + 1 - dB)) (by omega)]
            grind
          · simp only [hle_d, ↓reduceIte]; grind
      rcases ih hA'_bd with ⟨Q', R, hA'_eq, hR_bd⟩
      refine ⟨polyAdd M Q', R, ?_, hR_bd⟩
      intro k
      have hk' := hA'_eq k
      unfold A' at hk'
      rw [polyCoeff_add, polyCoeff_scale, polyMul_comm_eq M B k] at hk'
      rw [polyCoeff_add] at hk'
      rw [polyCoeff_add, polyMul_add_right_eq B M Q' k, polyCoeff_add]
      grind

/-- **Euclidean Bézout GCD Theorem in `ℚ[Y]` (`ratPoly_bezout`)**:
For any `Q ∈ ℚ[Y]` with `HasExactDeg Q d` and any `F ∈ ℚ[Y]` with `PolyBoundedDeg F dF`,
there exist `G, S, T ∈ ℚ[Y]` and `dG ≤ d` such that:
1. `HasExactDeg G dG`,
2. `(∃ U₁, PolyEq F (polyMul G U₁))` and `(∃ U₂, PolyEq Q (polyMul G U₂))`,
3. `PolyEq G (polyAdd (polyMul S F) (polyMul T Q))`. -/
theorem ratPoly_bezout :
    ∀ (d : Nat) {Q : List Rat},
      HasExactDeg Q d →
      ∀ (dF : Nat) {F : List Rat},
        PolyBoundedDeg F dF →
        ∃ (G : List Rat) (dG : Nat) (S T : List Rat),
          dG ≤ d ∧
          HasExactDeg G dG ∧
          (∃ U₁ : List Rat, PolyEq F (polyMul G U₁)) ∧
          (∃ U₂ : List Rat, PolyEq Q (polyMul G U₂)) ∧
          PolyEq G (polyAdd (polyMul S F) (polyMul T Q)) := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro Q hQ dF F hF
    by_cases hd0 : d = 0
    · subst hd0
      let q₀ := polyCoeff Q 0
      have hq₀_ne : q₀ ≠ 0 := hQ.1
      have hQ_const : PolyEq Q [q₀] := by
        intro k
        cases k with
        | zero => rfl
        | succ j => exact hQ.2 (j + 1) (Nat.succ_pos j)
      refine ⟨Q, 0, [], [1], Nat.le_refl 0, hQ, ?_, ?_, ?_⟩
      · refine ⟨polyScale q₀⁻¹ F, ?_⟩
        intro k
        have hm := polyMul_congr hQ_const (polyEq_refl (polyScale q₀⁻¹ F)) k
        rw [hm, polyCoeff_mul]
        have h1 : finSum (k + 1) (fun i => polyCoeff [q₀] i * polyCoeff (polyScale q₀⁻¹ F) (k - i)) =
            q₀ * polyCoeff (polyScale q₀⁻¹ F) k := by
          rw [finSum_succ_left k]
          have htail : finSum k (fun i => polyCoeff [q₀] (i + 1) * polyCoeff (polyScale q₀⁻¹ F) (k - (i + 1))) = 0 := by
            have hz : finSum k (fun i => polyCoeff [q₀] (i + 1) * polyCoeff (polyScale q₀⁻¹ F) (k - (i + 1))) =
                finSum k (fun _ => 0) :=
              finSum_congr k (fun i _ => by cases i <;> simp [polyCoeff])
            rw [hz, finSum_const_zero]
          rw [htail]; simp [polyCoeff]; grind
        rw [h1, polyCoeff_scale, ← Rat.mul_assoc, Rat.mul_inv_cancel q₀ hq₀_ne, Rat.one_mul]
      · exact ⟨[1], fun k => by rw [polyMul_comm_eq Q [1] k]; exact (polyMul_one_left Q k).symm⟩
      · intro k
        rw [polyCoeff_add, polyMul_one_left Q k]
        change polyCoeff Q k = 0 + polyCoeff Q k
        grind
    · have hd1 : 1 ≤ d := by omega
      rcases ratPoly_divMod hd1 hQ dF hF with ⟨Qdiv, R, hdiv, hR_bd⟩
      by_cases hR_zero : ∀ k ≤ d - 1, polyCoeff R k = 0
      · have hR_all0 : PolyIsZero R := by
          intro k
          by_cases hle : k ≤ d - 1
          · exact hR_zero k hle
          · exact hR_bd k (by omega)
        refine ⟨Q, d, [], [1], Nat.le_refl d, hQ, ?_, ?_, ?_⟩
        · refine ⟨Qdiv, ?_⟩
          intro k
          rw [hdiv k, polyCoeff_add, hR_all0 k]
          grind
        · exact ⟨[1], fun k => by rw [polyMul_comm_eq Q [1] k]; exact (polyMul_one_left Q k).symm⟩
        · intro k
          rw [polyCoeff_add, polyMul_one_left Q k]
          change polyCoeff Q k = 0 + polyCoeff Q k
          grind
      · have hexR : ∃ k ≤ d - 1, polyCoeff R k ≠ 0 := by
          apply Classical.byContradiction
          intro hno
          apply hR_zero
          intro k hk
          apply Classical.byContradiction
          intro hne
          exact hno ⟨k, hk, hne⟩
        rcases exists_hasExactDeg_of_bounded (d - 1) R hR_bd hexR with ⟨dR, hdR_le, hR_deg⟩
        have hdR_lt : dR < d := by omega
        rcases ih dR hdR_lt hR_deg d hQ.2 with ⟨G, dG, S', T', hdG_le, hG_deg, ⟨U_Q, hQ_div⟩, ⟨U_R, hR_div⟩, hbez'⟩
        refine ⟨G, dG, T', polyAdd S' (polyScale (-1) (polyMul T' Qdiv)),
          Nat.le_trans hdG_le (by omega), hG_deg, ?_, ⟨U_Q, hQ_div⟩, ?_⟩
        · refine ⟨polyAdd (polyMul U_Q Qdiv) U_R, ?_⟩
          intro k
          rw [hdiv k, polyCoeff_add, polyMul_add_right_eq G _ _ k, polyCoeff_add]
          have h1 : polyCoeff (polyMul Q Qdiv) k = polyCoeff (polyMul G (polyMul U_Q Qdiv)) k := by
            have ha := polyMul_congr hQ_div (polyEq_refl Qdiv) k
            rw [ha]
            exact polyMul_assoc_eq G U_Q Qdiv k
          rw [h1, hR_div k]
        · intro k
          rw [hbez' k, polyCoeff_add, polyCoeff_add]
          have hR_sub : PolyEq R (polyAdd F (polyScale (-1) (polyMul Qdiv Q))) := by
            intro j
            have hj := hdiv j
            rw [polyCoeff_add, polyMul_comm_eq Q Qdiv j] at hj
            rw [polyCoeff_add, polyCoeff_scale]
            grind
          have hTR : polyCoeff (polyMul T' R) k =
              polyCoeff (polyMul T' F) k - polyCoeff (polyMul (polyMul T' Qdiv) Q) k := by
            rw [polyMul_congr (polyEq_refl T') hR_sub k,
                polyMul_add_right_eq, polyCoeff_add,
                polyMul_scale_right_eq, polyCoeff_scale,
                ← polyMul_assoc_eq T' Qdiv Q k]
            grind
          rw [hTR, polyMul_add_left_eq, polyCoeff_add, polyMul_scale_left_eq, polyCoeff_scale]
          grind

/-- Prefix truncation `U.take m` agrees with `U` on all indices whenever `PolyBoundedDeg U (m - 1)` (`1 ≤ m`). -/
theorem polyEq_take_of_bounded {m : Nat} (hm : 1 ≤ m) {U : List Rat}
    (hU : PolyBoundedDeg U (m - 1)) :
    PolyEq U (U.take m) := by
  have htake_coeff : ∀ (L : List Rat) (n k : Nat),
      polyCoeff (L.take n) k = if k < n then polyCoeff L k else 0 := by
    intro L
    induction L with
    | nil =>
      intro n k
      simp [polyCoeff]
    | cons x xs ih =>
      intro n k
      cases n with
      | zero => simp
      | succ r =>
        cases k with
        | zero => simp [polyCoeff]
        | succ j =>
          change polyCoeff (xs.take r) j = if j + 1 < r + 1 then polyCoeff xs j else 0
          rw [ih r j]
          by_cases hlt : j < r
          · have hlt1 : j + 1 < r + 1 := Nat.succ_lt_succ hlt
            simp [hlt, hlt1]
          · have hn1 : ¬ (j + 1 < r + 1) := by omega
            simp [hlt, hn1]
  intro k
  rw [htake_coeff U m k]
  by_cases hlt : k < m
  · simp [hlt]
  · simp only [hlt, ↓reduceIte]
    exact hU k (by omega)

/-- **Cleared-Denominator Inverse Modulo `Y^m - 2` (`xmSubTwo_cleared_mod_inverse`)**:
For every `m ≥ 1` and every `Q ∈ ℤ[Y]` with `IntPolyNonZero Q` and `∀ k ≥ m, intPolyCoeff Q k = 0`,
there exist `T_ℤ, H_ℤ ∈ ℤ[Y]` and `D : Nat` (`1 ≤ D`) with `∀ k ≥ m, intPolyCoeff T_ℤ k = 0` such that
`Q * T_ℤ = D + (Y^m - 2) * H_ℤ` in `ℤ[Y]`. -/
theorem xmSubTwo_cleared_mod_inverse {m : Nat} (hm : 1 ≤ m) {Q : List Int}
    (hQ_nz : IntPolyNonZero Q) (hQ_deg : ∀ k : Nat, m ≤ k → intPolyCoeff Q k = 0) :
    ∃ (T_int H_int : List Int) (D : Nat),
      1 ≤ D ∧
      (∀ k : Nat, m ≤ k → intPolyCoeff T_int k = 0) ∧
      (∀ k : Nat,
        intPolyCoeff (intPolyMul Q T_int) k =
          intPolyCoeff [(D : Int)] k + intPolyCoeff (intPolyMul (xmSubTwoPoly m) H_int) k) := by
  let F := xmSubTwoPoly m
  have hF_ideg := xmSubTwoPoly_hasExactIntDeg hm
  have hF_rdeg : HasExactDeg (intPolyToRat F) m := (hasExactIntDeg_iff_rat F m).mp hF_ideg
  have hQ_rbd : PolyBoundedDeg (intPolyToRat Q) (m - 1) := by
    intro k hk
    rw [← intPolyCoeff_cast_rat, hQ_deg k (by omega)]
    rfl
  have hexQ : ∃ k ≤ m - 1, polyCoeff (intPolyToRat Q) k ≠ 0 := by
    apply Classical.byContradiction
    intro hno
    apply hQ_nz
    intro k
    by_cases hle : k ≤ m - 1
    · apply Classical.byContradiction
      intro hne
      exact hno ⟨k, hle, hne⟩
    · exact hQ_rbd k (by omega)
  rcases exists_hasExactDeg_of_bounded (m - 1) (intPolyToRat Q) hQ_rbd hexQ with ⟨d, hd_le, hQ_rdeg⟩
  rcases ratPoly_bezout d hQ_rdeg m hF_rdeg.2 with ⟨G, dG, S, T, hdG_le, hG_deg, ⟨U₁, hF_div⟩, _, hbez⟩
  -- Show dG = 0 by Eisenstein irreducibility of F = Y^m - 2!
  have hdG0 : dG = 0 := by
    by_cases hdG_pos : 1 ≤ dG
    · exfalso
      have hU₁_bd : PolyBoundedDeg U₁ U₁.length := fun _ hk => polyCoeff_eq_zero_of_length_le U₁ (Nat.le_of_lt hk)
      have hexU₁ : ∃ k ≤ U₁.length, polyCoeff U₁ k ≠ 0 := by
        apply Classical.byContradiction
        intro hno
        apply hF_rdeg.1
        rw [hF_div m, polyCoeff_mul]
        have hz : finSum (m + 1) (fun i => polyCoeff G i * polyCoeff U₁ (m - i)) =
            finSum (m + 1) (fun _ => 0) := by
          refine finSum_congr (m + 1) ?_
          intro i _
          have hu0 : polyCoeff U₁ (m - i) = 0 := by
            by_cases hle : m - i ≤ U₁.length
            · apply Classical.byContradiction
              intro hne
              exact hno ⟨m - i, hle, hne⟩
            · exact hU₁_bd (m - i) (by omega)
          rw [hu0]; grind
        rw [hz, finSum_const_zero]
      rcases exists_hasExactDeg_of_bounded U₁.length U₁ hU₁_bd hexU₁ with ⟨dU, _, hU₁_deg⟩
      have hGU_deg : HasExactDeg (polyMul G U₁) (dG + dU) := hasExactDeg_mul hG_deg hU₁_deg
      have hF_deg2 : HasExactDeg (intPolyToRat F) (dG + dU) :=
        hasExactDeg_congr (polyEq_symm hF_div) hGU_deg
      have hsum_m : dG + dU = m := by
        by_cases hlt : dG + dU < m
        · exact absurd (hF_deg2.2 m hlt) hF_rdeg.1
        · by_cases hgt : m < dG + dU
          · exact absurd (hF_rdeg.2 (dG + dU) hgt) hF_deg2.1
          · omega
      have hdU1 : 1 ≤ dU := by omega
      exact xmSubTwo_irreducible_over_Q hm hdG_pos hdU1 hG_deg hU₁_deg (polyEq_symm hF_div)
    · omega
  subst hdG0
  let g₀ := polyCoeff G 0
  have hg₀_ne : g₀ ≠ 0 := hG_deg.1
  let S₁ := polyScale g₀⁻¹ S
  let T₁ := polyScale g₀⁻¹ T
  have hbez1 : PolyEq [1] (polyAdd (polyMul S₁ (intPolyToRat F)) (polyMul T₁ (intPolyToRat Q))) := by
    intro k
    have hk := hbez k
    rw [polyCoeff_add, polyMul_scale_left_eq, polyMul_scale_left_eq,
        polyCoeff_scale, polyCoeff_scale, ← Rat.mul_add, ← polyCoeff_add, ← hk]
    cases k with
    | zero =>
      simp only [polyCoeff]
      exact (Rat.inv_mul_cancel g₀ hg₀_ne).symm
    | succ j =>
      have h0 : polyCoeff G (j + 1) = 0 := hG_deg.2 (j + 1) (Nat.succ_pos j)
      rw [h0, Rat.mul_zero]
      cases j <;> rfl
  have hT₁_bd : PolyBoundedDeg T₁ T₁.length := fun _ hk => polyCoeff_eq_zero_of_length_le T₁ (Nat.le_of_lt hk)
  rcases ratPoly_divMod hm hF_rdeg T₁.length hT₁_bd with ⟨QT, R₀, hT₁_div, hR₀_bd⟩
  let T₀ := R₀.take m
  have hT₀_eq : PolyEq R₀ T₀ := polyEq_take_of_bounded hm hR₀_bd
  let H₀ := polyScale (-1) (polyAdd (polyMul QT (intPolyToRat Q)) S₁)
  have hmod_rat : PolyEq (polyMul (intPolyToRat Q) T₀)
      (polyAdd [1] (polyMul (intPolyToRat F) H₀)) := by
    intro k
    have hb := hbez1 k
    have hT_rep : PolyEq T₁ (polyAdd (polyMul (intPolyToRat F) QT) T₀) := by
      intro j
      rw [hT₁_div j, polyCoeff_add, polyCoeff_add, hT₀_eq j]
    have hTQ := polyMul_congr hT_rep (polyEq_refl (intPolyToRat Q)) k
    rw [polyMul_add_left_eq, polyCoeff_add,
        polyMul_assoc_eq (intPolyToRat F) QT (intPolyToRat Q) k,
        polyMul_comm_eq T₀ (intPolyToRat Q) k] at hTQ
    rw [polyCoeff_add, polyMul_comm_eq S₁ (intPolyToRat F) k, hTQ] at hb
    unfold H₀
    rw [polyCoeff_add, polyMul_scale_right_eq, polyCoeff_scale,
        polyMul_add_right_eq, polyCoeff_add]
    grind
  let DT := ratPolyCommonDen T₀
  let DH := ratPolyCommonDen H₀
  let D := DT * DH
  have hD_pos : 1 ≤ D := Nat.mul_pos (ratPolyCommonDen_pos T₀) (ratPolyCommonDen_pos H₀)
  let T_int := scaleRatPolyToInt D T₀
  let H_int := scaleRatPolyToInt D H₀
  have hT_dvd : ∀ r ∈ T₀, r.den ∣ D := fun r hr =>
    Nat.dvd_mul_right_of_dvd (den_dvd_ratPolyCommonDen T₀ r hr) DH
  have hH_dvd : ∀ r ∈ H₀, r.den ∣ D := fun r hr =>
    Nat.dvd_mul_left_of_dvd (den_dvd_ratPolyCommonDen H₀ r hr) DT
  have hT_rat : intPolyToRat T_int = polyScale ((D : Nat) : Rat) T₀ :=
    intPolyToRat_scaleRatPolyToInt T₀ D hT_dvd
  have hH_rat : intPolyToRat H_int = polyScale ((D : Nat) : Rat) H₀ :=
    intPolyToRat_scaleRatPolyToInt H₀ D hH_dvd
  have hT_len : T_int.length ≤ m := by
    rw [length_scaleRatPolyToInt]
    unfold T₀
    exact List.length_take_le m R₀
  refine ⟨T_int, H_int, D, hD_pos, ?_, ?_⟩
  · intro k hk
    exact intPolyCoeff_eq_zero_of_length_le T_int k (Nat.le_trans hT_len hk)
  · intro k
    have hr : ((intPolyCoeff (intPolyMul Q T_int) k : Int) : Rat) =
        (((intPolyCoeff [(D : Int)] k + intPolyCoeff (intPolyMul F H_int) k : Int) : Rat)) := by
      rw [intPolyCoeff_cast_rat, intPolyToRat_mul, hT_rat,
          polyMul_scale_right_eq ((D : Nat) : Rat) (intPolyToRat Q) T₀ k,
          polyCoeff_scale, hmod_rat k,
          polyCoeff_add, Rat.intCast_add, intPolyCoeff_cast_rat, intPolyCoeff_cast_rat,
          intPolyToRat_mul, hH_rat,
          polyMul_scale_right_eq ((D : Nat) : Rat) (intPolyToRat F) H₀ k,
          polyCoeff_scale, Rat.mul_add]
      have hDc : (((D : Int) : Rat)) = ((D : Nat) : Rat) := rfl
      cases k with
      | zero =>
        simp only [intPolyToRat, polyCoeff, hDc, Rat.mul_one]
      | succ j =>
        cases j <;> simp only [intPolyToRat, polyCoeff, Rat.mul_zero]
    exact congrArg Rat.num hr

/-- Regular representation matrix `M_Q` (`m × m`) of multiplication by `Q(Y)` in `ℤ[Y]/(Y^m - 2)`:
`M_Q(i, j) = q_{i - j}` if `j ≤ i`, and `2 * q_{m + i - j}` if `i < j`. -/
def multModXmSubTwo (m : Nat) (Q : List Int) (i j : Nat) : Int :=
  if j ≤ i then intPolyCoeff Q (i - j) else 2 * intPolyCoeff Q (m + i - j)

/-- Shift integer polynomial `P` by `Y^j` (`j` leading zeros). -/
def intPolyShift : Nat → List Int → List Int
  | 0, P => P
  | j + 1, P => 0 :: intPolyShift j P

/-- Coefficient formula for `intPolyShift j P`. -/
theorem intPolyCoeff_shift :
    ∀ (j : Nat) (P : List Int) (k : Nat),
      intPolyCoeff (intPolyShift j P) k =
        if j ≤ k then intPolyCoeff P (k - j) else 0
  | 0, _, _ => by simp [intPolyShift]
  | _ + 1, _, 0 => by simp [intPolyShift, intPolyCoeff]
  | j + 1, P, r + 1 => by
    change intPolyCoeff (intPolyShift j P) r =
      if j + 1 ≤ r + 1 then intPolyCoeff P ((r + 1) - (j + 1)) else 0
    rw [intPolyCoeff_shift j P r]
    have hsub : (r + 1) - (j + 1) = r - j := by omega
    rw [hsub]
    by_cases hle : j ≤ r
    · have hle1 : j + 1 ≤ r + 1 := Nat.succ_le_succ hle
      simp [hle, hle1]
    · have hn1 : ¬ (j + 1 ≤ r + 1) := by omega
      simp [hle, hn1]

/-- Multiplication distributes over `intPolyShift`:
`intPolyCoeff (intPolyMul A (intPolyShift j B)) k = intPolyCoeff (intPolyShift j (intPolyMul A B)) k`. -/
theorem intPolyCoeff_mul_shift_right (A B : List Int) (j k : Nat) :
    intPolyCoeff (intPolyMul A (intPolyShift j B)) k =
      intPolyCoeff (intPolyShift j (intPolyMul A B)) k := by
  have hrat_shift : ∀ (s : Nat) (P : List Int) (r : Nat),
      polyCoeff (intPolyToRat (intPolyShift s P)) r =
        polyCoeff (polyMul (ratMonomial 1 s) (intPolyToRat P)) r := by
    intro s P r
    rw [← intPolyCoeff_cast_rat, intPolyCoeff_shift, polyCoeff_mul_ratMonomial]
    by_cases hle : s ≤ r
    · simp [hle, intPolyCoeff_cast_rat]
    · simp [hle]
  have hr : ((intPolyCoeff (intPolyMul A (intPolyShift j B)) k : Int) : Rat) =
      ((intPolyCoeff (intPolyShift j (intPolyMul A B)) k : Int) : Rat) := by
    rw [intPolyCoeff_cast_rat, intPolyCoeff_cast_rat, intPolyToRat_mul,
        polyMul_congr (polyEq_refl _) (hrat_shift j B) k,
        hrat_shift j (intPolyMul A B) k,
        intPolyToRat_mul,
        ← polyMul_assoc_eq (intPolyToRat A) (ratMonomial 1 j) (intPolyToRat B) k,
        polyMul_congr (polyMul_comm_eq (intPolyToRat A) (ratMonomial 1 j)) (polyEq_refl _) k,
        polyMul_assoc_eq (ratMonomial 1 j) (intPolyToRat A) (intPolyToRat B) k]
  exact congrArg Rat.num hr

/-- Linear mod-`(Y^m - 2)` folding functional `ρ_{m, N}(P)(i) = ∑_{q=0}^{N-1} 2^q * P_{q m + i}`. -/
def modXmSubTwo (m N : Nat) (P : List Int) (i : Nat) : Int :=
  intFinSum N (fun q => ((2 : Int) ^ q) * intPolyCoeff P (q * m + i))

/-- Stabilization of `modXmSubTwo`: if `P_k = 0` for all `k ≥ N₁ * m` and `N₁ ≤ N₂`,
then `modXmSubTwo m N₂ P i = modXmSubTwo m N₁ P i`. -/
theorem modXmSubTwo_eq_of_deg_bound {m : Nat} (P : List Int) (i : Nat)
    {N₁ N₂ : Nat} (hN : N₁ ≤ N₂)
    (hvan : ∀ k : Nat, N₁ * m ≤ k → intPolyCoeff P k = 0) :
    modXmSubTwo m N₂ P i = modXmSubTwo m N₁ P i := by
  let d := N₂ - N₁
  have hN₂ : N₂ = N₁ + d := by omega
  rw [hN₂]
  induction d with
  | zero => rfl
  | succ s ih =>
    unfold modXmSubTwo at ih ⊢
    have hs : N₁ + (s + 1) = (N₁ + s) + 1 := by omega
    rw [hs, intFinSum_succ, ih]
    have hk : N₁ * m ≤ (N₁ + s) * m + i := by
      have hm1 : N₁ * m ≤ (N₁ + s) * m := Nat.mul_le_mul_right m (by omega)
      omega
    rw [hvan _ hk, Int.mul_zero, Int.add_zero]

/-- Additivity of `modXmSubTwo`: `ρ(A + B) = ρ(A) + ρ(B)`. -/
theorem modXmSubTwo_add (m N : Nat) (A B : List Int) (i : Nat) :
    modXmSubTwo m N (intPolyAdd A B) i = modXmSubTwo m N A i + modXmSubTwo m N B i := by
  unfold modXmSubTwo
  rw [← intFinSum_add]
  refine intFinSum_congr N ?_
  intro q _
  rw [intPolyCoeff_add, Int.mul_add]

/-- Scaling of `modXmSubTwo`: `ρ(c • A) = c * ρ(A)`. -/
theorem modXmSubTwo_scale (m N : Nat) (c : Int) (A : List Int) (i : Nat) :
    modXmSubTwo m N (intPolyScale c A) i = c * modXmSubTwo m N A i := by
  unfold modXmSubTwo
  rw [← intFinSum_const_mul]
  refine intFinSum_congr N ?_
  intro q _
  rw [intPolyCoeff_scale]
  grind

/-- Exact column characterization: if `Q_k = 0` for `k ≥ m`, then for `i, j < m`,
`modXmSubTwo m 2 (intPolyShift j Q) i = multModXmSubTwo m Q i j`. -/
theorem modXmSubTwo_shift_eq_entry {m : Nat} {Q : List Int}
    (hQ : ∀ k : Nat, m ≤ k → intPolyCoeff Q k = 0)
    {i j : Nat} (_hi : i < m) (hj : j < m) :
    modXmSubTwo m 2 (intPolyShift j Q) i = multModXmSubTwo m Q i j := by
  unfold modXmSubTwo multModXmSubTwo
  simp only [intFinSum, Nat.zero_mul, Nat.zero_add, Nat.one_mul, Int.pow_zero, Int.pow_succ,
             Int.one_mul, intPolyCoeff_shift]
  by_cases hji : j ≤ i
  · have hjm : j ≤ m + i := by omega
    simp only [hji, hjm, ↓reduceIte]
    rw [hQ (m + i - j) (by omega)]
    omega
  · have hjm : j ≤ m + i := by omega
    simp only [hji, hjm, ↓reduceIte]
    omega

/-- Telescoping annihilation of `(Y^m - 2) * W` under `modXmSubTwo`:
for `1 ≤ m` and `i < m`, `modXmSubTwo m (N + 1) (intPolyMul (xmSubTwoPoly m) W) i = -(2^(N+1)) * W_{N*m + i}`. -/
theorem modXmSubTwo_mul_xmSubTwo {m : Nat} (hm : 1 ≤ m) (W : List Int) {i : Nat} (hi : i < m) :
    ∀ N : Nat,
      modXmSubTwo m (N + 1) (intPolyMul (xmSubTwoPoly m) W) i =
        -(((2 : Int) ^ (N + 1)) * intPolyCoeff W (N * m + i)) := by
  -- First compute single coefficient `((Y^m - 2) * W)_k`
  have hcoeff_xm : ∀ k : Nat,
      intPolyCoeff (intPolyMul (xmSubTwoPoly m) W) k =
        -2 * intPolyCoeff W k + (if m ≤ k then intPolyCoeff W (k - m) else 0) := by
    intro k
    rw [intPolyCoeff_mul]
    by_cases hmk : m ≤ k
    · simp only [hmk, ↓reduceIte]
      rw [intFinSum_split_at (k + 1) 0 _ (Nat.succ_pos k)]
      have h0 : intPolyCoeff (xmSubTwoPoly m) 0 * intPolyCoeff W (k - 0) =
          -2 * intPolyCoeff W k := by
        rw [intPolyCoeff_xmSubTwoPoly hm 0]
        simp
      rw [h0]
      rw [intFinSum_split_at (k + 1) m
        (fun r => if r = 0 then 0 else intPolyCoeff (xmSubTwoPoly m) r * intPolyCoeff W (k - r))
        (by omega)]
      have hm0_ne : m ≠ 0 := by omega
      have hrest0 : intFinSum (k + 1) (fun r =>
          if r = m then 0 else if r = 0 then 0
          else intPolyCoeff (xmSubTwoPoly m) r * intPolyCoeff W (k - r)) = 0 := by
        have hz : intFinSum (k + 1) (fun r =>
            if r = m then 0 else if r = 0 then 0
            else intPolyCoeff (xmSubTwoPoly m) r * intPolyCoeff W (k - r)) =
            intFinSum (k + 1) (fun _ => 0) := by
          refine intFinSum_congr (k + 1) ?_
          intro r _
          by_cases hrm : r = m
          · simp [hrm]
          · by_cases hr0 : r = 0
            · simp [hr0]
            · simp only [hrm, hr0, ↓reduceIte]
              rw [intPolyCoeff_xmSubTwoPoly hm r]
              simp [hr0, hrm]
        rw [hz, intFinSum_const_zero]
      rw [hrest0, Int.add_zero]
      simp only [hm0_ne, ↓reduceIte, intPolyCoeff_xmSubTwoPoly hm m, Int.one_mul]
    · simp only [hmk, ↓reduceIte, Int.add_zero]
      rw [intFinSum_split_at (k + 1) 0 _ (Nat.succ_pos k)]
      have h0 : intPolyCoeff (xmSubTwoPoly m) 0 * intPolyCoeff W (k - 0) =
          -2 * intPolyCoeff W k := by
        rw [intPolyCoeff_xmSubTwoPoly hm 0]; simp
      rw [h0]
      have hrest0 : intFinSum (k + 1) (fun r =>
          if r = 0 then 0 else intPolyCoeff (xmSubTwoPoly m) r * intPolyCoeff W (k - r)) = 0 := by
        have hz : intFinSum (k + 1) (fun r =>
            if r = 0 then 0 else intPolyCoeff (xmSubTwoPoly m) r * intPolyCoeff W (k - r)) =
            intFinSum (k + 1) (fun _ => 0) := by
          refine intFinSum_congr (k + 1) ?_
          intro r hr
          by_cases hr0 : r = 0
          · simp [hr0]
          · have hrm : r ≠ m := by omega
            simp only [hr0, ↓reduceIte, intPolyCoeff_xmSubTwoPoly hm r, hrm, Int.zero_mul]
        rw [hz, intFinSum_const_zero]
      rw [hrest0, Int.add_zero]
  intro N
  induction N with
  | zero =>
    unfold modXmSubTwo
    simp only [intFinSum, Nat.zero_mul, Nat.zero_add, Int.pow_zero, Int.pow_succ, Int.one_mul]
    rw [hcoeff_xm i]
    have hnm : ¬ (m ≤ i) := by omega
    simp only [hnm, ↓reduceIte, Int.add_zero]
    omega
  | succ s ih =>
    unfold modXmSubTwo at ih ⊢
    rw [intFinSum_succ, ih, hcoeff_xm ((s + 1) * m + i)]
    have hge : m ≤ (s + 1) * m + i := by
      have h1 : 1 * m ≤ (s + 1) * m := Nat.mul_le_mul_right m (Nat.succ_pos s)
      omega
    have hsub : (s + 1) * m + i - m = s * m + i := by
      have hm_add : (s + 1) * m + i = (s * m + i) + m := by grind
      omega
    simp only [hge, ↓reduceIte, hsub, Int.pow_succ ((2 : Int)) (s + 1)]
    grind

/-- Decomposition of a degree-`< m` polynomial `T` into `∑_{k < m} T_k * Y^k` at every coefficient `r`. -/
theorem intPolyCoeff_decomp_shifts {m : Nat} {T : List Int}
    (hT : ∀ k : Nat, m ≤ k → intPolyCoeff T k = 0) (r : Nat) :
    intPolyCoeff T r =
      intFinSum m (fun k => intPolyCoeff T k * intPolyCoeff (intPolyShift k [(1 : Int)]) r) := by
  have hmono : ∀ k : Nat, intPolyCoeff (intPolyShift k [(1 : Int)]) r = if r = k then 1 else 0 := by
    intro k
    rw [intPolyCoeff_shift]
    by_cases hkr : k ≤ r
    · simp only [hkr, ↓reduceIte]
      by_cases he : r = k
      · subst he; simp [intPolyCoeff]
      · have hpos : 1 ≤ r - k := by omega
        cases hd : r - k with
        | zero => omega
        | succ u => cases u <;> simp [intPolyCoeff]; all_goals omega
    · have hne : r ≠ k := by omega
      simp [hkr, hne]
  by_cases hlt : r < m
  · rw [intFinSum_split_at m r _ hlt, hmono r]
    simp only [↓reduceIte, Int.mul_one]
    have hrest0 : intFinSum m (fun k =>
        if k = r then 0 else intPolyCoeff T k * intPolyCoeff (intPolyShift k [(1 : Int)]) r) = 0 := by
      have hz : intFinSum m (fun k =>
          if k = r then 0 else intPolyCoeff T k * intPolyCoeff (intPolyShift k [(1 : Int)]) r) =
          intFinSum m (fun _ => 0) := by
        refine intFinSum_congr m ?_
        intro k _
        by_cases he : k = r
        · simp [he]
        · have hne : r ≠ k := by omega
          simp [he, hmono k, hne]
      rw [hz, intFinSum_const_zero]
    rw [hrest0, Int.add_zero]
  · rw [hT r (by omega)]
    have hz : intFinSum m (fun k => intPolyCoeff T k * intPolyCoeff (intPolyShift k [(1 : Int)]) r) =
        intFinSum m (fun _ => 0) := by
      refine intFinSum_congr m ?_
      intro k hk
      have hne : r ≠ k := by omega
      rw [hmono k]; simp [hne]
    rw [hz, intFinSum_const_zero]

/-- Homomorphism law for `multModXmSubTwo`: if `Q_k = 0` and `T_k = 0` for `k ≥ m`, then for `N ≥ 2`
and `i, j < m`, `modXmSubTwo m N (intPolyShift j (intPolyMul Q T)) i = intMatMul m (M_Q) (M_T) i j`
whenever `N * m > 3 * m`. -/
theorem modXmSubTwo_mul_eq_intMatMul {m : Nat} (hm : 1 ≤ m) {Q T : List Int}
    (hQ : ∀ k : Nat, m ≤ k → intPolyCoeff Q k = 0)
    (hT : ∀ k : Nat, m ≤ k → intPolyCoeff T k = 0)
    {N : Nat} (hN : 3 ≤ N) {i j : Nat} (hi : i < m) (hj : j < m) :
    modXmSubTwo m N (intPolyShift j (intPolyMul Q T)) i =
      intMatMul m (multModXmSubTwo m Q) (multModXmSubTwo m T) i j := by
  let TJ := intPolyShift j T
  -- Note: intPolyShift j (Q * T) = Q * TJ, and modXmSubTwo m N (Q * TJ) = modXmSubTwo m 3 (Q * TJ)
  have hQTJ_van : ∀ r : Nat, 3 * m ≤ r → intPolyCoeff (intPolyShift j (intPolyMul Q T)) r = 0 := by
    intro r hr
    rw [intPolyCoeff_shift]
    by_cases hjr : j ≤ r
    · simp only [hjr, ↓reduceIte, intPolyCoeff_mul]
      have hz : intFinSum (r - j + 1) (fun u => intPolyCoeff Q u * intPolyCoeff T (r - j - u)) =
          intFinSum (r - j + 1) (fun _ => 0) := by
        refine intFinSum_congr (r - j + 1) ?_
        intro u _
        by_cases hum : m ≤ u
        · rw [hQ u hum, Int.zero_mul]
        · rw [hT (r - j - u) (by omega), Int.mul_zero]
      rw [hz, intFinSum_const_zero]
    · simp [hjr]
  rw [modXmSubTwo_eq_of_deg_bound _ i hN hQTJ_van]
  -- Reduce TJ = intPolyShift j T modulo Y^m - 2:
  -- Notice TJ_r = (∑_{k < m} M_T(k, j) Y^k)_r + ((Y^m - 2) * W_T)_r where W_T = ∑_{u < j} T_{m + u - j} Y^u!
  -- Even simpler: compute `modXmSubTwo m 3 (Q * Y^k)` directly for any `k < 2 * m`!
  have hQ_shift : ∀ k : Nat, k < 2 * m →
      modXmSubTwo m 3 (intPolyShift k Q) i =
        if k < m then multModXmSubTwo m Q i k
        else 2 * multModXmSubTwo m Q i (k - m) := by
    intro k hk
    by_cases hkm : k < m
    · simp only [hkm, ↓reduceIte]
      have hvan2 : ∀ r : Nat, 2 * m ≤ r → intPolyCoeff (intPolyShift k Q) r = 0 := by
        intro r hr
        rw [intPolyCoeff_shift]
        split
        · exact hQ (r - k) (by omega)
        · rfl
      rw [modXmSubTwo_eq_of_deg_bound _ i (by decide : 2 ≤ 3) hvan2]
      exact modXmSubTwo_shift_eq_entry hQ hi hkm
    · simp only [hkm, ↓reduceIte]
      let k' := k - m
      have hk'_lt : k' < m := by omega
      rw [← modXmSubTwo_shift_eq_entry hQ hi hk'_lt]
      unfold modXmSubTwo
      simp only [intFinSum, Nat.zero_mul, Nat.zero_add, Nat.one_mul, Int.pow_zero, Int.pow_succ,
                 Int.one_mul, intPolyCoeff_shift]
      have hn0 : ¬ (k ≤ i) := by omega
      have h1_iff : (k ≤ m + i) ↔ (k' ≤ i) := by unfold k'; omega
      have h2_le : k ≤ 2 * m + i := by omega
      have h2_k' : k' ≤ m + i := by unfold k'; omega
      have hsub1 : m + i - k = i - k' := by unfold k'; omega
      have hsub2 : 2 * m + i - k = m + i - k' := by unfold k'; omega
      simp only [hn0, ↓reduceIte, h2_le, h2_k', hsub2]
      by_cases hk'i : k' ≤ i
      · have hki : k ≤ m + i := h1_iff.mpr hk'i
        simp only [hki, hk'i, ↓reduceIte, hsub1]
        grind
      · have hnki : ¬ (k ≤ m + i) := fun h => hk'i (h1_iff.mp h)
        simp only [hnki, hk'i, ↓reduceIte]
        grind
  -- Expand `(Q * T) * Y^j` coefficientwise over `u < m` in `T_u`:
  have hcoeff_QTJ : ∀ r : Nat,
      intPolyCoeff (intPolyShift j (intPolyMul Q T)) r =
        intFinSum m (fun u => intPolyCoeff T u * intPolyCoeff (intPolyShift (u + j) Q) r) := by
    intro r
    rw [← intPolyCoeff_mul_shift_right Q T j r, intPolyCoeff_mul]
    -- Also expand RHS via `T = ∑_{u < m} T_u Y^u`, so `Y^j T = ∑_{u < m} T_u Y^{u+j}`
    have hTJ_decomp : ∀ s : Nat,
        intPolyCoeff (intPolyShift j T) s =
          intFinSum m (fun u => intPolyCoeff T u * intPolyCoeff (intPolyShift (u + j) [(1 : Int)]) s) := by
      intro s
      rw [intPolyCoeff_shift]
      by_cases hjs : j ≤ s
      · simp only [hjs, ↓reduceIte, intPolyCoeff_decomp_shifts hT (s - j)]
        refine intFinSum_congr m ?_
        intro u _
        rw [intPolyCoeff_shift, intPolyCoeff_shift]
        by_cases hus : u ≤ s - j
        · have huj : u + j ≤ s := by omega
          have hsub_eq : s - (u + j) = (s - j) - u := by omega
          simp [hus, huj, hsub_eq]
        · have hnuj : ¬ (u + j ≤ s) := by omega
          simp [hus, hnuj]
      · simp only [hjs, ↓reduceIte]
        have hz : intFinSum m (fun u => intPolyCoeff T u * intPolyCoeff (intPolyShift (u + j) [(1 : Int)]) s) =
            intFinSum m (fun _ => 0) := by
          refine intFinSum_congr m ?_
          intro u _
          rw [intPolyCoeff_shift]
          have hn : ¬ (u + j ≤ s) := by omega
          simp [hn]
        rw [hz, intFinSum_const_zero]
    have hconv : intFinSum (r + 1) (fun v => intPolyCoeff Q v * intPolyCoeff (intPolyShift j T) (r - v)) =
        intFinSum (r + 1) (fun v =>
          intFinSum m (fun u => intPolyCoeff T u *
            (intPolyCoeff Q v * intPolyCoeff (intPolyShift (u + j) [(1 : Int)]) (r - v)))) := by
      refine intFinSum_congr (r + 1) ?_
      intro v _
      rw [hTJ_decomp (r - v), ← intFinSum_const_mul]
      refine intFinSum_congr m ?_
      intro u _; grind
    rw [hconv, intFinSum_comm (r + 1) m]
    refine intFinSum_congr m ?_
    intro u _
    rw [intFinSum_const_mul, ← intPolyCoeff_mul, intPolyCoeff_mul_shift_right]
    have hQ1 : intPolyCoeff (intPolyMul Q [(1 : Int)]) (r - (u + j)) =
        intPolyCoeff Q (r - (u + j)) := by
      have hr1 : ((intPolyCoeff (intPolyMul Q [(1 : Int)]) (r - (u + j)) : Int) : Rat) =
          ((intPolyCoeff Q (r - (u + j)) : Int) : Rat) := by
        rw [intPolyCoeff_cast_rat, intPolyToRat_mul]
        change polyCoeff (polyMul (intPolyToRat Q) [1]) _ = _
        rw [polyMul_comm_eq _ [1], polyMul_one_left, ← intPolyCoeff_cast_rat]
      exact congrArg Rat.num hr1
    rw [intPolyCoeff_shift, intPolyCoeff_shift]
    by_cases hle : u + j ≤ r
    · simp [hle, hQ1]
    · simp [hle]
  -- Sum `2^q * coeff` over `q < 3` and commute `q < 3` with `u < m`!
  have hmod_sum : modXmSubTwo m 3 (intPolyShift j (intPolyMul Q T)) i =
      intFinSum m (fun u => intPolyCoeff T u * modXmSubTwo m 3 (intPolyShift (u + j) Q) i) := by
    unfold modXmSubTwo
    have hc : intFinSum 3 (fun q => (2 : Int) ^ q * intPolyCoeff (intPolyShift j (intPolyMul Q T)) (q * m + i)) =
        intFinSum 3 (fun q => intFinSum m (fun u =>
          intPolyCoeff T u * ((2 : Int) ^ q * intPolyCoeff (intPolyShift (u + j) Q) (q * m + i)))) := by
      refine intFinSum_congr 3 ?_
      intro q _
      rw [hcoeff_QTJ (q * m + i), ← intFinSum_const_mul]
      refine intFinSum_congr m ?_
      intro u _; grind
    rw [hc, intFinSum_comm 3 m]
    refine intFinSum_congr m ?_
    intro u _
    rw [← intFinSum_const_mul]
  rw [hmod_sum]
  -- Re-index `u < m` by `k = (u + j) mod m`:
  -- For `k < m`: if `j ≤ k`, `u = k - j` (`u + j = k < m`); if `k < j`, `u = m + k - j` (`u + j = m + k ≥ m`)!
  unfold intMatMul
  -- Bijection on `{0, ..., m - 1}`: `k ↦ if j ≤ k then k - j else m + k - j`
  -- Prove by splitting `u < m` at `m - j` (`u < m - j` vs `m - j ≤ u < m`) and `k < m` at `j` (`k < j` vs `j ≤ k < m`)!
  have hsplit_finSum : ∀ (A B : Nat) (g : Nat → Int),
      intFinSum (A + B) g = intFinSum A g + intFinSum B (fun r => g (A + r)) := by
    intro A B g
    induction B with
    | zero => simp [intFinSum]
    | succ s ih =>
      have hs : A + (s + 1) = (A + s) + 1 := by omega
      rw [hs, intFinSum_succ, intFinSum_succ, ih]
      omega
  have hm_split1 : m = (m - j) + j := by omega
  have hm_split2 : m = j + (m - j) := by omega
  conv => lhs; arg 1; rw [hm_split1]
  conv => rhs; arg 1; rw [hm_split2]
  rw [hsplit_finSum (m - j) j, hsplit_finSum j (m - j)]
  have hpart_low : intFinSum (m - j) (fun u =>
      intPolyCoeff T u * modXmSubTwo m 3 (intPolyShift (u + j) Q) i) =
      intFinSum (m - j) (fun r =>
        multModXmSubTwo m Q i (j + r) * multModXmSubTwo m T (j + r) j) := by
    refine intFinSum_congr (m - j) ?_
    intro u hu
    rw [hQ_shift (u + j) (by omega)]
    have hlt : u + j < m := by omega
    have hle : j ≤ j + u := by omega
    have hcomm_u : u + j = j + u := Nat.add_comm u j
    simp only [↓reduceIte, multModXmSubTwo, hle, hcomm_u]
    have hsub : j + u - j = u := by omega
    rw [hsub]
    grind
  have hpart_high : intFinSum j (fun r =>
      intPolyCoeff T (m - j + r) * modXmSubTwo m 3 (intPolyShift (m - j + r + j) Q) i) =
      intFinSum j (fun k =>
        multModXmSubTwo m Q i k * multModXmSubTwo m T k j) := by
    refine intFinSum_congr j ?_
    intro k hk
    have hsum_mj : m - j + k + j = m + k := by omega
    rw [hsum_mj, hQ_shift (m + k) (by omega)]
    have hnlt : ¬ (m + k < m) := by omega
    have hsub1 : m + k - m = k := by omega
    have hnle : ¬ (j ≤ k) := by omega
    have hidx : m - j + k = m + k - j := by omega
    simp only [hnlt, ↓reduceIte, hsub1, hidx]
    conv => rhs; arg 2; unfold multModXmSubTwo; simp only [hnle, ↓reduceIte]
    grind
  rw [hpart_low, hpart_high]
  omega

/-- **Anisotropy of the Norm Determinant in `ℚ[Y]/(Y^m - 2)` (`multModXmSubTwo_det_ne_zero`)**:
For **every** `m ≥ 1` and **every** `Q ∈ ℤ[Y]` with `IntPolyNonZero Q` and `∀ k ≥ m, intPolyCoeff Q k = 0`,
`intDet m (multModXmSubTwo m Q) ≠ 0` (and hence `1 ≤ (intDet m (multModXmSubTwo m Q)).natAbs`). -/
theorem multModXmSubTwo_det_ne_zero {m : Nat} (hm : 1 ≤ m) {Q : List Int}
    (hQ_nz : IntPolyNonZero Q) (hQ_deg : ∀ k : Nat, m ≤ k → intPolyCoeff Q k = 0) :
    intDet m (multModXmSubTwo m Q) ≠ 0 := by
  rcases xmSubTwo_cleared_mod_inverse hm hQ_nz hQ_deg with ⟨T_int, H_int, D, hD_pos, hT_deg, hmod_eq⟩
  let N : Nat := H_int.length + m + 4
  have hN3 : 3 ≤ N := by unfold N; omega
  have hmat_eq : intDet m (intMatMul m (multModXmSubTwo m Q) (multModXmSubTwo m T_int)) =
      intDet m (fun i j => if i = j then (D : Int) else 0) := by
    refine intDet_congr m ?_
    intro i hi j hj
    rw [← modXmSubTwo_mul_eq_intMatMul hm hQ_deg hT_deg hN3 hi hj]
    -- Show `intPolyShift j (Q * T_int)` and `intPolyShift j ([D] + (Y^m - 2) * H_int)` have identical coeffs!
    have hshift_eq : modXmSubTwo m N (intPolyShift j (intPolyMul Q T_int)) i =
        modXmSubTwo m N (intPolyAdd (intPolyShift j [(D : Int)])
          (intPolyMul (xmSubTwoPoly m) (intPolyShift j H_int))) i := by
      unfold modXmSubTwo
      refine intFinSum_congr N ?_
      intro q _
      refine congrArg ((2 : Int) ^ q * ·) ?_
      rw [intPolyCoeff_add, intPolyCoeff_mul_shift_right, intPolyCoeff_shift,
          intPolyCoeff_shift, intPolyCoeff_shift]
      by_cases hle : j ≤ q * m + i
      · simp only [hle, ↓reduceIte, hmod_eq (q * m + i - j)]
      · simp [hle]
    rw [hshift_eq, modXmSubTwo_add]
    -- Second term vanishes by telescoping!
    have hN_split : N = (H_int.length + m + 3) + 1 := by unfold N; omega
    have hvan_H : modXmSubTwo m N (intPolyMul (xmSubTwoPoly m) (intPolyShift j H_int)) i = 0 := by
      rw [hN_split, modXmSubTwo_mul_xmSubTwo hm (intPolyShift j H_int) hi (H_int.length + m + 3)]
      have hlen_gt : (intPolyShift j H_int).length ≤ (H_int.length + m + 3) * m + i := by
        have hsh_len : ∀ (s : Nat) (L : List Int), (intPolyShift s L).length = L.length + s := by
          intro s L; induction s with
          | zero => simp [intPolyShift]
          | succ u ih => simp [intPolyShift, ih]; omega
        rw [hsh_len]
        have hm1 : H_int.length + m + 3 ≤ (H_int.length + m + 3) * m := by
          have := Nat.mul_le_mul_left (H_int.length + m + 3) hm
          rw [Nat.mul_one] at this; exact this
        omega
      rw [intPolyCoeff_eq_zero_of_length_le _ _ hlen_gt]
      simp
    rw [hvan_H, Int.add_zero]
    -- First term is `modXmSubTwo m N (intPolyShift j [D]) i = if i = j then D else 0`!
    have hD_van : ∀ r : Nat, 1 * m ≤ r → intPolyCoeff (intPolyShift j [(D : Int)]) r = 0 := by
      intro r hr
      rw [intPolyCoeff_shift]
      by_cases hle : j ≤ r
      · simp only [hle, ↓reduceIte]
        have hpos : 1 ≤ r - j := by omega
        cases hd : r - j with
        | zero => omega
        | succ u => cases u <;> rfl
      · simp [hle]
    rw [modXmSubTwo_eq_of_deg_bound _ i (by unfold N; omega : 1 ≤ N) hD_van]
    unfold modXmSubTwo
    simp only [intFinSum, Nat.zero_mul, Nat.zero_add, Int.pow_zero, Int.one_mul, intPolyCoeff_shift]
    by_cases hij : i = j
    · subst hij; simp [intPolyCoeff]
    · by_cases hji : j ≤ i
      · simp only [hji, ↓reduceIte, hij]
        cases hd : i - j with
        | zero => omega
        | succ u => cases u <;> rfl
      · simp [hji, hij]
  rw [intDet_mul, intDet_diag_const] at hmat_eq
  intro hdet0
  rw [hdet0, Int.zero_mul] at hmat_eq
  have hDm_pos : (0 : Int) < (D : Int) ^ m := by
    have hDp : (0 : Int) < (D : Int) := by omega
    have hpow : ∀ e : Nat, (0 : Int) < (D : Int) ^ e := by
      intro e; induction e with
      | zero => rw [Int.pow_zero]; decide
      | succ r ihr => rw [Int.pow_succ]; exact Int.mul_pos ihr hDp
    exact hpow m
  omega

/-- Evaluation of a degree-`< m` integer polynomial `Q` as `∑_{k < m} Q_k y^k`. -/
theorem evalIntPoly_eq_finSum_of_deg_lt (Q : List Int) (y : Rat) :
    ∀ m : Nat,
      (∀ k : Nat, m ≤ k → intPolyCoeff Q k = 0) →
      evalIntPoly Q y = finSum m (fun k => ((intPolyCoeff Q k : Int) : Rat) * ratPow y k) := by
  induction Q with
  | nil =>
    intro m _
    have hz : finSum m (fun k => ((intPolyCoeff [] k : Int) : Rat) * ratPow y k) =
        finSum m (fun _ => 0) :=
      finSum_congr m (fun _ _ => by simp [intPolyCoeff])
    rw [hz, finSum_const_zero]
    rfl
  | cons c cs ih =>
    intro m hvan
    cases m with
    | zero =>
      have hc0 : c = 0 := hvan 0 (Nat.zero_le 0)
      have hcs0 : evalIntPoly cs y = 0 := by
        have h := ih 0 (fun k _ => hvan (k + 1) (Nat.zero_le _))
        simp [finSum] at h
        exact h
      simp only [evalIntPoly, hc0, hcs0, finSum]; grind
    | succ s =>
      rw [finSum_succ_left s]
      simp only [evalIntPoly, intPolyCoeff, ratPow]
      rw [ih s (fun k hk => hvan (k + 1) (Nat.succ_le_succ hk))]
      have hpow_shift : finSum s (fun k => ((intPolyCoeff cs k : Int) : Rat) * (y * ratPow y k)) =
          y * finSum s (fun k => ((intPolyCoeff cs k : Int) : Rat) * ratPow y k) := by
        rw [← finSum_const_mul]
        refine finSum_congr s (fun _ _ => by grind)
      rw [hpow_shift]
      grind

/-- Adjugate auxiliary polynomial `A_Q(y) = ∑_{j=0}^{m-1} C_Q(j, 0) * y^j`. -/
def adjPolyA (m : Nat) (Q : List Int) (y : Rat) : Rat :=
  finSum m (fun j => ((intAdjugate (m - 1) (multModXmSubTwo m Q) j 0 : Int) : Rat) * ratPow y j)

/-- Adjugate remainder polynomial `B_Q(y) = ∑_{j=0}^{m-1} C_Q(j, 0) * (∑_{i=0}^{j-1} Q_{m + i - j} y^i)`. -/
def adjPolyB (m : Nat) (Q : List Int) (y : Rat) : Rat :=
  finSum m (fun j =>
    ((intAdjugate (m - 1) (multModXmSubTwo m Q) j 0 : Int) : Rat) *
      finSum j (fun i => ((intPolyCoeff Q (m + i - j) : Int) : Rat) * ratPow y i))

/-- **Exact Norm-Adjugate Evaluation Identity (`adjugate_mod_xmSubTwo_eval_id`)**:
For every `m ≥ 1`, every `Q ∈ ℤ[Y]` with `∀ k ≥ m, intPolyCoeff Q k = 0`, and every `y ∈ ℚ`,
`(intDet m (multModXmSubTwo m Q) : Rat) = evalIntPoly Q y * adjPolyA m Q y - (y^m - 2) * adjPolyB m Q y`. -/
theorem adjugate_mod_xmSubTwo_eval_id {m : Nat} (hm : 1 ≤ m) {Q : List Int}
    (hQ_deg : ∀ k : Nat, m ≤ k → intPolyCoeff Q k = 0) (y : Rat) :
    ((intDet m (multModXmSubTwo m Q) : Int) : Rat) =
      evalIntPoly Q y * adjPolyA m Q y - (ratPow y m - 2) * adjPolyB m Q y := by
  let MQ := multModXmSubTwo m Q
  let CQ := intAdjugate (m - 1) MQ
  -- Column-eigenvector identity: for every `j < m`,
  -- `∑_{i < m} MQ(i, j) * y^i = evalIntPoly Q y * y^j - (y^m - 2) * ∑_{i < j} Q_{m + i - j} * y^i`.
  have hcol_id : ∀ j : Nat, j < m →
      finSum m (fun i => ((MQ i j : Int) : Rat) * ratPow y i) =
        evalIntPoly Q y * ratPow y j -
          (ratPow y m - 2) * finSum j (fun i => ((intPolyCoeff Q (m + i - j) : Int) : Rat) * ratPow y i) := by
    intro j hj
    have hsplit_rat : ∀ (A B : Nat) (g : Nat → Rat),
        finSum (A + B) g = finSum A g + finSum B (fun r => g (A + r)) := by
      intro A B g
      induction B with
      | zero => simp [finSum]; grind
      | succ s ih =>
        have hs : A + (s + 1) = (A + s) + 1 := by omega
        rw [hs, finSum_succ, finSum_succ, ih]; grind
    have hm_eq1 : m = j + (m - j) := by omega
    have hm_eq2 : m = (m - j) + j := by omega
    have hlhs_split : finSum m (fun i => ((MQ i j : Int) : Rat) * ratPow y i) =
        finSum j (fun i => ((MQ i j : Int) : Rat) * ratPow y i) +
        finSum (m - j) (fun k => ((MQ (j + k) j : Int) : Rat) * ratPow y (j + k)) := by
      conv => lhs; arg 1; rw [hm_eq1]
      exact hsplit_rat j (m - j) _
    rw [hlhs_split, evalIntPoly_eq_finSum_of_deg_lt Q y m hQ_deg]
    have hQ_split : finSum m (fun k => ((intPolyCoeff Q k : Int) : Rat) * ratPow y k) =
        finSum (m - j) (fun k => ((intPolyCoeff Q k : Int) : Rat) * ratPow y k) +
        finSum j (fun i => ((intPolyCoeff Q ((m - j) + i) : Int) : Rat) * ratPow y ((m - j) + i)) := by
      conv => lhs; arg 1; rw [hm_eq2]
      exact hsplit_rat (m - j) j _
    rw [hQ_split]
    have hpow_add : ∀ a b : Nat, ratPow y (a + b) = ratPow y a * ratPow y b := by
      intro a b
      induction a with
      | zero => simp [ratPow]
      | succ s ih =>
        have hs : (s + 1) + b = (s + b) + 1 := by omega
        rw [hs]
        change y * ratPow y (s + b) = (y * ratPow y s) * ratPow y b
        rw [ih]; grind
    have hhigh_eq : finSum (m - j) (fun k => ((MQ (j + k) j : Int) : Rat) * ratPow y (j + k)) =
        finSum (m - j) (fun k => ((intPolyCoeff Q k : Int) : Rat) * ratPow y k) * ratPow y j := by
      rw [Rat.mul_comm, ← finSum_const_mul]
      refine finSum_congr (m - j) ?_
      intro k _
      unfold MQ multModXmSubTwo
      have hle : j ≤ j + k := by omega
      have hsub : j + k - j = k := by omega
      simp only [hle, ↓reduceIte, hsub, hpow_add j k]
      grind
    have hlow_eq : finSum j (fun i => ((MQ i j : Int) : Rat) * ratPow y i) =
        finSum j (fun i => ((intPolyCoeff Q ((m - j) + i) : Int) : Rat) * ratPow y ((m - j) + i)) * ratPow y j -
          (ratPow y m - 2) * finSum j (fun i => ((intPolyCoeff Q (m + i - j) : Int) : Rat) * ratPow y i) := by
      have hm1 : finSum j (fun i => ((intPolyCoeff Q ((m - j) + i) : Int) : Rat) * ratPow y ((m - j) + i)) * ratPow y j =
          finSum j (fun i => ((intPolyCoeff Q (m + i - j) : Int) : Rat) * (ratPow y m * ratPow y i)) := by
        rw [Rat.mul_comm, ← finSum_const_mul]
        refine finSum_congr j ?_
        intro i _
        have hidx : (m - j) + i = m + i - j := by omega
        have hp : ratPow y j * ratPow y ((m - j) + i) = ratPow y m * ratPow y i := by
          rw [← hpow_add j ((m - j) + i), ← hpow_add m i]
          exact congrArg (ratPow y) (by omega)
        calc ratPow y j * (((intPolyCoeff Q ((m - j) + i) : Int) : Rat) * ratPow y ((m - j) + i))
            = ((intPolyCoeff Q (m + i - j) : Int) : Rat) * (ratPow y j * ratPow y ((m - j) + i)) := by
              rw [hidx]; grind
          _ = _ := by rw [hp]
      rw [hm1, ← finSum_const_mul]
      have hsub_sum : ∀ (L : Nat) (f g : Nat → Rat),
          finSum L f - finSum L g = finSum L (fun i => f i - g i) := by
        intro L f g; induction L with
        | zero => simp [finSum]; grind
        | succ s ih => simp only [finSum_succ, ← ih]; grind
      rw [hsub_sum]
      refine finSum_congr j ?_
      intro i hi
      unfold MQ multModXmSubTwo
      have hnle : ¬ (j ≤ i) := by omega
      simp only [hnle, ↓reduceIte, Rat.intCast_mul]
      have h2 : (((2 : Int) : Rat)) = 2 := rfl
      rw [h2]
      grind
    rw [hhigh_eq, hlow_eq]
    grind
  -- Now sum `hcol_id j` weighted by `CQ j 0` over `j < m` and apply `intMul_intAdjugate_right`!
  have hsum_comm_rat : ∀ (A B : Nat) (F : Nat → Nat → Rat),
      finSum A (fun j => finSum B (fun i => F i j)) =
      finSum B (fun i => finSum A (fun j => F i j)) := by
    intro A B F
    induction A with
    | zero =>
      simp only [finSum]
      have hz : finSum B (fun _ => (0 : Rat)) = 0 := finSum_const_zero B
      exact hz.symm
    | succ s ih =>
      rw [finSum_succ, ih, ← finSum_add]
      refine finSum_congr B (fun i _ => by rw [finSum_succ])
  have hlhs_adj :
      finSum m (fun j => ((CQ j 0 : Int) : Rat) * finSum m (fun i => ((MQ i j : Int) : Rat) * ratPow y i)) =
        ((intDet m MQ : Int) : Rat) := by
    have h1 : finSum m (fun j => ((CQ j 0 : Int) : Rat) * finSum m (fun i => ((MQ i j : Int) : Rat) * ratPow y i)) =
        finSum m (fun j => finSum m (fun i => (((MQ i j * CQ j 0 : Int) : Rat)) * ratPow y i)) := by
      refine finSum_congr m ?_
      intro j _
      rw [← finSum_const_mul]
      refine finSum_congr m (fun i _ => by rw [Rat.intCast_mul]; grind)
    rw [h1, hsum_comm_rat m m]
    have h2 : finSum m (fun i => finSum m (fun j => (((MQ i j * CQ j 0 : Int) : Rat)) * ratPow y i)) =
        finSum m (fun i => (((intFinSum m (fun j => MQ i j * CQ j 0) : Int) : Rat)) * ratPow y i) := by
      refine finSum_congr m ?_
      intro i _
      have hcast : ∀ K : Nat,
          finSum K (fun j => (((MQ i j * CQ j 0 : Int) : Rat)) * ratPow y i) =
            (((intFinSum K (fun j => MQ i j * CQ j 0) : Int) : Rat)) * ratPow y i := by
        intro K; induction K with
        | zero => simp [finSum, intFinSum]
        | succ s ih => rw [finSum_succ, intFinSum_succ, Rat.intCast_add, ih]; grind
      exact hcast m
    rw [h2]
    cases m with
    | zero => omega
    | succ k =>
      rw [finSum_succ_left k]
      have h00 := intMul_intAdjugate_right k MQ (r₁ := 0) (r₂ := 0) (Nat.succ_pos k) (Nat.succ_pos k)
      change intFinSum (k + 1) (fun j => MQ 0 j * CQ j 0) = if 0 = 0 then intDet (k + 1) MQ else 0 at h00
      simp only [↓reduceIte] at h00
      have htail0 : finSum k (fun i =>
          (((intFinSum (k + 1) (fun j => MQ (i + 1) j * CQ j 0) : Int) : Rat)) * ratPow y (i + 1)) = 0 := by
        have hz : finSum k (fun i =>
            (((intFinSum (k + 1) (fun j => MQ (i + 1) j * CQ j 0) : Int) : Rat)) * ratPow y (i + 1)) =
            finSum k (fun _ => 0) := by
          refine finSum_congr k ?_
          intro i hi
          have hi0 := intMul_intAdjugate_right k MQ (r₁ := i + 1) (r₂ := 0) (Nat.succ_lt_succ hi) (Nat.succ_pos k)
          change intFinSum (k + 1) (fun j => MQ (i + 1) j * CQ j 0) =
            if i + 1 = 0 then intDet (k + 1) MQ else 0 at hi0
          have hne : i + 1 ≠ 0 := by omega
          simp only [hne, ↓reduceIte] at hi0
          rw [hi0]
          change (0 : Rat) * _ = 0
          grind
        rw [hz, finSum_const_zero]
      rw [h00, htail0]
      simp [ratPow]
      grind
  rw [← hlhs_adj]
  have hrhs_adj :
      finSum m (fun j => ((CQ j 0 : Int) : Rat) * finSum m (fun i => ((MQ i j : Int) : Rat) * ratPow y i)) =
        evalIntPoly Q y * adjPolyA m Q y - (ratPow y m - 2) * adjPolyB m Q y := by
    have hsub_sum : ∀ (L : Nat) (f g : Nat → Rat),
        finSum L f - finSum L g = finSum L (fun j => f j - g j) := by
      intro L f g; induction L with
      | zero => simp [finSum]; grind
      | succ s ih => simp only [finSum_succ, ← ih]; grind
    unfold adjPolyA adjPolyB
    rw [← finSum_const_mul, ← finSum_const_mul, hsub_sum]
    refine finSum_congr m ?_
    intro j hj
    rw [hcol_id j hj]
    change ((CQ j 0 : Int) : Rat) * _ =
      evalIntPoly Q y * (((CQ j 0 : Int) : Rat) * ratPow y j) -
      (ratPow y m - 2) * (((CQ j 0 : Int) : Rat) *
        finSum j (fun i => ((intPolyCoeff Q (m + i - j) : Int) : Rat) * ratPow y i))
    grind
  exact hrhs_adj

/-- Explicit upper bound on `|adjPolyA m Q y|` for `1 ≤ m` and `0 ≤ y ≤ 2`:
`|adjPolyA m Q y| ≤ (m * 2^(m - 1) * (m - 1)! * 2^(m - 1)) * (intPolyHeight Q)^(m - 1)`. -/
theorem adjPolyA_abs_le_on_two {m : Nat} (hm : 1 ≤ m) (Q : List Int) {y : Rat}
    (hy0 : (0 : Rat) ≤ y) (hy2 : y ≤ 2) :
    ratAbs (adjPolyA m Q y) ≤
      (((m * factNat (m - 1) * 4 ^ (m - 1) : Nat) : Rat)) *
        ratPow ((intPolyHeight Q : Nat) : Rat) (m - 1) := by
  let H := intPolyHeight Q
  have hMQ_le : ∀ r c, r < m → c < m → (multModXmSubTwo m Q r c).natAbs ≤ 2 * H := by
    intro r c _ _
    unfold multModXmSubTwo
    split
    · have h1 := intPolyCoeff_natAbs_le_height Q (r - c)
      unfold H; omega
    · rw [Int.natAbs_mul]
      have h1 := intPolyCoeff_natAbs_le_height Q (m + r - c)
      have h2 : ((2 : Int)).natAbs = 2 := rfl
      rw [h2]
      exact Nat.mul_le_mul_left 2 h1
  have hy_pow_le : ∀ j : Nat, j < m → ratAbs (ratPow y j) ≤ ((2 ^ (m - 1) : Nat) : Rat) := by
    intro j hj
    have hpow_b : ∀ k : Nat, (0 : Rat) ≤ ratPow y k ∧ ratPow y k ≤ ((2 ^ k : Nat) : Rat) := by
      intro k; induction k with
      | zero => simp [ratPow]; decide
      | succ s ih =>
        rcases ih with ⟨ih0, ih2⟩
        change (0 : Rat) ≤ y * ratPow y s ∧ y * ratPow y s ≤ ((2 ^ (s + 1) : Nat) : Rat)
        refine ⟨Rat.mul_nonneg hy0 ih0, ?_⟩
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ s) 2, Rat.natCast_mul]
        have h2c : (((2 : Nat) : Rat)) = 2 := rfl
        rw [h2c]
        exact rat_mul_le_mul hy2 ih2 hy0 (Rat.natCast_le_natCast.mpr (Nat.zero_le _))
    rcases hpow_b j with ⟨hp0, hp2⟩
    rw [ratAbs_of_nonneg hp0]
    exact Rat.le_trans hp2 (Rat.natCast_le_natCast.mpr (nat_pow_mono_exp (by decide) (by omega)))
  let M_term : Nat := 2 ^ (m - 1) * (factNat (m - 1) * (2 * H) ^ (m - 1))
  have hsum_le : ∀ K : Nat, K ≤ m →
      ratAbs (finSum K (fun j => ((intAdjugate (m - 1) (multModXmSubTwo m Q) j 0 : Int) : Rat) * ratPow y j)) ≤
        (((K * M_term : Nat) : Rat)) := by
    intro K hKm
    induction K with
    | zero =>
      simp only [finSum, Nat.zero_mul]
      have ha0 : ratAbs 0 = 0 := by unfold ratAbs; split <;> grind
      rw [ha0]; exact Rat.le_refl
    | succ s ih =>
      rw [finSum_succ]
      have htri := ratAbs_add
        (finSum s (fun j => ((intAdjugate (m - 1) (multModXmSubTwo m Q) j 0 : Int) : Rat) * ratPow y j))
        (((intAdjugate (m - 1) (multModXmSubTwo m Q) s 0 : Int) : Rat) * ratPow y s)
      have ih_s := ih (by omega)
      rw [ratAbs_mul, ratAbs_intCast] at htri
      have hadj_le := intAdjugate_natAbs_le hm (multModXmSubTwo m Q) hMQ_le (by omega : s < m) hm
      have hyp_le := hy_pow_le s (by omega)
      have hprod_le : (((intAdjugate (m - 1) (multModXmSubTwo m Q) s 0).natAbs : Nat) : Rat) *
          ratAbs (ratPow y s) ≤ ((M_term : Nat) : Rat) := by
        have hm1 := rat_mul_le_mul
          (Rat.natCast_le_natCast.mpr hadj_le)
          hyp_le
          (Rat.natCast_le_natCast.mpr (Nat.zero_le _))
          (Rat.natCast_le_natCast.mpr (Nat.zero_le _))
        have hM_eq : ((factNat (m - 1) * (2 * H) ^ (m - 1) : Nat) : Rat) *
            ((2 ^ (m - 1) : Nat) : Rat) = ((M_term : Nat) : Rat) := by
          rw [← Rat.natCast_mul]
          unfold M_term
          exact congrArg (fun x : Nat => (x : Rat)) (Nat.mul_comm _ _)
        rw [hM_eq] at hm1
        exact hm1
      have hadd_M : ((s * M_term : Nat) : Rat) + ((M_term : Nat) : Rat) =
          (((s + 1) * M_term : Nat) : Rat) := by
        rw [← Rat.natCast_add]
        exact congrArg (fun x : Nat => (x : Rat)) (by grind)
      grind
  unfold adjPolyA
  have htop := hsum_le m (Nat.le_refl m)
  have hpow_mul : ∀ (a b k : Nat), (a * b) ^ k = a ^ k * b ^ k := by
    intro a b k; induction k with
    | zero => rfl
    | succ r ihr => simp only [Nat.pow_succ, ihr]; grind
  have h4_eq : m * M_term = (m * factNat (m - 1) * 4 ^ (m - 1)) * H ^ (m - 1) := by
    unfold M_term
    rw [hpow_mul 2 H (m - 1)]
    have h22 : ∀ k : Nat, 2 ^ k * 2 ^ k = 4 ^ k := by
      intro k; rw [← hpow_mul 2 2 k]
    have hre : m * (2 ^ (m - 1) * (factNat (m - 1) * (2 ^ (m - 1) * H ^ (m - 1)))) =
        m * factNat (m - 1) * (2 ^ (m - 1) * 2 ^ (m - 1)) * H ^ (m - 1) := by grind
    rw [hre, h22 (m - 1)]
  rw [h4_eq, Rat.natCast_mul, natCast_pow_eq_ratPow H (m - 1)] at htop
  exact htop


private theorem um_rat_add_le_add {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) :
    a + c ≤ b + d := by grind

/-- Explicit upper bound on `|adjPolyB m Q y|` for `1 ≤ m` and `0 ≤ y ≤ 2`:
`|adjPolyB m Q y| ≤ (m * m * (m - 1)! * 4^(m - 1)) * (intPolyHeight Q)^m`. -/
theorem adjPolyB_abs_le_on_two {m : Nat} (hm : 1 ≤ m) (Q : List Int) {y : Rat}
    (hy0 : (0 : Rat) ≤ y) (hy2 : y ≤ 2) :
    ratAbs (adjPolyB m Q y) ≤
      (((m * m * factNat (m - 1) * 4 ^ (m - 1) : Nat) : Rat)) *
        ratPow ((intPolyHeight Q : Nat) : Rat) m := by
  let H := intPolyHeight Q
  have hMQ_le : ∀ r c, r < m → c < m → (multModXmSubTwo m Q r c).natAbs ≤ 2 * H := by
    intro r c _ _
    unfold multModXmSubTwo
    split
    · have h1 := intPolyCoeff_natAbs_le_height Q (r - c)
      unfold H; omega
    · rw [Int.natAbs_mul]
      have h1 := intPolyCoeff_natAbs_le_height Q (m + r - c)
      have h2 : ((2 : Int)).natAbs = 2 := rfl
      rw [h2]
      exact Nat.mul_le_mul_left 2 h1
  have hy_pow_le : ∀ i : Nat, i < m → ratAbs (ratPow y i) ≤ ((2 ^ (m - 1) : Nat) : Rat) := by
    intro i hi
    have hpow_b : ∀ k : Nat, (0 : Rat) ≤ ratPow y k ∧ ratPow y k ≤ ((2 ^ k : Nat) : Rat) := by
      intro k; induction k with
      | zero => simp [ratPow]; decide
      | succ s ih =>
        rcases ih with ⟨ih0, ih2⟩
        change (0 : Rat) ≤ y * ratPow y s ∧ y * ratPow y s ≤ ((2 ^ (s + 1) : Nat) : Rat)
        refine ⟨Rat.mul_nonneg hy0 ih0, ?_⟩
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ s) 2, Rat.natCast_mul]
        have h2c : (((2 : Nat) : Rat)) = 2 := rfl
        rw [h2c]
        exact rat_mul_le_mul hy2 ih2 hy0 (Rat.natCast_le_natCast.mpr (Nat.zero_le _))
    rcases hpow_b i with ⟨hp0, hp2⟩
    rw [ratAbs_of_nonneg hp0]
    exact Rat.le_trans hp2 (Rat.natCast_le_natCast.mpr (nat_pow_mono_exp (by decide) (by omega)))
  let W_in : Nat := H * (2 ^ (m - 1))
  have hinner_le : ∀ j : Nat, j < m →
      ratAbs (finSum j (fun i => ((intPolyCoeff Q (m + i - j) : Int) : Rat) * ratPow y i)) ≤
        (((m * W_in : Nat) : Rat)) := by
    intro j hj
    have haux : ∀ k : Nat, k ≤ j →
        ratAbs (finSum k (fun i => ((intPolyCoeff Q (m + i - j) : Int) : Rat) * ratPow y i)) ≤
          (((k * W_in : Nat) : Rat)) := by
      intro k hkj
      induction k with
      | zero =>
        simp only [finSum, Nat.zero_mul]
        have ha0 : ratAbs 0 = 0 := by unfold ratAbs; split <;> grind
        rw [ha0]; exact Rat.le_refl
      | succ s ih =>
        rw [finSum_succ]
        have htri := ratAbs_add
          (finSum s (fun i => ((intPolyCoeff Q (m + i - j) : Int) : Rat) * ratPow y i))
          (((intPolyCoeff Q (m + s - j) : Int) : Rat) * ratPow y s)
        rw [ratAbs_mul, ratAbs_intCast] at htri
        have ih_s := ih (by omega)
        have hc_le := intPolyCoeff_natAbs_le_height Q (m + s - j)
        have hyp_le := hy_pow_le s (by omega)
        have hm1 := rat_mul_le_mul
          (Rat.natCast_le_natCast.mpr hc_le)
          hyp_le
          (Rat.natCast_le_natCast.mpr (Nat.zero_le _))
          (Rat.natCast_le_natCast.mpr (Nat.zero_le _))
        rw [← Rat.natCast_mul] at hm1
        change _ ≤ ((W_in : Nat) : Rat) at hm1
        have hadd_s : ((s * W_in : Nat) : Rat) + ((W_in : Nat) : Rat) =
            ((((s + 1) * W_in : Nat) : Rat)) := by
          rw [← Rat.natCast_add]
          exact congrArg (fun x : Nat => (x : Rat)) (by rw [Nat.succ_mul])
        exact Rat.le_trans htri (by rw [← hadd_s]; exact um_rat_add_le_add ih_s hm1)
    exact Rat.le_trans (haux j (Nat.le_refl j))
      (Rat.natCast_le_natCast.mpr (Nat.mul_le_mul_right _ (Nat.le_of_lt hj)))
  let M_B : Nat := (factNat (m - 1) * (2 * H) ^ (m - 1)) * (m * W_in)
  have hsum_le : ∀ K : Nat, K ≤ m →
      ratAbs (finSum K (fun j =>
        ((intAdjugate (m - 1) (multModXmSubTwo m Q) j 0 : Int) : Rat) *
          finSum j (fun i => ((intPolyCoeff Q (m + i - j) : Int) : Rat) * ratPow y i))) ≤
        (((K * M_B : Nat) : Rat)) := by
    intro K hKm
    induction K with
    | zero =>
      simp only [finSum, Nat.zero_mul]
      have ha0 : ratAbs 0 = 0 := by unfold ratAbs; split <;> grind
      rw [ha0]; exact Rat.le_refl
    | succ s ih =>
      rw [finSum_succ]
      have htri := ratAbs_add
        (finSum s (fun j =>
          ((intAdjugate (m - 1) (multModXmSubTwo m Q) j 0 : Int) : Rat) *
            finSum j (fun i => ((intPolyCoeff Q (m + i - j) : Int) : Rat) * ratPow y i)))
        (((intAdjugate (m - 1) (multModXmSubTwo m Q) s 0 : Int) : Rat) *
          finSum s (fun i => ((intPolyCoeff Q (m + i - s) : Int) : Rat) * ratPow y i))
      rw [ratAbs_mul, ratAbs_intCast] at htri
      have ih_s := ih (by omega)
      have hadj_le := intAdjugate_natAbs_le hm (multModXmSubTwo m Q) hMQ_le (by omega : s < m) hm
      have hin_le := hinner_le s (by omega)
      have hm1 := rat_mul_le_mul
        (Rat.natCast_le_natCast.mpr hadj_le)
        hin_le
        (Rat.natCast_le_natCast.mpr (Nat.zero_le _))
        (Rat.natCast_le_natCast.mpr (Nat.zero_le _))
      rw [← Rat.natCast_mul] at hm1
      change _ ≤ ((M_B : Nat) : Rat) at hm1
      have hadd_s : ((s * M_B : Nat) : Rat) + ((M_B : Nat) : Rat) =
          ((((s + 1) * M_B : Nat) : Rat)) := by
        rw [← Rat.natCast_add]
        exact congrArg (fun x : Nat => (x : Rat)) (by rw [Nat.succ_mul])
      exact Rat.le_trans htri (by rw [← hadd_s]; exact um_rat_add_le_add ih_s hm1)
  unfold adjPolyB
  have htop := hsum_le m (Nat.le_refl m)
  have hMB_eq : m * M_B = (m * m * factNat (m - 1) * 4 ^ (m - 1)) * (H ^ m) := by
    unfold M_B W_in
    rw [Nat.mul_pow 2 H (m - 1)]
    have h22 : 2 ^ (m - 1) * 2 ^ (m - 1) = 4 ^ (m - 1) := (Nat.mul_pow 2 2 (m - 1)).symm
    have hHm : H ^ (m - 1) * H = H ^ m := by
      have hm_eq : m = (m - 1) + 1 := by omega
      conv => rhs; rw [hm_eq, Nat.pow_succ]
    generalize factNat (m - 1) = F1
    generalize 2 ^ (m - 1) = P2 at h22 ⊢
    generalize 4 ^ (m - 1) = P4 at h22 ⊢
    generalize H ^ (m - 1) = H1 at hHm ⊢
    generalize H ^ m = Hm at hHm ⊢
    have hre : m * ((F1 * (P2 * H1)) * (m * (H * P2))) =
        (m * m * F1 * (P2 * P2)) * (H1 * H) := by grind
    rw [hre, h22, hHm]
  rw [hMB_eq, Rat.natCast_mul, natCast_pow_eq_ratPow H m] at htop
  exact htop

/-! ### 4. Constructive `m`-th Root `root2Approx m`, Horner Norm `umNormPoly` & Transcendence -/

private theorem um_nat_pow_le_pow_left {a b : Nat} (h : a ≤ b) :
    ∀ k : Nat, a ^ k ≤ b ^ k
  | 0 => Nat.le_refl 1
  | k + 1 => by
    simp only [Nat.pow_succ]
    exact Nat.mul_le_mul (um_nat_pow_le_pow_left h k) h

private theorem um_nat_pow_lt_pow_left {a b : Nat} (hlt : a < b) :
    ∀ k : Nat, 1 ≤ k → a ^ k < b ^ k
  | 0, hk => by omega
  | 1, _ => by simp; exact hlt
  | s + 2, _ => by
    have ih := um_nat_pow_lt_pow_left hlt (s + 1) (by omega)
    have hb_pos : 0 < b := by omega
    have h1 : a ^ (s + 1) * a ≤ a ^ (s + 1) * b :=
      Nat.mul_le_mul_left (a ^ (s + 1)) (Nat.le_of_lt hlt)
    have h2 : a ^ (s + 1) * b < b ^ (s + 1) * b :=
      (Nat.mul_lt_mul_right hb_pos).mpr ih
    rw [Nat.pow_succ a (s + 1), Nat.pow_succ b (s + 1)]
    exact Nat.lt_of_le_of_lt h1 h2

/-- Elementary binomial-free upper bound `(u + 1)^m ≤ u^m + m * (u + 1)^(m - 1)`. -/
theorem succ_pow_le_pow_add_mul :
    ∀ (m u : Nat), (u + 1) ^ m ≤ u ^ m + m * (u + 1) ^ (m - 1)
  | 0, _ => by simp
  | 1, _ => by simp
  | r + 2, u => by
    have ih := succ_pow_le_pow_add_mul (r + 1) u
    have hmul_u : (u + 1) ^ (r + 1) * u ≤
        u ^ (r + 2) + (r + 1) * (u + 1) ^ (r + 1) := by
      have hm1 := Nat.mul_le_mul_right u ih
      rw [Nat.add_mul] at hm1
      have hu_pow : u ^ (r + 1) * u = u ^ (r + 2) := (Nat.pow_succ u (r + 1)).symm
      have hterm2 : (r + 1) * (u + 1) ^ r * u ≤ (r + 1) * (u + 1) ^ (r + 1) := by
        have hle : u ≤ u + 1 := Nat.le_succ u
        have hm2 := Nat.mul_le_mul_left ((r + 1) * (u + 1) ^ r) hle
        have hrw : (r + 1) * (u + 1) ^ r * (u + 1) = (r + 1) * (u + 1) ^ (r + 1) := by
          rw [Nat.mul_assoc, ← Nat.pow_succ (u + 1) r]
        rw [hrw] at hm2
        exact hm2
      rw [hu_pow] at hm1
      exact Nat.le_trans hm1 (Nat.add_le_add_left hterm2 _)
    have hexp : (u + 1) ^ (r + 2) = (u + 1) ^ (r + 1) * u + (u + 1) ^ (r + 1) := by
      rw [Nat.pow_succ (u + 1) (r + 1), Nat.mul_add, Nat.mul_one]
    have hr_sub : r + 2 - 1 = r + 1 := rfl
    rw [hexp, hr_sub]
    have hcomb : (r + 1) * (u + 1) ^ (r + 1) + (u + 1) ^ (r + 1) =
        (r + 2) * (u + 1) ^ (r + 1) := by rw [← Nat.succ_mul]
    omega

/-- Downward fuel search for `⌊N^(1/m)⌋`. -/
def irootAux (m N : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => if (k + 1) ^ m ≤ N then k + 1 else irootAux m N k

/-- Constructive integer `m`-th root `⌊N^(1/m)⌋`. -/
def irootNat (m N : Nat) : Nat :=
  irootAux m N N

/-- `(irootNat m N)^m ≤ N` for `1 ≤ m`. -/
theorem irootNat_pow_le {m : Nat} (hm : 1 ≤ m) (N : Nat) :
    (irootNat m N) ^ m ≤ N := by
  have haux : ∀ fuel : Nat, (irootAux m N fuel) ^ m ≤ N := by
    intro fuel
    induction fuel with
    | zero =>
      unfold irootAux
      cases m with
      | zero => omega
      | succ s => simp [Nat.pow_succ]
    | succ k ih =>
      unfold irootAux
      split
      · assumption
      · exact ih
  exact haux N

/-- `N < (irootNat m N + 1)^m` for `1 ≤ m`. -/
theorem lt_succ_irootNat_pow {m : Nat} (hm : 1 ≤ m) (N : Nat) :
    N < (irootNat m N + 1) ^ m := by
  have haux : ∀ fuel : Nat, N < (fuel + 1) ^ m → N < (irootAux m N fuel + 1) ^ m := by
    intro fuel
    induction fuel with
    | zero =>
      intro htop
      simpa [irootAux] using htop
    | succ k ih =>
      intro htop
      unfold irootAux
      by_cases hle : (k + 1) ^ m ≤ N
      · simp [hle, htop]
      · simp only [hle, ↓reduceIte]
        exact ih (by omega)
  apply haux N
  have h1 : (N + 1) ^ 1 ≤ (N + 1) ^ m := nat_pow_mono_exp (Nat.succ_pos N) hm
  rw [Nat.pow_one] at h1
  omega

/-- `a^m ≤ N → a ≤ irootNat m N` for `1 ≤ m`. -/
theorem le_irootNat_of_pow_le {m N a : Nat} (hm : 1 ≤ m) (ha : a ^ m ≤ N) :
    a ≤ irootNat m N := by
  apply Classical.byContradiction
  intro hnot
  have hge : irootNat m N + 1 ≤ a := by omega
  have hpow := um_nat_pow_le_pow_left hge m
  have hlt := lt_succ_irootNat_pow hm N
  omega

/-- Denominator `D_{m, k} = 2 * m * 2^m * (k + 1)` of the `k`-th rational `2^(1/m)` approximant. -/
def root2Den (m k : Nat) : Nat :=
  2 * m * (2 ^ m) * (k + 1)

/-- Numerator `u_{m, k} = ⌊(2 D_{m, k}^m)^(1/m)⌋` of the `k`-th rational `2^(1/m)` approximant. -/
def root2Num (m k : Nat) : Nat :=
  irootNat m (2 * (root2Den m k) ^ m)

/-- `k`-th constructive rational approximant `r_{m, k} = u_{m, k} / D_{m, k}` to `2^(1/m)`. -/
def root2Approx (m k : Nat) : Rat :=
  ((root2Num m k : Nat) : Rat) / ((root2Den m k : Nat) : Rat)

/-- Integer interval bounds on `root2Num m k` for `2 ≤ m`:
`D ≤ u < 2 D`, `u^m ≤ 2 D^m`, and `2 D^m ≤ u^m + (m * 2^m) * D^(m - 1)`. -/
theorem root2Num_bounds {m : Nat} (hm2 : 2 ≤ m) (k : Nat) :
    root2Den m k ≤ root2Num m k ∧
    root2Num m k < 2 * root2Den m k ∧
    (root2Num m k) ^ m ≤ 2 * ((root2Den m k) ^ m) ∧
    2 * ((root2Den m k) ^ m) ≤ (root2Num m k) ^ m + (m * (2 ^ m)) * ((root2Den m k) ^ (m - 1)) := by
  have hm1 : 1 ≤ m := by omega
  have hD_pos : 1 ≤ root2Den m k := by
    unfold root2Den
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hm1) (Nat.pow_pos (by decide)))
      (Nat.succ_pos k)
  have _hDm_pos : 1 ≤ (root2Den m k) ^ m := Nat.pow_pos hD_pos
  have hD_le_u : root2Den m k ≤ root2Num m k :=
    le_irootNat_of_pow_le hm1 (by omega : (root2Den m k) ^ m ≤ 2 * ((root2Den m k) ^ m))
  have hum_le : (root2Num m k) ^ m ≤ 2 * ((root2Den m k) ^ m) :=
    irootNat_pow_le hm1 (2 * ((root2Den m k) ^ m))
  have hu_lt_2D : root2Num m k < 2 * root2Den m k := by
    apply Classical.byContradiction
    intro hnot
    have hge : 2 * root2Den m k ≤ root2Num m k := by omega
    have hpow := um_nat_pow_le_pow_left hge m
    rw [Nat.mul_pow 2 (root2Den m k) m] at hpow
    have h4 : 4 ≤ 2 ^ m := by
      have hp := nat_pow_mono_exp (b := 2) (by decide) hm2
      simpa using hp
    have h4D : 4 * ((root2Den m k) ^ m) ≤ (2 ^ m) * ((root2Den m k) ^ m) :=
      Nat.mul_le_mul_right ((root2Den m k) ^ m) h4
    omega
  have hup : 2 * ((root2Den m k) ^ m) < (root2Num m k + 1) ^ m :=
    lt_succ_irootNat_pow hm1 (2 * ((root2Den m k) ^ m))
  have hgap := succ_pow_le_pow_add_mul m (root2Num m k)
  have hu1_le : root2Num m k + 1 ≤ 2 * root2Den m k := by omega
  have hu1_pow : (root2Num m k + 1) ^ (m - 1) ≤ (2 ^ m) * ((root2Den m k) ^ (m - 1)) := by
    have hp1 := um_nat_pow_le_pow_left hu1_le (m - 1)
    rw [Nat.mul_pow 2 (root2Den m k) (m - 1)] at hp1
    have hp2 : 2 ^ (m - 1) ≤ 2 ^ m := nat_pow_mono_exp (by decide) (by omega)
    exact Nat.le_trans hp1 (Nat.mul_le_mul_right ((root2Den m k) ^ (m - 1)) hp2)
  have hmul_m := Nat.mul_le_mul_left m hu1_pow
  rw [← Nat.mul_assoc m (2 ^ m) ((root2Den m k) ^ (m - 1))] at hmul_m
  exact ⟨hD_le_u, hu_lt_2D, hum_le, by omega⟩

/-- Rational enclosure of `root2Approx m k` for `2 ≤ m`:
`1 ≤ r_{m, k} ≤ 2` and `0 ≤ 2 - (r_{m, k})^m ≤ 1 / (2 * (k + 1))`. -/
theorem root2Approx_enclosure {m : Nat} (hm2 : 2 ≤ m) (k : Nat) :
    (1 : Rat) ≤ root2Approx m k ∧
    root2Approx m k ≤ 2 ∧
    (0 : Rat) ≤ (2 : Rat) - ratPow (root2Approx m k) m ∧
    (2 : Rat) - ratPow (root2Approx m k) m ≤ (1 : Rat) / ((2 * (k + 1) : Nat) : Rat) := by
  rcases root2Num_bounds hm2 k with ⟨hlo, hlt, hum_le, hum_hi⟩
  let D := root2Den m k
  let u := root2Num m k
  have hm1 : 1 ≤ m := by omega
  have hD_nat_pos : 1 ≤ D := by
    unfold D root2Den
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hm1) (Nat.pow_pos (by decide)))
      (Nat.succ_pos k)
  have hD_pos : (0 : Rat) < ((D : Nat) : Rat) := rat_natCast_pos hD_nat_pos
  have hDm_pos : (0 : Rat) < ((D ^ m : Nat) : Rat) := rat_natCast_pos (Nat.pow_pos hD_nat_pos)
  have hinvD := Rat.mul_inv_cancel ((D : Nat) : Rat) (um_rat_ne_zero_of_pos hD_pos)
  have hr_ge1 : (1 : Rat) ≤ root2Approx m k := by
    unfold root2Approx
    rw [Rat.div_def]
    have hm := rat_mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hlo)
      (Rat.le_of_lt (rat_inv_pos hD_pos))
    rw [hinvD] at hm
    exact hm
  have hr_le2 : root2Approx m k ≤ 2 := by
    unfold root2Approx
    apply rat_div_le_of_le_mul hD_pos
    have hu_le : ((u : Nat) : Rat) ≤ ((2 * D : Nat) : Rat) :=
      Rat.natCast_le_natCast.mpr (Nat.le_of_lt hlt)
    rw [Rat.natCast_mul] at hu_le
    exact hu_le
  have hpow_div : ∀ e : Nat,
      ratPow (((u : Nat) : Rat) / ((D : Nat) : Rat)) e =
        (((u ^ e : Nat) : Rat)) / (((D ^ e : Nat) : Rat)) := by
    intro e
    induction e with
    | zero =>
      simp only [ratPow, Nat.pow_zero]
      rw [Rat.div_def]
      have h1 : (((1 : Nat) : Rat)) = 1 := rfl
      rw [h1, Rat.mul_inv_cancel 1 (by decide)]
    | succ s ih =>
      change (((u : Nat) : Rat) / ((D : Nat) : Rat)) *
          ratPow (((u : Nat) : Rat) / ((D : Nat) : Rat)) s = _
      rw [ih, Nat.pow_succ u s, Nat.pow_succ D s, Rat.natCast_mul, Rat.natCast_mul]
      have hDs_pos : (0 : Rat) < ((D ^ s : Nat) : Rat) := rat_natCast_pos (Nat.pow_pos hD_nat_pos)
      simp only [Rat.div_def]
      rw [rat_inv_mul_distrib (um_rat_ne_zero_of_pos hDs_pos) (um_rat_ne_zero_of_pos hD_pos)
          (um_rat_ne_zero_of_pos (rat_mul_pos hDs_pos hD_pos))]
      grind
  have hrm_eq : ratPow (root2Approx m k) m = (((u ^ m : Nat) : Rat)) / (((D ^ m : Nat) : Rat)) :=
    hpow_div m
  have hdiff_nn : (0 : Rat) ≤ (2 : Rat) - ratPow (root2Approx m k) m := by
    have hle2 : ratPow (root2Approx m k) m ≤ 2 := by
      rw [hrm_eq]
      apply rat_div_le_of_le_mul hDm_pos
      have hc : (((2 * (D ^ m) : Nat) : Rat)) = (2 : Rat) * (((D ^ m : Nat) : Rat)) := by
        rw [Rat.natCast_mul]; rfl
      rw [← hc]
      exact Rat.natCast_le_natCast.mpr hum_le
    grind
  have hdiff_hi : (2 : Rat) - ratPow (root2Approx m k) m ≤
      (1 : Rat) / ((2 * (k + 1) : Nat) : Rat) := by
    have h2k_pos : (0 : Rat) < ((2 * (k + 1) : Nat) : Rat) := rat_natCast_pos (by omega)
    have hnat_rat : (((2 * (D ^ m) : Nat) : Rat)) ≤
        (((u ^ m + (m * (2 ^ m)) * (D ^ (m - 1)) : Nat) : Rat)) :=
      Rat.natCast_le_natCast.mpr hum_hi
    rw [Rat.natCast_mul 2 (D ^ m), Rat.natCast_add] at hnat_rat
    have hmul_inv := rat_mul_le_mul_of_nonneg_right hnat_rat (Rat.le_of_lt (rat_inv_pos hDm_pos))
    have hl : ((2 : Nat) : Rat) * ((D ^ m : Nat) : Rat) * (((D ^ m : Nat) : Rat))⁻¹ = 2 := by
      rw [Rat.mul_assoc, Rat.mul_inv_cancel _ (um_rat_ne_zero_of_pos hDm_pos)]
      grind
    have hDm_split : (m * (2 ^ m)) * (D ^ (m - 1)) * (2 * (k + 1)) = D ^ m := by
      have hm_eq : m = (m - 1) + 1 := by omega
      have hpow_s : D ^ m = (D ^ (m - 1)) * D := by
        conv => lhs; rw [hm_eq, Nat.pow_succ]
      rw [hpow_s]
      unfold D root2Den
      generalize 2 ^ m = P2
      generalize (2 * m * P2 * (k + 1)) ^ (m - 1) = Dm1
      grind
    have hrem_div : ((((m * (2 ^ m)) * (D ^ (m - 1)) : Nat) : Rat)) *
        ((((D ^ m : Nat) : Rat))⁻¹) =
        (1 : Rat) / ((2 * (k + 1) : Nat) : Rat) := by
      rw [← hDm_split, Rat.natCast_mul ((m * (2 ^ m)) * (D ^ (m - 1))) (2 * (k + 1))]
      let A_nat := (m * (2 ^ m)) * (D ^ (m - 1))
      have hA_pos : (0 : Rat) < ((A_nat : Nat) : Rat) :=
        rat_natCast_pos (Nat.mul_pos (Nat.mul_pos hm1 (Nat.pow_pos (by decide)))
          (Nat.pow_pos hD_nat_pos))
      change ((A_nat : Nat) : Rat) * ((((A_nat : Nat) : Rat) * ((2 * (k + 1) : Nat) : Rat))⁻¹) = _
      rw [rat_inv_mul_distrib (um_rat_ne_zero_of_pos hA_pos) (um_rat_ne_zero_of_pos h2k_pos)
          (um_rat_ne_zero_of_pos (rat_mul_pos hA_pos h2k_pos)),
          Rat.div_def]
      have hcA := Rat.mul_inv_cancel ((A_nat : Nat) : Rat) (um_rat_ne_zero_of_pos hA_pos)
      calc ((A_nat : Nat) : Rat) * ((((A_nat : Nat) : Rat))⁻¹ * (((2 * (k + 1) : Nat) : Rat))⁻¹)
          = (((A_nat : Nat) : Rat) * (((A_nat : Nat) : Rat))⁻¹) *
            (((2 * (k + 1) : Nat) : Rat))⁻¹ := by grind
        _ = 1 * (((2 * (k + 1) : Nat) : Rat))⁻¹ := by rw [hcA]
    have hr : ((((u ^ m : Nat) : Rat)) + ((((m * (2 ^ m)) * (D ^ (m - 1)) : Nat) : Rat))) *
        ((((D ^ m : Nat) : Rat))⁻¹) =
        ratPow (root2Approx m k) m + (1 : Rat) / ((2 * (k + 1) : Nat) : Rat) := by
      rw [hrm_eq, Rat.div_def, ← hrem_div]
      generalize (((u ^ m : Nat) : Rat)) = Um_r
      generalize ((((m * (2 ^ m)) * (D ^ (m - 1)) : Nat) : Rat)) = Am_r
      generalize (((D ^ m : Nat) : Rat))⁻¹ = Dm_inv
      grind
    rw [hl, hr] at hmul_inv
    grind
  exact ⟨hr_ge1, hr_le2, hdiff_nn, hdiff_hi⟩

/-- Cauchy modulus for `root2Approx m` (`2 ≤ m`):
`|root2Approx m a - root2Approx m b| ≤ 1 / (2 * (a + 1)) + 1 / (2 * (b + 1))`. -/
theorem root2Approx_cauchy_bound {m : Nat} (hm2 : 2 ≤ m) (a b : Nat) :
    ratAbs (root2Approx m a - root2Approx m b) ≤
      (1 : Rat) / ((2 * (a + 1) : Nat) : Rat) + (1 : Rat) / ((2 * (b + 1) : Nat) : Rat) := by
  have hm1 : 1 ≤ m := by omega
  have hone_side : ∀ x y : Nat,
      root2Approx m x - root2Approx m y ≤ (1 : Rat) / ((2 * (y + 1) : Nat) : Rat) := by
    intro x y
    let Dx := root2Den m x
    let Dy := root2Den m y
    let ux := root2Num m x
    let uy := root2Num m y
    have hDx_pos : 1 ≤ Dx := by
      unfold Dx root2Den
      exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hm1) (Nat.pow_pos (by decide)))
        (Nat.succ_pos x)
    have hDy_pos : 1 ≤ Dy := by
      unfold Dy root2Den
      exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hm1) (Nat.pow_pos (by decide)))
        (Nat.succ_pos y)
    have hcross : ux * Dy ≤ (uy + 1) * Dx := by
      apply Classical.byContradiction
      intro hnot
      have hgt : (uy + 1) * Dx < ux * Dy := by omega
      have hpow_lt := um_nat_pow_lt_pow_left hgt m hm1
      rw [Nat.mul_pow (uy + 1) Dx m, Nat.mul_pow ux Dy m] at hpow_lt
      have hux_le : ux ^ m ≤ 2 * (Dx ^ m) := irootNat_pow_le hm1 (2 * (Dx ^ m))
      have huy_gt : 2 * (Dy ^ m) < (uy + 1) ^ m := lt_succ_irootNat_pow hm1 (2 * (Dy ^ m))
      have hrhs : (ux ^ m) * (Dy ^ m) ≤ (2 * (Dx ^ m)) * (Dy ^ m) :=
        Nat.mul_le_mul_right (Dy ^ m) hux_le
      have hlhs : (2 * (Dx ^ m)) * (Dy ^ m) < ((uy + 1) ^ m) * (Dx ^ m) := by
        have hcomm : (2 * (Dx ^ m)) * (Dy ^ m) = (2 * (Dy ^ m)) * (Dx ^ m) := by
          rw [Nat.mul_assoc, Nat.mul_comm (Dx ^ m) (Dy ^ m), ← Nat.mul_assoc]
        rw [hcomm]
        exact (Nat.mul_lt_mul_right (Nat.pow_pos hDx_pos)).mpr huy_gt
      omega
    have hDx_rpos : (0 : Rat) < ((Dx : Nat) : Rat) := rat_natCast_pos hDx_pos
    have hDy_rpos : (0 : Rat) < ((Dy : Nat) : Rat) := rat_natCast_pos hDy_pos
    have hrat_cross : ((ux : Nat) : Rat) * ((Dy : Nat) : Rat) ≤
        (((uy : Nat) : Rat) + 1) * ((Dx : Nat) : Rat) := by
      have hc : (((ux * Dy : Nat) : Rat)) ≤ ((((uy + 1) * Dx : Nat) : Rat)) :=
        Rat.natCast_le_natCast.mpr hcross
      rw [Rat.natCast_mul, Rat.natCast_mul, Rat.natCast_add] at hc
      exact hc
    have hinv_nn : (0 : Rat) ≤ (((Dx : Nat) : Rat))⁻¹ * (((Dy : Nat) : Rat))⁻¹ :=
      Rat.mul_nonneg (Rat.le_of_lt (rat_inv_pos hDx_rpos)) (Rat.le_of_lt (rat_inv_pos hDy_rpos))
    have hm := rat_mul_le_mul_of_nonneg_right hrat_cross hinv_nn
    have hcan_x := Rat.mul_inv_cancel ((Dx : Nat) : Rat) (um_rat_ne_zero_of_pos hDx_rpos)
    have hcan_y := Rat.mul_inv_cancel ((Dy : Nat) : Rat) (um_rat_ne_zero_of_pos hDy_rpos)
    have hl : ((ux : Nat) : Rat) * ((Dy : Nat) : Rat) *
        ((((Dx : Nat) : Rat))⁻¹ * (((Dy : Nat) : Rat))⁻¹) = root2Approx m x := by
      unfold root2Approx; rw [Rat.div_def]
      calc ((ux : Nat) : Rat) * ((Dy : Nat) : Rat) *
            ((((Dx : Nat) : Rat))⁻¹ * (((Dy : Nat) : Rat))⁻¹)
          = (((ux : Nat) : Rat) * (((Dx : Nat) : Rat))⁻¹) *
            (((Dy : Nat) : Rat) * (((Dy : Nat) : Rat))⁻¹) := by grind
        _ = ((ux : Nat) : Rat) * (((Dx : Nat) : Rat))⁻¹ := by rw [hcan_y]; grind
    have hr : (((uy : Nat) : Rat) + 1) * ((Dx : Nat) : Rat) *
        ((((Dx : Nat) : Rat))⁻¹ * (((Dy : Nat) : Rat))⁻¹) =
        root2Approx m y + (1 : Rat) / ((Dy : Nat) : Rat) := by
      unfold root2Approx; simp only [Rat.div_def]
      calc (((uy : Nat) : Rat) + 1) * ((Dx : Nat) : Rat) *
            ((((Dx : Nat) : Rat))⁻¹ * (((Dy : Nat) : Rat))⁻¹)
          = ((((uy : Nat) : Rat) + 1) * (((Dy : Nat) : Rat))⁻¹) *
            (((Dx : Nat) : Rat) * (((Dx : Nat) : Rat))⁻¹) := by grind
        _ = ((uy : Nat) : Rat) * (((Dy : Nat) : Rat))⁻¹ + 1 * (((Dy : Nat) : Rat))⁻¹ := by
          rw [hcan_x]; grind
    rw [hl, hr] at hm
    have h2y_pos : (0 : Rat) < ((2 * (y + 1) : Nat) : Rat) := rat_natCast_pos (by omega)
    have hDy_ge : ((2 * (y + 1) : Nat) : Rat) ≤ ((Dy : Nat) : Rat) := by
      apply Rat.natCast_le_natCast.mpr
      unfold Dy root2Den
      have hm2_pos : 1 ≤ m * (2 ^ m) := Nat.mul_pos hm1 (Nat.pow_pos (by decide))
      have h1 := Nat.mul_le_mul_left 2 hm2_pos
      have h2 := Nat.mul_le_mul_right (y + 1) h1
      simpa [Nat.mul_assoc] using h2
    have hdiv_le : (1 : Rat) / ((Dy : Nat) : Rat) ≤ (1 : Rat) / ((2 * (y + 1) : Nat) : Rat) := by
      apply rat_div_le_of_le_mul hDy_rpos
      rw [Rat.div_def]
      have hm2 := Rat.mul_le_mul_of_nonneg_left hDy_ge
        (show (0 : Rat) ≤ (1 : Rat) * (((2 * (y + 1) : Nat) : Rat))⁻¹ by
          have := rat_inv_pos h2y_pos; grind)
      have hc2 : (1 : Rat) * (((2 * (y + 1) : Nat) : Rat))⁻¹ * ((2 * (y + 1) : Nat) : Rat) = 1 := by
        rw [Rat.mul_assoc, Rat.inv_mul_cancel _ (um_rat_ne_zero_of_pos h2y_pos)]
        grind
      rw [hc2] at hm2
      exact hm2
    grind
  have h1 := hone_side a b
  have h2 := hone_side b a
  have hp_a : (0 : Rat) < (1 : Rat) / ((2 * (a + 1) : Nat) : Rat) := by
    rw [Rat.div_def]
    exact rat_mul_pos (by decide) (rat_inv_pos (rat_natCast_pos (by omega)))
  have hp_b : (0 : Rat) < (1 : Rat) / ((2 * (b + 1) : Nat) : Rat) := by
    rw [Rat.div_def]
    exact rat_mul_pos (by decide) (rat_inv_pos (rat_natCast_pos (by omega)))
  unfold ratAbs
  split <;> grind

/-- Constructive `CauchyReal` for `2^(1/m) + ∑_{j=1}^∞ 2^{-j!}` when `2 ≤ m`. -/
def levequeUmCauchyGe2 (m : Nat) (hm2 : 2 ≤ m) : CauchyReal where
  seq := fun k => root2Approx m k + liouvilleSeq 2 (k + 1)
  is_cauchy := fun a b => by
    have hsplit : (root2Approx m a + liouvilleSeq 2 (a + 1)) -
        (root2Approx m b + liouvilleSeq 2 (b + 1)) =
        (root2Approx m a - root2Approx m b) +
          (liouvilleSeq 2 (a + 1) - liouvilleSeq 2 (b + 1)) := by grind
    rw [hsplit]
    have htri := ratAbs_add (root2Approx m a - root2Approx m b)
      (liouvilleSeq 2 (a + 1) - liouvilleSeq 2 (b + 1))
    have hroot_mod := root2Approx_cauchy_bound hm2 a b
    have hliouv_one : ∀ u v : Nat, u < v →
        ratAbs (liouvilleSeq 2 (v + 1) - liouvilleSeq 2 (u + 1)) ≤
          (1 : Rat) / ((2 * (u + 1) : Nat) : Rat) := by
      intro u v huv
      rcases liouvilleSeq_tail_bounds (b := 2) (by decide) (Nat.succ_lt_succ huv) with ⟨hlo, hhi⟩
      have hp : (0 : Rat) < ((2 ^ factNat (u + 2) : Nat) : Rat) :=
        rat_natCast_pos (Nat.pow_pos (by decide))
      have hnn : (0 : Rat) ≤ liouvilleSeq 2 (v + 1) - liouvilleSeq 2 (u + 1) := by
        have hpos : (0 : Rat) < (1 : Rat) / ((2 ^ factNat (u + 2) : Nat) : Rat) := by
          rw [Rat.div_def]; exact rat_mul_pos (by decide) (rat_inv_pos hp)
        grind
      rw [ratAbs_of_nonneg hnn]
      have h2u_pos : (0 : Rat) < ((2 * (u + 1) : Nat) : Rat) := rat_natCast_pos (by omega)
      have hgrow : (2 : Rat) * ((2 * (u + 1) : Nat) : Rat) ≤
          ((2 ^ factNat (u + 2) : Nat) : Rat) := by
        have hnat : 2 * (2 * (u + 1)) ≤ 2 ^ factNat (u + 2) := by
          have h4 := four_mul_succ_le_two_pow_fact_add_two u
          omega
        have hc : (((2 * (2 * (u + 1)) : Nat) : Rat)) = (2 : Rat) * ((2 * (u + 1) : Nat) : Rat) := by
          rw [Rat.natCast_mul]; rfl
        rw [← hc]
        exact Rat.natCast_le_natCast.mpr hnat
      have hdiv : (2 : Rat) / ((2 ^ factNat (u + 2) : Nat) : Rat) ≤
          (1 : Rat) / ((2 * (u + 1) : Nat) : Rat) := by
        apply rat_div_le_of_le_mul hp
        rw [Rat.div_def]
        have hm := Rat.mul_le_mul_of_nonneg_left hgrow
          (show (0 : Rat) ≤ (1 : Rat) * (((2 * (u + 1) : Nat) : Rat))⁻¹ by
            have := rat_inv_pos h2u_pos; grind)
        have hcan : (1 : Rat) * (((2 * (u + 1) : Nat) : Rat))⁻¹ *
            ((2 : Rat) * ((2 * (u + 1) : Nat) : Rat)) = 2 := by
          have hc := Rat.inv_mul_cancel ((2 * (u + 1) : Nat) : Rat) (um_rat_ne_zero_of_pos h2u_pos)
          calc (1 : Rat) * (((2 * (u + 1) : Nat) : Rat))⁻¹ *
                ((2 : Rat) * ((2 * (u + 1) : Nat) : Rat))
              = (2 : Rat) * ((((2 * (u + 1) : Nat) : Rat))⁻¹ *
                ((2 * (u + 1) : Nat) : Rat)) := by grind
            _ = 2 := by rw [hc]; grind
        rw [hcan] at hm
        exact hm
      exact Rat.le_trans hhi hdiv
    have hpa : (0 : Rat) < (1 : Rat) / ((2 * (a + 1) : Nat) : Rat) := by
      rw [Rat.div_def]; exact rat_mul_pos (by decide) (rat_inv_pos (rat_natCast_pos (by omega)))
    have hpb : (0 : Rat) < (1 : Rat) / ((2 * (b + 1) : Nat) : Rat) := by
      rw [Rat.div_def]; exact rat_mul_pos (by decide) (rat_inv_pos (rat_natCast_pos (by omega)))
    have hliouv_mod : ratAbs (liouvilleSeq 2 (a + 1) - liouvilleSeq 2 (b + 1)) ≤
        (1 : Rat) / ((2 * (a + 1) : Nat) : Rat) + (1 : Rat) / ((2 * (b + 1) : Nat) : Rat) := by
      by_cases hlt : a < b
      · have h1 := hliouv_one a b hlt
        have hneg : liouvilleSeq 2 (a + 1) - liouvilleSeq 2 (b + 1) =
            -(liouvilleSeq 2 (b + 1) - liouvilleSeq 2 (a + 1)) := by grind
        rw [hneg, ratAbs_neg]; grind
      · by_cases hgt : b < a
        · have h1 := hliouv_one b a hgt; grind
        · have heq : a = b := by omega
          subst heq
          have h0 : liouvilleSeq 2 (a + 1) - liouvilleSeq 2 (a + 1) = 0 := by grind
          have ha0 : ratAbs 0 = 0 := by unfold ratAbs; split <;> grind
          rw [h0, ha0]; grind
    have hhalf_sum : ∀ k : Nat,
        (1 : Rat) / ((2 * (k + 1) : Nat) : Rat) + (1 : Rat) / ((2 * (k + 1) : Nat) : Rat) =
          (1 : Rat) / ((k + 1 : Nat) : Rat) := by
      intro k
      rw [Rat.natCast_mul]
      have h2 : (((2 : Nat) : Rat)) = 2 := rfl
      rw [h2]
      have hk_pos : (0 : Rat) < ((k + 1 : Nat) : Rat) := rat_natCast_pos (Nat.succ_pos k)
      simp only [Rat.div_def]
      rw [rat_inv_mul_distrib (by decide) (um_rat_ne_zero_of_pos hk_pos)
          (um_rat_ne_zero_of_pos (rat_mul_pos (by decide) hk_pos))]
      have h2inv : (2 : Rat) * (2 : Rat)⁻¹ = 1 := Rat.mul_inv_cancel 2 (by decide)
      calc 1 * ((2 : Rat)⁻¹ * (((k + 1 : Nat) : Rat))⁻¹) +
            1 * ((2 : Rat)⁻¹ * (((k + 1 : Nat) : Rat))⁻¹)
          = ((2 : Rat) * (2 : Rat)⁻¹) * (((k + 1 : Nat) : Rat))⁻¹ := by grind
        _ = 1 * (((k + 1 : Nat) : Rat))⁻¹ := by rw [h2inv]
    have _ := hhalf_sum a
    have _ := hhalf_sum b
    grind

/-- Canonical constructive LeVeque `U_m` generator for all `m ≥ 1`
(`liouvilleCauchy 2` for `m ≤ 1`, and `2^(1/m) + ∑_{j=1}^∞ 2^{-j!}` for `m ≥ 2`). -/
def levequeUmCauchy (m : Nat) : CauchyReal :=
  if h : 2 ≤ m then levequeUmCauchyGe2 m h
  else liouvilleCauchy 2 (by decide)

/-- Horner decomposition `P(X + Y) ≡ ∑_{i=0}^{m-1} (umSplit m P i)(X) * Y^i (mod Y^m - 2)`. -/
def umSplit (m : Nat) : List Int → Nat → List Int
  | [], _ => []
  | c :: cs, 0 =>
    intPolyAdd [c] (intPolyAdd (0 :: umSplit m cs 0) (intPolyScale 2 (umSplit m cs (m - 1))))
  | _ :: cs, k + 1 =>
    intPolyAdd (0 :: umSplit m cs (k + 1)) (umSplit m cs k)

/-- Exact remainder quotient `(P(s + r) - ∑_{i=0}^{m-1} U_i(s) r^i) / (r^m - 2)`. -/
def umErr (m : Nat) : List Int → Rat → Rat → Rat
  | [], _, _ => 0
  | _ :: cs, s, r =>
    evalIntPoly (umSplit m cs (m - 1)) s + (s + r) * umErr m cs s r

/-- Uniform upper bound on `|umErr m P s r|` on `0 ≤ s ≤ 1`, `0 ≤ r ≤ 2`. -/
def umErrBound (m : Nat) : List Int → Nat
  | [] => 0
  | _ :: cs => intPolyL1 (umSplit m cs (m - 1)) + 3 * umErrBound m cs

private theorem evalIntPoly_intPolyAdd (A B : List Int) (x : Rat) :
    evalIntPoly (intPolyAdd A B) x = evalIntPoly A x + evalIntPoly B x := by
  rw [← polyEval_intPolyToRat, intPolyToRat_add, polyEval_add,
      polyEval_intPolyToRat, polyEval_intPolyToRat]

private theorem evalIntPoly_intPolyScale (c : Int) (A : List Int) (x : Rat) :
    evalIntPoly (intPolyScale c A) x = (c : Rat) * evalIntPoly A x := by
  rw [← polyEval_intPolyToRat, intPolyToRat_scale, polyEval_scale, polyEval_intPolyToRat]

private theorem evalIntPoly_intPolyMul (A B : List Int) (x : Rat) :
    evalIntPoly (intPolyMul A B) x = evalIntPoly A x * evalIntPoly B x := by
  rw [← polyEval_intPolyToRat, intPolyToRat_mul, polyEval_mul,
      polyEval_intPolyToRat, polyEval_intPolyToRat]

/-- Exact Horner evaluation identity for `umSplit` (`2 ≤ m`):
`evalIntPoly P (s + r) = ∑_{i < m} U_i(s) * r^i + (r^m - 2) * umErr m P s r`. -/
theorem evalIntPoly_umSplit {m : Nat} (hm2 : 2 ≤ m) :
    ∀ (P : List Int) (s r : Rat),
      evalIntPoly P (s + r) =
        finSum m (fun i => evalIntPoly (umSplit m P i) s * ratPow r i) +
        (ratPow r m - 2) * umErr m P s r
  | [], _, _ => by
    simp only [evalIntPoly, umSplit, umErr]
    rw [finSum_congr m (fun i _ => by change (0 : Rat) * ratPow _ i = 0; grind), finSum_const_zero]
    grind
  | c :: cs, s, r => by
    have ih := evalIntPoly_umSplit hm2 cs s r
    let k := m - 1
    have hm_eq : m = k + 1 := by unfold k; omega
    have hsplit_sum :
        finSum m (fun i => evalIntPoly (umSplit m (c :: cs) i) s * ratPow r i) =
          (c : Rat) + (s + r) * finSum m (fun i => evalIntPoly (umSplit m cs i) s * ratPow r i) -
            (ratPow r m - 2) * evalIntPoly (umSplit m cs k) s := by
      conv => lhs; arg 1; rw [hm_eq]
      rw [finSum_succ_left k]
      have h0 : evalIntPoly (umSplit m (c :: cs) 0) s * ratPow r 0 =
          (c : Rat) + s * evalIntPoly (umSplit m cs 0) s +
            2 * evalIntPoly (umSplit m cs k) s := by
        simp only [umSplit, ratPow, evalIntPoly_intPolyAdd, evalIntPoly_intPolyScale]
        change (((c : Rat) + s * 0) +
          (((0 : Rat) + s * evalIntPoly (umSplit m cs 0) s) +
            ((2 : Int) : Rat) * evalIntPoly (umSplit m cs k) s)) * 1 = _
        have h2 : (((2 : Int) : Rat)) = 2 := rfl
        rw [h2]
        grind
      have htail : finSum k (fun j => evalIntPoly (umSplit m (c :: cs) (j + 1)) s * ratPow r (j + 1)) =
          s * finSum k (fun j => evalIntPoly (umSplit m cs (j + 1)) s * ratPow r (j + 1)) +
          r * finSum k (fun j => evalIntPoly (umSplit m cs j) s * ratPow r j) := by
        rw [← finSum_const_mul, ← finSum_const_mul, ← finSum_add]
        refine finSum_congr k ?_
        intro j _
        simp only [umSplit, evalIntPoly_intPolyAdd]
        change (((0 : Rat) + s * evalIntPoly (umSplit m cs (j + 1)) s) +
            evalIntPoly (umSplit m cs j) s) * (r * ratPow r j) =
          s * (evalIntPoly (umSplit m cs (j + 1)) s * (r * ratPow r j)) +
          r * (evalIntPoly (umSplit m cs j) s * ratPow r j)
        grind
      rw [h0, htail]
      have hs_full : finSum m (fun i => evalIntPoly (umSplit m cs i) s * ratPow r i) =
          evalIntPoly (umSplit m cs 0) s +
          finSum k (fun j => evalIntPoly (umSplit m cs (j + 1)) s * ratPow r (j + 1)) := by
        conv => lhs; arg 1; rw [hm_eq]
        rw [finSum_succ_left k]
        simp [ratPow]
      have hr_full : finSum m (fun i => evalIntPoly (umSplit m cs i) s * ratPow r i) =
          finSum k (fun j => evalIntPoly (umSplit m cs j) s * ratPow r j) +
          evalIntPoly (umSplit m cs k) s * ratPow r k := by
        conv => lhs; arg 1; rw [hm_eq]
        rw [finSum_succ k]
      have hrm : r * (evalIntPoly (umSplit m cs k) s * ratPow r k) =
          ratPow r m * evalIntPoly (umSplit m cs k) s := by
        conv => rhs; arg 1; rw [hm_eq]
        change r * (evalIntPoly (umSplit m cs k) s * ratPow r k) =
          (r * ratPow r k) * evalIntPoly (umSplit m cs k) s
        grind
      have _h1 : s * finSum m (fun i => evalIntPoly (umSplit m cs i) s * ratPow r i) =
          s * evalIntPoly (umSplit m cs 0) s +
          s * finSum k (fun j => evalIntPoly (umSplit m cs (j + 1)) s * ratPow r (j + 1)) := by
        rw [hs_full]; grind
      have _h2 : r * finSum m (fun i => evalIntPoly (umSplit m cs i) s * ratPow r i) =
          r * finSum k (fun j => evalIntPoly (umSplit m cs j) s * ratPow r j) +
          ratPow r m * evalIntPoly (umSplit m cs k) s := by
        rw [hr_full]
        calc r * (finSum k (fun j => evalIntPoly (umSplit m cs j) s * ratPow r j) +
                evalIntPoly (umSplit m cs k) s * ratPow r k)
            = r * finSum k (fun j => evalIntPoly (umSplit m cs j) s * ratPow r j) +
              r * (evalIntPoly (umSplit m cs k) s * ratPow r k) := by grind
          _ = _ := by rw [hrm]
      grind
    change (c : Rat) + (s + r) * evalIntPoly cs (s + r) =
      finSum m (fun i => evalIntPoly (umSplit m (c :: cs) i) s * ratPow r i) +
      (ratPow r m - 2) * (evalIntPoly (umSplit m cs k) s + (s + r) * umErr m cs s r)
    rw [ih, hsplit_sum]
    grind

/-- `|umErr m P s r| ≤ umErrBound m P` whenever `0 ≤ s ≤ 1` and `0 ≤ r ≤ 2`. -/
theorem umErr_abs_le_on_box (m : Nat) :
    ∀ (P : List Int) {s r : Rat},
      (0 : Rat) ≤ s → s ≤ 1 → (0 : Rat) ≤ r → r ≤ 2 →
      ratAbs (umErr m P s r) ≤ ((umErrBound m P : Nat) : Rat)
  | [], _, _, _, _, _, _ => by
    simp only [umErr, umErrBound]
    have ha0 : ratAbs 0 = 0 := by unfold ratAbs; split <;> grind
    rw [ha0]; exact Rat.le_refl
  | _ :: cs, s, r, hs0, hs1, hr0, hr2 => by
    simp only [umErr, umErrBound]
    have hU := evalIntPoly_abs_le_on_unit (umSplit m cs (m - 1)) hs0 hs1
    have ih := umErr_abs_le_on_box m cs hs0 hs1 hr0 hr2
    have htri := ratAbs_add (evalIntPoly (umSplit m cs (m - 1)) s) ((s + r) * umErr m cs s r)
    have hsr_nn : (0 : Rat) ≤ s + r := by grind
    have hsr_le3 : s + r ≤ 3 := by grind
    rw [ratAbs_mul, ratAbs_of_nonneg hsr_nn] at htri
    have hmul : (s + r) * ratAbs (umErr m cs s r) ≤ (3 : Rat) * ((umErrBound m cs : Nat) : Rat) :=
      rat_mul_le_mul hsr_le3 ih hsr_nn (Rat.natCast_le_natCast.mpr (Nat.zero_le _))
    rw [Rat.natCast_add, Rat.natCast_mul]
    have h3 : (((3 : Nat) : Rat)) = 3 := rfl
    rw [h3]
    grind

/-- Zero polynomial maps to zero components under `umSplit m`. -/
theorem umSplit_zero_of_isZero (m : Nat) :
    ∀ (P : List Int),
      PolyIsZero (intPolyToRat P) →
      ∀ i : Nat, PolyIsZero (intPolyToRat (umSplit m P i))
  | [], _, _ => fun _ => rfl
  | c :: cs, hz, i => by
    have hc0 : (c : Rat) = 0 := hz 0
    have hcs : PolyIsZero (intPolyToRat cs) := fun k => hz (k + 1)
    have ih := umSplit_zero_of_isZero m cs hcs
    cases i with
    | zero =>
      intro k
      simp only [umSplit, intPolyToRat_add, intPolyToRat_scale, polyCoeff_add, polyCoeff_scale]
      cases k with
      | zero =>
        simp only [intPolyToRat, polyCoeff_cons_zero, hc0, ih (m - 1) 0]; grind
      | succ t =>
        simp only [intPolyToRat, polyCoeff_cons_succ, polyCoeff_nil, ih 0 t, ih (m - 1) (t + 1)]
        grind
    | succ r =>
      intro k
      simp only [umSplit, intPolyToRat_add, polyCoeff_add]
      cases k with
      | zero =>
        change (0 : Rat) + polyCoeff (intPolyToRat (umSplit m cs r)) 0 = 0
        rw [ih r 0]; grind
      | succ t =>
        change polyCoeff (intPolyToRat (umSplit m cs (r + 1))) t +
          polyCoeff (intPolyToRat (umSplit m cs r)) (t + 1) = 0
        rw [ih (r + 1) t, ih r (t + 1)]; grind

/-- Exact leading-degree preservation under `umSplit m` (`2 ≤ m`):
`umSplit m P 0` has exact degree `d` (with leading coeff `P_d`), and every `umSplit m P i` (`1 ≤ i`)
vanishes at all degrees `≥ d`. -/
theorem umSplit_hasExactDeg {m : Nat} (hm2 : 2 ≤ m) :
    ∀ (P : List Int) (d : Nat),
      HasExactDeg (intPolyToRat P) d →
      HasExactDeg (intPolyToRat (umSplit m P 0)) d ∧
      polyCoeff (intPolyToRat (umSplit m P 0)) d = polyCoeff (intPolyToRat P) d ∧
      (∀ i : Nat, 1 ≤ i → ∀ k : Nat, d ≤ k → polyCoeff (intPolyToRat (umSplit m P i)) k = 0)
  | [], d, hd => absurd (polyCoeff_nil d) hd.1
  | c :: cs, 0, hd => by
    have hcs0 : PolyIsZero (intPolyToRat cs) := fun k => hd.2 (k + 1) (Nat.succ_pos k)
    have ih0 := umSplit_zero_of_isZero m cs hcs0
    have hU0_0 : polyCoeff (intPolyToRat (umSplit m (c :: cs) 0)) 0 = (c : Rat) := by
      simp only [umSplit, intPolyToRat_add, intPolyToRat_scale, polyCoeff_add, polyCoeff_scale]
      change (c : Rat) + ((0 : Rat) + ((2 : Int) : Rat) * polyCoeff (intPolyToRat (umSplit m cs (m - 1))) 0) = _
      rw [ih0 (m - 1) 0]; grind
    have hU0_bd : PolyBoundedDeg (intPolyToRat (umSplit m (c :: cs) 0)) 0 := by
      intro k hk
      cases k with
      | zero => omega
      | succ t =>
        simp only [umSplit, intPolyToRat_add, intPolyToRat_scale, polyCoeff_add, polyCoeff_scale]
        change (0 : Rat) + (polyCoeff (intPolyToRat (umSplit m cs 0)) t +
          ((2 : Int) : Rat) * polyCoeff (intPolyToRat (umSplit m cs (m - 1))) (t + 1)) = 0
        rw [ih0 0 t, ih0 (m - 1) (t + 1)]; grind
    have hUi_van : ∀ i : Nat, 1 ≤ i → ∀ k : Nat, 0 ≤ k →
        polyCoeff (intPolyToRat (umSplit m (c :: cs) i)) k = 0 := by
      intro i hi k _
      cases i with
      | zero => omega
      | succ r =>
        simp only [umSplit, intPolyToRat_add, polyCoeff_add]
        cases k with
        | zero =>
          change (0 : Rat) + polyCoeff (intPolyToRat (umSplit m cs r)) 0 = 0
          rw [ih0 r 0]; grind
        | succ t =>
          change polyCoeff (intPolyToRat (umSplit m cs (r + 1))) t +
            polyCoeff (intPolyToRat (umSplit m cs r)) (t + 1) = 0
          rw [ih0 (r + 1) t, ih0 r (t + 1)]; grind
    exact ⟨⟨by rw [hU0_0]; exact hd.1, hU0_bd⟩, hU0_0, hUi_van⟩
  | c :: cs, d + 1, hd => by
    have hcs_deg : HasExactDeg (intPolyToRat cs) d :=
      ⟨hd.1, fun k hk => hd.2 (k + 1) (Nat.succ_lt_succ hk)⟩
    rcases umSplit_hasExactDeg hm2 cs d hcs_deg with ⟨hU0_deg, hU0_lead, hUi_van⟩
    have hm1_pos : 1 ≤ m - 1 := by omega
    have hU0'_lead : polyCoeff (intPolyToRat (umSplit m (c :: cs) 0)) (d + 1) =
        polyCoeff (intPolyToRat (c :: cs)) (d + 1) := by
      simp only [umSplit, intPolyToRat_add, intPolyToRat_scale, polyCoeff_add, polyCoeff_scale]
      change (0 : Rat) + (polyCoeff (intPolyToRat (umSplit m cs 0)) d +
        ((2 : Int) : Rat) * polyCoeff (intPolyToRat (umSplit m cs (m - 1))) (d + 1)) =
        polyCoeff (intPolyToRat cs) d
      rw [hU0_lead, hUi_van (m - 1) hm1_pos (d + 1) (by omega)]; grind
    have hU0'_bd : PolyBoundedDeg (intPolyToRat (umSplit m (c :: cs) 0)) (d + 1) := by
      intro k hk
      cases k with
      | zero => omega
      | succ t =>
        simp only [umSplit, intPolyToRat_add, intPolyToRat_scale, polyCoeff_add, polyCoeff_scale]
        change (0 : Rat) + (polyCoeff (intPolyToRat (umSplit m cs 0)) t +
          ((2 : Int) : Rat) * polyCoeff (intPolyToRat (umSplit m cs (m - 1))) (t + 1)) = 0
        rw [hU0_deg.2 t (by omega), hUi_van (m - 1) hm1_pos (t + 1) (by omega)]; grind
    have hUi'_van : ∀ i : Nat, 1 ≤ i → ∀ k : Nat, d + 1 ≤ k →
        polyCoeff (intPolyToRat (umSplit m (c :: cs) i)) k = 0 := by
      intro i hi k hk
      cases i with
      | zero => omega
      | succ r =>
        cases k with
        | zero => omega
        | succ t =>
          simp only [umSplit, intPolyToRat_add, polyCoeff_add]
          change polyCoeff (intPolyToRat (umSplit m cs (r + 1))) t +
            polyCoeff (intPolyToRat (umSplit m cs r)) (t + 1) = 0
          have h1 : polyCoeff (intPolyToRat (umSplit m cs (r + 1))) t = 0 :=
            hUi_van (r + 1) (Nat.succ_pos r) t (by omega)
          have h2 : polyCoeff (intPolyToRat (umSplit m cs r)) (t + 1) = 0 := by
            cases r with
            | zero => exact hU0_deg.2 (t + 1) (by omega)
            | succ r' => exact hUi_van (r' + 1) (Nat.succ_pos r') (t + 1) (by omega)
          rw [h1, h2]; grind
    exact ⟨⟨by rw [hU0'_lead]; exact hd.1, hU0'_bd⟩, hU0'_lead, hUi'_van⟩

/-- Polymorphic minor submatrix obtained by deleting row `r` and column `c`. -/
def genSubMatrix {α : Type} (M : Nat → Nat → α) (r c : Nat) : Nat → Nat → α :=
  fun i j => M (skipIdx r i) (skipIdx c j)

/-- Finite sum of integer polynomials `∑_{i=0}^{K-1} f(i)`. -/
def intPolyFinSum : Nat → (Nat → List Int) → List Int
  | 0, _ => []
  | k + 1, f => intPolyAdd (intPolyFinSum k f) (f k)

/-- Laplace determinant of an `n × n` matrix of integer polynomials `List Int`. -/
def intPolyDet : Nat → (Nat → Nat → List Int) → List Int
  | 0, _ => [1]
  | n + 1, M =>
    intPolyFinSum (n + 1) (fun c =>
      intPolyScale (altSign c) (intPolyMul (M 0 c) (intPolyDet n (genSubMatrix M 0 c))))

/-- Laplace determinant of an `n × n` matrix of rationals `Rat`. -/
def umRatDet : Nat → (Nat → Nat → Rat) → Rat
  | 0, _ => 1
  | n + 1, M =>
    finSum (n + 1) (fun c =>
      ((altSign c : Int) : Rat) * M 0 c * umRatDet n (genSubMatrix M 0 c))

private theorem ratDet_congr :
    ∀ (n : Nat) {A B : Nat → Nat → Rat},
      (∀ i j, i < n → j < n → A i j = B i j) →
      umRatDet n A = umRatDet n B
  | 0, _, _, _ => rfl
  | n + 1, A, B, h => by
    unfold umRatDet
    refine finSum_congr (n + 1) ?_
    intro c hc
    have h0c : A 0 c = B 0 c := h 0 c (Nat.succ_pos n) hc
    have hsub : umRatDet n (genSubMatrix A 0 c) = umRatDet n (genSubMatrix B 0 c) := by
      refine ratDet_congr n ?_
      intro i j hi hj
      unfold genSubMatrix
      have h1 : skipIdx 0 i < n + 1 := by unfold skipIdx; split <;> omega
      have h2 : skipIdx c j < n + 1 := by unfold skipIdx; split <;> omega
      exact h _ _ h1 h2
    rw [h0c, hsub]

private theorem intCast_intDet :
    ∀ (n : Nat) (B : Nat → Nat → Int),
      ((intDet n B : Int) : Rat) = umRatDet n (fun i j => ((B i j : Int) : Rat))
  | 0, _ => rfl
  | n + 1, B => by
    have hsum : ∀ (K : Nat) (g : Nat → Int),
        ((intFinSum K g : Int) : Rat) = finSum K (fun k => ((g k : Int) : Rat)) := by
      intro K g; induction K with
      | zero => rfl
      | succ s ih => rw [intFinSum_succ, finSum_succ, Rat.intCast_add, ih]
    change ((intFinSum (n + 1) (fun c => altSign c * B 0 c * intDet n (subMatrix B 0 c)) : Int) : Rat) = _
    rw [hsum]
    unfold umRatDet
    refine finSum_congr (n + 1) ?_
    intro c _
    rw [Rat.intCast_mul, Rat.intCast_mul, intCast_intDet n (subMatrix B 0 c)]
    rfl

private theorem evalIntPoly_intPolyDet :
    ∀ (n : Nat) (M : Nat → Nat → List Int) (s : Rat),
      evalIntPoly (intPolyDet n M) s = umRatDet n (fun i j => evalIntPoly (M i j) s)
  | 0, _, _ => by
    simp only [intPolyDet, umRatDet, evalIntPoly]
    grind
  | n + 1, M, s => by
    have hsum : ∀ (K : Nat) (f : Nat → List Int),
        evalIntPoly (intPolyFinSum K f) s = finSum K (fun k => evalIntPoly (f k) s) := by
      intro K f; induction K with
      | zero => rfl
      | succ t ih => rw [intPolyFinSum, evalIntPoly_intPolyAdd, finSum_succ, ih]
    unfold intPolyDet umRatDet
    rw [hsum]
    refine finSum_congr (n + 1) ?_
    intro c _
    rw [evalIntPoly_intPolyScale, evalIntPoly_intPolyMul, evalIntPoly_intPolyDet n (genSubMatrix M 0 c) s]
    have hsub : umRatDet n (fun i j => evalIntPoly (genSubMatrix M 0 c i j) s) =
        umRatDet n (genSubMatrix (fun i j => evalIntPoly (M i j) s) 0 c) := rfl
    rw [hsub]
    grind

private theorem ratDet_scale_all :
    ∀ (n : Nat) (α : Rat) (M : Nat → Nat → Rat),
      umRatDet n (fun i j => α * M i j) = ratPow α n * umRatDet n M
  | 0, _, _ => by
    simp only [umRatDet, ratPow]
    grind
  | n + 1, α, M => by
    unfold umRatDet
    change finSum (n + 1) (fun c =>
        ((altSign c : Int) : Rat) * (α * M 0 c) * umRatDet n (genSubMatrix (fun i j => α * M i j) 0 c)) =
      (α * ratPow α n) * finSum (n + 1) (fun c =>
        ((altSign c : Int) : Rat) * M 0 c * umRatDet n (genSubMatrix M 0 c))
    rw [← finSum_const_mul]
    refine finSum_congr (n + 1) ?_
    intro c _
    have hsub : genSubMatrix (fun i j => α * M i j) 0 c = fun i j => α * genSubMatrix M 0 c i j := rfl
    rw [hsub, ratDet_scale_all n α (genSubMatrix M 0 c)]
    grind

/-- Polynomial multiplication matrix modulo `Y^m - 2` associated to `U : Nat → List Int`. -/
def polyMultModXmSubTwo (m : Nat) (U : Nat → List Int) (i j : Nat) : List Int :=
  if j ≤ i then U (i - j) else intPolyScale 2 (U (m + i - j))

/-- Generalized degree-`m` Galois norm polynomial `N_{m, P}(X) = det_m(M_{U(X)}) ∈ ℤ[X]`. -/
def umNormPoly (m : Nat) (P : List Int) : List Int :=
  intPolyDet m (polyMultModXmSubTwo m (umSplit m P))

private theorem intPolyDet_deg_le :
    ∀ (n d : Nat) (M : Nat → Nat → List Int),
      (∀ i j, i < n → j < n → ∀ k, d < k → polyCoeff (intPolyToRat (M i j)) k = 0) →
      ∀ k, n * d < k → polyCoeff (intPolyToRat (intPolyDet n M)) k = 0
  | 0, _, _, _, k, hk => by
    cases k with
    | zero => omega
    | succ _ => simp [intPolyDet, intPolyToRat, polyCoeff_cons_succ, polyCoeff_nil]
  | n + 1, d, M, hM, k, hk => by
    have hsum_van : ∀ (K : Nat) (f : Nat → List Int),
        (∀ c, c < K → polyCoeff (intPolyToRat (f c)) k = 0) →
        polyCoeff (intPolyToRat (intPolyFinSum K f)) k = 0 := by
      intro K f hf; induction K with
      | zero => exact polyCoeff_nil k
      | succ s ih =>
        unfold intPolyFinSum
        rw [intPolyToRat_add, polyCoeff_add, ih (fun c hc => hf c (Nat.lt_succ_of_lt hc)),
            hf s (Nat.lt_succ_self s)]
        grind
    unfold intPolyDet
    apply hsum_van (n + 1)
    intro c hc
    rw [intPolyToRat_scale, intPolyToRat_mul, polyCoeff_scale, polyCoeff_mul]
    have hz : finSum (k + 1) (fun u =>
        polyCoeff (intPolyToRat (M 0 c)) u *
          polyCoeff (intPolyToRat (intPolyDet n (genSubMatrix M 0 c))) (k - u)) =
        finSum (k + 1) (fun _ => 0) := by
      refine finSum_congr (k + 1) ?_
      intro u _
      by_cases hud : d < u
      · rw [hM 0 c (Nat.succ_pos n) hc u hud]; grind
      · have hku : n * d < k - u := by
          have _hnd : (n + 1) * d = n * d + d := Nat.succ_mul n d
          omega
        have ih_sub := intPolyDet_deg_le n d (genSubMatrix M 0 c)
          (fun i j hi hj r hr => by
            unfold genSubMatrix
            have h1 : skipIdx 0 i < n + 1 := by unfold skipIdx; split <;> omega
            have h2 : skipIdx c j < n + 1 := by unfold skipIdx; split <;> omega
            exact hM _ _ h1 h2 r hr)
          (k - u) hku
        rw [ih_sub]; grind
    rw [hz, finSum_const_zero]; grind

private theorem intPolyDet_diag_hasExactDeg :
    ∀ (n d : Nat) (M : Nat → Nat → List Int),
      (∀ i, i < n → HasExactDeg (intPolyToRat (M i i)) d) →
      (∀ i j, i < n → j < n → i ≠ j → ∀ k, d ≤ k → polyCoeff (intPolyToRat (M i j)) k = 0) →
      HasExactDeg (intPolyToRat (intPolyDet n M)) (n * d)
  | 0, d, _, _, _ => by
    rw [Nat.zero_mul]
    refine ⟨?_, ?_⟩
    · simp [intPolyDet, intPolyToRat]
    · intro k hk
      cases k with
      | zero => omega
      | succ _ => simp [intPolyDet, intPolyToRat, polyCoeff_cons_succ, polyCoeff_nil]
  | n + 1, d, M, hdiag, hoff => by
    have hsplit_fin : ∀ (K : Nat) (f : Nat → List Int) (r : Nat),
        polyCoeff (intPolyToRat (intPolyFinSum (K + 1) f)) r =
          polyCoeff (intPolyToRat (f 0)) r +
            polyCoeff (intPolyToRat (intPolyFinSum K (fun t => f (t + 1)))) r := by
      intro K f r
      induction K with
      | zero =>
        simp only [intPolyFinSum, intPolyToRat_add, polyCoeff_add]
        change (0 : Rat) + polyCoeff (intPolyToRat (f 0)) r =
          polyCoeff (intPolyToRat (f 0)) r + 0
        grind
      | succ s ih =>
        change polyCoeff (intPolyToRat (intPolyAdd (intPolyFinSum (s + 1) f) (f (s + 1)))) r =
          polyCoeff (intPolyToRat (f 0)) r +
            polyCoeff (intPolyToRat (intPolyAdd (intPolyFinSum s (fun t => f (t + 1))) (f (s + 1)))) r
        simp only [intPolyToRat_add, polyCoeff_add]
        rw [ih]
        grind
    have hsub00 : HasExactDeg (intPolyToRat (intPolyDet n (genSubMatrix M 0 0))) (n * d) := by
      refine intPolyDet_diag_hasExactDeg n d (genSubMatrix M 0 0) ?_ ?_
      · intro i hi
        unfold genSubMatrix skipIdx
        simp only [Nat.not_lt_zero, ↓reduceIte]
        exact hdiag (i + 1) (Nat.succ_lt_succ hi)
      · intro i j hi hj hij k hk
        unfold genSubMatrix skipIdx
        simp only [Nat.not_lt_zero, ↓reduceIte]
        exact hoff (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj) (by omega) k hk
    have hterm0 : HasExactDeg
        (intPolyToRat (intPolyScale (altSign 0) (intPolyMul (M 0 0) (intPolyDet n (genSubMatrix M 0 0)))))
        ((n + 1) * d) := by
      have hm0 : HasExactDeg (polyMul (intPolyToRat (M 0 0)) (intPolyToRat (intPolyDet n (genSubMatrix M 0 0))))
          (d + n * d) := hasExactDeg_mul (hdiag 0 (Nat.succ_pos n)) hsub00
      have hd_eq : d + n * d = (n + 1) * d := by rw [Nat.succ_mul, Nat.add_comm]
      rw [hd_eq] at hm0
      have ha0 : altSign 0 = 1 := rfl
      rw [ha0]
      refine ⟨?_, ?_⟩
      · rw [intPolyToRat_scale, intPolyToRat_mul, polyCoeff_scale]
        change (1 : Rat) * _ ≠ 0
        rw [Rat.one_mul]
        exact hm0.1
      · intro k hk
        rw [intPolyToRat_scale, intPolyToRat_mul, polyCoeff_scale, hm0.2 k hk]
        grind
    have hall_le : ∀ i j, i < n + 1 → j < n + 1 → ∀ k, d < k →
        polyCoeff (intPolyToRat (M i j)) k = 0 := by
      intro i j hi hj k hk
      by_cases he : i = j
      · subst he; exact (hdiag i hi).2 k hk
      · exact hoff i j hi hj he k (Nat.le_of_lt hk)
    have htail_van : ∀ k, (n + 1) * d ≤ k →
        polyCoeff (intPolyToRat (intPolyFinSum n (fun t =>
          intPolyScale (altSign (t + 1)) (intPolyMul (M 0 (t + 1)) (intPolyDet n (genSubMatrix M 0 (t + 1))))))) k = 0 := by
      intro k hk
      have hsum0 : ∀ (K : Nat), K ≤ n →
          polyCoeff (intPolyToRat (intPolyFinSum K (fun t =>
            intPolyScale (altSign (t + 1)) (intPolyMul (M 0 (t + 1)) (intPolyDet n (genSubMatrix M 0 (t + 1))))))) k = 0 := by
        intro K hKn
        induction K with
        | zero => exact polyCoeff_nil k
        | succ s ih =>
          unfold intPolyFinSum
          rw [intPolyToRat_add, polyCoeff_add, ih (by omega)]
          rw [intPolyToRat_scale, intPolyToRat_mul, polyCoeff_scale, polyCoeff_mul]
          have hz : finSum (k + 1) (fun u =>
              polyCoeff (intPolyToRat (M 0 (s + 1))) u *
                polyCoeff (intPolyToRat (intPolyDet n (genSubMatrix M 0 (s + 1)))) (k - u)) =
              finSum (k + 1) (fun _ => 0) := by
            refine finSum_congr (k + 1) ?_
            intro u _
            by_cases hud : d ≤ u
            · rw [hoff 0 (s + 1) (Nat.succ_pos n) (by omega) (by omega) u hud]; grind
            · have hku : n * d < k - u := by
                have _hnd : (n + 1) * d = n * d + d := Nat.succ_mul n d
                omega
              have hd_sub := intPolyDet_deg_le n d (genSubMatrix M 0 (s + 1))
                (fun i j hi hj r hr => by
                  unfold genSubMatrix
                  have h1 : skipIdx 0 i < n + 1 := by unfold skipIdx; split <;> omega
                  have h2 : skipIdx (s + 1) j < n + 1 := by unfold skipIdx; split <;> omega
                  exact hall_le _ _ h1 h2 r hr)
                (k - u) hku
              rw [hd_sub]; grind
          rw [hz, finSum_const_zero]; grind
      exact hsum0 n (Nat.le_refl n)
    unfold intPolyDet
    refine ⟨?_, ?_⟩
    · rw [hsplit_fin n _ ((n + 1) * d), htail_van ((n + 1) * d) (Nat.le_refl _), Rat.add_zero]
      exact hterm0.1
    · intro k hk
      rw [hsplit_fin n _ k, hterm0.2 k hk, htail_van k (Nat.le_of_lt hk), Rat.add_zero]

/-- **Galois Norm Non-Vanishing (`umNormPoly_nonZero`)**:
For every `m ≥ 2` and every non-zero `P ∈ ℤ[X]`, `IntPolyNonZero (umNormPoly m P)`. -/
theorem umNormPoly_nonZero {m : Nat} (hm2 : 2 ≤ m) {P : List Int} (hP : IntPolyNonZero P) :
    IntPolyNonZero (umNormPoly m P) := by
  have hbd : PolyBoundedDeg (intPolyToRat P) P.length := by
    intro k hk
    apply polyCoeff_eq_zero_of_length_le
    rw [length_intPolyToRat]; omega
  have hex : ∃ k ≤ P.length, polyCoeff (intPolyToRat P) k ≠ 0 := by
    apply Classical.byContradiction
    intro hall
    apply hP
    intro k
    by_cases hle : k ≤ P.length
    · apply Classical.byContradiction
      intro hne; exact hall ⟨k, hle, hne⟩
    · exact hbd k (by omega)
  rcases exists_hasExactDeg_of_bounded P.length (intPolyToRat P) hbd hex with ⟨d, _, hPdeg⟩
  rcases umSplit_hasExactDeg hm2 P d hPdeg with ⟨hU0_deg, _, hUi_van⟩
  have hnorm_deg : HasExactDeg (intPolyToRat (umNormPoly m P)) (m * d) := by
    unfold umNormPoly
    refine intPolyDet_diag_hasExactDeg m d (polyMultModXmSubTwo m (umSplit m P)) ?_ ?_
    · intro i _
      unfold polyMultModXmSubTwo
      have hle : i ≤ i := Nat.le_refl i
      have hsub : i - i = 0 := Nat.sub_self i
      simp only [hle, ↓reduceIte, hsub]
      exact hU0_deg
    · intro i j _hi hj hij k hk
      unfold polyMultModXmSubTwo
      by_cases hji : j ≤ i
      · simp only [hji, ↓reduceIte]
        exact hUi_van (i - j) (by omega) k hk
      · simp only [hji, ↓reduceIte, intPolyToRat_scale, polyCoeff_scale]
        rw [hUi_van (m + i - j) (by omega) k hk]; grind
  intro hz
  exact hnorm_deg.1 (hz (m * d))

/-- Tabulate `f(start), f(start + 1), ..., f(start + len - 1)` as a `List Rat`. -/
def tabulateRat (f : Nat → Rat) : Nat → Nat → List Rat
  | _, 0 => []
  | start, len + 1 => f start :: tabulateRat f (start + 1) len

private theorem length_tabulateRat (f : Nat → Rat) :
    ∀ (start len : Nat), (tabulateRat f start len).length = len
  | _, 0 => rfl
  | start, len + 1 => by simp [tabulateRat, length_tabulateRat f (start + 1) len]

private theorem polyCoeff_tabulateRat (f : Nat → Rat) :
    ∀ (start len i : Nat), i < len → polyCoeff (tabulateRat f start len) i = f (start + i)
  | _, 0, _, hi => by omega
  | start, _ + 1, 0, _ => by simp [tabulateRat]
  | start, len + 1, i + 1, hi => by
    simp only [tabulateRat, polyCoeff_cons_succ]
    rw [polyCoeff_tabulateRat f (start + 1) len i (by omega)]
    exact congrArg f (by omega)

private theorem mem_tabulateRat_le (f : Nat → Rat) (B : Nat) :
    ∀ (start len : Nat),
      (∀ i, i < len → ratAbs (f (start + i)) ≤ ((B : Nat) : Rat)) →
      ∀ r ∈ tabulateRat f start len, ratAbs r ≤ ((B : Nat) : Rat)
  | _, 0, _, _, hr => by simp [tabulateRat] at hr
  | start, len + 1, hbound, r, hr => by
    simp only [tabulateRat] at hr
    cases List.mem_cons.mp hr with
    | inl heq =>
      subst heq
      simpa using hbound 0 (Nat.succ_pos len)
    | inr hmem =>
      refine mem_tabulateRat_le f B (start + 1) len ?_ r hmem
      intro i hi
      have h1 := hbound (i + 1) (Nat.succ_lt_succ hi)
      have ha : start + 1 + i = start + (i + 1) := by omega
      rw [ha]
      exact h1

private theorem intPolyHeight_scaleRatPolyToInt_le {D B : Nat} (hD : 1 ≤ D) (hB : 1 ≤ B) :
    ∀ (U : List Rat),
      (∀ r ∈ U, r.den ∣ D) →
      (∀ r ∈ U, ratAbs r ≤ ((B : Nat) : Rat)) →
      intPolyHeight (scaleRatPolyToInt D U) ≤ D * B
  | [], _, _ => by
    simp only [scaleRatPolyToInt, intPolyHeight]
    exact Nat.mul_pos hD hB
  | r :: rs, hdvd, habs => by
    simp only [scaleRatPolyToInt, intPolyHeight]
    have ihr := intPolyHeight_scaleRatPolyToInt_le hD hB rs
      (fun x hx => hdvd x (List.mem_cons_of_mem r hx))
      (fun x hx => habs x (List.mem_cons_of_mem r hx))
    have hc_eq : (((r.num * (((D / r.den : Nat) : Int)) : Int) : Rat)) = ((D : Nat) : Rat) * r := by
      have hscale := intPolyToRat_scaleRatPolyToInt (r :: rs) D hdvd
      simp only [scaleRatPolyToInt, intPolyToRat, polyScale] at hscale
      exact (List.cons.inj hscale).1
    have hc_abs : (r.num * (((D / r.den : Nat) : Int))).natAbs ≤ D * B := by
      apply Rat.natCast_le_natCast.mp
      rw [← ratAbs_intCast, hc_eq, ratAbs_mul,
          ratAbs_of_nonneg (Rat.natCast_le_natCast.mpr (Nat.zero_le D)),
          Rat.natCast_mul]
      exact Rat.mul_le_mul_of_nonneg_left (habs r List.mem_cons_self)
        (Rat.natCast_le_natCast.mpr (Nat.zero_le D))
    have hm_le : ∀ a b t : Nat, a ≤ t → b ≤ t → Nat.max a b ≤ t := by
      intro a b t ha hb
      have hd : Nat.max a b = if a ≤ b then b else a := rfl
      rw [hd]; split <;> omega
    exact hm_le _ _ _ hc_abs ihr

private def umNatFinSum : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | k + 1, f => umNatFinSum k f + f k

private theorem le_umNatFinSum :
    ∀ (K i : Nat) (f : Nat → Nat), i < K → f i ≤ umNatFinSum K f
  | 0, _, _, hi => by omega
  | k + 1, i, f, hi => by
    unfold umNatFinSum
    by_cases hik : i = k
    · subst hik; omega
    · have h1 := le_umNatFinSum k i f (by omega)
      omega

/-- **Full Transcendence of LeVeque's `ξ_m` (`levequeUm_transcendental`)**:
For every `m ≥ 1`, `¬ IsAlgebraicCauchy (levequeUmCauchy m)`. -/
theorem levequeUm_transcendental {m : Nat} (_hm1 : 1 ≤ m) :
    ¬ IsAlgebraicCauchy (levequeUmCauchy m) := by
  unfold levequeUmCauchy
  by_cases hm2 : 2 ≤ m
  · simp only [hm2, ↓reduceDIte]
    have hm1 : 1 ≤ m := by omega
    rintro ⟨P, hP_nz, htends⟩
    apply liouvilleCauchy_transcendental (b := 2) (by decide)
    refine ⟨umNormPoly m P, umNormPoly_nonZero hm2 hP_nz, ?_⟩
    let B_U : Nat := 1 + umNatFinSum m (fun i => intPolyL1 (umSplit m P i))
    let C_E : Nat := umErrBound m P
    let K_m : Nat := m * factNat (m - 1) * 4 ^ (m - 1)
    let C_A : Nat := K_m * (B_U ^ (m - 1)) + 1
    let C_B : Nat := (m * K_m) * (B_U ^ m) + 1
    let C_rem : Nat := C_A * C_E + C_B + 1
    intro ε hε
    have h2_pos : (0 : Rat) < 2 := by decide
    have hhalf_pos : (0 : Rat) < ε / 2 := by
      rw [Rat.div_def]; exact rat_mul_pos hε (rat_inv_pos h2_pos)
    have hCA_pos : (0 : Rat) < ((C_A : Nat) : Rat) := rat_natCast_pos (by unfold C_A; omega)
    have hCrem_pos : (0 : Rat) < ((C_rem : Nat) : Rat) := rat_natCast_pos (by unfold C_rem; omega)
    have hε1_pos : (0 : Rat) < (ε / 2) / ((C_A : Nat) : Rat) := by
      rw [Rat.div_def]; exact rat_mul_pos hhalf_pos (rat_inv_pos hCA_pos)
    rcases htends ((ε / 2) / ((C_A : Nat) : Rat)) hε1_pos with ⟨N₁, hN₁⟩
    let D_target : Nat := (((C_rem : Nat) : Rat) / (ε / 2)).num.natAbs + 2
    refine ⟨Nat.max (N₁ + 1) (D_target + 1), fun K hK => ?_⟩
    cases K with
    | zero =>
      have : 1 ≤ 0 := Nat.le_trans (Nat.succ_pos N₁) (Nat.le_trans (Nat.le_max_left _ _) hK)
      omega
    | succ M =>
      have hM_ge_N₁ : N₁ ≤ M := by
        have h1 : N₁ + 1 ≤ M + 1 := Nat.le_trans (Nat.le_max_left _ _) hK
        omega
      have _hM_ge_Dt : D_target ≤ M := by
        have h1 : D_target + 1 ≤ M + 1 := Nat.le_trans (Nat.le_max_right _ _) hK
        omega
      let s := liouvilleSeq 2 (M + 1)
      let r := root2Approx m M
      rcases liouvilleSeq_in_unit (b := 2) (by decide) (M + 1) with ⟨hs0, hs1⟩
      rcases root2Approx_enclosure hm2 M with ⟨hr1, hr2, hrd_nn, hrd_hi⟩
      have hr0 : (0 : Rat) ≤ r := by grind
      let f_s : Nat → Rat := fun i => evalIntPoly (umSplit m P i) s
      let V_rat : List Rat := tabulateRat f_s 0 m
      let D : Nat := ratPolyCommonDen V_rat
      let Q_s : List Int := scaleRatPolyToInt D V_rat
      have hD_pos_nat : 1 ≤ D := ratPolyCommonDen_pos V_rat
      have hD_rpos : (0 : Rat) < ((D : Nat) : Rat) := rat_natCast_pos hD_pos_nat
      have hDm_rpos : (0 : Rat) < ratPow ((D : Nat) : Rat) m := ratPow_pos hD_rpos m
      have hDm1_rpos : (0 : Rat) < ratPow ((D : Nat) : Rat) (m - 1) := ratPow_pos hD_rpos (m - 1)
      have hQs_deg : ∀ k : Nat, m ≤ k → intPolyCoeff Q_s k = 0 := by
        intro k hk
        apply intPolyCoeff_eq_zero_of_length_le
        unfold Q_s
        rw [length_scaleRatPolyToInt, length_tabulateRat]
        exact hk
      have hQs_coeff : ∀ i : Nat, i < m →
          ((intPolyCoeff Q_s i : Int) : Rat) = ((D : Nat) : Rat) * f_s i := by
        intro i hi
        rw [intPolyCoeff_cast_rat]
        unfold Q_s
        rw [intPolyToRat_scaleRatPolyToInt V_rat D (den_dvd_ratPolyCommonDen V_rat),
            polyCoeff_scale]
        unfold V_rat
        rw [polyCoeff_tabulateRat f_s 0 m i hi, Nat.zero_add]
      have hQs_height : intPolyHeight Q_s ≤ D * B_U := by
        apply intPolyHeight_scaleRatPolyToInt_le hD_pos_nat (by unfold B_U; omega) V_rat
          (den_dvd_ratPolyCommonDen V_rat)
        apply mem_tabulateRat_le f_s B_U 0 m
        intro i hi
        rw [Nat.zero_add]
        have h1 := evalIntPoly_abs_le_on_unit (umSplit m P i) hs0 hs1
        have h2 : intPolyL1 (umSplit m P i) ≤ B_U := by
          have hl := le_umNatFinSum m i (fun t => intPolyL1 (umSplit m P t)) hi
          unfold B_U; omega
        exact Rat.le_trans h1 (Rat.natCast_le_natCast.mpr h2)
      have hdet_Qs : ((intDet m (multModXmSubTwo m Q_s) : Int) : Rat) =
          ratPow ((D : Nat) : Rat) m * evalIntPoly (umNormPoly m P) s := by
        rw [intCast_intDet, umNormPoly, evalIntPoly_intPolyDet, ← ratDet_scale_all]
        refine ratDet_congr m ?_
        intro i j hi hj
        unfold multModXmSubTwo polyMultModXmSubTwo
        by_cases hji : j ≤ i
        · simp only [hji, ↓reduceIte]
          exact hQs_coeff (i - j) (by omega)
        · simp only [hji, ↓reduceIte, Rat.intCast_mul, evalIntPoly_intPolyScale]
          rw [hQs_coeff (m + i - j) (by omega)]
          have h2 : (((2 : Int) : Rat)) = 2 := rfl
          rw [h2]; grind
      have heval_Qs : evalIntPoly Q_s r =
          ((D : Nat) : Rat) * finSum m (fun i => f_s i * ratPow r i) := by
        rw [evalIntPoly_eq_finSum_of_deg_lt Q_s r m hQs_deg, ← finSum_const_mul]
        refine finSum_congr m ?_
        intro i hi
        rw [hQs_coeff i hi]
        grind
      have hadj_id := adjugate_mod_xmSubTwo_eval_id hm1 hQs_deg r
      rw [hdet_Qs, heval_Qs] at hadj_id
      have hseq_eq : (levequeUmCauchyGe2 m hm2).seq M = s + r := by
        change r + s = s + r; grind
      have hhorner := evalIntPoly_umSplit hm2 P s r
      change evalIntPoly P (s + r) = finSum m (fun i => f_s i * ratPow r i) +
        (ratPow r m - 2) * umErr m P s r at hhorner
      have hDm_split : ratPow ((D : Nat) : Rat) m =
          ((D : Nat) : Rat) * ratPow ((D : Nat) : Rat) (m - 1) := by
        have hm_eq : m = (m - 1) + 1 := by omega
        conv => lhs; rw [hm_eq]
        rw [ratPow_succ]
      let α_A : Rat := adjPolyA m Q_s r / ratPow ((D : Nat) : Rat) (m - 1)
      let α_B : Rat := adjPolyB m Q_s r / ratPow ((D : Nat) : Rat) m
      have hNP_decomp : evalIntPoly (umNormPoly m P) s =
          evalIntPoly P ((levequeUmCauchyGe2 m hm2).seq M) * α_A +
          ((2 : Rat) - ratPow r m) * (α_A * umErr m P s r + α_B) := by
        have hcan_m := Rat.inv_mul_cancel (ratPow ((D : Nat) : Rat) m) (um_rat_ne_zero_of_pos hDm_rpos)
        have hcan_1 := Rat.mul_inv_cancel ((D : Nat) : Rat) (um_rat_ne_zero_of_pos hD_rpos)
        have hinv_m : (ratPow ((D : Nat) : Rat) m)⁻¹ =
            (((D : Nat) : Rat))⁻¹ * (ratPow ((D : Nat) : Rat) (m - 1))⁻¹ := by
          rw [hDm_split,
              rat_inv_mul_distrib (um_rat_ne_zero_of_pos hD_rpos) (um_rat_ne_zero_of_pos hDm1_rpos)
                (um_rat_ne_zero_of_pos (rat_mul_pos hD_rpos hDm1_rpos))]
        have hmul_id := congrArg (fun z => (ratPow ((D : Nat) : Rat) m)⁻¹ * z) hadj_id
        have hl : (ratPow ((D : Nat) : Rat) m)⁻¹ *
            (ratPow ((D : Nat) : Rat) m * evalIntPoly (umNormPoly m P) s) =
            evalIntPoly (umNormPoly m P) s := by
          rw [← Rat.mul_assoc, hcan_m, Rat.one_mul]
        change (ratPow ((D : Nat) : Rat) m)⁻¹ *
            (ratPow ((D : Nat) : Rat) m * evalIntPoly (umNormPoly m P) s) =
          (ratPow ((D : Nat) : Rat) m)⁻¹ *
            (((D : Nat) : Rat) * finSum m (fun i => f_s i * ratPow r i) * adjPolyA m Q_s r -
              (ratPow r m - 2) * adjPolyB m Q_s r) at hmul_id
        rw [hl] at hmul_id
        rw [hmul_id, hseq_eq, hhorner]
        unfold α_A α_B
        simp only [Rat.div_def]
        rw [hinv_m]
        generalize (ratPow ((D : Nat) : Rat) (m - 1))⁻¹ = Dm1_inv
        generalize ratPow r m = Rm_val
        generalize finSum m (fun i => f_s i * ratPow r i) = S_val
        calc ((((D : Nat) : Rat))⁻¹ * Dm1_inv) *
              (((D : Nat) : Rat) * S_val * adjPolyA m Q_s r - (Rm_val - 2) * adjPolyB m Q_s r)
            = (((D : Nat) : Rat) * (((D : Nat) : Rat))⁻¹) *
                (S_val * (adjPolyA m Q_s r * Dm1_inv)) -
              (Rm_val - 2) * (adjPolyB m Q_s r * ((((D : Nat) : Rat))⁻¹ * Dm1_inv)) := by grind
          _ = _ := by rw [hcan_1]; grind
      have hαA_le : ratAbs α_A ≤ ((C_A : Nat) : Rat) := by
        unfold α_A
        rw [Rat.div_def, ratAbs_mul,
            ratAbs_of_nonneg (Rat.le_of_lt (rat_inv_pos hDm1_rpos)), ← Rat.div_def]
        apply rat_div_le_of_le_mul hDm1_rpos
        have hA_raw := adjPolyA_abs_le_on_two hm1 Q_s hr0 hr2
        have hH_pow : ratPow ((intPolyHeight Q_s : Nat) : Rat) (m - 1) ≤
            ratPow ((B_U : Nat) : Rat) (m - 1) * ratPow ((D : Nat) : Rat) (m - 1) := by
          have hp := ratPow_mono (Rat.natCast_le_natCast.mpr (Nat.zero_le _))
            (Rat.natCast_le_natCast.mpr hQs_height) (m - 1)
          rw [Rat.natCast_mul, ratPow_mul_distrib] at hp
          rw [Rat.mul_comm (ratPow ((D : Nat) : Rat) (m - 1))] at hp
          exact hp
        have hmA := Rat.mul_le_mul_of_nonneg_left hH_pow
          (Rat.natCast_le_natCast.mpr (Nat.zero_le K_m))
        have hKm_eq : ((K_m : Nat) : Rat) *
            (ratPow ((B_U : Nat) : Rat) (m - 1) * ratPow ((D : Nat) : Rat) (m - 1)) ≤
            ((C_A : Nat) : Rat) * ratPow ((D : Nat) : Rat) (m - 1) := by
          rw [← natCast_pow_eq_ratPow B_U (m - 1), ← Rat.mul_assoc, ← Rat.natCast_mul]
          exact rat_mul_le_mul_of_nonneg_right
            (Rat.natCast_le_natCast.mpr (by unfold C_A; omega))
            (Rat.le_of_lt hDm1_rpos)
        exact Rat.le_trans hA_raw (Rat.le_trans hmA hKm_eq)
      have hαB_le : ratAbs α_B ≤ ((C_B : Nat) : Rat) := by
        unfold α_B
        rw [Rat.div_def, ratAbs_mul,
            ratAbs_of_nonneg (Rat.le_of_lt (rat_inv_pos hDm_rpos)), ← Rat.div_def]
        apply rat_div_le_of_le_mul hDm_rpos
        have hB_raw := adjPolyB_abs_le_on_two hm1 Q_s hr0 hr2
        have hH_pow : ratPow ((intPolyHeight Q_s : Nat) : Rat) m ≤
            ratPow ((B_U : Nat) : Rat) m * ratPow ((D : Nat) : Rat) m := by
          have hp := ratPow_mono (Rat.natCast_le_natCast.mpr (Nat.zero_le _))
            (Rat.natCast_le_natCast.mpr hQs_height) m
          rw [Rat.natCast_mul, ratPow_mul_distrib] at hp
          rw [Rat.mul_comm (ratPow ((D : Nat) : Rat) m)] at hp
          exact hp
        have hmKm : m * m * factNat (m - 1) * 4 ^ (m - 1) = m * K_m := by
          unfold K_m; simp only [Nat.mul_assoc]
        rw [hmKm] at hB_raw
        have hmB := Rat.mul_le_mul_of_nonneg_left hH_pow
          (Rat.natCast_le_natCast.mpr (Nat.zero_le (m * K_m)))
        have hCB_eq : ((m * K_m : Nat) : Rat) *
            (ratPow ((B_U : Nat) : Rat) m * ratPow ((D : Nat) : Rat) m) ≤
            ((C_B : Nat) : Rat) * ratPow ((D : Nat) : Rat) m := by
          rw [← natCast_pow_eq_ratPow B_U m, ← Rat.mul_assoc, ← Rat.natCast_mul]
          exact rat_mul_le_mul_of_nonneg_right
            (Rat.natCast_le_natCast.mpr (by unfold C_B; omega))
            (Rat.le_of_lt hDm_rpos)
        exact Rat.le_trans hB_raw (Rat.le_trans hmB hCB_eq)
      have hE_le := umErr_abs_le_on_box m P hs0 hs1 hr0 hr2
      have hrem_le : ratAbs (α_A * umErr m P s r + α_B) ≤ ((C_rem : Nat) : Rat) := by
        have ht := ratAbs_add (α_A * umErr m P s r) α_B
        rw [ratAbs_mul] at ht
        have hm1_e := rat_mul_le_mul hαA_le hE_le (ratAbs_nonneg _)
          (Rat.natCast_le_natCast.mpr (Nat.zero_le _))
        rw [← Rat.natCast_mul] at hm1_e
        unfold C_rem
        rw [Rat.natCast_add, Rat.natCast_add]
        have h1 : (((1 : Nat) : Rat)) = 1 := rfl
        rw [h1]
        grind
      change ratAbs (evalIntPoly (umNormPoly m P) s) ≤ ε
      rw [hNP_decomp]
      have htri := ratAbs_add
        (evalIntPoly P ((levequeUmCauchyGe2 m hm2).seq M) * α_A)
        (((2 : Rat) - ratPow r m) * (α_A * umErr m P s r + α_B))
      have hterm1 : ratAbs (evalIntPoly P ((levequeUmCauchyGe2 m hm2).seq M) * α_A) ≤ ε / 2 := by
        rw [ratAbs_mul]
        have hP_le := hN₁ M hM_ge_N₁
        have hm := rat_mul_le_mul hP_le hαA_le (ratAbs_nonneg _) (Rat.le_of_lt hCA_pos)
        have hcan : ((ε / 2) / ((C_A : Nat) : Rat)) * ((C_A : Nat) : Rat) = ε / 2 := by
          rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ (um_rat_ne_zero_of_pos hCA_pos)]
          grind
        rw [hcan] at hm
        exact hm
      have hterm2 : ratAbs (((2 : Rat) - ratPow r m) * (α_A * umErr m P s r + α_B)) ≤ ε / 2 := by
        rw [ratAbs_mul, ratAbs_of_nonneg hrd_nn]
        have hm := rat_mul_le_mul hrd_hi hrem_le hrd_nn (Rat.le_of_lt hCrem_pos)
        have h2M_pos : (0 : Rat) < ((2 * (M + 1) : Nat) : Rat) := rat_natCast_pos (by omega)
        have h2M_ge : (((C_rem : Nat) : Rat) / (ε / 2)) ≤ ((2 * (M + 1) : Nat) : Rat) := by
          have hceil := rat_le_num_natAbs (((C_rem : Nat) : Rat) / (ε / 2))
          have hstep : (((((C_rem : Nat) : Rat) / (ε / 2)).num.natAbs : Nat) : Rat) ≤
              ((D_target : Nat) : Rat) := Rat.natCast_le_natCast.mpr (by unfold D_target; omega)
          have hnat : D_target ≤ 2 * (M + 1) := by omega
          exact Rat.le_trans hceil (Rat.le_trans hstep (Rat.natCast_le_natCast.mpr hnat))
        have hrhs : ((1 : Rat) / ((2 * (M + 1) : Nat) : Rat)) * ((C_rem : Nat) : Rat) ≤ ε / 2 := by
          have heq_div : ((1 : Rat) / ((2 * (M + 1) : Nat) : Rat)) * ((C_rem : Nat) : Rat) =
              ((C_rem : Nat) : Rat) / ((2 * (M + 1) : Nat) : Rat) := by
            simp only [Rat.div_def]; grind
          rw [heq_div]
          apply rat_div_le_of_le_mul h2M_pos
          have hm2_r := Rat.mul_le_mul_of_nonneg_left h2M_ge (Rat.le_of_lt hhalf_pos)
          have hcan : (ε / 2) * (((C_rem : Nat) : Rat) / (ε / 2)) = ((C_rem : Nat) : Rat) := by
            rw [Rat.div_def]
            have hc := Rat.mul_inv_cancel (ε / 2) (um_rat_ne_zero_of_pos hhalf_pos)
            calc (ε / 2) * (((C_rem : Nat) : Rat) * (ε / 2)⁻¹)
                = ((C_rem : Nat) : Rat) * ((ε / 2) * (ε / 2)⁻¹) := by grind
              _ = ((C_rem : Nat) : Rat) := by rw [hc]; grind
          rw [hcan] at hm2_r
          exact hm2_r
        exact Rat.le_trans hm hrhs
      have hsum_eps : ε / 2 + ε / 2 = ε := by
        simp only [Rat.div_def]
        have hc := Rat.mul_inv_cancel (2 : Rat) (by decide)
        calc ε * (2 : Rat)⁻¹ + ε * (2 : Rat)⁻¹ = ε * ((2 : Rat) * (2 : Rat)⁻¹) := by grind
          _ = ε := by rw [hc]; grind
      exact Rat.le_trans htri (by rw [← hsum_eps]; exact um_rat_add_le_add hterm1 hterm2)
  · simp only [hm2, ↓reduceDIte]
    exact liouvilleCauchy_transcendental (b := 2) (by decide)

/-! ### 5. Sub-Degree Repulsion, Degree-`m` Super-Approximation, Infinite `U_m` Hierarchy & Negative Control -/

/-- Multiplication of `L : List Int` by the linear polynomial `A + B Y` preserving exact list length `+ 1`. -/
def intLinearMul (A B : Int) (L : List Int) : List Int :=
  intPolyAdd (intPolyScale A L) (0 :: intPolyScale B L)

private theorem length_intPolyAdd_le_succ :
    ∀ (U V : List Int), U.length + 1 = V.length → (intPolyAdd U V).length = V.length
  | [], _, _ => by simp [intPolyAdd]
  | _ :: _, [], h => by simp at h
  | _ :: us, _ :: vs, h => by
    simp only [List.length_cons] at h
    simp [intPolyAdd, length_intPolyAdd_le_succ us vs (by omega)]

private theorem length_intLinearMul (A B : Int) (L : List Int) :
    (intLinearMul A B L).length = L.length + 1 := by
  unfold intLinearMul
  have hV : (0 :: intPolyScale B L).length = L.length + 1 := by simp [intPolyScale]
  rw [← hV]
  apply length_intPolyAdd_le_succ
  simp [intPolyScale]

private theorem evalIntPoly_intLinearMul (A B : Int) (L : List Int) (y : Rat) :
    evalIntPoly (intLinearMul A B L) y = ((A : Rat) + (B : Rat) * y) * evalIntPoly L y := by
  unfold intLinearMul
  rw [evalIntPoly_intPolyAdd, evalIntPoly_intPolyScale]
  change (A : Rat) * evalIntPoly L y + ((0 : Rat) + y * evalIntPoly (intPolyScale B L) y) = _
  rw [evalIntPoly_intPolyScale]
  grind

/-- Exact denominator-cleared shifted polynomial `B^(polyDeg P) * P(Y + A / B) ∈ ℤ[Y]`. -/
def intShiftPolyCleared : List Int → Int → Int → List Int
  | [], _, _ => []
  | [c], _, _ => [c]
  | c :: c₁ :: rest, A, B =>
    intPolyAdd [c * (B ^ (c₁ :: rest).length)]
      (intLinearMul A B (intShiftPolyCleared (c₁ :: rest) A B))

/-- Length of `intShiftPolyCleared P A B` equals `P.length`. -/
theorem length_intShiftPolyCleared :
    ∀ (P : List Int) (A B : Int), (intShiftPolyCleared P A B).length = P.length
  | [], _, _ => rfl
  | [_], _, _ => rfl
  | c :: c₁ :: rest, A, B => by
    unfold intShiftPolyCleared
    have ih := length_intShiftPolyCleared (c₁ :: rest) A B
    have hlen_lin : (intLinearMul A B (intShiftPolyCleared (c₁ :: rest) A B)).length =
        (c₁ :: rest).length + 1 := by
      rw [length_intLinearMul, ih]
    cases hlin : intLinearMul A B (intShiftPolyCleared (c₁ :: rest) A B) with
    | nil =>
      rw [hlin] at hlen_lin
      simp at hlen_lin
    | cons _ tail_lin =>
      rw [hlin] at hlen_lin
      simp only [List.length_cons] at hlen_lin ⊢
      simp only [intPolyAdd, List.length_cons]
      exact hlen_lin

/-- Exact evaluation identity: for `1 ≤ B`,
`evalIntPoly (intShiftPolyCleared P A B) y = B^(polyDeg P) * evalIntPoly P (y + A / B)`. -/
theorem evalIntPoly_intShiftPolyCleared :
    ∀ (P : List Int) (A : Int) {B : Nat}, 1 ≤ B → ∀ (y : Rat),
      evalIntPoly (intShiftPolyCleared P A (B : Int)) y =
        ratPow ((B : Nat) : Rat) (polyDeg P) *
          evalIntPoly P (y + (A : Rat) / ((B : Nat) : Rat))
  | [], _, _, _, _ => by
    simp only [intShiftPolyCleared, polyDeg, ratPow, evalIntPoly]; grind
  | [c], _, _, _, _ => by
    simp only [intShiftPolyCleared, polyDeg, ratPow, evalIntPoly]; grind
  | c :: c₁ :: rest, A, B, hB, y => by
    have hB_rpos : (0 : Rat) < ((B : Nat) : Rat) := rat_natCast_pos hB
    have hinv := Rat.inv_mul_cancel ((B : Nat) : Rat) (um_rat_ne_zero_of_pos hB_rpos)
    have hdeg_tail : polyDeg (c₁ :: rest) + 1 = (c₁ :: rest).length := by
      cases rest <;> rfl
    have hdeg_head : polyDeg (c :: c₁ :: rest) = polyDeg (c₁ :: rest) + 1 := by
      unfold polyDeg; exact hdeg_tail.symm
    have hpow_cast : ∀ e : Nat, ((((B : Int) ^ e : Int) : Rat)) = ratPow ((B : Nat) : Rat) e := by
      intro e; induction e with
      | zero => rfl
      | succ s ih =>
        rw [Int.pow_succ, Rat.intCast_mul, ih, ratPow_succ]
        have hBc : (((B : Int) : Rat)) = ((B : Nat) : Rat) := rfl
        rw [hBc]; grind
    unfold intShiftPolyCleared
    rw [evalIntPoly_intPolyAdd, evalIntPoly_intLinearMul,
        evalIntPoly_intShiftPolyCleared (c₁ :: rest) A hB y, hdeg_head]
    change (((c * ((B : Int) ^ (c₁ :: rest).length) : Int) : Rat) + y * 0) +
        ((A : Rat) + (((B : Int) : Rat)) * y) *
          (ratPow ((B : Nat) : Rat) (polyDeg (c₁ :: rest)) *
            evalIntPoly (c₁ :: rest) (y + (A : Rat) / ((B : Nat) : Rat))) =
      (((B : Nat) : Rat) * ratPow ((B : Nat) : Rat) (polyDeg (c₁ :: rest))) *
        ((c : Rat) + (y + (A : Rat) / ((B : Nat) : Rat)) *
          evalIntPoly (c₁ :: rest) (y + (A : Rat) / ((B : Nat) : Rat)))
    rw [Rat.intCast_mul, hpow_cast, ← hdeg_tail, ratPow_succ]
    have hBc : (((B : Int) : Rat)) = ((B : Nat) : Rat) := rfl
    rw [hBc, Rat.div_def]
    generalize ratPow ((B : Nat) : Rat) (polyDeg (c₁ :: rest)) = R
    generalize evalIntPoly (c₁ :: rest) (y + (A : Rat) * (((B : Nat) : Rat))⁻¹) = E
    have hA_can : (A : Rat) * (((B : Nat) : Rat))⁻¹ * ((B : Nat) : Rat) = (A : Rat) := by
      calc (A : Rat) * (((B : Nat) : Rat))⁻¹ * ((B : Nat) : Rat)
          = (A : Rat) * ((((B : Nat) : Rat))⁻¹ * ((B : Nat) : Rat)) := by grind
        _ = (A : Rat) := by rw [hinv]; grind
    grind

private theorem evalIntPoly_zero_of_isZero :
    ∀ (Q : List Int), PolyIsZero (intPolyToRat Q) → ∀ y : Rat, evalIntPoly Q y = 0
  | [], _, _ => rfl
  | c :: cs, hz, y => by
    have hc0 : (c : Rat) = 0 := hz 0
    have hcs := evalIntPoly_zero_of_isZero cs (fun k => hz (k + 1)) y
    change (c : Rat) + y * evalIntPoly cs y = 0
    rw [hc0, hcs]; grind

private theorem nat_cast_window_nodup :
    ∀ (len start : Nat), ((List.range len).map (fun i => ((start + i : Nat) : Rat))).Nodup
  | 0, _ => List.Pairwise.nil
  | k + 1, s => by
    have hrw : (List.range (k + 1)).map (fun i => ((s + i : Nat) : Rat)) =
        ((s : Nat) : Rat) :: (List.range k).map (fun i => (((s + 1) + i : Nat) : Rat)) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      simp only [Nat.add_zero]
      refine congrArg (((s : Nat) : Rat) :: ·) (List.map_congr_left ?_)
      intro i _
      simp only [Function.comp_apply]
      exact congrArg (fun n : Nat => (n : Rat)) (by omega)
    rw [hrw]
    refine List.nodup_cons.mpr ⟨?_, nat_cast_window_nodup k (s + 1)⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨i, _, heq⟩
    have hlt : ((s : Nat) : Rat) < (((s + 1) + i : Nat) : Rat) :=
      Rat.natCast_lt_natCast.mpr (by omega)
    grind

/-- Non-zero preservation under `intShiftPolyCleared`: for `1 ≤ B`,
`IntPolyNonZero P → IntPolyNonZero (intShiftPolyCleared P A (B : Int))`. -/
theorem intShiftPolyCleared_nonZero {P : List Int} (A : Int) {B : Nat} (hB : 1 ≤ B)
    (hP : IntPolyNonZero P) :
    IntPolyNonZero (intShiftPolyCleared P A (B : Int)) := by
  intro hz
  have hQ_eval0 : ∀ y : Rat, evalIntPoly (intShiftPolyCleared P A (B : Int)) y = 0 :=
    evalIntPoly_zero_of_isZero _ hz
  have hB_rpos : (0 : Rat) < ((B : Nat) : Rat) := rat_natCast_pos hB
  have hpow_pos : (0 : Rat) < ratPow ((B : Nat) : Rat) (polyDeg P) := ratPow_pos hB_rpos (polyDeg P)
  have hP_eval0 : ∀ x : Rat, evalIntPoly P x = 0 := by
    intro x
    let y := x - (A : Rat) / ((B : Nat) : Rat)
    have hid := evalIntPoly_intShiftPolyCleared P A hB y
    rw [hQ_eval0 y] at hid
    have hxy : y + (A : Rat) / ((B : Nat) : Rat) = x := by unfold y; grind
    rw [hxy] at hid
    have hm := congrArg (fun z => (ratPow ((B : Nat) : Rat) (polyDeg P))⁻¹ * z) hid.symm
    change (ratPow ((B : Nat) : Rat) (polyDeg P))⁻¹ *
        (ratPow ((B : Nat) : Rat) (polyDeg P) * evalIntPoly P x) =
      (ratPow ((B : Nat) : Rat) (polyDeg P))⁻¹ * 0 at hm
    rw [← Rat.mul_assoc, Rat.inv_mul_cancel _ (um_rat_ne_zero_of_pos hpow_pos),
        Rat.one_mul, Rat.mul_zero] at hm
    exact hm
  let nodes := (List.range (P.length + 1)).map (fun i => ((i : Nat) : Rat))
  have hnd : nodes.Nodup := by
    simpa using nat_cast_window_nodup (P.length + 1) 0
  have hbd : PolyBoundedDeg (intPolyToRat P) P.length := by
    intro k hk
    apply polyCoeff_eq_zero_of_length_le
    rw [length_intPolyToRat]; omega
  have hjet : ∀ α ∈ nodes, ∀ k < 1, hasseEval (intPolyToRat P) α k = 0 := by
    intro α _ k hk
    have hk0 : k = 0 := by omega
    subst hk0
    rw [hasseEval_zero, polyEval_intPolyToRat]
    exact hP_eval0 α
  have hsum : P.length < natListSum (nodes.map (fun _ => 1)) := by
    rw [natListSum_replicate_one]
    unfold nodes; simp
  exact hP (zero_of_jet_multiplicity_gt_deg nodes hnd (fun _ => 1) (intPolyToRat P)
    P.length hbd hjet hsum)

/-- Coefficient height bound on `intShiftPolyCleared P A B` when `A.natAbs ≤ B` and `1 ≤ B`:
`intPolyHeight (intShiftPolyCleared P A (B : Int)) ≤ 2^(polyDeg P + 1) * intPolyHeight P * B^(polyDeg P)`. -/
theorem intPolyHeight_intShiftPolyCleared_le :
    ∀ (P : List Int) (A : Int) {B : Nat},
      1 ≤ B → A.natAbs ≤ B →
      intPolyHeight (intShiftPolyCleared P A (B : Int)) ≤
        (2 ^ (polyDeg P + 1)) * intPolyHeight P * (B ^ polyDeg P) := by
  have hcoeff_bd : ∀ (P : List Int) (A : Int) {B : Nat},
      1 ≤ B → A.natAbs ≤ B →
      ∀ k : Nat,
        (intPolyCoeff (intShiftPolyCleared P A (B : Int)) k).natAbs ≤
          (2 ^ (polyDeg P + 1) - 1) * intPolyHeight P * (B ^ polyDeg P) := by
    intro P
    induction P with
    | nil =>
      intro _ _ _ _ k
      simp [intShiftPolyCleared, intPolyCoeff]
    | cons c tail ih =>
      cases tail with
      | nil =>
        intro _ _ _ _ k
        simp only [intShiftPolyCleared, polyDeg, Nat.zero_add, Nat.pow_one, Nat.pow_zero, Nat.mul_one]
        cases k with
        | zero =>
          simp only [intPolyCoeff, intPolyHeight]
          have h21 : 2 - 1 = 1 := rfl
          rw [h21, Nat.one_mul]
          exact Nat.le_max_left c.natAbs 1
        | succ _ =>
          simp [intPolyCoeff]
      | cons c₁ rest =>
        intro A B hB hAB k
        have hdeg_tail : polyDeg (c₁ :: rest) + 1 = (c₁ :: rest).length := by
          cases rest <;> rfl
        have hdeg_head : polyDeg (c :: c₁ :: rest) = polyDeg (c₁ :: rest) + 1 := by
          unfold polyDeg; exact hdeg_tail.symm
        have hH_tail : intPolyHeight (c₁ :: rest) ≤ intPolyHeight (c :: c₁ :: rest) :=
          Nat.le_max_right c.natAbs (intPolyHeight (c₁ :: rest))
        have hc_le : c.natAbs ≤ intPolyHeight (c :: c₁ :: rest) :=
          Nat.le_max_left c.natAbs (intPolyHeight (c₁ :: rest))
        unfold intShiftPolyCleared
        change (intPolyCoeff (intPolyAdd [c * ((B : Int) ^ (c₁ :: rest).length)]
          (intLinearMul A (B : Int) (intShiftPolyCleared (c₁ :: rest) A (B : Int)))) k).natAbs ≤ _
        rw [intPolyCoeff_add]
        let M_tail : Nat := (2 ^ (polyDeg (c₁ :: rest) + 1) - 1) * intPolyHeight (c :: c₁ :: rest) *
          (B ^ polyDeg (c₁ :: rest))
        have ih_le : ∀ r : Nat, (intPolyCoeff (intShiftPolyCleared (c₁ :: rest) A (B : Int)) r).natAbs ≤ M_tail := by
          intro r
          have h1 := ih A hB hAB r
          have h2 : (2 ^ (polyDeg (c₁ :: rest) + 1) - 1) * intPolyHeight (c₁ :: rest) * (B ^ polyDeg (c₁ :: rest)) ≤ M_tail :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hH_tail)
          exact Nat.le_trans h1 h2
        have hlin_le : (intPolyCoeff (intLinearMul A (B : Int) (intShiftPolyCleared (c₁ :: rest) A (B : Int))) k).natAbs ≤
            2 * B * M_tail := by
          unfold intLinearMul
          rw [intPolyCoeff_add, intPolyCoeff_scale]
          have htri := Int.natAbs_add_le
            (A * intPolyCoeff (intShiftPolyCleared (c₁ :: rest) A (B : Int)) k)
            (intPolyCoeff (0 :: intPolyScale (B : Int) (intShiftPolyCleared (c₁ :: rest) A (B : Int))) k)
          rw [Int.natAbs_mul] at htri
          have hterm1 : A.natAbs * (intPolyCoeff (intShiftPolyCleared (c₁ :: rest) A (B : Int)) k).natAbs ≤
              B * M_tail := Nat.mul_le_mul hAB (ih_le k)
          have hterm2 : (intPolyCoeff (0 :: intPolyScale (B : Int) (intShiftPolyCleared (c₁ :: rest) A (B : Int))) k).natAbs ≤
              B * M_tail := by
            cases k with
            | zero => simp [intPolyCoeff]
            | succ t =>
              simp only [intPolyCoeff, intPolyCoeff_scale, Int.natAbs_mul]
              have hBa : ((B : Int)).natAbs = B := rfl
              rw [hBa]
              exact Nat.mul_le_mul_left B (ih_le t)
          have h2B : B * M_tail + B * M_tail = 2 * B * M_tail := by rw [← Nat.two_mul, ← Nat.mul_assoc]
          omega
        have hc0_le : (intPolyCoeff [c * ((B : Int) ^ (c₁ :: rest).length)] k).natAbs ≤
            intPolyHeight (c :: c₁ :: rest) * (B ^ (polyDeg (c₁ :: rest) + 1)) := by
          cases k with
          | zero =>
            simp only [intPolyCoeff, Int.natAbs_mul]
            have hBp : (((B : Int) ^ (c₁ :: rest).length)).natAbs = B ^ (c₁ :: rest).length := by
              have haux : ∀ e : Nat, (((B : Int) ^ e)).natAbs = B ^ e := by
                intro e; induction e with
                | zero => rfl
                | succ s ihs =>
                  rw [Int.pow_succ, Int.natAbs_mul, ihs, Nat.pow_succ]
                  rfl
              exact haux (c₁ :: rest).length
            rw [hBp, ← hdeg_tail]
            exact Nat.mul_le_mul_right _ hc_le
          | succ s =>
            cases s <;> simp [intPolyCoeff]
        have htri_top := Int.natAbs_add_le
          (intPolyCoeff [c * ((B : Int) ^ (c₁ :: rest).length)] k)
          (intPolyCoeff (intLinearMul A (B : Int) (intShiftPolyCleared (c₁ :: rest) A (B : Int))) k)
        rw [hdeg_head]
        have hp2_rw : polyDeg (c₁ :: rest) + 1 + 1 = polyDeg (c₁ :: rest) + 2 := rfl
        rw [hp2_rw]
        have hcomb : intPolyHeight (c :: c₁ :: rest) * (B ^ (polyDeg (c₁ :: rest) + 1)) + 2 * B * M_tail =
            (2 ^ (polyDeg (c₁ :: rest) + 2) - 1) * intPolyHeight (c :: c₁ :: rest) *
              (B ^ (polyDeg (c₁ :: rest) + 1)) := by
          unfold M_tail
          have hp2_pos : 1 ≤ 2 ^ (polyDeg (c₁ :: rest) + 1) := Nat.pow_pos (by decide)
          have hp2_succ : 2 ^ (polyDeg (c₁ :: rest) + 2) = 2 * (2 ^ (polyDeg (c₁ :: rest) + 1)) := by
            rw [Nat.pow_succ 2 (polyDeg (c₁ :: rest) + 1), Nat.mul_comm]
          have hsub_id : 1 + 2 * (2 ^ (polyDeg (c₁ :: rest) + 1) - 1) =
              2 ^ (polyDeg (c₁ :: rest) + 2) - 1 := by
            rw [hp2_succ]; omega
          have hB_succ : B ^ (polyDeg (c₁ :: rest) + 1) = (B ^ polyDeg (c₁ :: rest)) * B :=
            Nat.pow_succ B (polyDeg (c₁ :: rest))
          rw [← hsub_id, hB_succ]
          generalize 2 ^ (polyDeg (c₁ :: rest) + 1) - 1 = S2
          generalize intPolyHeight (c :: c₁ :: rest) = H_tot
          generalize B ^ polyDeg (c₁ :: rest) = B_pow
          grind
        exact Nat.le_trans htri_top (by rw [← hcomb]; exact Nat.add_le_add hc0_le hlin_le)
  intro P A B hB hAB
  have hall := hcoeff_bd P A hB hAB
  let T_max : Nat := (2 ^ (polyDeg P + 1)) * intPolyHeight P * (B ^ polyDeg P)
  have hT_pos : 1 ≤ T_max :=
    Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by decide)) (intPolyHeight_pos P)) (Nat.pow_pos hB)
  have hlist_max : ∀ (L : List Int),
      (∀ i, (intPolyCoeff L i).natAbs ≤ T_max) →
      intPolyHeight L ≤ T_max := by
    intro L
    induction L with
    | nil =>
      intro _
      simp [intPolyHeight, hT_pos]
    | cons x xs ih =>
      intro hx
      simp only [intPolyHeight]
      have hx0 : x.natAbs ≤ T_max := hx 0
      have ihx : intPolyHeight xs ≤ T_max := ih (fun i => hx (i + 1))
      have hd : Nat.max x.natAbs (intPolyHeight xs) =
          if x.natAbs ≤ intPolyHeight xs then intPolyHeight xs else x.natAbs := rfl
      rw [hd]; split <;> omega
  refine hlist_max (intShiftPolyCleared P A (B : Int)) ?_
  intro i
  have h1 := hall i
  have h2 : (2 ^ (polyDeg P + 1) - 1) * intPolyHeight P * (B ^ polyDeg P) ≤ T_max :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.sub_le _ 1))
  exact Nat.le_trans h1 h2

/-- Weighted `L^1` norm on `[0, 3]` for `cs : List Int`. -/
def intPolyL1On3 : List Int → Nat
  | [] => 0
  | c :: cs => c.natAbs + 3 * intPolyL1On3 cs

/-- Horner Lipschitz constant on `[0, 3]` for `cs : List Int`. -/
def intPolyLipOn3 : List Int → Nat
  | [] => 0
  | _ :: cs => intPolyL1On3 cs + 3 * intPolyLipOn3 cs

private theorem evalIntPoly_abs_le_on_three :
    ∀ (cs : List Int) {x : Rat}, (0 : Rat) ≤ x → x ≤ 3 →
      ratAbs (evalIntPoly cs x) ≤ ((intPolyL1On3 cs : Nat) : Rat)
  | [], _, _, _ => by
    simp only [evalIntPoly, intPolyL1On3]
    have ha0 : ratAbs 0 = 0 := by unfold ratAbs; split <;> grind
    rw [ha0]; exact Rat.le_refl
  | c :: cs, x, hx0, hx3 => by
    change ratAbs ((c : Rat) + x * evalIntPoly cs x) ≤ ((c.natAbs + 3 * intPolyL1On3 cs : Nat) : Rat)
    have ih := evalIntPoly_abs_le_on_three cs hx0 hx3
    have htri := ratAbs_add (c : Rat) (x * evalIntPoly cs x)
    rw [ratAbs_mul, ratAbs_of_nonneg hx0, ratAbs_intCast c] at htri
    have hmul : x * ratAbs (evalIntPoly cs x) ≤ (3 : Rat) * ((intPolyL1On3 cs : Nat) : Rat) :=
      rat_mul_le_mul hx3 ih hx0 (Rat.natCast_le_natCast.mpr (Nat.zero_le _))
    rw [Rat.natCast_add, Rat.natCast_mul]
    have h3 : (((3 : Nat) : Rat)) = 3 := rfl
    rw [h3]; grind

/-- Horner Lipschitz bound on `[0, 3]`:
`|evalIntPoly cs x - evalIntPoly cs y| ≤ intPolyLipOn3 cs * |x - y|`. -/
theorem evalIntPoly_lipschitz_on_three :
    ∀ (cs : List Int) {x y : Rat},
      (0 : Rat) ≤ x → x ≤ 3 → (0 : Rat) ≤ y → y ≤ 3 →
      ratAbs (evalIntPoly cs x - evalIntPoly cs y) ≤
        ((intPolyLipOn3 cs : Nat) : Rat) * ratAbs (x - y)
  | [], _, _, _, _, _, _ => by
    change ratAbs ((0 : Rat) - 0) ≤ (0 : Rat) * _
    have h0 : (0 : Rat) - 0 = 0 := by grind
    have ha0 : ratAbs 0 = 0 := by unfold ratAbs; split <;> grind
    rw [h0, ha0]; grind
  | c :: cs, x, y, hx0, hx3, hy0, hy3 => by
    change ratAbs (((c : Rat) + x * evalIntPoly cs x) - ((c : Rat) + y * evalIntPoly cs y)) ≤
      ((intPolyL1On3 cs + 3 * intPolyLipOn3 cs : Nat) : Rat) * ratAbs (x - y)
    have hsplit : ((c : Rat) + x * evalIntPoly cs x) - ((c : Rat) + y * evalIntPoly cs y) =
        (x - y) * evalIntPoly cs x + y * (evalIntPoly cs x - evalIntPoly cs y) := by grind
    rw [hsplit]
    have htri := ratAbs_add ((x - y) * evalIntPoly cs x) (y * (evalIntPoly cs x - evalIntPoly cs y))
    rw [ratAbs_mul, ratAbs_mul, ratAbs_of_nonneg hy0] at htri
    have hbx := evalIntPoly_abs_le_on_three cs hx0 hx3
    have ih := evalIntPoly_lipschitz_on_three cs hx0 hx3 hy0 hy3
    have hm1 : ratAbs (x - y) * ratAbs (evalIntPoly cs x) ≤
        ratAbs (x - y) * ((intPolyL1On3 cs : Nat) : Rat) :=
      Rat.mul_le_mul_of_nonneg_left hbx (ratAbs_nonneg _)
    have hm2 : y * ratAbs (evalIntPoly cs x - evalIntPoly cs y) ≤
        (3 : Rat) * (((intPolyLipOn3 cs : Nat) : Rat) * ratAbs (x - y)) :=
      rat_mul_le_mul hy3 ih hy0
        (Rat.mul_nonneg (Rat.natCast_le_natCast.mpr (Nat.zero_le _)) (ratAbs_nonneg _))
    rw [Rat.natCast_add, Rat.natCast_mul]
    have h3 : (((3 : Nat) : Rat)) = 3 := rfl
    rw [h3]; grind

private theorem intPolyLipOn3_le_of_length :
    ∀ (cs : List Int) (m H : Nat),
      cs.length ≤ m → intPolyHeight cs ≤ H →
      intPolyL1On3 cs ≤ (3 ^ m - 1) * H ∧ intPolyLipOn3 cs ≤ m * (3 ^ m) * H
  | [], _, _, _, _ => by simp [intPolyL1On3, intPolyLipOn3]
  | _ :: _, 0, _, hlen, _ => by simp at hlen
  | c :: cs, k + 1, H, hlen, hH => by
    simp only [List.length_cons] at hlen
    simp only [intPolyHeight] at hH
    have hc_le : c.natAbs ≤ H := Nat.le_trans (Nat.le_max_left _ _) hH
    have hcs_H : intPolyHeight cs ≤ H := Nat.le_trans (Nat.le_max_right _ _) hH
    rcases intPolyLipOn3_le_of_length cs k H (by omega) hcs_H with ⟨hL1, hLip⟩
    simp only [intPolyL1On3, intPolyLipOn3]
    have hp3_pos : 1 ≤ 3 ^ k := Nat.pow_pos (by decide)
    have hpow_succ : 3 ^ (k + 1) = 3 * (3 ^ k) := by rw [Nat.pow_succ, Nat.mul_comm]
    refine ⟨?_, ?_⟩
    · have hm1 : 3 * intPolyL1On3 cs ≤ 3 * ((3 ^ k - 1) * H) := Nat.mul_le_mul_left 3 hL1
      have hsub_le : 1 + 3 * (3 ^ k - 1) ≤ 3 ^ (k + 1) - 1 := by
        rw [hpow_succ]; omega
      have hmul_H := Nat.mul_le_mul_right H hsub_le
      have hexp_H : (1 + 3 * (3 ^ k - 1)) * H = H + 3 * ((3 ^ k - 1) * H) := by
        generalize 3 ^ k - 1 = S3
        grind
      rw [hexp_H] at hmul_H
      exact Nat.le_trans (Nat.add_le_add hc_le hm1) hmul_H
    · have hL1_le : intPolyL1On3 cs ≤ (3 ^ k) * H :=
        Nat.le_trans hL1 (Nat.mul_le_mul_right H (Nat.sub_le (3 ^ k) 1))
      have hm2 : 3 * intPolyLipOn3 cs ≤ 3 * (k * (3 ^ k) * H) := Nat.mul_le_mul_left 3 hLip
      have hrhs : (3 ^ k) * H + 3 * (k * (3 ^ k) * H) ≤ (k + 1) * (3 ^ (k + 1)) * H := by
        rw [hpow_succ]
        generalize 3 ^ k = P3
        have h1 : P3 * H + 3 * (k * P3 * H) = (1 + 3 * k) * (P3 * H) := by grind
        have h2 : (k + 1) * (3 * P3) * H = (3 * k + 3) * (P3 * H) := by grind
        rw [h1, h2]
        exact Nat.mul_le_mul_right _ (by omega)
      exact Nat.le_trans (Nat.add_le_add hL1_le hm2) hrhs

private theorem length_le_polyDeg_succ :
    ∀ P : List Int, P.length ≤ polyDeg P + 1
  | [] => by simp [polyDeg]
  | [_] => by simp [polyDeg]
  | _ :: c₁ :: rest => by simp [polyDeg]

/-- Upward search for the smallest `K ≥ cur` satisfying `target ≤ (2^(K!))^(K + 1 - E_sub)`. -/
def findUmKAux (E_sub target cur : Nat) : Nat → Nat
  | 0 => cur
  | fuel + 1 =>
    if target ≤ (2 ^ factNat cur) ^ (cur + 1 - E_sub) then cur
    else findUmKAux E_sub target (cur + 1) fuel

/-- Canonical LeVeque factorial index `K(m, T_coeff, H) ≥ 2 m^2` for sub-degree repulsion in `ℚ(2^(1/m))`. -/
def findUmK (m T_coeff H : Nat) : Nat :=
  let K0 := 2 * m * m
  let target := T_coeff * (H ^ m)
  findUmKAux (m * (m - 1)) target K0 target

/-- **Generalized LeVeque Factorial Window Lemma (`findUmK_spec`)**:
For `2 ≤ m`, `1 ≤ T_coeff`, and `1 ≤ H`, `K := findUmK m T_coeff H` satisfies `2 m^2 ≤ K`,
`T_coeff * H^m * (2^(K!))^(m (m - 1)) ≤ 2^((K + 1)!)`, and
`2^(K!) ≤ max(2^((2 m^2)!), T_coeff^2) * H^(2 m)`. -/
theorem findUmK_spec {m T_coeff H : Nat} (hm2 : 2 ≤ m) (hT : 1 ≤ T_coeff) (hH : 1 ≤ H) :
    let K := findUmK m T_coeff H
    2 * m * m ≤ K ∧
    T_coeff * (H ^ m) * ((2 ^ factNat K) ^ (m * (m - 1))) ≤ 2 ^ factNat (K + 1) ∧
    2 ^ factNat K ≤ Nat.max (2 ^ factNat (2 * m * m)) (T_coeff * T_coeff) * (H ^ (2 * m)) := by
  let K0 := 2 * m * m
  let E_sub := m * (m - 1)
  let target := T_coeff * (H ^ m)
  have hK0_ge8 : 8 ≤ K0 := by
    unfold K0
    rw [Nat.mul_assoc 2 m m]
    have h4 : 4 ≤ m * m := Nat.mul_le_mul hm2 hm2
    exact Nat.mul_le_mul_left 2 h4
  have h2E_le_K0 : 2 * E_sub ≤ K0 := by
    unfold E_sub K0
    rw [Nat.mul_assoc 2 m m]
    exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left m (Nat.sub_le m 1))
  have haux : ∀ (fuel cur : Nat),
      K0 ≤ cur →
      target ≤ (2 ^ factNat (cur + fuel)) ^ (cur + fuel + 1 - E_sub) →
      (K0 < cur → (2 ^ factNat (cur - 1)) ^ (cur - E_sub) < target) →
      K0 ≤ findUmKAux E_sub target cur fuel ∧
      target ≤ (2 ^ factNat (findUmKAux E_sub target cur fuel)) ^
        (findUmKAux E_sub target cur fuel + 1 - E_sub) ∧
      (findUmKAux E_sub target cur fuel = K0 ∨
        (K0 < findUmKAux E_sub target cur fuel ∧
          (2 ^ factNat (findUmKAux E_sub target cur fuel - 1)) ^
            (findUmKAux E_sub target cur fuel - E_sub) < target)) := by
    intro fuel
    induction fuel with
    | zero =>
      intro cur hcur hend hprev
      simp only [Nat.add_zero, findUmKAux] at hend ⊢
      refine ⟨hcur, hend, ?_⟩
      by_cases heq : cur = K0
      · exact Or.inl heq
      · exact Or.inr ⟨by omega, hprev (by omega)⟩
    | succ f ih =>
      intro cur hcur hend hprev
      by_cases hok : target ≤ (2 ^ factNat cur) ^ (cur + 1 - E_sub)
      · have hstep : findUmKAux E_sub target cur (f + 1) = cur := by
          change (if target ≤ (2 ^ factNat cur) ^ (cur + 1 - E_sub) then cur
            else findUmKAux E_sub target (cur + 1) f) = cur
          simp only [hok, ↓reduceIte]
        rw [hstep]
        refine ⟨hcur, hok, ?_⟩
        by_cases heq : cur = K0
        · exact Or.inl heq
        · exact Or.inr ⟨by omega, hprev (by omega)⟩
      · have hstep : findUmKAux E_sub target cur (f + 1) = findUmKAux E_sub target (cur + 1) f := by
          change (if target ≤ (2 ^ factNat cur) ^ (cur + 1 - E_sub) then cur
            else findUmKAux E_sub target (cur + 1) f) = findUmKAux E_sub target (cur + 1) f
          simp only [hok, ↓reduceIte]
        rw [hstep]
        have hend' : target ≤ (2 ^ factNat (cur + 1 + f)) ^ (cur + 1 + f + 1 - E_sub) := by
          have ha : cur + 1 + f = cur + (f + 1) := by omega
          rw [ha]; exact hend
        refine ih (cur + 1) (by omega) hend' ?_
        intro _
        have hc1 : cur + 1 - 1 = cur := by omega
        rw [hc1]; omega
  have hend_top : target ≤ (2 ^ factNat (K0 + target)) ^ (K0 + target + 1 - E_sub) := by
    have h1 : 2 * (K0 + target) ≤ 2 ^ factNat (K0 + target) := by
      have hrw : K0 + target = (K0 + target - 1) + 1 := by omega
      rw [hrw]
      exact two_mul_succ_le_pow_fact (b := 2) (by decide) (K0 + target - 1)
    have hbase_ge : target ≤ 2 ^ factNat (K0 + target) := by omega
    have hpow_ge : 2 ^ factNat (K0 + target) ≤
        (2 ^ factNat (K0 + target)) ^ (K0 + target + 1 - E_sub) := by
      have hs : 1 ≤ K0 + target + 1 - E_sub := by omega
      simpa using nat_pow_mono_exp (Nat.pow_pos (by decide)) hs
    exact Nat.le_trans hbase_ge hpow_ge
  rcases haux target K0 (Nat.le_refl K0) hend_top (fun h => by omega) with ⟨hK_lo, hK_dom, hK_min⟩
  let K := findUmK m T_coeff H
  change K0 ≤ K at hK_lo
  change target ≤ (2 ^ factNat K) ^ (K + 1 - E_sub) at hK_dom
  change K = K0 ∨ (K0 < K ∧ (2 ^ factNat (K - 1)) ^ (K - E_sub) < target) at hK_min
  have hB_next : target * ((2 ^ factNat K) ^ E_sub) ≤ 2 ^ factNat (K + 1) := by
    have hm := Nat.mul_le_mul_right ((2 ^ factNat K) ^ E_sub) hK_dom
    have hrhs_eq : (2 ^ factNat K) ^ (K + 1 - E_sub) * ((2 ^ factNat K) ^ E_sub) =
        2 ^ factNat (K + 1) := by
      rw [← Nat.pow_add, ← Nat.pow_mul]
      have hexp : factNat K * (K + 1 - E_sub + E_sub) = factNat (K + 1) := by
        have hk1 : K + 1 - E_sub + E_sub = K + 1 := by omega
        rw [hk1, factNat_succ_eq, Nat.mul_comm]
      rw [hexp]
    rw [hrhs_eq] at hm
    exact hm
  have hB_upper : 2 ^ factNat K ≤ Nat.max (2 ^ factNat K0) (T_coeff * T_coeff) * (H ^ (2 * m)) := by
    cases hK_min with
    | inl heq0 =>
      rw [heq0]
      have hH2m_pos : 1 ≤ H ^ (2 * m) := Nat.pow_pos hH
      have h1 : 2 ^ factNat K0 ≤ Nat.max (2 ^ factNat K0) (T_coeff * T_coeff) :=
        Nat.le_max_left _ _
      have hm1 := Nat.mul_le_mul h1 hH2m_pos
      simpa using hm1
    | inr hgt =>
      rcases hgt with ⟨hK_gt, hprev_lt⟩
      let Bprev := 2 ^ factNat (K - 1)
      have hBK_eq : 2 ^ factNat K = Bprev ^ K := by
        have hK_succ : K = (K - 1) + 1 := by omega
        have hf : factNat K = factNat (K - 1) * K := by
          conv => lhs; rw [hK_succ, factNat_succ_eq]
          rw [← hK_succ, Nat.mul_comm]
        rw [hf, Nat.pow_mul]
      have hK_le_2 : K ≤ (K - E_sub) * 2 := by omega
      have hpow_le : Bprev ^ K ≤ Bprev ^ ((K - E_sub) * 2) :=
        nat_pow_mono_exp (Nat.pow_pos (by decide)) hK_le_2
      rw [Nat.pow_mul] at hpow_le
      have hprev_le : Bprev ^ (K - E_sub) ≤ target := Nat.le_of_lt hprev_lt
      have hsq_le : (Bprev ^ (K - E_sub)) ^ 2 ≤ target * target := by
        rw [Nat.pow_succ, Nat.pow_one]
        exact Nat.mul_le_mul hprev_le hprev_le
      have ht_sq : target * target = (T_coeff * T_coeff) * (H ^ (2 * m)) := by
        unfold target
        have hHm2 : (H ^ m) * (H ^ m) = H ^ (2 * m) := by
          rw [← Nat.pow_add]
          have h2m : m + m = 2 * m := by omega
          rw [h2m]
        rw [← hHm2]
        generalize H ^ m = Hm_v
        grind
      have hmax_r : (T_coeff * T_coeff) * (H ^ (2 * m)) ≤
          Nat.max (2 ^ factNat K0) (T_coeff * T_coeff) * (H ^ (2 * m)) :=
        Nat.mul_le_mul_right _ (Nat.le_max_right _ _)
      have _ := hT
      rw [hBK_eq]
      exact Nat.le_trans hpow_le (Nat.le_trans hsq_le (by rw [ht_sq]; exact hmax_r))
  exact ⟨hK_lo, hB_next, hB_upper⟩

/-- **Sub-Degree Mahler Repulsion in `ℚ(2^(1/m))` (`levequeUm_subdegree_repulsion`)**:
For every `m ≥ 2` and every degree `1 ≤ n < m`,
`MahlerUpperBound (levequeUmCauchy m) n ((m - 1) + 2 * m * (m * (m - 1)))` holds unconditionally. -/
theorem levequeUm_subdegree_repulsion {m n : Nat} (hm2 : 2 ≤ m) (hn1 : 1 ≤ n) (hnm : n < m) :
    MahlerUpperBound (levequeUmCauchy m) n ((m - 1) + 2 * m * (m * (m - 1))) := by
  unfold levequeUmCauchy
  simp only [hm2, ↓reduceDIte]
  have hm1 : 1 ≤ m := by omega
  let E_sub : Nat := m * (m - 1)
  let w_m : Nat := (m - 1) + 2 * m * E_sub
  let K_m : Nat := m * factNat (m - 1) * 4 ^ (m - 1)
  let C'_m : Nat := K_m * ((2 ^ m) ^ (m - 1))
  let L_m : Nat := m * (3 ^ m)
  let T_coeff : Nat := 8 * L_m * C'_m
  let D_m : Nat := Nat.max (2 ^ factNat (2 * m * m)) (T_coeff * T_coeff)
  let C_big : Nat := 4 * C'_m * (D_m ^ E_sub)
  have hKm_pos : 1 ≤ K_m :=
    Nat.mul_pos (Nat.mul_pos hm1 (factNat_pos (m - 1))) (Nat.pow_pos (by decide))
  have hCm_pos : 1 ≤ C'_m := Nat.mul_pos hKm_pos (Nat.pow_pos (Nat.pow_pos (by decide)))
  have hLm_pos : 1 ≤ L_m := Nat.mul_pos hm1 (Nat.pow_pos (by decide))
  have hT_pos : 1 ≤ T_coeff := Nat.mul_pos (Nat.mul_pos (by decide) hLm_pos) hCm_pos
  have hDm_pos : 1 ≤ D_m := Nat.le_trans (Nat.pow_pos (by decide)) (Nat.le_max_left _ _)
  have hCbig_pos : 1 ≤ C_big :=
    Nat.mul_pos (Nat.mul_pos (by decide) hCm_pos) (Nat.pow_pos hDm_pos)
  let c : Rat := (1 : Rat) / ((C_big : Nat) : Rat)
  have hCbig_rpos : (0 : Rat) < ((C_big : Nat) : Rat) := rat_natCast_pos hCbig_pos
  have hc_pos : (0 : Rat) < c := by
    unfold c; rw [Rat.div_def]; exact rat_mul_pos (by decide) (rat_inv_pos hCbig_rpos)
  refine ⟨c, hc_pos, ?_⟩
  intro P hdeg hnz _
  have hPlen_le_m : P.length ≤ m := by
    have h1 := length_le_polyDeg_succ P
    omega
  let H := intPolyHeight P
  have hH_pos : 1 ≤ H := intPolyHeight_pos P
  have hH_rpos : (0 : Rat) < ((H : Nat) : Rat) := rat_natCast_pos hH_pos
  rcases findUmK_spec hm2 hT_pos hH_pos with ⟨hK_lo, hBK_dom, hBK_upper⟩
  let K := findUmK m T_coeff H
  let BK := 2 ^ factNat K
  let AK := liouvilleClearedNat 2 K
  have hBK_pos : 1 ≤ BK := Nat.pow_pos (by decide)
  have hAK_le : AK ≤ BK := liouvilleClearedNat_le_pow (b := 2) (by decide) K
  let Q := intShiftPolyCleared P (AK : Int) (BK : Int)
  have hQ_nz : IntPolyNonZero Q := intShiftPolyCleared_nonZero (AK : Int) hBK_pos hnz
  have hQ_deg : ∀ k : Nat, m ≤ k → intPolyCoeff Q k = 0 := by
    intro k hk
    apply intPolyCoeff_eq_zero_of_length_le
    unfold Q
    rw [length_intShiftPolyCleared]
    omega
  have hQ_H : intPolyHeight Q ≤ (2 ^ m) * H * (BK ^ n) := by
    have hAK_abs : ((AK : Int)).natAbs ≤ BK := hAK_le
    have hraw := intPolyHeight_intShiftPolyCleared_le P (AK : Int) hBK_pos hAK_abs
    have hp2 : 2 ^ (polyDeg P + 1) ≤ 2 ^ m := nat_pow_mono_exp (by decide) (by omega)
    have hpB : BK ^ polyDeg P ≤ BK ^ n := nat_pow_mono_exp hBK_pos hdeg
    exact Nat.le_trans hraw (Nat.mul_le_mul (Nat.mul_le_mul_right H hp2) hpB)
  have hdet_ne : intDet m (multModXmSubTwo m Q) ≠ 0 :=
    multModXmSubTwo_det_ne_zero hm1 hQ_nz hQ_deg
  have hdet_ge1 : (1 : Rat) ≤ ratAbs ((intDet m (multModXmSubTwo m Q) : Int) : Rat) := by
    rw [ratAbs_intCast]
    exact Rat.natCast_le_natCast.mpr (Int.natAbs_pos.mpr hdet_ne)
  let M_B_Q : Nat := (m * K_m) * ((intPolyHeight Q) ^ m) + 1
  refine ⟨K + M_B_Q, fun M hM => ?_⟩
  have hKM_lt : K < M + 1 :=
    Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_right K M_B_Q) hM)
  have hMBQ_le : M_B_Q ≤ M :=
    Nat.le_trans (Nat.le_add_left M_B_Q K) hM
  let r := root2Approx m M
  let sM := liouvilleSeq 2 (M + 1)
  let sK := liouvilleSeq 2 K
  rcases root2Approx_enclosure hm2 M with ⟨hr1, hr2, hrd_nn, hrd_hi⟩
  rcases liouvilleSeq_in_unit (b := 2) (by decide) (M + 1) with ⟨hsM0, hsM1⟩
  rcases liouvilleSeq_in_unit (b := 2) (by decide) K with ⟨hsK0, hsK1⟩
  have hr0 : (0 : Rat) ≤ r := by grind
  have herr_half : ratAbs ((ratPow r m - 2) * adjPolyB m Q r) ≤ (1 : Rat) / 2 := by
    have hneg_rm : ratPow r m - 2 = -((2 : Rat) - ratPow r m) := by grind
    rw [ratAbs_mul, hneg_rm, ratAbs_neg, ratAbs_of_nonneg hrd_nn]
    have hB_raw := adjPolyB_abs_le_on_two hm1 Q hr0 hr2
    have hmKm : m * m * factNat (m - 1) * 4 ^ (m - 1) = m * K_m := by
      unfold K_m; simp only [Nat.mul_assoc]
    rw [hmKm, ← natCast_pow_eq_ratPow (intPolyHeight Q) m, ← Rat.natCast_mul] at hB_raw
    have hB_le : ratAbs (adjPolyB m Q r) ≤ ((M_B_Q : Nat) : Rat) :=
      Rat.le_trans hB_raw (Rat.natCast_le_natCast.mpr (by unfold M_B_Q; omega))
    have hm1_mul := rat_mul_le_mul hrd_hi hB_le hrd_nn (Rat.natCast_le_natCast.mpr (Nat.zero_le _))
    have h2M_pos : (0 : Rat) < ((2 * (M + 1) : Nat) : Rat) := rat_natCast_pos (by omega)
    have hdiv_half : ((1 : Rat) / ((2 * (M + 1) : Nat) : Rat)) * ((M_B_Q : Nat) : Rat) ≤ (1 : Rat) / 2 := by
      have heq_d : ((1 : Rat) / ((2 * (M + 1) : Nat) : Rat)) * ((M_B_Q : Nat) : Rat) =
          ((M_B_Q : Nat) : Rat) / ((2 * (M + 1) : Nat) : Rat) := by
        simp only [Rat.div_def]; grind
      rw [heq_d]
      apply rat_div_le_of_le_mul h2M_pos
      have hnat_2 : 2 * M_B_Q ≤ 2 * (M + 1) := by omega
      have hrat_2 : (2 : Rat) * ((M_B_Q : Nat) : Rat) ≤ ((2 * (M + 1) : Nat) : Rat) := by
        have hc2 : (((2 * M_B_Q : Nat) : Rat)) = (2 : Rat) * ((M_B_Q : Nat) : Rat) := by
          rw [Rat.natCast_mul]; rfl
        rw [← hc2]
        exact Rat.natCast_le_natCast.mpr hnat_2
      have hm_half := Rat.mul_le_mul_of_nonneg_left hrat_2 (Rat.le_of_lt rat_half_pos)
      have hl : ((1 : Rat) / 2) * ((2 : Rat) * ((M_B_Q : Nat) : Rat)) = ((M_B_Q : Nat) : Rat) := by
        calc ((1 : Rat) / 2) * ((2 : Rat) * ((M_B_Q : Nat) : Rat))
            = (((1 : Rat) / 2) * 2) * ((M_B_Q : Nat) : Rat) := by grind
          _ = ((M_B_Q : Nat) : Rat) := by rw [rat_half_mul_two]; grind
      rw [hl] at hm_half
      exact hm_half
    exact Rat.le_trans hm1_mul hdiv_half
  have hprod_ge_half : (1 : Rat) / 2 ≤ ratAbs (evalIntPoly Q r) * ratAbs (adjPolyA m Q r) := by
    have hadj := adjugate_mod_xmSubTwo_eval_id hm1 hQ_deg r
    have hsplit : ((intDet m (multModXmSubTwo m Q) : Int) : Rat) =
        evalIntPoly Q r * adjPolyA m Q r + (-((ratPow r m - 2) * adjPolyB m Q r)) := by
      rw [hadj]; grind
    have htri := ratAbs_add (evalIntPoly Q r * adjPolyA m Q r)
      (-((ratPow r m - 2) * adjPolyB m Q r))
    rw [← hsplit, ratAbs_mul, ratAbs_neg] at htri
    have _ := rat_half_add_half
    grind
  have hadjA_le : ratAbs (adjPolyA m Q r) ≤
      (((C'_m * (H ^ (m - 1)) * (BK ^ (n * (m - 1))) : Nat) : Rat)) := by
    have hraw := adjPolyA_abs_le_on_two hm1 Q hr0 hr2
    change ratAbs (adjPolyA m Q r) ≤
      ((K_m : Nat) : Rat) * ratPow ((intPolyHeight Q : Nat) : Rat) (m - 1) at hraw
    rw [← natCast_pow_eq_ratPow (intPolyHeight Q) (m - 1), ← Rat.natCast_mul] at hraw
    have hpow_nat : K_m * ((intPolyHeight Q) ^ (m - 1)) ≤
        C'_m * (H ^ (m - 1)) * (BK ^ (n * (m - 1))) := by
      have hp1 := um_nat_pow_le_pow_left hQ_H (m - 1)
      rw [Nat.mul_pow ((2 ^ m) * H) (BK ^ n) (m - 1),
          Nat.mul_pow (2 ^ m) H (m - 1),
          ← Nat.pow_mul BK n (m - 1)] at hp1
      have hm1_k := Nat.mul_le_mul_left K_m hp1
      have hre : K_m * (((2 ^ m) ^ (m - 1) * H ^ (m - 1)) * (BK ^ (n * (m - 1)))) =
          C'_m * (H ^ (m - 1)) * (BK ^ (n * (m - 1))) := by
        unfold C'_m; simp only [Nat.mul_assoc]
      rw [hre] at hm1_k
      exact hm1_k
    exact Rat.le_trans hraw (Rat.natCast_le_natCast.mpr hpow_nat)
  have hevalQ_le : ratAbs (evalIntPoly Q r) ≤
      (((BK ^ n : Nat) : Rat)) * ratAbs (evalIntPoly P (r + sK)) := by
    unfold Q
    rw [evalIntPoly_intShiftPolyCleared P (AK : Int) hBK_pos r]
    have hsK_div : ((AK : Int) : Rat) / ((BK : Nat) : Rat) = sK := by
      unfold sK AK BK
      rw [liouvilleSeq_eq_div (b := 2) (by decide) K]
      rfl
    rw [hsK_div, ratAbs_mul,
        ratAbs_of_nonneg (ratPow_nonneg (Rat.natCast_le_natCast.mpr (Nat.zero_le BK)) (polyDeg P)),
        ← natCast_pow_eq_ratPow BK (polyDeg P)]
    exact rat_mul_le_mul_of_nonneg_right
      (Rat.natCast_le_natCast.mpr (nat_pow_mono_exp hBK_pos hdeg))
      (ratAbs_nonneg _)
  let Den_head : Nat := 2 * C'_m * (H ^ (m - 1)) * (BK ^ (n * m))
  have hDen_head_pos : 1 ≤ Den_head :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hCm_pos) (Nat.pow_pos hH_pos))
      (Nat.pow_pos hBK_pos)
  have hDen_head_rpos : (0 : Rat) < ((Den_head : Nat) : Rat) := rat_natCast_pos hDen_head_pos
  have hhead_ge : (1 : Rat) / ((Den_head : Nat) : Rat) ≤ ratAbs (evalIntPoly P (r + sK)) := by
    have hm_prod := rat_mul_le_mul hevalQ_le hadjA_le (ratAbs_nonneg _)
      (Rat.natCast_le_natCast.mpr (Nat.zero_le _))
    have hhalf_le := Rat.le_trans hprod_ge_half hm_prod
    have hm2_r := rat_mul_le_mul_of_nonneg_right hhalf_le (by decide : (0 : Rat) ≤ 2)
    rw [rat_half_mul_two] at hm2_r
    apply rat_div_le_of_le_mul hDen_head_rpos
    have hBk_nm : (BK ^ n) * (BK ^ (n * (m - 1))) = BK ^ (n * m) := by
      rw [← Nat.pow_add]
      have hnm_eq : n + n * (m - 1) = n * m := by
        have hm_s : m = (m - 1) + 1 := by omega
        conv => rhs; arg 2; rw [hm_s]
        rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
      rw [hnm_eq]
    have hcast_den : ((Den_head : Nat) : Rat) =
        (((BK ^ n : Nat) : Rat)) * (((C'_m * (H ^ (m - 1)) * (BK ^ (n * (m - 1))) : Nat) : Rat)) * 2 := by
      unfold Den_head
      rw [← hBk_nm]
      have hnat_eq : 2 * C'_m * (H ^ (m - 1)) * ((BK ^ n) * (BK ^ (n * (m - 1)))) =
          (BK ^ n) * (C'_m * (H ^ (m - 1)) * (BK ^ (n * (m - 1)))) * 2 := by
        generalize H ^ (m - 1) = Hm1_v
        generalize BK ^ n = Bn_v
        generalize BK ^ (n * (m - 1)) = Bnm1_v
        grind
      rw [hnat_eq, Rat.natCast_mul, Rat.natCast_mul]
      rfl
    rw [hcast_den]
    generalize (((BK ^ n : Nat) : Rat)) = Bn_r at hm2_r ⊢
    generalize (((C'_m * (H ^ (m - 1)) * (BK ^ (n * (m - 1))) : Nat) : Rat)) = C_r at hm2_r ⊢
    calc (1 : Rat) ≤ (Bn_r * ratAbs (evalIntPoly P (r + sK)) * C_r) * 2 := hm2_r
      _ = ratAbs (evalIntPoly P (r + sK)) * (Bn_r * C_r * 2) := by grind
  let Den_net : Nat := 2 * Den_head
  have hDen_net_pos : 1 ≤ Den_net := Nat.mul_pos (by decide) hDen_head_pos
  have hDen_net_rpos : (0 : Rat) < ((Den_net : Nat) : Rat) := rat_natCast_pos hDen_net_pos
  have htail_le : ratAbs (evalIntPoly P (r + sM) - evalIntPoly P (r + sK)) ≤
      (1 : Rat) / ((Den_net : Nat) : Rat) := by
    have hlip := evalIntPoly_lipschitz_on_three P
      (x := r + sM) (y := r + sK) (by grind) (by grind) (by grind) (by grind)
    have hsub_rs : (r + sM) - (r + sK) = sM - sK := by grind
    rw [hsub_rs] at hlip
    rcases liouvilleSeq_tail_bounds (b := 2) (by decide) (K := K) (M := M + 1) hKM_lt
      with ⟨ht_lo, ht_hi⟩
    have hp_next : (0 : Rat) < ((2 ^ factNat (K + 1) : Nat) : Rat) :=
      rat_natCast_pos (Nat.pow_pos (by decide))
    have ht_nn : (0 : Rat) ≤ sM - sK := by
      unfold sM sK
      have := rat_inv_pos hp_next
      rw [Rat.div_def] at ht_lo
      grind
    have h2div_nn : (0 : Rat) ≤ (2 : Rat) / ((2 ^ factNat (K + 1) : Nat) : Rat) := by
      rw [Rat.div_def]
      exact Rat.mul_nonneg (by decide) (Rat.le_of_lt (rat_inv_pos hp_next))
    rw [ratAbs_of_nonneg ht_nn] at hlip
    have hLip_bd : intPolyLipOn3 P ≤ L_m * H :=
      (intPolyLipOn3_le_of_length P m H hPlen_le_m (Nat.le_refl H)).2
    have hm1_lip := rat_mul_le_mul (Rat.natCast_le_natCast.mpr hLip_bd) ht_hi
      (Rat.natCast_le_natCast.mpr (Nat.zero_le _)) h2div_nn
    have hstep1 := Rat.le_trans hlip hm1_lip
    have heq_div : ((L_m * H : Nat) : Rat) * ((2 : Rat) / ((2 ^ factNat (K + 1) : Nat) : Rat)) =
        ((2 * L_m * H : Nat) : Rat) / ((2 ^ factNat (K + 1) : Nat) : Rat) := by
      have ha : 2 * L_m * H = 2 * (L_m * H) := Nat.mul_assoc 2 L_m H
      rw [ha, Rat.natCast_mul 2 (L_m * H)]
      have h2 : (((2 : Nat) : Rat)) = 2 := rfl
      rw [h2]; simp only [Rat.div_def]; grind
    rw [heq_div] at hstep1
    have hdom_nat : (2 * L_m * H) * Den_net ≤ 2 ^ factNat (K + 1) := by
      have hnm_le_E : n * m ≤ E_sub := by
        unfold E_sub
        have h1 : n * m ≤ (m - 1) * m := Nat.mul_le_mul_right m (by omega)
        rw [Nat.mul_comm (m - 1) m] at h1
        exact h1
      have hBk_le_E : BK ^ (n * m) ≤ BK ^ E_sub := nat_pow_mono_exp hBK_pos hnm_le_E
      have hHm_eq : H * (H ^ (m - 1)) = H ^ m := by
        have hm_eq : m = (m - 1) + 1 := by omega
        conv => rhs; rw [hm_eq, Nat.pow_succ]
        exact Nat.mul_comm H (H ^ (m - 1))
      have hprod_eq : (2 * L_m * H) * Den_net =
          T_coeff * (H ^ m) * (BK ^ (n * m)) := by
        unfold Den_net Den_head T_coeff
        rw [← hHm_eq]
        generalize H ^ (m - 1) = Hm1_v
        generalize BK ^ (n * m) = Bnm_v
        grind
      rw [hprod_eq]
      exact Nat.le_trans (Nat.mul_le_mul_left (T_coeff * (H ^ m)) hBk_le_E) hBK_dom
    have hstep2 : ((2 * L_m * H : Nat) : Rat) / ((2 ^ factNat (K + 1) : Nat) : Rat) ≤
        (1 : Rat) / ((Den_net : Nat) : Rat) := by
      apply rat_div_le_of_le_mul hp_next
      rw [Rat.div_def]
      have hdom_rat : ((2 * L_m * H : Nat) : Rat) * ((Den_net : Nat) : Rat) ≤
          ((2 ^ factNat (K + 1) : Nat) : Rat) := by
        rw [← Rat.natCast_mul]; exact Rat.natCast_le_natCast.mpr hdom_nat
      have hm2 := Rat.mul_le_mul_of_nonneg_left hdom_rat
        (show (0 : Rat) ≤ (1 : Rat) * (((Den_net : Nat) : Rat))⁻¹ by
          have := rat_inv_pos hDen_net_rpos; grind)
      have hcan : (1 : Rat) * (((Den_net : Nat) : Rat))⁻¹ *
          (((2 * L_m * H : Nat) : Rat) * ((Den_net : Nat) : Rat)) =
          ((2 * L_m * H : Nat) : Rat) := by
        have hc := Rat.inv_mul_cancel ((Den_net : Nat) : Rat) (um_rat_ne_zero_of_pos hDen_net_rpos)
        calc (1 : Rat) * (((Den_net : Nat) : Rat))⁻¹ *
              (((2 * L_m * H : Nat) : Rat) * ((Den_net : Nat) : Rat))
            = ((2 * L_m * H : Nat) : Rat) *
              ((((Den_net : Nat) : Rat))⁻¹ * ((Den_net : Nat) : Rat)) := by grind
          _ = ((2 * L_m * H : Nat) : Rat) := by rw [hc]; grind
      rw [hcan] at hm2
      exact hm2
    exact Rat.le_trans hstep1 hstep2
  have hnet_ge : (1 : Rat) / ((Den_net : Nat) : Rat) ≤ ratAbs (evalIntPoly P (r + sM)) := by
    have hdecomp : evalIntPoly P (r + sK) =
        evalIntPoly P (r + sM) + (-(evalIntPoly P (r + sM) - evalIntPoly P (r + sK))) := by grind
    have htri := ratAbs_add (evalIntPoly P (r + sM))
      (-(evalIntPoly P (r + sM) - evalIntPoly P (r + sK)))
    rw [← hdecomp, ratAbs_neg] at htri
    have hdouble : (1 : Rat) / ((Den_net : Nat) : Rat) + (1 : Rat) / ((Den_net : Nat) : Rat) =
        (1 : Rat) / ((Den_head : Nat) : Rat) := by
      unfold Den_net
      rw [Rat.natCast_mul]
      have h2 : (((2 : Nat) : Rat)) = 2 := rfl
      rw [h2]; simp only [Rat.div_def]
      rw [rat_inv_mul_distrib (by decide) (um_rat_ne_zero_of_pos hDen_head_rpos)
          (um_rat_ne_zero_of_pos (rat_mul_pos (by decide) hDen_head_rpos))]
      have hc := Rat.mul_inv_cancel (2 : Rat) (by decide)
      calc 1 * ((2 : Rat)⁻¹ * (((Den_head : Nat) : Rat))⁻¹) +
            1 * ((2 : Rat)⁻¹ * (((Den_head : Nat) : Rat))⁻¹)
          = ((2 : Rat) * (2 : Rat)⁻¹) * (((Den_head : Nat) : Rat))⁻¹ := by grind
        _ = 1 * (((Den_head : Nat) : Rat))⁻¹ := by rw [hc]
    rw [← hdouble] at hhead_ge
    grind
  have hDen_le_Cbig : Den_net ≤ C_big * (H ^ w_m) := by
    have hnm_le_E : n * m ≤ E_sub := by
      unfold E_sub
      have h1 : n * m ≤ (m - 1) * m := Nat.mul_le_mul_right m (by omega)
      rw [Nat.mul_comm (m - 1) m] at h1; exact h1
    have hBk1 : BK ^ (n * m) ≤ BK ^ E_sub := nat_pow_mono_exp hBK_pos hnm_le_E
    have hBk2 : BK ^ E_sub ≤ (D_m ^ E_sub) * (H ^ (2 * m * E_sub)) := by
      have hp := um_nat_pow_le_pow_left hBK_upper E_sub
      rw [Nat.mul_pow D_m (H ^ (2 * m)) E_sub, ← Nat.pow_mul H (2 * m) E_sub] at hp
      exact hp
    have hBk_tot := Nat.le_trans hBk1 hBk2
    have hm1_d := Nat.mul_le_mul_left (4 * C'_m * (H ^ (m - 1))) hBk_tot
    have hlhs_eq : Den_net = (4 * C'_m * (H ^ (m - 1))) * (BK ^ (n * m)) := by
      unfold Den_net Den_head
      generalize H ^ (m - 1) = Hm1_v
      generalize BK ^ (n * m) = Bnm_v
      grind
    have hrhs_eq : (4 * C'_m * (H ^ (m - 1))) * ((D_m ^ E_sub) * (H ^ (2 * m * E_sub))) =
        C_big * (H ^ w_m) := by
      unfold C_big w_m
      have hHw : (H ^ (m - 1)) * (H ^ (2 * m * E_sub)) = H ^ ((m - 1) + 2 * m * E_sub) :=
        (Nat.pow_add H (m - 1) (2 * m * E_sub)).symm
      rw [← hHw]
      generalize H ^ (m - 1) = Hm1_v
      generalize D_m ^ E_sub = DmE_v
      generalize H ^ (2 * m * E_sub) = H2E_v
      grind
    rw [← hlhs_eq, hrhs_eq] at hm1_d
    exact hm1_d
  have hHw_rpos : (0 : Rat) < ratPow ((H : Nat) : Rat) w_m := ratPow_pos hH_rpos w_m
  have hc_le_net : c / ratPow ((H : Nat) : Rat) w_m ≤ (1 : Rat) / ((Den_net : Nat) : Rat) := by
    have heq_lhs : c / ratPow ((H : Nat) : Rat) w_m =
        (1 : Rat) / (((C_big : Nat) : Rat) * ratPow ((H : Nat) : Rat) w_m) := by
      unfold c; simp only [Rat.div_def]
      rw [rat_inv_mul_distrib (um_rat_ne_zero_of_pos hCbig_rpos) (um_rat_ne_zero_of_pos hHw_rpos)
          (um_rat_ne_zero_of_pos (rat_mul_pos hCbig_rpos hHw_rpos))]
      grind
    rw [heq_lhs]
    apply rat_div_le_of_le_mul (rat_mul_pos hCbig_rpos hHw_rpos)
    rw [Rat.div_def]
    have hden_rat : ((Den_net : Nat) : Rat) ≤
        ((C_big : Nat) : Rat) * ratPow ((H : Nat) : Rat) w_m := by
      rw [← natCast_pow_eq_ratPow H w_m, ← Rat.natCast_mul]
      exact Rat.natCast_le_natCast.mpr hDen_le_Cbig
    have hm := Rat.mul_le_mul_of_nonneg_left hden_rat
      (show (0 : Rat) ≤ (1 : Rat) * (((Den_net : Nat) : Rat))⁻¹ by
        have := rat_inv_pos hDen_net_rpos; grind)
    have hcan : (1 : Rat) * (((Den_net : Nat) : Rat))⁻¹ * ((Den_net : Nat) : Rat) = 1 := by
      rw [Rat.mul_assoc, Rat.inv_mul_cancel _ (um_rat_ne_zero_of_pos hDen_net_rpos)]
      grind
    rw [hcan] at hm
    exact hm
  have _ := hn1
  have _ := hK_lo
  have _ := hMBQ_le
  exact Rat.le_trans hc_le_net hnet_ge

private theorem um_ratPow_sub_ratPow (a b : Rat) :
    ∀ m : Nat,
      ratPow a m - ratPow b m =
        (a - b) * finSum m (fun j => ratPow a j * ratPow b (m - 1 - j))
  | 0 => by simp [ratPow, finSum]; grind
  | s + 1 => by
    have ih := um_ratPow_sub_ratPow a b s
    simp only [Nat.add_sub_cancel]
    rw [finSum_succ s, Nat.sub_self s]
    have hlow : finSum s (fun j => ratPow a j * ratPow b (s - j)) =
        b * finSum s (fun j => ratPow a j * ratPow b (s - 1 - j)) := by
      rw [← finSum_const_mul]
      refine finSum_congr s ?_
      intro j hj
      have hsj : s - j = (s - 1 - j) + 1 := by omega
      rw [hsj]
      change ratPow a j * (b * ratPow b (s - 1 - j)) = b * (ratPow a j * ratPow b (s - 1 - j))
      grind
    rw [hlow]
    change (a * ratPow a s) - (b * ratPow b s) =
      (a - b) * (b * finSum s (fun j => ratPow a j * ratPow b (s - 1 - j)) + ratPow a s * 1)
    calc (a * ratPow a s) - (b * ratPow b s)
        = b * (ratPow a s - ratPow b s) + (a - b) * ratPow a s := by grind
      _ = b * ((a - b) * finSum s (fun j => ratPow a j * ratPow b (s - 1 - j))) +
          (a - b) * ratPow a s := by rw [ih]
      _ = (a - b) * (b * finSum s (fun j => ratPow a j * ratPow b (s - 1 - j)) + ratPow a s * 1) := by
          grind

private theorem xmSubTwoPoly_props {m : Nat} (hm1 : 1 ≤ m) :
    (xmSubTwoPoly m).length = m + 1 ∧
    polyDeg (xmSubTwoPoly m) = m ∧
    intPolyHeight (xmSubTwoPoly m) = 2 ∧
    IntPolyNonZero (xmSubTwoPoly m) ∧
    (∀ z : Rat, evalIntPoly (xmSubTwoPoly m) z = ratPow z m - 2) := by
  cases m with
  | zero => omega
  | succ k =>
    have hrep_eval : ∀ (n : Nat) (z : Rat),
        evalIntPoly (List.replicate n (0 : Int) ++ [1]) z = ratPow z n := by
      intro n z
      induction n with
      | zero =>
        simp only [List.replicate, List.nil_append, evalIntPoly, ratPow]
        grind
      | succ s ih =>
        simp only [List.replicate_succ, List.cons_append, evalIntPoly, ih]
        change (0 : Rat) + z * ratPow z s = z * ratPow z s
        grind
    have hrep_height : ∀ n : Nat, intPolyHeight (List.replicate n (0 : Int) ++ [1]) = 1 := by
      intro n
      induction n with
      | zero => rfl
      | succ s ih =>
        simp only [List.replicate_succ, List.cons_append, intPolyHeight, ih]
        rfl
    have hlen : (xmSubTwoPoly (k + 1)).length = k + 2 := by
      unfold xmSubTwoPoly
      simp
    have hdeg : polyDeg (xmSubTwoPoly (k + 1)) = k + 1 := by
      unfold xmSubTwoPoly
      cases k with
      | zero => rfl
      | succ r =>
        simp [List.replicate_succ, polyDeg]
    have hH : intPolyHeight (xmSubTwoPoly (k + 1)) = 2 := by
      unfold xmSubTwoPoly
      simp only [intPolyHeight, hrep_height k]
      rfl
    have hnz : IntPolyNonZero (xmSubTwoPoly (k + 1)) := by
      intro hz
      have h0 := hz 0
      unfold xmSubTwoPoly at h0
      simp only [intPolyToRat, polyCoeff_cons_zero] at h0
      exact absurd h0 (by decide)
    have hev : ∀ z : Rat, evalIntPoly (xmSubTwoPoly (k + 1)) z = ratPow z (k + 1) - 2 := by
      intro z
      unfold xmSubTwoPoly
      change ((-2 : Int) : Rat) + z * evalIntPoly (List.replicate k (0 : Int) ++ [1]) z =
        z * ratPow z k - 2
      rw [hrep_eval k z]
      have hm2 : (((-2 : Int) : Rat)) = -2 := rfl
      rw [hm2]; grind
    exact ⟨hlen, hdeg, hH, hnz, hev⟩

/-- Degree-`m` LeVeque annihilator `Q_{m, K}(X) = (B_K X - A_K)^m - 2 B_K^m ∈ ℤ[X]`. -/
def levequeDegMPoly (m K : Nat) : List Int :=
  intShiftPolyCleared (xmSubTwoPoly m) (-(liouvilleClearedNat 2 K : Int)) ((2 ^ factNat K : Nat) : Int)

/-- **Degree-`m` Super-Polynomial Mahler Approximation (`levequeUm_not_deg_m_bounded`)**:
For every `m ≥ 1` and every exponent `w : Nat`, `¬ MahlerUpperBound (levequeUmCauchy m) m w`. -/
theorem levequeUm_not_deg_m_bounded {m : Nat} (hm1 : 1 ≤ m) (w : Nat) :
    ¬ MahlerUpperBound (levequeUmCauchy m) m w := by
  unfold levequeUmCauchy
  by_cases hm2 : 2 ≤ m
  · simp only [hm2, ↓reduceDIte]
    rintro ⟨c, hc_pos, hbound⟩
    let cInvNat : Nat := ((1 : Rat) / c).num.natAbs + 1
    let H_fac : Nat := 2 ^ (m + 2)
    let C_up : Nat := 2 * m * (3 ^ (m - 1)) + 1
    let K : Nat := m * w + m + C_up * (H_fac ^ w) + 2 * cInvNat + 5
    let BK : Nat := 2 ^ factNat K
    let AK : Nat := liouvilleClearedNat 2 K
    let Bnext : Nat := 2 ^ factNat (K + 1)
    let QK : List Int := levequeDegMPoly m K
    have hBK_pos : 1 ≤ BK := Nat.pow_pos (by decide)
    have hBK_rpos : (0 : Rat) < ((BK : Nat) : Rat) := rat_natCast_pos hBK_pos
    have hBKm_rpos : (0 : Rat) < ratPow ((BK : Nat) : Rat) m := ratPow_pos hBK_rpos m
    have hBn_rpos : (0 : Rat) < ((Bnext : Nat) : Rat) :=
      rat_natCast_pos (Nat.pow_pos (by decide))
    rcases xmSubTwoPoly_props hm1 with ⟨hxm_len, hxm_deg, hxm_H, hxm_nz, hxm_eval⟩
    have hQK_len : QK.length = m + 1 := by
      unfold QK levequeDegMPoly
      rw [length_intShiftPolyCleared, hxm_len]
    have hQK_deg : polyDeg QK ≤ m := by
      have haux : ∀ L : List Int, polyDeg L ≤ L.length - 1 := by
        intro L; cases L with
        | nil => simp [polyDeg]
        | cons _ tail => cases tail <;> simp [polyDeg]
      have h1 := haux QK
      rw [hQK_len] at h1
      simpa using h1
    have hQK_nz : IntPolyNonZero QK :=
      intShiftPolyCleared_nonZero (-(AK : Int)) hBK_pos hxm_nz
    have hQK_H : intPolyHeight QK ≤ H_fac * (BK ^ m) := by
      have hAK_le : (-(AK : Int)).natAbs ≤ BK := by
        rw [Int.natAbs_neg]
        exact liouvilleClearedNat_le_pow (b := 2) (by decide) K
      have hraw := intPolyHeight_intShiftPolyCleared_le (xmSubTwoPoly m) (-(AK : Int)) hBK_pos hAK_le
      rw [hxm_deg, hxm_H] at hraw
      have hfac_eq : (2 ^ (m + 1)) * 2 = H_fac := by
        unfold H_fac
        rw [Nat.pow_succ 2 (m + 1)]
      rw [hfac_eq] at hraw
      exact hraw
    have heval_QK : ∀ M : Nat,
        evalIntPoly QK ((levequeUmCauchyGe2 m hm2).seq M) =
          ratPow ((BK : Nat) : Rat) m *
            (ratPow (root2Approx m M + (liouvilleSeq 2 (M + 1) - liouvilleSeq 2 K)) m - 2) := by
      intro M
      unfold QK levequeDegMPoly
      rw [evalIntPoly_intShiftPolyCleared (xmSubTwoPoly m) (-(AK : Int)) hBK_pos,
          hxm_deg, hxm_eval]
      have hsK : ((-(AK : Int) : Int) : Rat) / ((BK : Nat) : Rat) = -liouvilleSeq 2 K := by
        unfold AK BK
        rw [liouvilleSeq_eq_div (b := 2) (by decide) K, Rat.intCast_neg]
        change (-(((liouvilleClearedNat 2 K : Nat) : Rat))) / ((2 ^ factNat K : Nat) : Rat) = _
        simp only [Rat.div_def]; grind
      rw [hsK]
      have harg : (levequeUmCauchyGe2 m hm2).seq M + (-liouvilleSeq 2 K) =
          root2Approx m M + (liouvilleSeq 2 (M + 1) - liouvilleSeq 2 K) := by
        change (root2Approx m M + liouvilleSeq 2 (M + 1)) + (-liouvilleSeq 2 K) = _
        grind
      rw [harg]
    have hmvt_bounds : ∀ {r δ : Rat},
        (1 : Rat) ≤ r → r ≤ 2 → (0 : Rat) ≤ δ → δ ≤ 1 →
        (2 : Rat) * δ ≤ ratPow (r + δ) m - ratPow r m ∧
        ratPow (r + δ) m - ratPow r m ≤ (((m * (3 ^ (m - 1)) : Nat) : Rat)) * δ := by
      intro r δ hr1 hr2 hδ0 hδ1
      rw [um_ratPow_sub_ratPow (r + δ) r m]
      have hdiff : (r + δ) - r = δ := by grind
      rw [hdiff]
      have hr0_loc : (0 : Rat) ≤ r := Rat.le_trans (by decide) hr1
      have hrd1 : (1 : Rat) ≤ r + δ := by grind
      have hrd0_loc : (0 : Rat) ≤ r + δ := Rat.le_trans (by decide) hrd1
      have hrd3 : r + δ ≤ 3 := by grind
      have hr3 : r ≤ 3 := by grind
      have hsum_lo_hi : ∀ k : Nat, k ≤ m →
          ((k : Nat) : Rat) ≤ finSum k (fun j => ratPow (r + δ) j * ratPow r (m - 1 - j)) ∧
          finSum k (fun j => ratPow (r + δ) j * ratPow r (m - 1 - j)) ≤
            (((k * (3 ^ (m - 1)) : Nat) : Rat)) := by
        intro k hkm
        induction k with
        | zero =>
          simp only [finSum, Nat.zero_mul]
          exact ⟨Rat.le_refl, Rat.le_refl⟩
        | succ s ih =>
          rcases ih (by omega) with ⟨ih_lo, ih_hi⟩
          rw [finSum_succ s]
          have hterm_ge1 : (1 : Rat) ≤ ratPow (r + δ) s * ratPow r (m - 1 - s) := by
            have h1 := ratPow_mono (by decide) hrd1 s
            have h2 := ratPow_mono (by decide) hr1 (m - 1 - s)
            rw [ratPow_one_base] at h1 h2
            have hm := rat_mul_le_mul h1 h2 (by decide) (Rat.le_trans (by decide) h2)
            grind
          have hterm_le3 : ratPow (r + δ) s * ratPow r (m - 1 - s) ≤ ((3 ^ (m - 1) : Nat) : Rat) := by
            have h1 := ratPow_mono hrd0_loc hrd3 s
            have h2 := ratPow_mono hr0_loc hr3 (m - 1 - s)
            have hm := rat_mul_le_mul h1 h2
              (ratPow_nonneg hrd0_loc s) (ratPow_nonneg (by decide) (m - 1 - s))
            have h3 : (3 : Rat) = ((3 : Nat) : Rat) := rfl
            rw [h3, ← natCast_pow_eq_ratPow 3 s, ← natCast_pow_eq_ratPow 3 (m - 1 - s),
                ← Rat.natCast_mul, ← Nat.pow_add] at hm
            have hexp : s + (m - 1 - s) = m - 1 := by omega
            rw [hexp] at hm
            exact hm
          have hcast_s1 : (((s + 1 : Nat) : Rat)) = ((s : Nat) : Rat) + 1 := by
            rw [Rat.natCast_add]; rfl
          have hcast_hi : ((((s + 1) * (3 ^ (m - 1)) : Nat) : Rat)) =
              (((s * (3 ^ (m - 1)) : Nat) : Rat)) + ((3 ^ (m - 1) : Nat) : Rat) := by
            rw [Nat.succ_mul, Rat.natCast_add]
          exact ⟨by rw [hcast_s1]; exact um_rat_add_le_add ih_lo hterm_ge1,
                 by rw [hcast_hi]; exact um_rat_add_le_add ih_hi hterm_le3⟩
      rcases hsum_lo_hi m (Nat.le_refl m) with ⟨hslo, hshi⟩
      have hm_ge2 : (2 : Rat) ≤ ((m : Nat) : Rat) := Rat.natCast_le_natCast.mpr hm2
      have hlo_m := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans hm_ge2 hslo) hδ0
      have hhi_m := Rat.mul_le_mul_of_nonneg_left hshi hδ0
      exact ⟨by grind, by grind⟩
    have hnot0 : ¬ SeqTendsToZero (fun M => evalIntPoly QK ((levequeUmCauchyGe2 m hm2).seq M)) := by
      let δ₀ : Rat := ratPow ((BK : Nat) : Rat) m / ((Bnext : Nat) : Rat)
      have hδ₀_pos : (0 : Rat) < δ₀ := by
        unfold δ₀; rw [Rat.div_def]; exact rat_mul_pos hBKm_rpos (rat_inv_pos hBn_rpos)
      apply not_tendsToZero_of_eventuallyGeAbs hδ₀_pos
      refine ⟨K + Bnext, fun M hM => ?_⟩
      have hKM1 : K < M + 1 :=
        Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_right K Bnext) hM)
      have hBnM : Bnext ≤ 2 * (M + 1) := by
        have h1 : Bnext ≤ M := Nat.le_trans (Nat.le_add_left Bnext K) hM
        omega
      dsimp only
      rw [heval_QK M]
      rcases root2Approx_enclosure hm2 M with ⟨hr1, hr2, hrd_nn, hrd_hi⟩
      rcases liouvilleSeq_tail_bounds (b := 2) (by decide) (K := K) (M := M + 1) hKM1
        with ⟨ht_lo, _⟩
      let δ := liouvilleSeq 2 (M + 1) - liouvilleSeq 2 K
      have hδ_nn : (0 : Rat) ≤ δ := by
        unfold δ; rw [Rat.div_def] at ht_lo; have := rat_inv_pos hBn_rpos; grind
      have hδ_le1 : δ ≤ 1 := by
        unfold δ
        rcases liouvilleSeq_in_unit (b := 2) (by decide) (M + 1) with ⟨_, h1⟩
        rcases liouvilleSeq_in_unit (b := 2) (by decide) K with ⟨h0, _⟩
        grind
      rcases hmvt_bounds hr1 hr2 hδ_nn hδ_le1 with ⟨hmvt_lo, _⟩
      have hmvt_2 : (2 : Rat) / ((Bnext : Nat) : Rat) ≤
          ratPow (root2Approx m M + δ) m - ratPow (root2Approx m M) m := by
        have hm := Rat.mul_le_mul_of_nonneg_left ht_lo (by decide : (0 : Rat) ≤ 2)
        have hl : (2 : Rat) * ((1 : Rat) / ((Bnext : Nat) : Rat)) =
            (2 : Rat) / ((Bnext : Nat) : Rat) := by simp only [Rat.div_def]; grind
        rw [hl] at hm
        exact Rat.le_trans hm hmvt_lo
      have herr_1 : (2 : Rat) - ratPow (root2Approx m M) m ≤
          (1 : Rat) / ((Bnext : Nat) : Rat) := by
        have h2M_pos : (0 : Rat) < ((2 * (M + 1) : Nat) : Rat) := rat_natCast_pos (by omega)
        have h1 : (1 : Rat) / ((2 * (M + 1) : Nat) : Rat) ≤ (1 : Rat) / ((Bnext : Nat) : Rat) := by
          apply rat_div_le_of_le_mul h2M_pos
          rw [Rat.div_def]
          have hge : ((Bnext : Nat) : Rat) ≤ ((2 * (M + 1) : Nat) : Rat) :=
            Rat.natCast_le_natCast.mpr hBnM
          have hm := Rat.mul_le_mul_of_nonneg_left hge
            (show (0 : Rat) ≤ (1 : Rat) * (((Bnext : Nat) : Rat))⁻¹ by
              have := rat_inv_pos hBn_rpos; grind)
          have hc : (1 : Rat) * (((Bnext : Nat) : Rat))⁻¹ * ((Bnext : Nat) : Rat) = 1 := by
            rw [Rat.mul_assoc, Rat.inv_mul_cancel _ (um_rat_ne_zero_of_pos hBn_rpos)]; grind
          rw [hc] at hm; exact hm
        exact Rat.le_trans hrd_hi h1
      have hinner_ge : (1 : Rat) / ((Bnext : Nat) : Rat) ≤
          ratPow (root2Approx m M + δ) m - 2 := by
        have h11 : (1 : Rat) / ((Bnext : Nat) : Rat) + (1 : Rat) / ((Bnext : Nat) : Rat) =
            (2 : Rat) / ((Bnext : Nat) : Rat) := by simp only [Rat.div_def]; grind
        have _ := hrd_nn
        grind
      have hinner_nn : (0 : Rat) ≤ ratPow (root2Approx m M + δ) m - 2 := by
        have hp : (0 : Rat) < (1 : Rat) / ((Bnext : Nat) : Rat) := by
          rw [Rat.div_def]; exact rat_mul_pos (by decide) (rat_inv_pos hBn_rpos)
        grind
      rw [ratAbs_mul, ratAbs_of_nonneg (Rat.le_of_lt hBKm_rpos), ratAbs_of_nonneg hinner_nn]
      have hm := Rat.mul_le_mul_of_nonneg_left hinner_ge (Rat.le_of_lt hBKm_rpos)
      unfold δ₀; simp only [Rat.div_def] at hm ⊢; grind
    rcases hbound QK hQK_deg hQK_nz hnot0 with ⟨N₀, hN₀⟩
    let M := Nat.max N₀ (K + Bnext)
    have hlower : c / ratPow ((intPolyHeight QK : Nat) : Rat) w ≤
        ratAbs (evalIntPoly QK ((levequeUmCauchyGe2 m hm2).seq M)) :=
      hN₀ M (Nat.le_max_left N₀ _)
    have hM_big : K + Bnext ≤ M := Nat.le_max_right N₀ _
    have hKM1_top : K < M + 1 :=
      Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_right K Bnext) hM_big)
    have hBnM_top : Bnext ≤ 2 * (M + 1) := by
      have h1 : Bnext ≤ M := Nat.le_trans (Nat.le_add_left Bnext K) hM_big
      omega
    have hHB_pos : 1 ≤ H_fac * (BK ^ m) :=
      Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos hBK_pos)
    have hpw2_pos : (0 : Rat) < ratPow ((H_fac * (BK ^ m) : Nat) : Rat) w :=
      ratPow_pos (rat_natCast_pos hHB_pos) w
    have hlower2 : c / ratPow ((H_fac * (BK ^ m) : Nat) : Rat) w ≤
        c / ratPow ((intPolyHeight QK : Nat) : Rat) w := by
      have hHq_pos : (0 : Rat) < ((intPolyHeight QK : Nat) : Rat) :=
        rat_natCast_pos (intPolyHeight_pos QK)
      have hpw1_pos : (0 : Rat) < ratPow ((intPolyHeight QK : Nat) : Rat) w :=
        ratPow_pos hHq_pos w
      have hpw_mono : ratPow ((intPolyHeight QK : Nat) : Rat) w ≤
          ratPow ((H_fac * (BK ^ m) : Nat) : Rat) w :=
        ratPow_mono (Rat.natCast_le_natCast.mpr (Nat.zero_le _))
          (Rat.natCast_le_natCast.mpr hQK_H) w
      apply rat_div_le_of_le_mul hpw2_pos
      rw [Rat.div_def]
      have hm := Rat.mul_le_mul_of_nonneg_left hpw_mono
        (Rat.mul_nonneg (Rat.le_of_lt hc_pos) (Rat.le_of_lt (rat_inv_pos hpw1_pos)))
      have hcan : c * (ratPow ((intPolyHeight QK : Nat) : Rat) w)⁻¹ *
          ratPow ((intPolyHeight QK : Nat) : Rat) w = c := by
        rw [Rat.mul_assoc, Rat.inv_mul_cancel _ (um_rat_ne_zero_of_pos hpw1_pos)]; grind
      rw [hcan] at hm
      exact hm
    have hupper : ratAbs (evalIntPoly QK ((levequeUmCauchyGe2 m hm2).seq M)) ≤
        (((C_up * (BK ^ m) : Nat) : Rat)) / ((Bnext : Nat) : Rat) := by
      rw [heval_QK M]
      rcases root2Approx_enclosure hm2 M with ⟨hr1, hr2, hrd_nn, hrd_hi⟩
      rcases liouvilleSeq_tail_bounds (b := 2) (by decide) (K := K) (M := M + 1) hKM1_top
        with ⟨ht_lo, ht_hi⟩
      let δ := liouvilleSeq 2 (M + 1) - liouvilleSeq 2 K
      have hδ_nn : (0 : Rat) ≤ δ := by
        unfold δ; rw [Rat.div_def] at ht_lo; have := rat_inv_pos hBn_rpos; grind
      have hδ_le1 : δ ≤ 1 := by
        unfold δ
        rcases liouvilleSeq_in_unit (b := 2) (by decide) (M + 1) with ⟨_, h1⟩
        rcases liouvilleSeq_in_unit (b := 2) (by decide) K with ⟨h0, _⟩
        grind
      rcases hmvt_bounds hr1 hr2 hδ_nn hδ_le1 with ⟨hmvt_lo, hmvt_hi⟩
      have herr_1 : (2 : Rat) - ratPow (root2Approx m M) m ≤
          (1 : Rat) / ((Bnext : Nat) : Rat) := by
        have h2M_pos : (0 : Rat) < ((2 * (M + 1) : Nat) : Rat) := rat_natCast_pos (by omega)
        have h1 : (1 : Rat) / ((2 * (M + 1) : Nat) : Rat) ≤ (1 : Rat) / ((Bnext : Nat) : Rat) := by
          apply rat_div_le_of_le_mul h2M_pos
          rw [Rat.div_def]
          have hge : ((Bnext : Nat) : Rat) ≤ ((2 * (M + 1) : Nat) : Rat) :=
            Rat.natCast_le_natCast.mpr hBnM_top
          have hm := Rat.mul_le_mul_of_nonneg_left hge
            (show (0 : Rat) ≤ (1 : Rat) * (((Bnext : Nat) : Rat))⁻¹ by
              have := rat_inv_pos hBn_rpos; grind)
          have hc : (1 : Rat) * (((Bnext : Nat) : Rat))⁻¹ * ((Bnext : Nat) : Rat) = 1 := by
            rw [Rat.mul_assoc, Rat.inv_mul_cancel _ (um_rat_ne_zero_of_pos hBn_rpos)]; grind
          rw [hc] at hm; exact hm
        exact Rat.le_trans hrd_hi h1
      have hinner_abs : ratAbs (ratPow (root2Approx m M + δ) m - 2) ≤
          ((C_up : Nat) : Rat) / ((Bnext : Nat) : Rat) := by
        have hsplit : ratPow (root2Approx m M + δ) m - 2 =
            (ratPow (root2Approx m M + δ) m - ratPow (root2Approx m M) m) +
              (-((2 : Rat) - ratPow (root2Approx m M) m)) := by grind
        have ht := ratAbs_add (ratPow (root2Approx m M + δ) m - ratPow (root2Approx m M) m)
          (-((2 : Rat) - ratPow (root2Approx m M) m))
        have hmvt_nn : (0 : Rat) ≤ ratPow (root2Approx m M + δ) m - ratPow (root2Approx m M) m := by
          have := Rat.mul_nonneg (by decide : (0 : Rat) ≤ 2) hδ_nn
          grind
        rw [← hsplit, ratAbs_of_nonneg hmvt_nn, ratAbs_neg, ratAbs_of_nonneg hrd_nn] at ht
        have hm_hi := Rat.mul_le_mul_of_nonneg_left ht_hi
          (Rat.natCast_le_natCast.mpr (Nat.zero_le (m * (3 ^ (m - 1)))))
        have htr_hi := Rat.le_trans hmvt_hi hm_hi
        have hmvt_div : ratPow (root2Approx m M + δ) m - ratPow (root2Approx m M) m ≤
            (((2 * m * (3 ^ (m - 1)) : Nat) : Rat)) / ((Bnext : Nat) : Rat) := by
          have ha : 2 * m * (3 ^ (m - 1)) = 2 * (m * (3 ^ (m - 1))) :=
            Nat.mul_assoc 2 m (3 ^ (m - 1))
          rw [ha, Rat.natCast_mul 2 (m * (3 ^ (m - 1)))]
          have h2 : (((2 : Nat) : Rat)) = 2 := rfl
          rw [h2]
          simp only [Rat.div_def] at htr_hi ⊢
          generalize (((m * (3 ^ (m - 1)) : Nat) : Rat)) = M3_r at htr_hi ⊢
          exact Rat.le_trans htr_hi (by grind)
        unfold C_up
        rw [Rat.natCast_add]
        have h1 : (((1 : Nat) : Rat)) = 1 := rfl
        rw [h1]
        simp only [Rat.div_def] at hmvt_div herr_1 ⊢
        generalize (((2 * m * (3 ^ (m - 1)) : Nat) : Rat)) = M3_2 at hmvt_div ⊢
        grind
      rw [ratAbs_mul, ratAbs_of_nonneg (Rat.le_of_lt hBKm_rpos)]
      have hm := Rat.mul_le_mul_of_nonneg_left hinner_abs (Rat.le_of_lt hBKm_rpos)
      rw [← natCast_pow_eq_ratPow BK m] at hm ⊢
      rw [Rat.natCast_mul C_up (BK ^ m)]
      simp only [Rat.div_def] at hm ⊢
      generalize (((BK ^ m : Nat) : Rat)) = BKm_v at hm ⊢
      grind
    have hcomb : c / ratPow ((H_fac * (BK ^ m) : Nat) : Rat) w ≤
        (((C_up * (BK ^ m) : Nat) : Rat)) / ((Bnext : Nat) : Rat) :=
      Rat.le_trans hlower2 (Rat.le_trans hlower hupper)
    have hdom_nat : (C_up * (BK ^ m)) * ((H_fac * (BK ^ m)) ^ w) * BK ≤ Bnext := by
      have h2K_le_BK : 2 * K ≤ BK := by
        unfold BK
        have hk : K = (K - 1) + 1 := by unfold K; omega
        rw [hk]; exact two_mul_succ_le_pow_fact (b := 2) (by decide) (K - 1)
      have hCup_le_2K : C_up * (H_fac ^ w) ≤ 2 * K := by unfold K; omega
      have hCup_le_BK : C_up * (H_fac ^ w) ≤ BK := Nat.le_trans hCup_le_2K h2K_le_BK
      rw [Nat.mul_pow H_fac (BK ^ m) w, ← Nat.pow_mul BK m w]
      have hre : (C_up * (BK ^ m)) * ((H_fac ^ w) * (BK ^ (m * w))) * BK =
          (C_up * (H_fac ^ w)) * ((BK ^ m) * (BK ^ (m * w)) * BK) := by
        generalize BK ^ m = Bm_v
        generalize H_fac ^ w = Hw_v
        generalize BK ^ (m * w) = Bmw_v
        grind
      rw [hre]
      have hlhs_le : (C_up * (H_fac ^ w)) * ((BK ^ m) * (BK ^ (m * w)) * BK) ≤
          BK * ((BK ^ m) * (BK ^ (m * w)) * BK) :=
        Nat.mul_le_mul_right _ hCup_le_BK
      have hBK_pow : BK * ((BK ^ m) * (BK ^ (m * w)) * BK) =
          2 ^ (factNat K * (m * w + m + 2)) := by
        have h1 : BK * ((BK ^ m) * (BK ^ (m * w)) * BK) =
            BK ^ (1 + m + m * w + 1) := by
          conv => lhs; arg 1; rw [← Nat.pow_one BK]
          conv => lhs; arg 2; arg 2; rw [← Nat.pow_one BK]
          rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]
          exact congrArg (BK ^ ·) (by omega)
        rw [h1]
        unfold BK
        rw [← Nat.pow_mul]
        exact congrArg (fun e => 2 ^ (factNat K * e)) (by omega)
      rw [hBK_pow] at hlhs_le
      have hk_le : m * w + m + 2 ≤ K + 1 := by unfold K; omega
      have hexp_le : factNat K * (m * w + m + 2) ≤ factNat (K + 1) := by
        rw [factNat_succ_eq K, Nat.mul_comm (K + 1) (factNat K)]
        exact Nat.mul_le_mul_left (factNat K) hk_le
      exact Nat.le_trans hlhs_le (nat_pow_mono_exp (by decide) hexp_le)
    have hBK_gt_c : cInvNat + 1 ≤ BK := by
      have h1 : 2 * K ≤ BK := by
        unfold BK
        have hk : K = (K - 1) + 1 := by unfold K; omega
        rw [hk]; exact two_mul_succ_le_pow_fact (b := 2) (by decide) (K - 1)
      have h2 : cInvNat + 1 ≤ 2 * K := by unfold K; omega
      exact Nat.le_trans h2 h1
    have hone_lt_cBK : (1 : Rat) < c * ((BK : Nat) : Rat) := by
      have hc1 := rat_le_num_natAbs ((1 : Rat) / c)
      have hc2 : ((((1 : Rat) / c).num.natAbs : Nat) : Rat) ≤ ((cInvNat : Nat) : Rat) :=
        Rat.natCast_le_natCast.mpr (Nat.le_succ _)
      have hmul_c := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans hc1 hc2) (Rat.le_of_lt hc_pos)
      have hcan : c * ((1 : Rat) / c) = 1 := by
        rw [Rat.div_def, ← Rat.mul_assoc]
        have hc0 := Rat.mul_inv_cancel c (um_rat_ne_zero_of_pos hc_pos)
        grind
      rw [hcan] at hmul_c
      have hBK_rat : ((cInvNat : Nat) : Rat) + 1 ≤ ((BK : Nat) : Rat) := by
        have hc : (((cInvNat + 1 : Nat) : Rat)) = ((cInvNat : Nat) : Rat) + 1 := by
          rw [Rat.natCast_add]; rfl
        rw [← hc]; exact Rat.natCast_le_natCast.mpr hBK_gt_c
      have hm2_c := Rat.mul_le_mul_of_nonneg_left hBK_rat (Rat.le_of_lt hc_pos)
      grind
    have hrhs_le : (((C_up * (BK ^ m) : Nat) : Rat)) / ((Bnext : Nat) : Rat) ≤
        ((1 : Rat) / ((BK : Nat) : Rat)) / ratPow ((H_fac * (BK ^ m) : Nat) : Rat) w := by
      apply rat_div_le_of_le_mul hBn_rpos
      have hdom_rat : (((C_up * (BK ^ m) : Nat) : Rat)) *
          ratPow ((H_fac * (BK ^ m) : Nat) : Rat) w * ((BK : Nat) : Rat) ≤ ((Bnext : Nat) : Rat) := by
        rw [← natCast_pow_eq_ratPow (H_fac * (BK ^ m)) w, ← Rat.natCast_mul, ← Rat.natCast_mul]
        exact Rat.natCast_le_natCast.mpr hdom_nat
      simp only [Rat.div_def]
      have hm := Rat.mul_le_mul_of_nonneg_left hdom_rat
        (Rat.mul_nonneg
          (show (0 : Rat) ≤ (1 : Rat) * (((BK : Nat) : Rat))⁻¹ by
            have := rat_inv_pos hBK_rpos; grind)
          (Rat.le_of_lt (rat_inv_pos hpw2_pos)))
      have hcan : (((1 : Rat) * (((BK : Nat) : Rat))⁻¹) *
          (ratPow ((H_fac * (BK ^ m) : Nat) : Rat) w)⁻¹) *
          ((((C_up * (BK ^ m) : Nat) : Rat)) * ratPow ((H_fac * (BK ^ m) : Nat) : Rat) w *
            ((BK : Nat) : Rat)) =
          (((C_up * (BK ^ m) : Nat) : Rat)) := by
        have hc1 := Rat.inv_mul_cancel ((BK : Nat) : Rat) (um_rat_ne_zero_of_pos hBK_rpos)
        have hc2 := Rat.inv_mul_cancel (ratPow ((H_fac * (BK ^ m) : Nat) : Rat) w)
          (um_rat_ne_zero_of_pos hpw2_pos)
        generalize (((C_up * (BK ^ m) : Nat) : Rat)) = CB_r
        generalize ratPow ((H_fac * (BK ^ m) : Nat) : Rat) w = HW_r at hc2 ⊢
        calc (((1 : Rat) * (((BK : Nat) : Rat))⁻¹) * HW_r⁻¹) *
              (CB_r * HW_r * ((BK : Nat) : Rat))
            = CB_r * (((((BK : Nat) : Rat))⁻¹ * ((BK : Nat) : Rat)) * (HW_r⁻¹ * HW_r)) := by grind
          _ = CB_r := by rw [hc1, hc2]; grind
      rw [hcan] at hm
      exact hm
    have hc_le_inv : c / ratPow ((H_fac * (BK ^ m) : Nat) : Rat) w ≤
        ((1 : Rat) / ((BK : Nat) : Rat)) / ratPow ((H_fac * (BK ^ m) : Nat) : Rat) w :=
      Rat.le_trans hcomb hrhs_le
    have hm_w := rat_mul_le_mul_of_nonneg_right hc_le_inv (Rat.le_of_lt hpw2_pos)
    have hl1 : (c / ratPow ((H_fac * (BK ^ m) : Nat) : Rat) w) *
        ratPow ((H_fac * (BK ^ m) : Nat) : Rat) w = c := by
      rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ (um_rat_ne_zero_of_pos hpw2_pos)]; grind
    have hr1 : (((1 : Rat) / ((BK : Nat) : Rat)) / ratPow ((H_fac * (BK ^ m) : Nat) : Rat) w) *
        ratPow ((H_fac * (BK ^ m) : Nat) : Rat) w = (1 : Rat) / ((BK : Nat) : Rat) := by
      rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ (um_rat_ne_zero_of_pos hpw2_pos)]; grind
    rw [hl1, hr1] at hm_w
    have hm_B := rat_mul_le_mul_of_nonneg_right hm_w (Rat.le_of_lt hBK_rpos)
    have hr2 : ((1 : Rat) / ((BK : Nat) : Rat)) * ((BK : Nat) : Rat) = 1 := by
      rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ (um_rat_ne_zero_of_pos hBK_rpos)]; grind
    rw [hr2] at hm_B
    grind
  · simp only [hm2, ↓reduceDIte]
    have hm_eq1 : m = 1 := by omega
    rw [hm_eq1]
    exact liouvilleCauchy_not_mahler_deg1_bounded (b := 2) (by decide) w

/-- **LeVeque's Theorem (1953) for Arbitrary Mahler Class `U_m` (`levequeUm_is_mahler_Um`)**:
For every `m ≥ 1`, `levequeUmCauchy m` belongs to `IsMahlerUm · m` and `IsMahlerU`. -/
theorem levequeUm_is_mahler_Um {m : Nat} (hm1 : 1 ≤ m) :
    IsMahlerUm (levequeUmCauchy m) m ∧ IsMahlerU (levequeUmCauchy m) := by
  by_cases hm2 : 2 ≤ m
  · have hum : IsMahlerUm (levequeUmCauchy m) m := by
      refine ⟨levequeUm_transcendental hm1, hm1, ?_, levequeUm_not_deg_m_bounded hm1⟩
      intro n hn1 hnm
      exact ⟨(m - 1) + 2 * m * (m * (m - 1)), levequeUm_subdegree_repulsion hm2 hn1 hnm⟩
    exact ⟨hum, isMahlerU_of_isMahlerUm hum⟩
  · have hm_eq1 : m = 1 := by omega
    subst hm_eq1
    unfold levequeUmCauchy
    have hn2 : ¬ (2 ≤ 1) := by decide
    simp only [hn2, ↓reduceDIte]
    exact liouvilleCauchy_is_mahler_U1 (b := 2) (by decide)

/-- **Infinite Mahler `U_m` Hierarchy Theorem (`mahler_Um_infinite_hierarchy`)**:
Every Mahler subclass `U_m` (`m ≥ 1`) is non-empty! -/
theorem mahler_Um_infinite_hierarchy (m : Nat) (hm1 : 1 ≤ m) :
    ∃ ξ : CauchyReal, IsMahlerUm ξ m ∧ IsMahlerU ξ :=
  ⟨levequeUmCauchy m, levequeUm_is_mahler_Um hm1⟩

/-- **Pairwise Disjointness of All Mahler Subclasses `U_m` (`mahler_Um_pairwise_disjoint`)**:
For every `ξ : CauchyReal` and all `m₁, m₂ : Nat`,
`IsMahlerUm ξ m₁ → IsMahlerUm ξ m₂ → m₁ = m₂`. -/
theorem mahler_Um_pairwise_disjoint {ξ : CauchyReal} {m₁ m₂ : Nat}
    (h₁ : IsMahlerUm ξ m₁) (h₂ : IsMahlerUm ξ m₂) :
    m₁ = m₂ := by
  by_cases hlt : m₁ < m₂
  · rcases h₂.2.2.1 m₁ h₁.2.1 hlt with ⟨w, hw⟩
    exact absurd hw (h₁.2.2.2 w)
  · by_cases hgt : m₂ < m₁
    · rcases h₁.2.2.1 m₂ h₂.2.1 hgt with ⟨w, hw⟩
      exact absurd hw (h₂.2.2.2 w)
    · omega

/-- Multiplication matrix of a degree-`< m` polynomial `Q ∈ ℤ[Y]` modulo the **reducible**
binomial `Y^m - 1` (`Y^m ≡ 1`). -/
def multModXmSubOne (m : Nat) (Q : List Int) (i j : Nat) : Int :=
  if j ≤ i then intPolyCoeff Q (i - j)
  else intPolyCoeff Q (m + i - j)

/-- **Paranoid Negative Control (`user:math-conjecture-audit` Witness — Reducible `Y^3 - 1` Collapse)**:
Dropping Eisenstein irreducibility by replacing `Y^3 - 2` with reducible `Y^3 - 1 = (Y - 1)(Y^2 + Y + 1)`
causes the non-zero sub-degree linear polynomial `Q(Y) = Y - 1 = [-1, 1]` (`deg Q = 1 < 3`) to have
vanishing `3 × 3` multiplication determinant `intDet 3 (multModXmSubOne 3 [-1, 1]) = 0`! -/
theorem control_reducible_xm_sub_one_det_zero :
    IntPolyNonZero [-1, 1] ∧
    (∀ k : Nat, 3 ≤ k → intPolyCoeff [-1, 1] k = 0) ∧
    intDet 3 (multModXmSubOne 3 [-1, 1]) = 0 := by
  refine ⟨?_, ?_, by decide⟩
  · intro hz
    have h1 := hz 1
    simp [intPolyToRat] at h1
  · intro k hk
    apply intPolyCoeff_eq_zero_of_length_le
    change 2 ≤ k
    omega

end DiophantineParanoid.Transcendental
