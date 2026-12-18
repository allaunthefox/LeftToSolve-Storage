import FormalConjectures.ErdosProblems.«723»

/-!
# Reduction of `Erdos723.erdos_723.variants.leq_11` Isolating Order 10 via Hyperoval Dichotomy

This reduction closes all orders `n <= 11` except `n = 10` directly inside the file:
1. `n <= 1` is excluded by `Configuration.ProjectivePlane.one_lt_order` (`exists_config` forces
   at least three distinct points on a line, so `2 <= pp.order`).
2. `n in {2, 3, 4, 5, 7, 8, 9, 11}` are certified as prime powers (`IsPrimePow n`).
3. `n = 6` (`v = 43`) is unconditionally refuted in-file via the Bruck-Ryser (1949) rational
   incidence quadratic-form identity, explicit `(2, 1, 1, 0)` quaternion 4-block norm scaling on
   `44 = 11 * 4` coordinates, sign-pivoted Witt square elimination, and elementary mod-3 infinite
   descent (`6 * w^2 != d^2 + u^2` for `w != 0`).
4. The sole remaining order `n = 10` (`v = 111`) is decomposed into two published coding-theoretic
   steps:
   - `H1`: Lam-Thiel-Swiercz-McKay (1983), non-existence of a 12-oval (even-intersection 12-set,
     equivalently `W_12 = 0` in the extended binary code) in any projective plane of order 10.
   - `H2`: MacWilliams-Sloane-Thompson (1973) & Lam-Thiel-Swiercz (1986, 1989), non-existence of
     an oval-free projective plane of order 10 (`W_12 = 0 -> W_19 = 24675` when `W_15 = W_16 = 0`).
-/

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R3

open Configuration

-- Step H1 (Lam-Thiel-Swiercz-McKay 1983): No projective plane of order 10 contains a 12-oval
-- (a 12-point subset meeting every line in an even number of points, i.e., 0 or 2 points).
def H1 : Prop :=
  ∀ incidence : Fin 111 → Fin 111 → Bool,
    (∀ l, (Finset.univ.filter fun p => incidence l p = true).card = 11) →
    (∀ p, (Finset.univ.filter fun l => incidence l p = true).card = 11) →
    (∀ l m, l ≠ m → ∃! p, incidence l p = true ∧ incidence m p = true) →
    (∀ p q, p ≠ q → ∃! l, incidence l p = true ∧ incidence l q = true) →
    ∀ oval : Finset (Fin 111), oval.card = 12 →
      ∃ l, (oval.filter fun p => incidence l p = true).card % 2 = 1

-- Step H2 (Lam-Thiel-Swiercz 1989 given W_12 = 0): No oval-free projective plane of order 10 exists.
def H2 : Prop :=
  ∀ incidence : Fin 111 → Fin 111 → Bool,
    (∀ l, (Finset.univ.filter fun p => incidence l p = true).card = 11) →
    (∀ p, (Finset.univ.filter fun l => incidence l p = true).card = 11) →
    (∀ l m, l ≠ m → ∃! p, incidence l p = true ∧ incidence m p = true) →
    (∀ p q, p ≠ q → ∃! l, incidence l p = true ∧ incidence l q = true) →
    (∀ oval : Finset (Fin 111), oval.card = 12 →
      ∃ l, (oval.filter fun p => incidence l p = true).card % 2 = 1) →
    False

lemma incidence_of_order {P L : Type} [Membership P L] [Fintype P] [Fintype L]
    [ProjectivePlane P L] {n v : ℕ} (order_eq : ProjectivePlane.order P L = n)
    (size_eq : n ^ 2 + n + 1 = v) :
    ∃ incidence : Fin v → Fin v → Bool,
      (∀ l, (Finset.univ.filter fun p => incidence l p = true).card = n + 1) ∧
      (∀ p, (Finset.univ.filter fun l => incidence l p = true).card = n + 1) ∧
      (∀ l m, l ≠ m → ∃! p, incidence l p = true ∧ incidence m p = true) ∧
      (∀ p q, p ≠ q → ∃! l, incidence l p = true ∧ incidence l q = true) := by
  classical
  have point_count : Fintype.card P = v := by
    rw [ProjectivePlane.card_points (P := P) L, order_eq, size_eq]
  have line_count : Fintype.card L = v := by
    rw [ProjectivePlane.card_lines P (L := L), order_eq, size_eq]
  let pointIndex : P ≃ Fin v := Fintype.equivFinOfCardEq point_count
  let lineIndex : L ≃ Fin v := Fintype.equivFinOfCardEq line_count
  let incidence (l p : Fin v) : Bool := decide (pointIndex.symm p ∈ lineIndex.symm l)
  have incidence_iff (l p : Fin v) : incidence l p = true ↔ pointIndex.symm p ∈ lineIndex.symm l := by
    simp [incidence]
  refine ⟨incidence, ?_, ?_, ?_, ?_⟩
  · intro l
    let onLine := Finset.univ.filter fun p => incidence l p = true
    have equiv : (↑onLine : Type) ≃ {p : P // p ∈ lineIndex.symm l} :=
      pointIndex.symm.subtypeEquiv (fun p => by simp [onLine, incidence_iff])
    calc
      onLine.card = Fintype.card onLine := (Fintype.card_coe onLine).symm
      _ = Nat.card {p : P // p ∈ lineIndex.symm l} :=
        (Fintype.card_congr equiv).trans Nat.card_eq_fintype_card.symm
      _ = n + 1 := (ProjectivePlane.pointCount_eq P (lineIndex.symm l)).trans (by rw [order_eq])
  · intro p
    let throughPoint := Finset.univ.filter fun l => incidence l p = true
    have equiv : (↑throughPoint : Type) ≃ {l : L // pointIndex.symm p ∈ l} :=
      lineIndex.symm.subtypeEquiv (fun l => by simp [throughPoint, incidence_iff])
    calc
      throughPoint.card = Fintype.card throughPoint := (Fintype.card_coe throughPoint).symm
      _ = Nat.card {l : L // pointIndex.symm p ∈ l} :=
        (Fintype.card_congr equiv).trans Nat.card_eq_fintype_card.symm
      _ = n + 1 := (ProjectivePlane.lineCount_eq L (pointIndex.symm p)).trans (by rw [order_eq])
  · intro l m distinct
    obtain ⟨p, onBoth, unique⟩ := HasPoints.existsUnique_point P L (lineIndex.symm l)
      (lineIndex.symm m) (fun equal => distinct (lineIndex.symm.injective equal))
    refine ⟨pointIndex p, ?_, ?_⟩
    · simpa only [incidence_iff, Equiv.symm_apply_apply] using onBoth
    · intro q onBoth'
      apply pointIndex.symm.injective
      rw [Equiv.symm_apply_apply]
      exact unique _ ⟨(incidence_iff _ _).mp onBoth'.1, (incidence_iff _ _).mp onBoth'.2⟩
  · intro p q distinct
    obtain ⟨l, onBoth, unique⟩ := HasLines.existsUnique_line P L (pointIndex.symm p)
      (pointIndex.symm q) (fun equal => distinct (pointIndex.symm.injective equal))
    refine ⟨lineIndex l, ?_, ?_⟩
    · simpa only [incidence_iff, Equiv.symm_apply_apply] using onBoth
    · intro m onBoth'
      apply lineIndex.symm.injective
      rw [Equiv.symm_apply_apply]
      exact unique _ ⟨(incidence_iff _ _).mp onBoth'.1, (incidence_iff _ _).mp onBoth'.2⟩

lemma incidence_quad_six (I : Fin 43 → Fin 43 → Bool)
    (col : ∀ p, (Finset.univ.filter fun l => I l p = true).card = 7)
    (pair : ∀ p q, p ≠ q → ∃! l, I l p = true ∧ I l q = true) (x : Fin 43 → ℚ) :
    ∑ l, (∑ p, if I l p = true then x p else 0) ^ 2 =
      6 * (∑ p, x p ^ 2) + (∑ p, x p) ^ 2 := by
  classical
  have hcount (p q : Fin 43) :
      (∑ l, if I l p = true ∧ I l q = true then (1 : ℚ) else 0) =
        if p = q then (6 : ℚ) + 1 else 1 := by
    by_cases eq : p = q
    · subst q
      norm_num [Finset.sum_boole, col]
    · obtain ⟨l, hl, hu⟩ := pair p q eq
      have onlyLine (k) : (I k p = true ∧ I k q = true) ↔ k = l :=
        ⟨hu k, fun e => e ▸ hl⟩
      simp [onlyLine, eq]
  have splitWeight (p q : Fin 43) :
      (if p = q then (6 : ℚ) + 1 else 1) * (x p * x q) =
        (if p = q then (6 : ℚ) * x p * x q else 0) + x p * x q := by
    split_ifs <;> ring
  calc
    _ = ∑ p : Fin 43, ∑ q : Fin 43,
        (∑ l : Fin 43, if I l p = true ∧ I l q = true then (1 : ℚ) else 0) * (x p * x q) := by
      simp_rw [pow_two, Finset.sum_mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro p _
      rw [Finset.sum_comm]
      simp_rw [Finset.sum_mul]
      simp [ite_mul, mul_ite, ← ite_and, and_comm]
    _ = _ := by
      rw [pow_two (∑ p, x p), Finset.sum_mul_sum]
      simp_rw [hcount, splitWeight]
      simp [Finset.sum_add_distrib, Finset.mul_sum, pow_two, mul_assoc]

lemma euler_six_norm (x0 x1 x2 x3 : ℚ) :
    (2 * x0 - x1 - x2) ^ 2 + (2 * x1 + x0 + x3) ^ 2 +
      (2 * x2 - x3 + x0) ^ 2 + (2 * x3 + x2 - x1) ^ 2 =
    6 * (x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2) := by
  ring

lemma four_blocks_six :
    ∃ B : (Option (Fin 43) → ℚ) ≃ₗ[ℚ] (Option (Fin 43) → ℚ),
      ∀ x, (∑ i, (B x i) ^ 2) = (6 : ℚ) * ∑ i, (x i) ^ 2 := by
  classical
  let f : (Fin 11 × Fin 4 → ℚ) →ₗ[ℚ] (Fin 11 × Fin 4 → ℚ) :=
    { toFun := fun x p =>
        let v := fun j ↦ x (p.1, j)
        ![2 * v 0 - v 1 - v 2,
          2 * v 1 + v 0 + v 3,
          2 * v 2 - v 3 + v 0,
          2 * v 3 + v 2 - v 1] p.2
      map_add' := fun x y => by ext ⟨i, j⟩; fin_cases j <;> simp <;> ring
      map_smul' := fun t x => by ext ⟨i, j⟩; fin_cases j <;> simp <;> ring }
  have hf : ∀ x, (∑ i, (f x i) ^ 2) = (6 : ℚ) * ∑ i, (x i) ^ 2 := by
    intro x
    simp only [Fintype.sum_prod_type, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simpa [Fin.sum_univ_succ, f, mul_add, add_assoc] using
      euler_six_norm (x (i, 0)) (x (i, 1)) (x (i, 2)) (x (i, 3))
  have hinj : Function.Injective f := by
    refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
    have hs : ∑ i, (x i) ^ 2 = 0 := by
      have h0 := (hf x).symm
      rw [hx] at h0
      simpa using h0
    ext i
    exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ ↦ sq_nonneg (x j))).mp hs i (Finset.mem_univ i))
  let F := LinearEquiv.ofInjectiveEndo f hinj
  let e : Fin 11 × Fin 4 ≃ Option (Fin 43) := Fintype.equivOfCardEq (by decide)
  let E := LinearEquiv.funCongrLeft ℚ ℚ e
  refine ⟨E.trans (F.trans E.symm), fun x ↦ ?_⟩
  have he (y : Option (Fin 43) → ℚ) : (∑ i, (E y i) ^ 2) = ∑ i, (y i) ^ 2 :=
    e.sum_comp (fun i ↦ (y i) ^ 2)
  rw [← he]
  simpa [F, he x] using hf (E x)

lemma witt_eliminate {ι : Type} [Fintype ι]
    (f : (Option ι → ℚ) →ₗ[ℚ] (ι → ℚ)) :
    ∃ z : Option ι → ℚ, z none = 1 ∧ ∀ i, (f z i) ^ 2 = (z (some i)) ^ 2 := by
  classical
  suffices h : ∀ s : Finset ι, ∀ g : (Option ι → ℚ) →ₗ[ℚ] (ι → ℚ),
      ∃ z, z none = 1 ∧ ∀ i ∈ s, (g z i) ^ 2 = (z (some i)) ^ 2 by
    simpa using h Finset.univ f
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun _ ↦ ⟨fun _ ↦ 1, rfl, by simp⟩
  | @insert i s hi ih =>
    intro g
    let u : Option ι → ℚ := Pi.single (some i) 1
    let l : (Option ι → ℚ) →ₗ[ℚ] ℚ := (LinearMap.proj i).comp g
    obtain ⟨e, he, hd⟩ : ∃ e : ℚ, e ^ 2 = 1 ∧ e - l u ≠ 0 := by
      by_cases h : l u = 1
      · exact ⟨-1, by norm_num, by rw [h]; norm_num⟩
      · exact ⟨1, by norm_num, sub_ne_zero.mpr (Ne.symm h)⟩
    let k := (e - l u)⁻¹ • (l - e • LinearMap.proj (some i))
    let C := LinearMap.id (R := ℚ) (M := Option ι → ℚ) + k.smulRight u
    have hfix (x) (j) (hj : j ≠ some i) : C x j = x j := by
      simp [C, u, Pi.single_eq_of_ne hj]
    have hpivot (x) : l (C x) = e * C x (some i) := by
      change l (x + k x • u) = e * (x (some i) + k x * u (some i))
      rw [map_add, map_smul, show u (some i) = 1 from Pi.single_eq_same ..]
      simp only [smul_eq_mul, mul_one, k, LinearMap.smul_apply, LinearMap.sub_apply,
        LinearMap.proj_apply]
      field_simp
      ring
    obtain ⟨x, hx, hs⟩ := ih (g.comp C)
    refine ⟨C x, (hfix x none (by simp)).trans hx, ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · change (l (C x)) ^ 2 = _
      rw [hpivot, mul_pow, he, one_mul]
    · rw [hfix x _ (by simpa using ne_of_mem_of_not_mem hj hi)]
      exact hs j hj

lemma mod3_sum_sq_zero (d u : ℕ) (h : (d * d + u * u) % 3 = 0) :
    d % 3 = 0 ∧ u % 3 = 0 := by
  have hd : d % 3 = 0 ∨ d % 3 = 1 ∨ d % 3 = 2 := by omega
  have hu : u % 3 = 0 ∨ u % 3 = 1 ∨ u % 3 = 2 := by omega
  have hdm : (d * d) % 3 = ((d % 3) * (d % 3)) % 3 := Nat.mul_mod d d 3
  have hum : (u * u) % 3 = ((u % 3) * (u % 3)) % 3 := Nat.mul_mod u u 3
  have hadd : (d * d + u * u) % 3 = ((d * d) % 3 + (u * u) % 3) % 3 := Nat.add_mod _ _ 3
  rcases hd with a | a | a <;> rcases hu with b | b | b <;>
    rw [hadd, hdm, hum, a, b] at h <;> omega

lemma no_six_mul_sq_eq_add_sq :
    ∀ w : ℕ, w ≠ 0 → ∀ d u : ℕ, 6 * (w * w) ≠ d * d + u * u := by
  intro w
  induction w using Nat.strongRecOn with
  | ind w ih =>
    intro hw d u heq
    have h6 : 6 * (w * w) = 3 * (2 * (w * w)) := by omega
    have hmod : (d * d + u * u) % 3 = 0 := by rw [← heq, h6, Nat.mul_mod_right]
    obtain ⟨hd3, hu3⟩ := mod3_sum_sq_zero d u hmod
    let d' := d / 3
    let u' := u / 3
    have hd_eq : d = 3 * d' := by dsimp [d']; omega
    have hu_eq : u = 3 * u' := by dsimp [u']; omega
    have hstep : 2 * (w * w) = 3 * (d' * d' + u' * u') := by
      rw [hd_eq, hu_eq] at heq
      have hr : 3 * (2 * (w * w)) = 3 * (3 * (d' * d' + u' * u')) := by
        calc
          3 * (2 * (w * w)) = 6 * (w * w) := by ring
          _ = (3 * d') * (3 * d') + (3 * u') * (3 * u') := heq
          _ = 3 * (3 * (d' * d' + u' * u')) := by ring
      omega
    have hw_mod : (2 * (w * w)) % 3 = 0 := by rw [hstep, Nat.mul_mod_right]
    have hw3 : w % 3 = 0 := by
      have hrem : w % 3 = 0 ∨ w % 3 = 1 ∨ w % 3 = 2 := by omega
      have hmw : (2 * (w * w)) % 3 = ((2 % 3) * ((w * w) % 3)) % 3 := Nat.mul_mod 2 (w * w) 3
      have hww : (w * w) % 3 = ((w % 3) * (w % 3)) % 3 := Nat.mul_mod w w 3
      rcases hrem with a | a | a <;> rw [hmw, hww, a] at hw_mod <;> omega
    let w' := w / 3
    have hw_eq : w = 3 * w' := by dsimp [w']; omega
    have hdesc : 6 * (w' * w') = d' * d' + u' * u' := by
      rw [hw_eq] at hstep
      have hr : 3 * (6 * (w' * w')) = 3 * (d' * d' + u' * u') := by
        calc
          3 * (6 * (w' * w')) = 2 * ((3 * w') * (3 * w')) := by ring
          _ = 3 * (d' * d' + u' * u') := hstep
      omega
    exact ih w' (by omega) (by omega) d' u' hdesc

lemma no_rational_six_eq_one_add_sq (s t : ℚ) (h : 1 + s ^ 2 = 6 * t ^ 2) : False := by
  have ht : t ≠ 0 := by
    rintro rfl
    nlinarith [sq_nonneg s]
  let w : ℕ := t.num.natAbs * s.den
  let d : ℕ := s.den * t.den
  let u : ℕ := s.num.natAbs * t.den
  have hw : w ≠ 0 :=
    mul_ne_zero (Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr ht)) s.den_ne_zero
  have heq_pow : 6 * w ^ 2 = d ^ 2 + u ^ 2 := by
    rw [← s.num_div_den, ← t.num_div_den] at h
    field_simp at h
    zify
    dsimp [w, d, u]
    simp only [mul_pow, sq_abs]
    qify
    linear_combination -h
  have heq_mul : 6 * (w * w) = d * d + u * u := by
    simpa only [pow_two] using heq_pow
  exact no_six_mul_sq_eq_add_sq w hw d u heq_mul

lemma no_incidence_six (I : Fin 43 → Fin 43 → Bool)
    (col : ∀ p, (Finset.univ.filter fun l => I l p = true).card = 7)
    (pair : ∀ p q, p ≠ q → ∃! l, I l p = true ∧ I l q = true) : False := by
  classical
  obtain ⟨B, hB⟩ := four_blocks_six
  let Y : (Option (Fin 43) → ℚ) →ₗ[ℚ] (Fin 43 → ℚ) :=
    { toFun := fun x l => ∑ p, if I l p = true then x (some p) else 0
      map_add' := fun x y => by ext l; simp [ite_add_zero, Finset.sum_add_distrib]
      map_smul' := fun c x => by ext l; simp [Finset.mul_sum, mul_ite] }
  obtain ⟨z, hz, he⟩ := witt_eliminate (Y.comp B.symm.toLinearMap)
  let x := B.symm z
  have hnorm := hB x
  rw [show B x = z from B.apply_symm_apply z, Fintype.sum_option, Fintype.sum_option, hz] at hnorm
  have hinc := incidence_quad_six I col pair (fun p ↦ x (some p))
  change (∑ p, (Y x p) ^ 2) = _ at hinc
  simp only [show ∀ p, (Y x p) ^ 2 = (z (some p)) ^ 2 from he] at hinc
  exact no_rational_six_eq_one_add_sq (∑ p, x (some p)) (x none)
    (by linear_combination hnorm - hinc)

lemma prime_power_or_exception (n : ℕ) (lower : 1 < n) (upper : n ≤ 11) :
    IsPrimePow n ∨ n = 6 ∨ n = 10 := by
  interval_cases n
  · exact Or.inl Nat.prime_two.isPrimePow
  · exact Or.inl Nat.prime_three.isPrimePow
  · exact Or.inl ((isPrimePow_nat_iff 4).mpr ⟨2, 2, Nat.prime_two, by decide, by decide⟩)
  · exact Or.inl Nat.prime_five.isPrimePow
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl Nat.prime_seven.isPrimePow
  · exact Or.inl ((isPrimePow_nat_iff 8).mpr ⟨2, 3, Nat.prime_two, by decide, by decide⟩)
  · exact Or.inl ((isPrimePow_nat_iff 9).mpr ⟨3, 2, Nat.prime_three, by decide, by decide⟩)
  · exact Or.inr (Or.inr rfl)
  · exact Or.inl Nat.prime_eleven.isPrimePow

theorem main : H1 → H2 → type_of% @Erdos723.erdos_723.variants.leq_11 := by
  intro noTenOval noTenOvalFree P L membership points lines plane upper
  let : ProjectivePlane P L := plane
  rcases prime_power_or_exception _ (ProjectivePlane.one_lt_order P L) upper with
    primePower | orderSix | orderTen
  · exact primePower
  · obtain ⟨incidence, _, pointDegrees, _, pointPairs⟩ :=
      incidence_of_order orderSix (v := 43) (by decide)
    exact (no_incidence_six incidence pointDegrees pointPairs).elim
  · obtain ⟨incidence, lineSizes, pointDegrees, linePairs, pointPairs⟩ :=
      incidence_of_order orderTen (v := 111) (by decide)
    exact (noTenOvalFree incidence lineSizes pointDegrees linePairs pointPairs
      (noTenOval incidence lineSizes pointDegrees linePairs pointPairs)).elim

end OMA.R_Erdos723_erdos_723_variants_leq_11_R3
