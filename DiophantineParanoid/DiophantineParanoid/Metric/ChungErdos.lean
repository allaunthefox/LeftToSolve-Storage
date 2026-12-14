import DiophantineParanoid.Core.RatAlgebra

/-!
# Sprint 1 (`AG-09a` / `AG-09a-1b`): Chung–Erdős Inequality & Kochen–Stone Borel–Cantelli

Paranoid-grade, zero-`sorry` formalization of:
1. **Finite Subadditivity (First Borel–Cantelli Engine)**:
   `μ(⋃_{i < n} A_i) ≤ ∑_{i < n} μ(A_i)`.
2. **Chung–Erdős Inequality (1952)** (*Trans. Amer. Math. Soc.* 72, 179–186):
   `(∑_{i < n} μ(A_i))^2 ≤ μ(⋃_{i < n} A_i) * ∑_{i < n} ∑_{j < n} μ(A_i ∩ A_j)`
   and its rational quotient form when `0 < ∑_{i < n} μ(A_i)`.
3. **Kochen–Stone Quasi-Independent Second Borel–Cantelli Tail Bound (1964)**
   (*Illinois J. Math.* 8, 248–251):
   Uniform pairwise correlation control `∑_{i,j} μ(A_i ∩ A_j) ≤ C * (∑_i μ(A_i))^2`
   across arbitrarily late finite windows forces every tail upper-envelope measure `T_{N_0}`
   (and hence `μ(limsup A_k)`) to satisfy `1 / C ≤ T_{N_0}`.
4. **Paranoid Positive & Negative Controls**:
   Non-vacuity on disjoint atoms (`2 = 2`), tightness on identical correlated events (`4/4 = 1`),
   and falsification of naive uncorrelated Second Borel–Cantelli (`2 ≤ 1 → False`).

Note: Any `n` measurable events on an arbitrary finite measure space `(Ω, ℱ, μ)` generate a
finite Boolean algebra of at most `2^n` atoms, so `FiniteAtomMeasure` captures every rational
finite-dimensional projection without heavy external `.olean` dependencies.
-/

namespace DiophantineParanoid.Metric

open DiophantineParanoid.Core

/-- A finite atom measure space on `{0, ..., numAtoms - 1}` with exact rational weights `w(ω) ≥ 0`. -/
structure FiniteAtomMeasure where
  /-- Number of measurable atoms in the finite partition. -/
  numAtoms : Nat
  /-- Rational measure weight assigned to atom `ω`. -/
  weight : Nat → Rat
  /-- Non-negativity of atom measure weights on `{0, ..., numAtoms - 1}`. -/
  weight_nonneg : ∀ ω, ω < numAtoms → (0 : Rat) ≤ weight ω

/-- Rational indicator `1_E(ω) ∈ {0, 1}` of a Boolean event `E`. -/
def ind (E : Nat → Bool) (ω : Nat) : Rat :=
  if E ω then 1 else 0

/-- Intersection `A ∩ B` of two Boolean events. -/
def eventInter (A B : Nat → Bool) (ω : Nat) : Bool :=
  A ω && B ω

/-- Finite union `⋃_{i < n} A_i` of an indexed family of Boolean events. -/
def eventUnion : Nat → (Nat → Nat → Bool) → Nat → Bool
  | 0, _, _ => false
  | n + 1, A, ω => eventUnion n A ω || A n ω

/-- Empty union evaluates to `false`. -/
@[simp] theorem eventUnion_zero (A : Nat → Nat → Bool) (ω : Nat) :
    eventUnion 0 A ω = false := rfl

/-- Successor step of `eventUnion`. -/
@[simp] theorem eventUnion_succ (n : Nat) (A : Nat → Nat → Bool) (ω : Nat) :
    eventUnion (n + 1) A ω = (eventUnion n A ω || A n ω) := rfl

/-- Windowed finite union `⋃_{k = start}^{start + len - 1} A_k`. -/
def eventWindowUnion (start len : Nat) (A : Nat → Nat → Bool) : Nat → Bool :=
  eventUnion len (fun k => A (start + k))

/-- Measure `μ(E) = ∑_{ω < numAtoms} w(ω) * 1_E(ω)` of an event `E`. -/
def FiniteAtomMeasure.meas (M : FiniteAtomMeasure) (E : Nat → Bool) : Rat :=
  finSum M.numAtoms (fun ω => M.weight ω * ind E ω)

/-- Indicator values lie in `[0, 1]`. -/
theorem ind_nonneg (E : Nat → Bool) (ω : Nat) : (0 : Rat) ≤ ind E ω := by
  unfold ind
  cases E ω <;> decide

/-- Indicator is idempotent: `(1_E(ω))^2 = 1_E(ω)`. -/
theorem ind_mul_self (E : Nat → Bool) (ω : Nat) : ind E ω * ind E ω = ind E ω := by
  unfold ind
  cases E ω <;> grind

/-- Indicator of intersection factors as product of indicators: `1_{A ∩ B} = 1_A * 1_B`. -/
theorem ind_eventInter (A B : Nat → Bool) (ω : Nat) :
    ind (eventInter A B) ω = ind A ω * ind B ω := by
  unfold ind eventInter
  cases A ω <;> cases B ω <;> grind

/-- Measure of any event is non-negative. -/
theorem FiniteAtomMeasure.meas_nonneg (M : FiniteAtomMeasure) (E : Nat → Bool) :
    (0 : Rat) ≤ M.meas E := by
  unfold FiniteAtomMeasure.meas
  refine finSum_nonneg M.numAtoms ?_
  intro ω hω
  exact Rat.mul_nonneg (M.weight_nonneg ω hω) (ind_nonneg E ω)

/-- Monotonicity of `FiniteAtomMeasure.meas` under event inclusion. -/
theorem FiniteAtomMeasure.meas_mono (M : FiniteAtomMeasure) {E₁ E₂ : Nat → Bool}
    (hsub : ∀ ω, ω < M.numAtoms → E₁ ω = true → E₂ ω = true) :
    M.meas E₁ ≤ M.meas E₂ := by
  unfold FiniteAtomMeasure.meas
  refine finSum_mono M.numAtoms ?_
  intro ω hω
  have hw : (0 : Rat) ≤ M.weight ω := M.weight_nonneg ω hω
  have hind : ind E₁ ω ≤ ind E₂ ω := by
    unfold ind
    cases h1 : E₁ ω
    · cases E₂ ω <;> decide
    · have h2 : E₂ ω = true := hsub ω hω h1
      rw [h2]
      decide
  exact Rat.mul_le_mul_of_nonneg_left hind hw

/-- Hit-count random variable `N_n(ω) = ∑_{i < n} 1_{A_i}(ω)`. -/
def hitCount (n : Nat) (A : Nat → Nat → Bool) (ω : Nat) : Rat :=
  finSum n (fun i => ind (A i) ω)

/-- If `i < n` and `A_i(ω) = true`, then `(⋃_{k < n} A_k)(ω) = true`. -/
theorem mem_eventUnion_of_lt {n i : Nat} (A : Nat → Nat → Bool) (ω : Nat)
    (hi : i < n) (hAi : A i ω = true) :
    eventUnion n A ω = true := by
  induction n with
  | zero => cases hi
  | succ k ih =>
    unfold eventUnion
    by_cases hik : i < k
    · rw [ih hik]
      rfl
    · have hieq : i = k := by omega
      subst hieq
      rw [hAi]
      cases eventUnion i A ω <;> rfl

/-- Outside `⋃_{i < n} A_i`, every individual event `A_i` (`i < n`) is `false`. -/
theorem not_mem_of_eventUnion_false {n : Nat} (A : Nat → Nat → Bool) (ω : Nat)
    (hU : eventUnion n A ω = false) :
    ∀ i, i < n → A i ω = false := by
  intro i hi
  cases hAi : A i ω
  · rfl
  · have htrue : eventUnion n A ω = true := mem_eventUnion_of_lt A ω hi hAi
    rw [hU] at htrue
    cases htrue

/-- Indicator of union is bounded above by hit-count: `1_{⋃_{i < n} A_i}(ω) ≤ N_n(ω)`. -/
theorem ind_eventUnion_le_hitCount (n : Nat) (A : Nat → Nat → Bool) (ω : Nat) :
    ind (eventUnion n A) ω ≤ hitCount n A ω := by
  induction n with
  | zero =>
    simp [ind, hitCount]
  | succ k ih =>
    have hstep : ind (eventUnion (k + 1) A) ω ≤
        ind (eventUnion k A) ω + ind (A k) ω := by
      unfold ind
      rw [eventUnion_succ]
      cases eventUnion k A ω <;> cases A k ω <;> grind
    have hprev : hitCount (k + 1) A ω = hitCount k A ω + ind (A k) ω := by
      unfold hitCount
      rw [finSum_succ]
    grind

/-- Support absorption law: `1_{⋃_{i < n} A_i}(ω) * N_n(ω) = N_n(ω)`. -/
theorem ind_eventUnion_mul_hitCount (n : Nat) (A : Nat → Nat → Bool) (ω : Nat) :
    ind (eventUnion n A) ω * hitCount n A ω = hitCount n A ω := by
  unfold ind
  cases hU : eventUnion n A ω
  · have hall : ∀ i, i < n → A i ω = false := not_mem_of_eventUnion_false A ω hU
    have hzero : hitCount n A ω = 0 := by
      unfold hitCount
      have hcong : finSum n (fun i => ind (A i) ω) = finSum n (fun _ => (0 : Rat)) := by
        refine finSum_congr n ?_
        intro i hi
        unfold ind
        rw [hall i hi]
        rfl
      rw [hcong, finSum_const_zero]
    rw [hzero]
    grind
  · simp only [↓reduceIte]
    grind

/-- Pointwise integrality lower bound `N_n(ω) ≤ (N_n(ω))^2` since `N_n(ω) ∈ ℕ`. -/
theorem hitCount_le_sq (n : Nat) (A : Nat → Nat → Bool) (ω : Nat) :
    hitCount n A ω ≤ hitCount n A ω * hitCount n A ω := by
  induction n with
  | zero =>
    unfold hitCount
    rw [finSum_zero]
    grind
  | succ k ih =>
    have hnn : (0 : Rat) ≤ hitCount k A ω := by
      unfold hitCount
      exact finSum_nonneg k (fun i _ => ind_nonneg (A i) ω)
    have hstep : hitCount (k + 1) A ω = hitCount k A ω + ind (A k) ω := by
      unfold hitCount
      rw [finSum_succ]
    rw [hstep]
    unfold ind
    cases A k ω
    · simp only [Bool.false_eq_true, ↓reduceIte]
      grind
    · simp only [↓reduceIte]
      have hexp : (hitCount k A ω + 1) * (hitCount k A ω + 1) =
          hitCount k A ω * hitCount k A ω + 2 * hitCount k A ω + 1 := by grind
      grind

/-- First moment of hit-count: `∑_ω w(ω) * N_n(ω) = ∑_{i < n} μ(A_i)`. -/
theorem expectation_hitCount (M : FiniteAtomMeasure) (n : Nat) (A : Nat → Nat → Bool) :
    finSum M.numAtoms (fun ω => M.weight ω * hitCount n A ω) =
      finSum n (fun i => M.meas (A i)) := by
  unfold hitCount FiniteAtomMeasure.meas
  have hdist : finSum M.numAtoms (fun ω => M.weight ω * finSum n (fun i => ind (A i) ω)) =
      finSum M.numAtoms (fun ω => finSum n (fun i => M.weight ω * ind (A i) ω)) := by
    refine finSum_congr M.numAtoms ?_
    intro ω _
    exact (finSum_const_mul n (M.weight ω) (fun i => ind (A i) ω)).symm
  rw [hdist, finSum_comm]

/-- Finite subadditivity: `μ(⋃_{i < n} A_i) ≤ ∑_{i < n} μ(A_i)`. -/
theorem FiniteAtomMeasure.meas_eventUnion_le_sum
    (M : FiniteAtomMeasure) (n : Nat) (A : Nat → Nat → Bool) :
    M.meas (eventUnion n A) ≤ finSum n (fun i => M.meas (A i)) := by
  rw [← expectation_hitCount M n A]
  unfold FiniteAtomMeasure.meas
  refine finSum_mono M.numAtoms ?_
  intro ω hω
  exact Rat.mul_le_mul_of_nonneg_left (ind_eventUnion_le_hitCount n A ω) (M.weight_nonneg ω hω)

/-- Square of hit-count expands into double sum of pairwise intersection indicators. -/
theorem hitCount_sq_eq_double_sum (n : Nat) (A : Nat → Nat → Bool) (ω : Nat) :
    hitCount n A ω * hitCount n A ω =
      finSum n (fun i => finSum n (fun j => ind (eventInter (A i) (A j)) ω)) := by
  unfold hitCount
  rw [← finSum_mul_const]
  refine finSum_congr n ?_
  intro i _
  rw [← finSum_const_mul]
  refine finSum_congr n ?_
  intro j _
  exact (ind_eventInter (A i) (A j) ω).symm

/-- Second moment of hit-count: `∑_ω w(ω) * N_n(ω)^2 = ∑_{i < n} ∑_{j < n} μ(A_i ∩ A_j)`. -/
theorem expectation_hitCount_sq (M : FiniteAtomMeasure) (n : Nat) (A : Nat → Nat → Bool) :
    finSum M.numAtoms (fun ω => M.weight ω * (hitCount n A ω * hitCount n A ω)) =
      finSum n (fun i => finSum n (fun j => M.meas (eventInter (A i) (A j)))) := by
  have hexp : finSum M.numAtoms (fun ω => M.weight ω * (hitCount n A ω * hitCount n A ω)) =
      finSum M.numAtoms (fun ω =>
        finSum n (fun i => finSum n (fun j => M.weight ω * ind (eventInter (A i) (A j)) ω))) := by
    refine finSum_congr M.numAtoms ?_
    intro ω _
    rw [hitCount_sq_eq_double_sum, ← finSum_const_mul]
    refine finSum_congr n ?_
    intro i _
    rw [← finSum_const_mul]
  rw [hexp, finSum_comm]
  refine finSum_congr n ?_
  intro i _
  rw [finSum_comm]
  rfl

/-- **Chung–Erdős Algebraic Inequality (1952)**:
For any finite family of events `A_0, ..., A_{n-1}`,
`(∑_{i < n} μ(A_i))^2 ≤ μ(⋃_{i < n} A_i) * ∑_{i < n} ∑_{j < n} μ(A_i ∩ A_j)`. -/
theorem sq_sum_meas_le_meas_union_mul_corr
    (M : FiniteAtomMeasure) (n : Nat) (A : Nat → Nat → Bool) :
    let b := finSum n (fun i => M.meas (A i))
    let a := finSum n (fun i => finSum n (fun j => M.meas (eventInter (A i) (A j))))
    b * b ≤ M.meas (eventUnion n A) * a := by
  intro b a
  have hb_eq : b = finSum M.numAtoms (fun ω => M.weight ω * hitCount n A ω) :=
    (expectation_hitCount M n A).symm
  have ha_eq : a = finSum M.numAtoms (fun ω => M.weight ω * (hitCount n A ω * hitCount n A ω)) :=
    (expectation_hitCount_sq M n A).symm
  have ha_nn : (0 : Rat) ≤ a := by
    refine finSum_nonneg n ?_
    intro i _
    exact finSum_nonneg n (fun j _ => M.meas_nonneg (eventInter (A i) (A j)))
  by_cases ha0 : a = 0
  · have hb_nn : (0 : Rat) ≤ b :=
      finSum_nonneg n (fun i _ => M.meas_nonneg (A i))
    have hb_le_a : b ≤ a := by
      rw [hb_eq, ha_eq]
      refine finSum_mono M.numAtoms ?_
      intro ω hω
      exact Rat.mul_le_mul_of_nonneg_left (hitCount_le_sq n A ω) (M.weight_nonneg ω hω)
    have hb0 : b = 0 := by grind
    rw [hb0, ha0]
    grind
  · have ha_pos : (0 : Rat) < a := by grind
    let U := eventUnion n A
    have hQ_nn : (0 : Rat) ≤
        finSum M.numAtoms (fun ω =>
          M.weight ω * ((a * ind U ω - b * hitCount n A ω) *
                        (a * ind U ω - b * hitCount n A ω))) := by
      refine finSum_nonneg M.numAtoms ?_
      intro ω hω
      exact Rat.mul_nonneg (M.weight_nonneg ω hω)
        (rat_sq_nonneg (a * ind U ω - b * hitCount n A ω))
    have hQ_expand :
        finSum M.numAtoms (fun ω =>
          M.weight ω * ((a * ind U ω - b * hitCount n A ω) *
                        (a * ind U ω - b * hitCount n A ω))) =
        (a * a) * M.meas U + (-(2 * a * b)) * b + (b * b) * a := by
      have hterm :
          finSum M.numAtoms (fun ω =>
            M.weight ω * ((a * ind U ω - b * hitCount n A ω) *
                          (a * ind U ω - b * hitCount n A ω))) =
          finSum M.numAtoms (fun ω =>
            ((a * a) * (M.weight ω * ind U ω) +
             (-(2 * a * b)) * (M.weight ω * hitCount n A ω)) +
            (b * b) * (M.weight ω * (hitCount n A ω * hitCount n A ω))) := by
        refine finSum_congr M.numAtoms ?_
        intro ω _
        have hu2 : ind U ω * ind U ω = ind U ω := ind_mul_self U ω
        have huN : ind U ω * hitCount n A ω = hitCount n A ω :=
          ind_eventUnion_mul_hitCount n A ω
        have hpoly :
            (a * ind U ω - b * hitCount n A ω) * (a * ind U ω - b * hitCount n A ω) =
              (a * a) * (ind U ω * ind U ω) -
              (2 * a * b) * (ind U ω * hitCount n A ω) +
              (b * b) * (hitCount n A ω * hitCount n A ω) := by grind
        rw [hpoly, hu2, huN]
        grind
      rw [hterm, finSum_add, finSum_add, finSum_const_mul, finSum_const_mul, finSum_const_mul]
      rw [← hb_eq, ← ha_eq]
      rfl
    rw [hQ_expand] at hQ_nn
    have hmul : a * (b * b) ≤ a * (M.meas U * a) := by grind
    exact rat_le_of_mul_le_mul_left ha_pos hmul

/-- **Chung–Erdős Rational Quotient Lower Bound (1952)**:
Whenever `0 < ∑_{i < n} μ(A_i)`, the correlation denominator is strictly positive and
`((∑_{i < n} μ(A_i))^2) / (∑_{i, j < n} μ(A_i ∩ A_j)) ≤ μ(⋃_{i < n} A_i)`. -/
theorem chung_erdos_lower_bound
    (M : FiniteAtomMeasure) (n : Nat) (A : Nat → Nat → Bool)
    (hpos : (0 : Rat) < finSum n (fun i => M.meas (A i))) :
    let b := finSum n (fun i => M.meas (A i))
    let a := finSum n (fun i => finSum n (fun j => M.meas (eventInter (A i) (A j))))
    (b * b) / a ≤ M.meas (eventUnion n A) := by
  intro b a
  have hcs : b * b ≤ M.meas (eventUnion n A) * a :=
    sq_sum_meas_le_meas_union_mul_corr M n A
  have ha_nn : (0 : Rat) ≤ a := by
    refine finSum_nonneg n ?_
    intro i _
    exact finSum_nonneg n (fun j _ => M.meas_nonneg (eventInter (A i) (A j)))
  have hU_nn : (0 : Rat) ≤ M.meas (eventUnion n A) := M.meas_nonneg (eventUnion n A)
  have ha_pos : (0 : Rat) < a := by
    by_cases ha0 : a = 0
    · rw [ha0] at hcs
      have hsq_pos : (0 : Rat) < b * b := rat_mul_pos hpos hpos
      grind
    · grind
  exact rat_div_le_of_le_mul ha_pos hcs

/-- **Sprint 1b — Kochen–Stone Quasi-Independent Window Lower Bound (1964)**:
If on the window `[start, start + len)` the measure sum `S` is strictly positive and
pairwise correlations satisfy `∑_{i,j < len} μ(A_{start+i} ∩ A_{start+j}) ≤ C * S^2` with `0 < C`,
then `(1 : Rat) / C ≤ μ(⋃_{k = start}^{start + len - 1} A_k)`. -/
theorem kochen_stone_window_lower_bound
    (M : FiniteAtomMeasure) (start len : Nat) (A : Nat → Nat → Bool) (C : Rat)
    (hC : (0 : Rat) < C)
    (hS : (0 : Rat) < finSum len (fun k => M.meas (A (start + k))))
    (hcorr :
      finSum len (fun i => finSum len (fun j =>
        M.meas (eventInter (A (start + i)) (A (start + j))))) ≤
      C * (finSum len (fun k => M.meas (A (start + k))) *
           finSum len (fun k => M.meas (A (start + k))))) :
    (1 : Rat) / C ≤ M.meas (eventWindowUnion start len A) := by
  let B : Nat → Nat → Bool := fun k => A (start + k)
  let S : Rat := finSum len (fun k => M.meas (B k))
  let D : Rat := finSum len (fun i => finSum len (fun j => M.meas (eventInter (B i) (B j))))
  have hcs : S * S ≤ M.meas (eventUnion len B) * D :=
    sq_sum_meas_le_meas_union_mul_corr M len B
  have hU_nn : (0 : Rat) ≤ M.meas (eventUnion len B) := M.meas_nonneg (eventUnion len B)
  have hstep : S * S ≤ M.meas (eventUnion len B) * (C * (S * S)) := by
    have hmul : M.meas (eventUnion len B) * D ≤ M.meas (eventUnion len B) * (C * (S * S)) :=
      Rat.mul_le_mul_of_nonneg_left hcorr hU_nn
    grind
  have hS2_pos : (0 : Rat) < S * S := rat_mul_pos hS hS
  have hcancel : (1 : Rat) ≤ (M.meas (eventUnion len B) * C) := by
    have hrew : (S * S) * 1 ≤ (S * S) * (M.meas (eventUnion len B) * C) := by grind
    exact rat_le_of_mul_le_mul_left hS2_pos hrew
  exact rat_div_le_of_le_mul hC hcancel

/-- **Sprint 1b — Kochen–Stone Tail Envelope Stability Theorem (1964)**:
Let `T : Nat → Rat` be an antitone sequence of tail upper-envelope measures
(representing `T N = μ(⋃_{k ≥ N} A_k)` on any outer/σ-additive probability extension)
bounding every finite window projection `(M start len).meas (eventWindowUnion start len A) ≤ T start`.
If for every cutoff `N₀` there exists a window `[start, start + len)` with `N₀ ≤ start` satisfying
pairwise quasi-independence with constant `C > 0`, then `(1 : Rat) / C ≤ T N₀` for EVERY `N₀`
(so `μ(limsup A_k) ≥ 1 / C`). -/
theorem kochen_stone_tail_lower_bound
    (M : Nat → Nat → FiniteAtomMeasure)
    (A : Nat → Nat → Bool)
    (T : Nat → Rat)
    (C : Rat) (hC : (0 : Rat) < C)
    (hT_antitone : ∀ n₁ n₂, n₁ ≤ n₂ → T n₂ ≤ T n₁)
    (hT_upper : ∀ start len, (M start len).meas (eventWindowUnion start len A) ≤ T start)
    (h_quasi_cofinal : ∀ N₀, ∃ start len, N₀ ≤ start ∧
      (0 : Rat) < finSum len (fun k => (M start len).meas (A (start + k))) ∧
      finSum len (fun i => finSum len (fun j =>
        (M start len).meas (eventInter (A (start + i)) (A (start + j))))) ≤
      C * (finSum len (fun k => (M start len).meas (A (start + k))) *
           finSum len (fun k => (M start len).meas (A (start + k))))) :
    ∀ N₀, (1 : Rat) / C ≤ T N₀ := by
  intro N₀
  rcases h_quasi_cofinal N₀ with ⟨start, len, hle, hS, hcorr⟩
  have hwin : (1 : Rat) / C ≤ (M start len).meas (eventWindowUnion start len A) :=
    kochen_stone_window_lower_bound (M start len) start len A C hC hS hcorr
  have hup : (M start len).meas (eventWindowUnion start len A) ≤ T start := hT_upper start len
  have hant : T start ≤ T N₀ := hT_antitone N₀ start hle
  grind

/-! ### Paranoid Controls: Non-Vacuity & Sharpness / Falsification Witnesses -/

/-- Two-atom counting space (`w(0) = 1`, `w(1) = 1`). -/
def twoAtomCountingSpace : FiniteAtomMeasure where
  numAtoms := 2
  weight := fun _ => 1
  weight_nonneg := fun _ _ => by decide

/-- **Positive Non-Vacuity Control 1**: On disjoint singletons `A_0 = {0}`, `A_1 = {1}`,
`chung_erdos_lower_bound` holds with exact equality `(1 + 1)^2 / (1 + 0 + 0 + 1) = 2 = μ(A_0 ∪ A_1)`. -/
theorem control_chung_erdos_disjoint_exact :
    let M := twoAtomCountingSpace
    let A : Nat → Nat → Bool := fun i ω => decide (i = ω)
    let b := finSum 2 (fun i => M.meas (A i))
    let a := finSum 2 (fun i => finSum 2 (fun j => M.meas (eventInter (A i) (A j))))
    (0 : Rat) < b ∧ (b * b) / a = 2 ∧ M.meas (eventUnion 2 A) = 2 := by
  simp [twoAtomCountingSpace, FiniteAtomMeasure.meas, finSum, ind, eventInter, eventUnion]
  grind

/-- **Sharpness Control 2**: On maximally correlated copies `A_0 = A_1 = {0}`,
`(∑ μ(A_i))^2 = 4` while `∑_{i,j} μ(A_i ∩ A_j) = 4`, making Chung–Erdős tight (`4 / 4 = 1 = μ(A_0 ∪ A_1)`). -/
theorem control_chung_erdos_correlated_tight :
    let M := twoAtomCountingSpace
    let A : Nat → Nat → Bool := fun _ ω => decide (ω = 0)
    let b := finSum 2 (fun i => M.meas (A i))
    let a := finSum 2 (fun i => finSum 2 (fun j => M.meas (eventInter (A i) (A j))))
    (b * b) / a = 1 ∧ M.meas (eventUnion 2 A) = 1 := by
  simp [twoAtomCountingSpace, FiniteAtomMeasure.meas, finSum, ind, eventInter, eventUnion]
  grind

/-- **Negative Control 3 (Falsification Witness)**: Dropping the off-diagonal correlation terms
`(∑_{i < 2} μ(A_i))^2 / (∑_{i < 2} μ(A_i)) ≤ μ(⋃_{i < 2} A_i)` is FALSE (`2 ≤ 1 → False`). -/
theorem control_uncorrelated_bound_falsified :
    ¬ (let M := twoAtomCountingSpace
       let A : Nat → Nat → Bool := fun _ ω => decide (ω = 0)
       let b := finSum 2 (fun i => M.meas (A i))
       let diag := finSum 2 (fun i => M.meas (A i))
       (b * b) / diag ≤ M.meas (eventUnion 2 A)) := by
  simp [twoAtomCountingSpace, FiniteAtomMeasure.meas, finSum, ind, eventUnion]
  grind

end DiophantineParanoid.Metric
