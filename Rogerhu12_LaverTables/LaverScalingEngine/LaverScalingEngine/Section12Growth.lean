/-
  LaverScalingEngine/Section12Growth.lean
  Zero-Mathlib (`Init`-only) formalization of Section 12 (`Proposition 12.1`,
  `A whole trial below one period threshold`) of `lt-n-huge-en.tex`
  (`source-en/growth.tex` lines 10–176):
  - Fixed combinatorial parameters `uSeq`, `uPartialSum`, `deltaVal` (`1 + H * 2^H`),
    `fVal` (`2 + ell`), `rVal` (`H + f * delta`), `lambdaSeq` (`j_*^i(0)`), and `bVal`
  - Working level `workLevel hLT b N = j_*(N * b) + 1 = q(N * b + 1)` ((12.1))
  - Rescaled orbit triples `U_i : 0 ↦ j_*(i) ↦ j_*(i + 1)`, `2 * j_*(i) ≤ j_*(i + 1)`,
    `2^i ≤ j_*(i)`, and `N^2 < s`
  - Scaled generator `V = J_1 ⊳ J_{2^N - 2}`, `K = V ⊳ J_1`, and orbit
    `α_i = K^i(0) = V(λ_i) = j_*(N * λ_{i - 1})` (`1 ≤ i ≤ r + δ + 1`)
  - Synchronization `B = (α_0, ..., α_H)`, `R_j = K^j ⊳ K`, `L = R_0^{u_0} ⋯ R_H^{u_H}`,
    `L_j`, `B → L B`, `C_m = L^m B`, `P = L`, and shifted witness
    `Q = R_1^{u_0 - 1} R_2^{u_1} ⋯ R_6^{u_5}`
  - Row doubling (`dougherty1` Lemmas 3–5): `X = K^r (K ⊳ K^{δ - 1})`, `w_i = X ⊳ U_i`,
    and list `(A_j, t_j)` (`0 ≤ j < D = 2^N`) proving (12.2)
  - Edge-prepending loop (`0 ≤ j < D`) yielding a `Trial s ell H` admitting every `x ≤ 2^N`
  - Scale selection (`2 * N^3 ≤ 2^N` for `N ≥ 16`) and `Proposition 12.1` (`proposition_12_1_small`).
-/

import LaverScalingEngine.Section5Trials
import LaverScalingEngine.Section11Scaling

namespace LaverScalingEngine

/-! ### 1. Fixed Parameters `u_j`, `δ = 1 + H 2^H`, `f`, `r`, `λ_i`, `b` (`growth.tex` lines 16–25) -/

/-- Exponent sequence `u_0 = H + 1`, `u_{j+1} = H * 2^j` (`growth.tex` line 19). -/
def uSeq (H : Nat) : Nat → Nat
  | 0 => H + 1
  | j + 1 => H * 2 ^ j

/-- Partial sum `∑_{i < k} u_i`. -/
def uPartialSum (H : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => uPartialSum H k + uSeq H k

theorem uPartialSum_succ_eq (H : Nat) :
    ∀ j : Nat, uPartialSum H (j + 1) = 1 + H * 2 ^ j
  | 0 => by
    simp only [uPartialSum, uSeq, Nat.zero_add, Nat.pow_zero, Nat.mul_one]
    omega
  | j + 1 => by
    have ih := uPartialSum_succ_eq H j
    change uPartialSum H (j + 1) + uSeq H (j + 1) = 1 + H * 2 ^ (j + 1)
    rw [ih]
    simp only [uSeq, Nat.pow_succ, ← Nat.mul_assoc]
    omega

/-- Verifies the manuscript recursion `u_j = ∑_{i < j} u_i - 1` for `j ≥ 1` (`growth.tex` line 19). -/
theorem uSeq_eq_partialSum_sub_one (H : Nat) {j : Nat} (hj : 1 ≤ j) :
    uSeq H j = uPartialSum H j - 1 := by
  cases j with
  | zero => omega
  | succ j' =>
    rw [uPartialSum_succ_eq H j']
    simp only [uSeq]
    omega

/-- Total displacement `δ = ∑_{j = 0}^H u_j = 1 + H * 2^H` (`growth.tex` line 20). -/
def deltaVal (H : Nat) : Nat :=
  uPartialSum H (H + 1)

theorem deltaVal_eq (H : Nat) : deltaVal H = 1 + H * 2 ^ H :=
  uPartialSum_succ_eq H H

theorem deltaVal_pos (H : Nat) : 1 ≤ deltaVal H := by
  rw [deltaVal_eq]
  omega

/-- Chain count `f = 2 + ell` (`growth.tex` line 20). -/
def fVal (ell : Nat) : Nat :=
  2 + ell

/-- Orbit index `r = H + f * δ` of `(C_f)_H` (`growth.tex` line 20). -/
def rVal (ell H : Nat) : Nat :=
  H + fVal ell * deltaVal H

/-- Iterated `j_*` sequence `λ_i = j_*^i(0)` (`growth.tex` line 24). -/
def lambdaSeq (hLT : LT) : Nat → Nat
  | 0 => 0
  | i + 1 => jStar hLT (lambdaSeq hLT i)

theorem lambdaSeq_zero (hLT : LT) : lambdaSeq hLT 0 = 0 := rfl

theorem lambdaSeq_one (hLT : LT) : lambdaSeq hLT 1 = 1 :=
  jStar_zero hLT

theorem lambdaSeq_two (hLT : LT) : lambdaSeq hLT 2 = 2 := by
  simp only [lambdaSeq, jStar_zero, jStar_one]

theorem lambdaSeq_step_lt (hLT : LT) :
    ∀ i : Nat, lambdaSeq hLT i < lambdaSeq hLT (i + 1)
  | 0 => by
    rw [lambdaSeq_zero, lambdaSeq_one]
    decide
  | i + 1 =>
    jStar_strictMono hLT (lambdaSeq_step_lt hLT i)

theorem lambdaSeq_strictMono (hLT : LT) {i j : Nat} (hij : i < j) :
    lambdaSeq hLT i < lambdaSeq hLT j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hij) with rfl | hlt
    · exact lambdaSeq_step_lt hLT i
    · exact Nat.lt_trans (ih hlt) (lambdaSeq_step_lt hLT j)

theorem lambdaSeq_mono (hLT : LT) {i j : Nat} (hij : i ≤ j) :
    lambdaSeq hLT i ≤ lambdaSeq hLT j := by
  rcases Nat.eq_or_lt_of_le hij with rfl | hlt
  · exact Nat.le_refl _
  · exact Nat.le_of_lt (lambdaSeq_strictMono hLT hlt)

theorem le_lambdaSeq (hLT : LT) : ∀ i : Nat, i ≤ lambdaSeq hLT i
  | 0 => Nat.zero_le _
  | i + 1 => by
    have h1 := le_lambdaSeq hLT i
    have h2 := lambdaSeq_step_lt hLT i
    omega

/-- Parameter `b = λ_{r + δ}` (`growth.tex` line 24). -/
def bVal (hLT : LT) (ell H : Nat) : Nat :=
  lambdaSeq hLT (rVal ell H + deltaVal H)

theorem bVal_pos (hLT : LT) (ell H : Nat) : 1 ≤ bVal hLT ell H := by
  have h1 : 1 ≤ rVal ell H + deltaVal H := by
    have := deltaVal_pos H
    omega
  exact Nat.le_trans h1 (le_lambdaSeq hLT _)

/-! ### 2. Rescaled Orbit, `2 * j_*(i) ≤ j_*(i + 1)`, and Working Level `s = q(Nb + 1)` (`growth.tex` lines 25–46) -/

theorem succ_le_jStar (hLT : LT) : ∀ t : Nat, t + 1 ≤ jStar hLT t
  | 0 => by rw [jStar_zero]; decide
  | t + 1 => by
    have ih := succ_le_jStar hLT t
    have hlt : jStar hLT t < jStar hLT (t + 1) := jStar_strictMono hLT (Nat.lt_succ_self t)
    omega

/-- Working level `s = j_*(N * b) + 1` (`growth.tex` eq. (12.1)). -/
def workLevel (hLT : LT) (b N : Nat) : Nat :=
  jStar hLT (N * b) + 1

/-- Equation (12.1) (`growth.tex` line 27): `j_*(N * b) + 1 = q(N * b + 1)`. -/
theorem workLevel_eq_qThresh (hLT : LT) (b N : Nat) :
    workLevel hLT b N = qThresh hLT (N * b + 1) := by
  simp only [workLevel, jStar]
  have hpos := qThresh_pos hLT (N * b + 1)
  omega

/-- Row `Y_i = J_1 ⊳ J_{2^i - 1}` and `U_i = Y_i ⊳ J_1` at any level `s > j_*(i + 1)`
    (`growth.tex` lines 34–42). -/
def rescaledU (s i : Nat) : Nat :=
  rowApp s (rowApp s 1 (2 ^ i - 1)) 1

theorem rescaledU_orbitTriple (hLT : LT) {s i : Nat}
    (hs : jStar hLT (i + 1) < s) :
    IsOrbitTriple s (rescaledU s i) 0 (jStar hLT i) (jStar hLT (i + 1)) := by
  have h_ji_lt_ji1 : jStar hLT i < jStar hLT (i + 1) :=
    jStar_strictMono hLT (Nat.lt_succ_self i)
  have h_i1_le_ji1 : i + 2 ≤ jStar hLT (i + 1) := succ_le_jStar hLT (i + 1)
  have hs_ge3 : 3 ≤ s := by
    have := succ_le_jStar hLT (i + 1)
    omega
  have hJ1_0 : J s 1 0 = 1 := by
    rw [J_one_eq_min_jStar hLT s 0, jStar_zero]
    omega
  have hJ1_1 : J s 1 1 = 2 := by
    rw [J_one_eq_min_jStar hLT s 1, jStar_one]
    omega
  have hcrit1 : crit s 1 = 0 := by
    apply (vTrunc_eq_iff (Nat.zero_le s)).mpr
    refine ⟨Nat.one_dvd 1, fun _ hbad => ?_⟩
    rcases hbad with ⟨q, hq⟩
    omega
  let Yi := rowApp s 1 (2 ^ i - 1)
  have hYi_vals :
      J s Yi 0 = 0 ∧
      J s Yi 1 = jStar hLT i ∧
      J s Yi 2 = jStar hLT (i + 1) := by
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · have hYi0 : Yi = 0 := by
        change laver s 1 (2 ^ 0 - 1) = 0
        exact laver_zero_right s 1
      rw [hYi0, J_zero_row_of_le (Nat.zero_le s),
        J_zero_row_of_le (by omega : 1 ≤ s),
        J_zero_row_of_le (by omega : 2 ≤ s),
        jStar_zero, jStar_one]
      exact ⟨rfl, rfl, rfl⟩
    · have hc_shift : crit s (2 ^ i - 1) = 0 := by
        apply (vTrunc_eq_iff (Nat.zero_le s)).mpr
        refine ⟨Nat.one_dvd _, fun _ h2 => ?_⟩
        have h2_dvd : 2 ∣ 2 ^ i := by
          conv => rhs; rw [show i = (i - 1) + 1 by omega, Nat.pow_succ]
          exact ⟨2 ^ (i - 1), Nat.mul_comm _ _⟩
        rcases h2 with ⟨q1, hq1⟩
        rcases h2_dvd with ⟨q2, hq2⟩
        have := pow2_pos i
        change 2 ^ i - 1 = 2 * q1 at hq1
        omega
      have hc_Yi : crit s Yi = 1 := by
        dsimp only [Yi]
        rw [crit_rowApp, hc_shift, hJ1_0]
      have hYi0 : J s Yi 0 = 0 := J_eq_of_lt_crit (by rw [hc_Yi]; decide)
      have hsh0 : J s (2 ^ i - 1) 0 = i := by
        have h := lemma_10_1_shift_trans (l := s) (t := i) (d := 1) (i := 0)
          isPow2_one (Nat.one_dvd i) hipos (Nat.zero_le 1) (by omega)
        simpa using h
      have hsh1 : J s (2 ^ i - 1) 1 = i + 1 :=
        lemma_10_1_shift_trans (l := s) (t := i) (d := 1) (i := 1)
          isPow2_one (Nat.one_dvd i) hipos (Nat.le_refl 1) (by omega)
      have hYi1 : J s Yi 1 = jStar hLT i := by
        dsimp only [Yi]
        conv => lhs; arg 3; rw [← hJ1_0]
        rw [J_rowApp_apply, hsh0, J_one_eq_min_jStar hLT s i]
        omega
      have hYi2 : J s Yi 2 = jStar hLT (i + 1) := by
        dsimp only [Yi]
        conv => lhs; arg 3; rw [← hJ1_1]
        rw [J_rowApp_apply, hsh1, J_one_eq_min_jStar hLT s (i + 1)]
        omega
      exact ⟨hYi0, hYi1, hYi2⟩
  rcases hYi_vals with ⟨hYi0, hYi1, hYi2⟩
  unfold rescaledU
  change IsOrbitTriple s (rowApp s Yi 1) 0 (jStar hLT i) (jStar hLT (i + 1))
  refine ⟨?_, ?_, ?_⟩
  · rw [crit_rowApp, hcrit1, hYi0]
  · conv => lhs; arg 3; rw [← hYi0]
    rw [J_rowApp_apply, hJ1_0, hYi1]
  · conv => lhs; arg 3; rw [← hYi1]
    rw [J_rowApp_apply, hJ1_1, hYi2]

/-- Doubling inequality `2 * j_*(i) ≤ j_*(i + 1)` (`growth.tex` lines 43–45). -/
theorem two_mul_jStar_le_succ (hLT : LT) (i : Nat) :
    2 * jStar hLT i ≤ jStar hLT (i + 1) := by
  let s := jStar hLT (i + 1) + 1
  have hs : jStar hLT (i + 1) < s := Nat.lt_succ_self _
  rcases rescaledU_orbitTriple hLT hs with ⟨_, hU0, hU1⟩
  have hunsat : J s (rescaledU s i) (0 + jStar hLT i) < s := by
    rw [Nat.zero_add, hU1]
    exact hs
  have hadd := J_add_le_of_unsat (s := s) (a := rescaledU s i) (t := 0) (jStar hLT i) hunsat
  rw [Nat.zero_add, hU0, hU1] at hadd
  omega

theorem pow2_le_jStar (hLT : LT) : ∀ i : Nat, 2 ^ i ≤ jStar hLT i
  | 0 => by rw [jStar_zero]; decide
  | i + 1 => by
    have ih := pow2_le_jStar hLT i
    have h2 := two_mul_jStar_le_succ hLT i
    rw [Nat.pow_succ]
    omega

private theorem sq_le_two_pow_of_ge_four : ∀ n : Nat, 4 ≤ n → n * n ≤ 2 ^ n
  | 0, h => by omega
  | n + 1, h => by
    rcases Nat.eq_or_lt_of_le h with heq | hgt
    · have hn3 : n = 3 := by omega
      subst hn3
      decide
    · have ih := sq_le_two_pow_of_ge_four n (by omega)
      have h2n1_le : 2 * n + 1 ≤ n * n := by
        have h4n : 4 * n ≤ n * n := Nat.mul_le_mul_right n (by omega : 4 ≤ n)
        omega
      have hexp : (n + 1) * (n + 1) = n * n + (2 * n + 1) := by
        rw [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
        omega
      rw [hexp, Nat.pow_succ]
      omega

/-- For `N ≥ 4` and `b ≥ 1`, `N^2 < workLevel hLT b N` (`growth.tex` line 45). -/
theorem sq_lt_workLevel (hLT : LT) {b N : Nat} (hb : 1 ≤ b) (hN4 : 4 ≤ N) :
    N * N < workLevel hLT b N := by
  have h1 : N * N ≤ 2 ^ N := sq_le_two_pow_of_ge_four N hN4
  have hN_le_Nb : N ≤ N * b := by
    have := Nat.mul_le_mul_left N hb
    simpa using this
  have h2 : 2 ^ N ≤ 2 ^ (N * b) := pow2_mono hN_le_Nb
  have h3 : 2 ^ (N * b) ≤ jStar hLT (N * b) := pow2_le_jStar hLT (N * b)
  simp only [workLevel]
  omega

/-! ### 3. Scaled Generator `V, K` and Orbit `α_i` (`growth.tex` lines 47–58) -/

/-- Row `V = J_1 ⊳ J_{2^N - 2}` (`growth.tex` line 47). -/
def scaledV (s N : Nat) : Nat :=
  rowApp s 1 (2 ^ N - 2)

/-- Row `K = V ⊳ J_1` (`growth.tex` line 47). -/
def scaledK (s N : Nat) : Nat :=
  rowApp s (scaledV s N) 1

/-- Orbit sequence `α_i = K^i(0)` (`growth.tex` line 50). -/
def alphaSeq (s N i : Nat) : Nat :=
  J s (rowPow s (scaledK s N) i) 0

theorem scaledK_orbit_props (hLT : LT) {ell H m : Nat}
    (hN_ge : max 4 (bVal hLT ell H) ≤ scaleN m) :
    let N := scaleN m
    let b := bVal hLT ell H
    let r := rVal ell H
    let δ := deltaVal H
    let s := workLevel hLT b N
    let V := scaledV s N
    let K := scaledK s N
    crit s V = 2 ∧
    crit s K = 0 ∧
    (∀ i, 1 ≤ i → i ≤ r + δ + 1 →
      alphaSeq s N i = J s V (lambdaSeq hLT i) ∧
      alphaSeq s N i = jStar hLT (N * lambdaSeq hLT (i - 1))) ∧
    alphaSeq s N 0 = 0 ∧
    alphaSeq s N 1 = 1 ∧
    alphaSeq s N 2 = jStar hLT N ∧
    alphaSeq s N (r + δ + 1) = s - 1 ∧
    (∀ i j, i < j → j ≤ r + δ + 1 → alphaSeq s N i < alphaSeq s N j) ∧
    (∀ i, i ≤ r + δ → J s K (alphaSeq s N i) = alphaSeq s N (i + 1)) := by
  intro N b r δ s V K
  have hN_def : N = scaleN m := rfl
  have hb_def : b = bVal hLT ell H := rfl
  have hr_def : r = rVal ell H := rfl
  have hδ_def : δ = deltaVal H := rfl
  have hs_def : s = workLevel hLT b N := rfl
  have hV_def : V = scaledV s N := rfl
  have hK_def : K = scaledK s N := rfl
  have hN4 : 4 ≤ N := Nat.le_trans (Nat.le_max_left 4 b) hN_ge
  have hbN : b ≤ N := Nat.le_trans (Nat.le_max_right 4 b) hN_ge
  have hb_pos : 1 ≤ b := bVal_pos hLT ell H
  have hNN_lt_s : N * N < s := sq_lt_workLevel hLT hb_pos hN4
  have hs_ge17 : 17 ≤ s := by
    have : 16 ≤ N * N := Nat.mul_le_mul hN4 hN4
    omega
  have hJ1_le_Nb : ∀ t, t ≤ N * b → J s 1 t = jStar hLT t := by
    intro t ht
    rw [J_one_eq_min_jStar hLT s t]
    have hle : jStar hLT t ≤ jStar hLT (N * b) := by
      rcases Nat.eq_or_lt_of_le ht with rfl | hlt
      · exact Nat.le_refl _
      · exact Nat.le_of_lt (jStar_strictMono hLT hlt)
    have hs_val : s = jStar hLT (N * b) + 1 := rfl
    omega
  have hNb_ge4 : 4 ≤ N * b := by
    have := Nat.mul_le_mul hN4 hb_pos
    simpa using this
  have hJ1_0 : J s 1 0 = 1 := by
    rw [hJ1_le_Nb 0 (Nat.zero_le _), jStar_zero]
  have hJ1_1 : J s 1 1 = 2 := by
    rw [hJ1_le_Nb 1 (by omega), jStar_one]
  have hcrit1 : crit s 1 = 0 := by
    apply (vTrunc_eq_iff (Nat.zero_le s)).mpr
    refine ⟨Nat.one_dvd 1, fun _ hbad => ?_⟩
    rcases hbad with ⟨q, hq⟩
    omega
  have hcrit_2N2 : crit s (2 ^ N - 2) = 1 := by
    apply (vTrunc_eq_iff (by omega : 1 ≤ s)).mpr
    have hexp : 2 ^ N - 2 = 2 * (2 ^ (N - 1) - 1) := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_one]
      have : 2 * 2 ^ (N - 1) = 2 ^ N := by
        conv => rhs; rw [show N = (N - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
      rw [this]
    refine ⟨⟨2 ^ (N - 1) - 1, hexp⟩, fun _ h4 => ?_⟩
    rcases h4 with ⟨q1, hq1⟩
    have hdiv_even : 2 ∣ 2 ^ (N - 1) := by
      conv => rhs; rw [show N - 1 = (N - 2) + 1 by omega, Nat.pow_succ]
      exact ⟨2 ^ (N - 2), Nat.mul_comm _ _⟩
    rcases hdiv_even with ⟨q2, hq2⟩
    have hge2 : 2 ≤ 2 ^ (N - 1) := by
      have := pow2_mono (show 1 ≤ N - 1 by omega)
      omega
    change 2 ^ N - 2 = 4 * q1 at hq1
    omega
  have hcritV : crit s V = 2 := by
    rw [hV_def]
    unfold scaledV
    rw [crit_rowApp, hcrit_2N2, hJ1_1]
  have hV0 : J s V 0 = 0 := J_eq_of_lt_crit (by rw [hcritV]; decide)
  have hcritK : crit s K = 0 := by
    rw [hK_def]
    unfold scaledK
    rw [crit_rowApp, hcrit1, hV0]
  have hV_lambda : ∀ j, j ≤ r + δ →
      J s V (lambdaSeq hLT (j + 1)) = jStar hLT (N * lambdaSeq hLT j) := by
    intro j hj
    have hlam_le_b : lambdaSeq hLT j ≤ b := lambdaSeq_mono hLT hj
    have hlam_le_Nb : lambdaSeq hLT j ≤ N * b := by
      have : b ≤ N * b := by
        have := Nat.mul_le_mul_right b (show 1 ≤ N by omega)
        simpa using this
      omega
    have hJ1_lam : J s 1 (lambdaSeq hLT j) = lambdaSeq hLT (j + 1) :=
      hJ1_le_Nb (lambdaSeq hLT j) hlam_le_Nb
    rw [← hJ1_lam, hV_def]
    unfold scaledV
    rw [J_rowApp_apply]
    have hscale : J s (2 ^ N - 2) (lambdaSeq hLT j) = N * lambdaSeq hLT j :=
      lemma_11_1_scale m hNN_lt_s (Nat.le_trans hlam_le_b hbN)
    rw [hscale]
    exact hJ1_le_Nb (N * lambdaSeq hLT j) (Nat.mul_le_mul_left N hlam_le_b)
  have h_alpha_V : ∀ i, 1 ≤ i → i ≤ r + δ + 1 →
      alphaSeq s N i = J s V (lambdaSeq hLT i) := by
    intro i hi1 hi_le
    induction i with
    | zero => omega
    | succ i' ih =>
      rcases Nat.eq_zero_or_pos i' with rfl | hi'_pos
      · unfold alphaSeq
        rw [J_rowPow_succ, J_rowPow_zero s _ (Nat.zero_le s)]
        change J s (rowApp s V 1) 0 = J s V (lambdaSeq hLT 1)
        conv => lhs; arg 3; rw [← hV0]
        rw [J_rowApp_apply, hJ1_0, lambdaSeq_one]
      · have hprev := ih hi'_pos (by omega)
        unfold alphaSeq at hprev ⊢
        rw [J_rowPow_succ, hprev]
        change J s (rowApp s V 1) (J s V (lambdaSeq hLT i')) = J s V (lambdaSeq hLT (i' + 1))
        rw [J_rowApp_apply]
        have hlam_le_b : lambdaSeq hLT i' ≤ b := lambdaSeq_mono hLT (by omega)
        have hlam_le_Nb : lambdaSeq hLT i' ≤ N * b := by
          have : b ≤ N * b := by
            have := Nat.mul_le_mul_right b (show 1 ≤ N by omega)
            simpa using this
          omega
        rw [hJ1_le_Nb (lambdaSeq hLT i') hlam_le_Nb]
        rfl
  have h_alpha_both : ∀ i, 1 ≤ i → i ≤ r + δ + 1 →
      alphaSeq s N i = J s V (lambdaSeq hLT i) ∧
      alphaSeq s N i = jStar hLT (N * lambdaSeq hLT (i - 1)) := by
    intro i hi1 hi_le
    have h1 := h_alpha_V i hi1 hi_le
    cases i with
    | zero => omega
    | succ j =>
      have h2 := hV_lambda j (by omega)
      simp only [Nat.add_sub_cancel]
      exact ⟨h1, by rw [h1, h2]⟩
  have hα0 : alphaSeq s N 0 = 0 := J_zero_row_of_le (Nat.zero_le s)
  have hrδ_ge1 : 1 ≤ r + δ := by have := deltaVal_pos H; omega
  have hα1 : alphaSeq s N 1 = 1 := by
    rw [(h_alpha_both 1 (Nat.le_refl 1) (by omega)).2]
    simp only [Nat.sub_self, lambdaSeq_zero, Nat.mul_zero, jStar_zero]
  have hα2 : alphaSeq s N 2 = jStar hLT N := by
    rw [(h_alpha_both 2 (by decide) (by omega)).2]
    change jStar hLT (N * lambdaSeq hLT 1) = jStar hLT N
    rw [lambdaSeq_one, Nat.mul_one]
  have hα_top : alphaSeq s N (r + δ + 1) = s - 1 := by
    rw [(h_alpha_both (r + δ + 1) (by omega) (Nat.le_refl _)).2]
    simp only [Nat.add_sub_cancel]
    have hlam_b : lambdaSeq hLT (r + δ) = b := rfl
    rw [hlam_b, hs_def]
    simp only [workLevel, Nat.add_sub_cancel]
  have hα_step : ∀ i, i ≤ r + δ → J s K (alphaSeq s N i) = alphaSeq s N (i + 1) := by
    intro i _
    unfold alphaSeq
    exact (J_rowPow_succ s K i 0).symm
  have hα_strictMono : ∀ i j, i < j → j ≤ r + δ + 1 → alphaSeq s N i < alphaSeq s N j := by
    intro i j hij hj_le
    rcases Nat.eq_zero_or_pos i with rfl | hi_pos
    · rw [hα0, (h_alpha_both j (by omega) hj_le).2]
      have := succ_le_jStar hLT (N * lambdaSeq hLT (j - 1))
      omega
    · rw [(h_alpha_both i hi_pos (by omega)).2, (h_alpha_both j (by omega) hj_le).2]
      apply jStar_strictMono hLT
      have hlam_lt : lambdaSeq hLT (i - 1) < lambdaSeq hLT (j - 1) :=
        lambdaSeq_strictMono hLT (by omega)
      exact (Nat.mul_lt_mul_left (by omega : 0 < N)).mpr hlam_lt
  exact ⟨hcritV, hcritK, h_alpha_both, hα0, hα1, hα2, hα_top, hα_strictMono, hα_step⟩

/-! ### 4. Synchronization (`R_j`, `L`, `L_j`, `C_m`, `P`, `Q`, `growth.tex` lines 59–99) -/

/-- Shifted orbit advancer `R_j = K^j ⊳ K` (`growth.tex` line 62). -/
def syncR (s K j : Nat) : Nat :=
  rowApp s (rowPow s K j) K

/-- Prefix product `L_j = R_0^{u_0} ⋯ R_{j-1}^{u_{j-1}}` (`growth.tex` line 63). -/
def syncLPrefix (s K H : Nat) : Nat → Nat
  | 0 => 0
  | j + 1 => rowComp s (syncLPrefix s K H j) (rowPow s (syncR s K j) (uSeq H j))

/-- Full synchronizer `L = R_0^{u_0} ⋯ R_H^{u_H}` (`growth.tex` line 62). -/
def syncL (s K H : Nat) : Nat :=
  syncLPrefix s K H (H + 1)

/-- Range product `R_{start}^{expFn start} ⋯ R_{start + len - 1}^{expFn (start + len - 1)}`. -/
private def syncRangeProd (s K : Nat) (expFn : Nat → Nat) (start : Nat) : Nat → Nat
  | 0 => 0
  | len + 1 =>
    rowComp s (syncRangeProd s K expFn start len)
      (rowPow s (syncR s K (start + len)) (expFn (start + len)))

/-- Shifted pre-cell witness `Q = R_1^{u_0 - 1} R_2^{u_1} ⋯ R_6^{u_5}` (`growth.tex` line 89). -/
def syncQ (s K H : Nat) : Nat :=
  syncRangeProd s K (fun a => if a = 1 then uSeq H 0 - 1 else uSeq H (a - 1)) 1 6

private theorem J_syncR_on_alpha {s K M : Nat}
    (hcritK : crit s K = 0)
    (hstep : ∀ i, i < M → J s K (J s (rowPow s K i) 0) = J s (rowPow s K (i + 1)) 0)
    (hmono : ∀ i₁ i₂, i₁ < i₂ → i₂ ≤ M →
      J s (rowPow s K i₁) 0 < J s (rowPow s K i₂) 0) :
    (∀ j, Fix s (syncR s K j) (J s (rowPow s K j) 0)) ∧
    (∀ j i, i < j → j ≤ M →
      J s (syncR s K j) (J s (rowPow s K i) 0) = J s (rowPow s K i) 0) ∧
    (∀ j i, j ≤ i → i < M →
      J s (syncR s K j) (J s (rowPow s K i) 0) = J s (rowPow s K (i + 1)) 0) := by
  have hfix : ∀ j, Fix s (syncR s K j) (J s (rowPow s K j) 0) := by
    intro j
    apply fix_of_le_crit
    unfold syncR
    rw [crit_rowApp, hcritK]
    exact Nat.le_refl _
  refine ⟨hfix, ?_, ?_⟩
  · intro j i hij hjM
    exact hfix j _ (hmono i j hij hjM)
  · intro j i hji hiM
    unfold syncR
    have hsplit : i = j + (i - j) := by omega
    conv => lhs; arg 3; rw [hsplit, J_rowPow_add]
    rw [J_rowApp_apply]
    have hstep_sub : J s K (J s (rowPow s K (i - j)) 0) = J s (rowPow s K ((i - j) + 1)) 0 :=
      hstep (i - j) (by omega)
    rw [hstep_sub, ← J_rowPow_add]
    have : j + (i - j + 1) = i + 1 := by omega
    rw [this]

private theorem J_rowPow_syncR_on_alpha {s K M : Nat}
    (hcritK : crit s K = 0)
    (hstep : ∀ i, i < M → J s K (J s (rowPow s K i) 0) = J s (rowPow s K (i + 1)) 0)
    (hmono : ∀ i₁ i₂, i₁ < i₂ → i₂ ≤ M →
      J s (rowPow s K i₁) 0 < J s (rowPow s K i₂) 0) :
    (∀ j u, Fix s (rowPow s (syncR s K j) u) (J s (rowPow s K j) 0)) ∧
    (∀ j u i, i < j → j ≤ M →
      J s (rowPow s (syncR s K j) u) (J s (rowPow s K i) 0) = J s (rowPow s K i) 0) ∧
    (∀ j u i, j ≤ i → i + u ≤ M →
      J s (rowPow s (syncR s K j) u) (J s (rowPow s K i) 0) = J s (rowPow s K (i + u)) 0) := by
  rcases J_syncR_on_alpha hcritK hstep hmono with ⟨hR_fix, _, hR_ge⟩
  have hpow_fix : ∀ j u, Fix s (rowPow s (syncR s K j) u) (J s (rowPow s K j) 0) := by
    intro j u t ht
    induction u with
    | zero =>
      have hj_le_s : J s (rowPow s K j) 0 ≤ s := J_le s _ _
      exact J_rowPow_zero s _ (by omega)
    | succ u ih =>
      rw [J_rowPow_succ, ih, hR_fix j t ht]
  refine ⟨hpow_fix, ?_, ?_⟩
  · intro j u i hij hjM
    exact hpow_fix j u _ (hmono i j hij hjM)
  · intro j u i hji hiuM
    induction u with
    | zero => rw [Nat.add_zero]; exact J_rowPow_zero s _ (J_le s _ _)
    | succ u ih =>
      rw [J_rowPow_succ, ih (by omega), hR_ge j (i + u) (by omega) (by omega)]
      have : i + u + 1 = i + (u + 1) := by omega
      rw [this]

private def rangeExpSum (expFn : Nat → Nat) (start : Nat) : Nat → Nat
  | 0 => 0
  | len + 1 => rangeExpSum expFn start len + expFn (start + len)

private theorem rangeExpSum_uSeq_zero (H k : Nat) :
    rangeExpSum (uSeq H) 0 k = uPartialSum H k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [rangeExpSum, uPartialSum, ih, Nat.zero_add]

private theorem J_syncRangeProd_fix {s K : Nat} (expFn : Nat → Nat)
    (hcritK : crit s K = 0) (start : Nat) :
    ∀ len : Nat, Fix s (syncRangeProd s K expFn start len) (J s (rowPow s K start) 0)
  | 0 => fun t ht =>
    J_zero_row_of_le (Nat.le_of_lt (Nat.lt_of_lt_of_le ht (J_le s _ _)))
  | len + 1 => by
    intro t ht
    simp only [syncRangeProd]
    rw [J_rowComp]
    have hle_j : J s (rowPow s K start) 0 ≤ J s (rowPow s K (start + len)) 0 := by
      rw [J_rowPow_add]
      exact J_mono s (rowPow s K start) (Nat.zero_le _)
    have hfix_right : Fix s (rowPow s (syncR s K (start + len)) (expFn (start + len)))
        (J s (rowPow s K (start + len)) 0) := by
      intro u hu
      induction (expFn (start + len)) with
      | zero => exact J_rowPow_zero s _ (Nat.le_of_lt (Nat.lt_of_lt_of_le hu (J_le s _ _)))
      | succ e ihe =>
        rw [J_rowPow_succ, ihe]
        apply fix_of_le_crit (u := J s (rowPow s K (start + len)) 0)
        · unfold syncR; rw [crit_rowApp, hcritK]; exact Nat.le_refl _
        · exact hu
    rw [hfix_right t (Nat.lt_of_lt_of_le ht hle_j)]
    exact J_syncRangeProd_fix expFn hcritK start len t ht

private theorem J_syncRangeProd_on_alpha {s K M : Nat} (expFn : Nat → Nat)
    (hcritK : crit s K = 0)
    (hstep : ∀ i, i < M → J s K (J s (rowPow s K i) 0) = J s (rowPow s K (i + 1)) 0)
    (hmono : ∀ i₁ i₂, i₁ < i₂ → i₂ ≤ M →
      J s (rowPow s K i₁) 0 < J s (rowPow s K i₂) 0) :
    ∀ (start len i : Nat),
      start + len ≤ M + 1 →
      (i < start → start ≤ M →
        J s (syncRangeProd s K expFn start len) (J s (rowPow s K i) 0) =
          J s (rowPow s K i) 0) ∧
      (start ≤ i → i < start + len →
        i + rangeExpSum expFn start (i - start + 1) ≤ M →
        J s (syncRangeProd s K expFn start len) (J s (rowPow s K i) 0) =
          J s (rowPow s K (i + rangeExpSum expFn start (i - start + 1))) 0) ∧
      (start + len ≤ i →
        i + rangeExpSum expFn start len ≤ M →
        J s (syncRangeProd s K expFn start len) (J s (rowPow s K i) 0) =
          J s (rowPow s K (i + rangeExpSum expFn start len)) 0) := by
  rcases J_rowPow_syncR_on_alpha hcritK hstep hmono with ⟨_, hpow_lt, hpow_ge⟩
  intro start len
  induction len with
  | zero =>
    intro i _
    refine ⟨?_, ?_, ?_⟩
    · intro _ _
      exact J_zero_row_of_le (J_le s _ _)
    · intro h1 h2
      omega
    · intro _ _
      simp only [syncRangeProd, rangeExpSum, Nat.add_zero]
      exact J_zero_row_of_le (J_le s _ _)
  | succ len ih =>
    intro i hbound
    refine ⟨?_, ?_, ?_⟩
    · intro hi_lt hstartM
      exact J_syncRangeProd_fix expFn hcritK start (len + 1) _ (hmono i start hi_lt hstartM)
    · intro hstart_le hi_lt hsum_le
      simp only [syncRangeProd, J_rowComp]
      rcases Nat.eq_or_lt_of_le (show i ≤ start + len by omega) with hi_top | hi_below
      · have hlen_eq : i - start = len := by omega
        have hsum_split : rangeExpSum expFn start (i - start + 1) =
            rangeExpSum expFn start len + expFn (start + len) := by
          rw [hlen_eq]
          rfl
        rw [hpow_ge (start + len) (expFn (start + len)) i (by omega)
          (by rw [hsum_split] at hsum_le; omega)]
        have h3 := (ih (i + expFn (start + len)) (by omega)).2.2 (by omega)
          (by rw [hsum_split] at hsum_le; omega)
        rw [h3]
        have hidx : i + expFn (start + len) + rangeExpSum expFn start len =
            i + rangeExpSum expFn start (i - start + 1) := by
          rw [hsum_split]
          omega
        rw [hidx]
      · rw [hpow_lt (start + len) (expFn (start + len)) i hi_below (by omega)]
        exact (ih i (by omega)).2.1 hstart_le hi_below hsum_le
    · intro hge_top hsum_le
      simp only [syncRangeProd, J_rowComp]
      have hsum_succ : rangeExpSum expFn start (len + 1) =
          rangeExpSum expFn start len + expFn (start + len) := rfl
      rw [hpow_ge (start + len) (expFn (start + len)) i (by omega)
        (by rw [hsum_succ] at hsum_le; omega)]
      have h3 := (ih (i + expFn (start + len)) (by omega)).2.2 (by omega)
        (by rw [hsum_succ] at hsum_le; omega)
      rw [h3]
      have hidx : i + expFn (start + len) + rangeExpSum expFn start len =
          i + rangeExpSum expFn start (len + 1) := by
        rw [hsum_succ]
        omega
      rw [hidx]

private theorem syncLPrefix_eq_rangeProd (s K H j : Nat) :
    syncLPrefix s K H j = syncRangeProd s K (uSeq H) 0 j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [syncLPrefix, syncRangeProd, ih, Nat.zero_add]

private theorem syncL_split (s K H : Nat) {j t : Nat} (hj : j ≤ H + 1) (ht : t ≤ s) :
    J s (syncL s K H) t =
      J s (syncLPrefix s K H j)
        (J s (syncRangeProd s K (uSeq H) j (H + 1 - j)) t) := by
  have hcomp : ∀ len u, u ≤ s →
      J s (syncRangeProd s K (uSeq H) 0 (j + len)) u =
        J s (syncRangeProd s K (uSeq H) 0 j)
          (J s (syncRangeProd s K (uSeq H) j len) u) := by
    intro len
    induction len with
    | zero =>
      intro u hu
      rw [Nat.add_zero]
      simp only [syncRangeProd]
      rw [J_zero_row_of_le hu]
    | succ len ih =>
      intro u _
      rw [Nat.add_succ]
      simp only [syncRangeProd, Nat.zero_add, J_rowComp]
      exact ih _ (J_le s _ _)
  unfold syncL
  rw [syncLPrefix_eq_rangeProd, syncLPrefix_eq_rangeProd]
  have hsum : H + 1 = j + (H + 1 - j) := by omega
  have hlhs : syncRangeProd s K (uSeq H) 0 (H + 1) =
      syncRangeProd s K (uSeq H) 0 (j + (H + 1 - j)) := by rw [← hsum]
  rw [hlhs]
  exact hcomp (H + 1 - j) t ht

/-! ### 5. Helpers for Row Doubling and Height-`(H - 1)` Short Chains -/

private def doubleRows (s L : Nat) (wRow : Nat → Nat) : Nat → Nat → Nat
  | 0, _ => L
  | i + 1, j =>
    if j < 2 ^ i then doubleRows s L wRow i j
    else rowApp s (wRow i) (doubleRows s L wRow i (j - 2 ^ i))

private def doublePts (s rPt : Nat) (vPt wRow : Nat → Nat) : Nat → Nat → Nat
  | 0, 0 => rPt
  | 0, _ + 1 => vPt 0
  | i + 1, j =>
    if j ≤ 2 ^ i then doublePts s rPt vPt wRow i j
    else J s (wRow i) (doublePts s rPt vPt wRow i (j - 2 ^ i))

private theorem fn_to_edgeChain_local {s M : Nat} (start : Column s M)
    (W : Nat → Column s M) (h0 : W 0 = start) :
    ∀ n : Nat, (∀ k, k < n → IsEdge (W k) (W (k + 1))) → EdgeChain start n (W n)
  | 0, _ => h0
  | n + 1, hEdges =>
    ⟨W n, fn_to_edgeChain_local start W h0 n (fun k hk => hEdges k (Nat.lt_succ_of_lt hk)),
      hEdges n (Nat.lt_succ_self n)⟩

/-! ### 6. Full Trial Construction at Fixed Scale `N = 2^(2^m) ≥ max 4 b` (`growth.tex` lines 25–160) -/

/-- Fixed-scale trial construction (`growth.tex` lines 25–160):
    For `ell ≥ 1`, `H ≥ max 6 ell`, and any scale index `m` with `scaleN m ≥ max 4 b`,
    there exists a `Trial s ell H` at `s = q(N * b + 1)` admitting every `x ≤ 2^N`. -/
theorem trial_at_fixed_scale (hLT : LT) {ell H m : Nat}
    (hell_pos : 1 ≤ ell) (hH6 : 6 ≤ H) (hell_le_H : ell ≤ H)
    (hN_ge : max 4 (bVal hLT ell H) ≤ scaleN m) :
    ∃ tr : Trial (workLevel hLT (bVal hLT ell H) (scaleN m)) ell H,
      ∀ x : Nat, x ≤ 2 ^ (scaleN m) → tr.Admits x := by
  let N := scaleN m
  let b := bVal hLT ell H
  let δ := deltaVal H
  let f := fVal ell
  let r := rVal ell H
  let s := workLevel hLT b N
  let K := scaledK s N
  have hN_def : N = scaleN m := rfl
  have hb_def : b = bVal hLT ell H := rfl
  have hδ_def : δ = deltaVal H := rfl
  have hf_def : f = fVal ell := rfl
  have hr_def : r = rVal ell H := rfl
  have hs_def : s = workLevel hLT b N := rfl
  have hf_eq : f = 2 + ell := rfl
  have hr_eq : r = H + f * δ := rfl
  have hN4 : 4 ≤ N := Nat.le_trans (Nat.le_max_left 4 b) hN_ge
  have hbN : b ≤ N := Nat.le_trans (Nat.le_max_right 4 b) hN_ge
  have hb_pos : 1 ≤ b := bVal_pos hLT ell H
  have hδ_pos : 1 ≤ δ := deltaVal_pos H
  have hf_ge3 : 3 ≤ f := by omega
  have hHδ_le_r : H + δ ≤ r := by
    have : 1 * δ ≤ f * δ := Nat.mul_le_mul_right δ (show 1 ≤ f by omega)
    omega
  rcases scaledK_orbit_props hLT hN_ge with
    ⟨_, hcritK, _, hα0, hα1, hα2, hα_top, hα_strictMono, hα_step⟩
  change crit s K = 0 at hcritK
  change alphaSeq s N 0 = 0 at hα0
  change alphaSeq s N 1 = 1 at hα1
  change alphaSeq s N 2 = jStar hLT N at hα2
  change alphaSeq s N (r + δ + 1) = s - 1 at hα_top
  change ∀ i j, i < j → j ≤ r + δ + 1 → alphaSeq s N i < alphaSeq s N j at hα_strictMono
  change ∀ i, i ≤ r + δ → J s K (alphaSeq s N i) = alphaSeq s N (i + 1) at hα_step
  have hs_pos : 1 ≤ s := by dsimp only [s, workLevel]; omega
  have hα_lt_s : ∀ i, i ≤ r + δ + 1 → alphaSeq s N i < s := by
    intro i hi
    rcases Nat.eq_or_lt_of_le hi with rfl | hlt
    · rw [hα_top]; omega
    · have := hα_strictMono i (r + δ + 1) hlt (Nat.le_refl _)
      rw [hα_top] at this
      omega
  have hα_mono : ∀ i j, i ≤ j → j ≤ r + δ + 1 → alphaSeq s N i ≤ alphaSeq s N j := by
    intro i j hij hj
    rcases Nat.eq_or_lt_of_le hij with rfl | hlt
    · exact Nat.le_refl _
    · exact Nat.le_of_lt (hα_strictMono i j hlt hj)
  -- Base column `B = (α_0, ..., α_H)` (`growth.tex` line 60)
  have hH_le_r : H ≤ r := by omega
  let B : Column s H :=
    Column.ofFn s H (alphaSeq s N)
      (fun i j hij hj => hα_strictMono i j hij (by omega))
      (fun i hi => hα_lt_s i (by omega))
  have hB_coord : ∀ i, i ≤ H → B.coord i = alphaSeq s N i :=
    fun i hi => Column.ofFn_coord _ _ _ hi
  have hBase : IsBaseColumn B := by
    refine ⟨hH6, K % 2 ^ s, Nat.mod_lt _ (pow2_pos s), ?_, ?_, ?_⟩
    · simp only [crit, vTrunc_mod_pow2]
      change crit s K < s
      rw [hcritK]
      exact hs_pos
    · rw [hB_coord 0 (Nat.zero_le H), hα0]
      simp only [crit, vTrunc_mod_pow2]
      exact hcritK.symm
    · intro i hiH
      rw [hB_coord (i + 1) hiH, hB_coord i (Nat.le_of_lt hiH), J_mod_left]
      exact (hα_step i (by omega)).symm
  -- Synchronization rows `L = syncL s K H` (`growth.tex` lines 60–83)
  let L := syncL s K H
  have hM_step : ∀ i, i < r + δ + 1 →
      J s K (J s (rowPow s K i) 0) = J s (rowPow s K (i + 1)) 0 :=
    fun i hi => hα_step i (by omega)
  have hM_mono : ∀ i₁ i₂, i₁ < i₂ → i₂ ≤ r + δ + 1 →
      J s (rowPow s K i₁) 0 < J s (rowPow s K i₂) 0 :=
    hα_strictMono
  have hL_range := J_syncRangeProd_on_alpha (M := r + δ + 1) (uSeq H) hcritK hM_step hM_mono
  have huPart_le_δ : ∀ i, i ≤ H → uPartialSum H (i + 1) ≤ δ := by
    intro i hi
    rw [uPartialSum_succ_eq, hδ_def, deltaVal_eq]
    have := Nat.mul_le_mul_left H (pow2_mono hi)
    omega
  have hL_on_B : ∀ i, i ≤ H →
      J s L (alphaSeq s N i) = alphaSeq s N (i + uPartialSum H (i + 1)) := by
    intro i hiH
    have hL_eq : L = syncRangeProd s K (uSeq H) 0 (H + 1) :=
      syncLPrefix_eq_rangeProd s K H (H + 1)
    rw [hL_eq]
    have hsum_eq : rangeExpSum (uSeq H) 0 (i - 0 + 1) = uPartialSum H (i + 1) := by
      rw [Nat.sub_zero, rangeExpSum_uSeq_zero]
    have hsum_bound : i + rangeExpSum (uSeq H) 0 (i - 0 + 1) ≤ r + δ + 1 := by
      rw [hsum_eq]
      have h1 := huPart_le_δ i hiH
      omega
    have hact := (hL_range 0 (H + 1) i (by omega)).2.1 (Nat.zero_le i) (by omega) hsum_bound
    rw [hsum_eq] at hact
    exact hact
  have hL_above_H : ∀ k, H ≤ k → k ≤ r →
      J s L (alphaSeq s N k) = alphaSeq s N (k + δ) := by
    intro k hkH hkr
    have hL_eq : L = syncRangeProd s K (uSeq H) 0 (H + 1) :=
      syncLPrefix_eq_rangeProd s K H (H + 1)
    rw [hL_eq]
    rcases Nat.eq_or_lt_of_le hkH with rfl | hgt
    · have hsum_eq : rangeExpSum (uSeq H) 0 (H - 0 + 1) = δ := by
        rw [Nat.sub_zero, rangeExpSum_uSeq_zero]; rfl
      have hact := (hL_range 0 (H + 1) H (by omega)).2.1 (Nat.zero_le H)
        (show H < 0 + (H + 1) by omega) (by rw [hsum_eq]; omega)
      rw [hsum_eq] at hact
      exact hact
    · have hsum_eq : rangeExpSum (uSeq H) 0 (H + 1) = δ := by
        rw [rangeExpSum_uSeq_zero]; rfl
      have hact := (hL_range 0 (H + 1) k (by omega)).2.2 (by omega)
        (by rw [hsum_eq]; omega)
      rw [hsum_eq] at hact
      exact hact
  -- Orbit index `cIdx m i` of `(C_m)_i` for `0 ≤ m ≤ f`, `0 ≤ i ≤ H`
  let cIdx : Nat → Nat → Nat := fun m i =>
    match m with
    | 0 => i
    | m' + 1 => i + uPartialSum H (i + 1) + m' * δ
  have hcIdx_strictMono : ∀ m i j, m ≤ f → i < j → j ≤ H → cIdx m i < cIdx m j := by
    intro m i j _ hij _
    cases m with
    | zero => exact hij
    | succ m' =>
      dsimp only [cIdx]
      rw [uPartialSum_succ_eq, uPartialSum_succ_eq]
      have hpow : 2 ^ i ≤ 2 ^ j := pow2_mono (Nat.le_of_lt hij)
      have hmul : H * 2 ^ i ≤ H * 2 ^ j := Nat.mul_le_mul_left H hpow
      omega
  have hcIdx_top : ∀ m, m ≤ f → cIdx m H = H + m * δ := by
    intro m _
    cases m with
    | zero => simp [cIdx]
    | succ m' =>
      dsimp only [cIdx]
      have h1 : uPartialSum H (H + 1) = δ := rfl
      rw [h1, Nat.succ_mul]
      omega
  have hcIdx_le_r : ∀ m i, m ≤ f → i ≤ H → cIdx m i ≤ r := by
    intro m i hm hi
    have hle_top : cIdx m i ≤ cIdx m H := by
      rcases Nat.eq_or_lt_of_le hi with rfl | hlt
      · exact Nat.le_refl _
      · exact Nat.le_of_lt (hcIdx_strictMono m i H hm hlt (Nat.le_refl H))
    rw [hcIdx_top m hm] at hle_top
    have hmul : m * δ ≤ f * δ := Nat.mul_le_mul_right δ hm
    omega
  let C : Nat → Column s H := fun m =>
    if hm : m ≤ f then
      Column.ofFn s H (fun i => alphaSeq s N (cIdx m i))
        (fun i j hij hj =>
          hα_strictMono _ _ (hcIdx_strictMono m i j hm hij hj)
            (by have := hcIdx_le_r m j hm hj; omega))
        (fun i hi =>
          hα_lt_s _ (by have := hcIdx_le_r m i hm hi; omega))
    else B
  have hC_coord : ∀ m i, m ≤ f → i ≤ H → (C m).coord i = alphaSeq s N (cIdx m i) := by
    intro m i hm hi
    simp only [C, hm, ↓reduceDIte]
    exact Column.ofFn_coord _ _ _ hi
  have hC0_eq_B : C 0 = B := by
    apply Column.ext
    intro i hi
    rw [hC_coord 0 i (Nat.zero_le f) hi, hB_coord i hi]
  have hC_step_unsat : ∀ m, m < f → J s L ((C m).coord H) < s := by
    intro m hmf
    rw [hC_coord m H (Nat.le_of_lt hmf) (Nat.le_refl H), hcIdx_top m (Nat.le_of_lt hmf)]
    have hkr : H + m * δ ≤ r := by
      have := Nat.mul_le_mul_right δ (Nat.le_of_lt hmf)
      omega
    rw [hL_above_H (H + m * δ) (Nat.le_add_right H _) hkr]
    have hkr1 : H + m * δ + δ ≤ r := by
      have h1 : (m + 1) * δ ≤ f * δ := Nat.mul_le_mul_right δ hmf
      rw [Nat.add_mul, Nat.one_mul] at h1
      omega
    exact hα_lt_s _ (by omega)
  have hC_act_L : ∀ m (hm : m < f), (C m).act L (hC_step_unsat m hm) = C (m + 1) := by
    intro m hmf
    apply Column.ext
    intro i hiH
    rw [(C m).act_coord L _ hiH, hC_coord m i (Nat.le_of_lt hmf) hiH,
      hC_coord (m + 1) i hmf hiH]
    cases m with
    | zero =>
      dsimp only [cIdx]
      simp only [Nat.zero_mul, Nat.add_zero]
      exact hL_on_B i hiH
    | succ m' =>
      have hkH : H ≤ cIdx (m' + 1) i := by
        dsimp only [cIdx]
        rw [uPartialSum_succ_eq]
        have := pow2_pos i
        have := Nat.mul_le_mul_left H this
        omega
      have hkr : cIdx (m' + 1) i ≤ r := hcIdx_le_r (m' + 1) i (Nat.le_of_lt hmf) hiH
      rw [hL_above_H (cIdx (m' + 1) i) hkH hkr]
      dsimp only [cIdx]
      rw [Nat.succ_mul, Nat.add_assoc]
  -- Prove `IsEdge B (C 1)` (`growth.tex` lines 69–79)
  have hEdge_B_C1 : IsEdge B (C 1) := by
    refine ⟨?_, ?_⟩
    · rw [hB_coord H (Nat.le_refl H), hC_coord 1 0 (by omega) (Nat.zero_le H)]
      dsimp only [cIdx]
      rw [uPartialSum_succ_eq H 0]
      simp only [Nat.zero_add, Nat.pow_zero, Nat.mul_one, Nat.zero_mul, Nat.add_zero]
      exact hα_strictMono H (1 + H) (by omega) (by omega)
    · intro j hj1 hjH
      let Lj := syncLPrefix s K H j
      have hFix_Lj : Fix s Lj (B.coord 0) := by
        rw [hB_coord 0 (Nat.zero_le H), hα0]
        intro t ht
        omega
      have hMap_Lj : ∀ i, i < j → J s Lj (B.coord i) = (C 1).coord i := by
        intro i hij
        rw [hB_coord i (by omega), hC_coord 1 i (by omega) (by omega)]
        have hαi_le_s : alphaSeq s N i ≤ s := Nat.le_of_lt (hα_lt_s i (by omega))
        have hsplit := syncL_split s K H (by omega : j ≤ H + 1) hαi_le_s
        have hsuf_fix : J s (syncRangeProd s K (uSeq H) j (H + 1 - j)) (alphaSeq s N i) =
            alphaSeq s N i :=
          (hL_range j (H + 1 - j) i (by omega)).1 hij (by omega)
        rw [hsuf_fix] at hsplit
        change J s L (alphaSeq s N i) = J s Lj (alphaSeq s N i) at hsplit
        rw [← hsplit, hL_on_B i (by omega)]
        dsimp only [cIdx]
        simp only [Nat.zero_mul, Nat.add_zero]
      have hStep_Lj : J s Lj ((C 1).coord (j - 1)) ≤ (C 1).coord j := by
        rw [hC_coord 1 (j - 1) (by omega) (by omega), hC_coord 1 j (by omega) hjH]
        dsimp only [cIdx, Lj]
        simp only [Nat.zero_mul, Nat.add_zero]
        have hmid_idx : (j - 1) + uPartialSum H (j - 1 + 1) = j + uSeq H j := by
          have hsub1 : j - 1 + 1 = j := by omega
          rw [hsub1, uSeq_eq_partialSum_sub_one H hj1]
          have hpos_ps : 1 ≤ uPartialSum H j := by
            have h1 : j = (j - 1) + 1 := by omega
            rw [h1, uPartialSum_succ_eq]
            omega
          omega
        rw [hmid_idx, syncLPrefix_eq_rangeProd]
        have hsum_j : rangeExpSum (uSeq H) 0 j = uPartialSum H j :=
          rangeExpSum_uSeq_zero H j
        have hsum_bound : j + uSeq H j + rangeExpSum (uSeq H) 0 j ≤ r + δ + 1 := by
          rw [hsum_j]
          have hps : uPartialSum H j + uSeq H j = uPartialSum H (j + 1) := rfl
          have hle_δ : uPartialSum H (j + 1) ≤ δ := huPart_le_δ j hjH
          omega
        have hact := (hL_range 0 j (j + uSeq H j) (by omega)).2.2 (by omega) hsum_bound
        change J s (syncRangeProd s K (uSeq H) 0 j) (alphaSeq s N (j + uSeq H j)) = _ at hact
        rw [hact, hsum_j]
        have hidx_eq : j + uSeq H j + uPartialSum H j = j + uPartialSum H (j + 1) := by
          simp only [uPartialSum]
          omega
        rw [hidx_eq]
        exact Nat.le_refl _
      exact ⟨Lj % 2 ^ s, edgeWitnessAt_mod hFix_Lj hMap_Lj hStep_Lj⟩
  have hC_edges : ∀ m, m < f → IsEdge (C m) (C (m + 1)) := by
    intro m hmf
    induction m with
    | zero =>
      rw [hC0_eq_B]
      exact hEdge_B_C1
    | succ m' ihm =>
      have hprev := ihm (by omega)
      have htr := edge_transport L hprev (hC_step_unsat (m' + 1) hmf)
      dsimp only at htr
      rw [hC_act_L m' (by omega), hC_act_L (m' + 1) hmf] at htr
      exact htr
  -- Verify pre-cell witness `Q = syncQ s K H` at `(C_0, C_1)` (`growth.tex` lines 88–97)
  let Qraw := syncQ s K H
  let qExp : Nat → Nat := fun a => if a = 1 then uSeq H 0 - 1 else uSeq H (a - 1)
  have hQ_range := J_syncRangeProd_on_alpha (M := r + δ + 1) qExp hcritK hM_step hM_mono
  have hqExp_sum : ∀ k, 1 ≤ k → rangeExpSum qExp 1 k = uPartialSum H k - 1 := by
    intro k hk1
    induction k with
    | zero => omega
    | succ k' ih =>
      rcases Nat.eq_zero_or_pos k' with rfl | hk'_pos
      · simp only [rangeExpSum, qExp, ↓reduceIte, uPartialSum, Nat.zero_add]
      · simp only [rangeExpSum, ih hk'_pos, qExp]
        have hne : ¬ (1 + k' = 1) := by omega
        simp only [hne, ↓reduceIte, Nat.add_sub_cancel_left, uPartialSum]
        have hpos_ps : 1 ≤ uPartialSum H k' := by
          have hk'_eq : k' = (k' - 1) + 1 := by omega
          rw [hk'_eq, uPartialSum_succ_eq]
          omega
        omega
  have hQ_fix : Fix s Qraw ((C 0).coord 1) := by
    rw [hC0_eq_B, hB_coord 1 (by omega)]
    exact J_syncRangeProd_fix qExp hcritK 1 6
  have hQ_map : ∀ i, i ≤ 5 → J s Qraw ((C 0).coord (i + 1)) = (C 1).coord i := by
    intro i hi5
    rw [hC0_eq_B, hB_coord (i + 1) (by omega), hC_coord 1 i (by omega) (by omega)]
    dsimp only [Qraw, syncQ, cIdx]
    simp only [Nat.zero_mul, Nat.add_zero]
    have hsub : i + 1 - 1 + 1 = i + 1 := by omega
    have hsum_i : (i + 1) + rangeExpSum qExp 1 (i + 1 - 1 + 1) = i + uPartialSum H (i + 1) := by
      rw [hsub, hqExp_sum (i + 1) (by omega)]
      have hpos_ps : 1 ≤ uPartialSum H (i + 1) := by rw [uPartialSum_succ_eq]; omega
      omega
    have hbd : (i + 1) + rangeExpSum qExp 1 (i + 1 - 1 + 1) ≤ r + δ + 1 := by
      rw [hsum_i]
      have h1 := huPart_le_δ i (by omega)
      omega
    have hact := (hQ_range 1 6 (i + 1) (by omega)).2.1 (by omega) (by omega) hbd
    change J s (syncRangeProd s K qExp 1 6) (alphaSeq s N (i + 1)) =
      alphaSeq s N ((i + 1) + rangeExpSum qExp 1 (i + 1 - 1 + 1)) at hact
    rw [hact, hsum_i]
  have hQ_step : J s Qraw ((C 1).coord 5) ≤ (C 1).coord 6 := by
    rw [hC_coord 1 5 (by omega) (by omega), hC_coord 1 6 (by omega) hH6]
    dsimp only [Qraw, syncQ, cIdx]
    simp only [Nat.zero_mul, Nat.add_zero]
    let e := uPartialSum H 6
    have he_def : e = uPartialSum H 6 := rfl
    have he_pos : 2 ≤ e := by
      rw [he_def, uPartialSum_succ_eq]
      omega
    have h5e_ge7 : 1 + 6 ≤ 5 + e := by omega
    have hsum6 : rangeExpSum qExp 1 6 = e - 1 := hqExp_sum 6 (by decide)
    have hu6 : uPartialSum H 7 = e + (e - 1) := by
      change uPartialSum H 6 + uSeq H 6 = e + (e - 1)
      rw [uSeq_eq_partialSum_sub_one H (by decide : 1 ≤ 6), ← he_def]
    have hidx6_le_r : 6 + (e + (e - 1)) ≤ r := by
      have h1 := hcIdx_le_r 1 6 (by omega) hH6
      dsimp only [cIdx] at h1
      simp only [Nat.zero_mul, Nat.add_zero] at h1
      change 6 + uPartialSum H 7 ≤ r at h1
      rw [hu6] at h1
      exact h1
    have hbd : (5 + e) + rangeExpSum qExp 1 6 ≤ r + δ + 1 := by
      rw [hsum6]
      omega
    have hact := (hQ_range 1 6 (5 + e) (by omega)).2.2 h5e_ge7 hbd
    change J s (syncRangeProd s K qExp 1 6) (alphaSeq s N (5 + e)) =
      alphaSeq s N ((5 + e) + rangeExpSum qExp 1 6) at hact
    change J s (syncRangeProd s K qExp 1 6) (alphaSeq s N (5 + e)) ≤
      alphaSeq s N (6 + uPartialSum H 7)
    rw [hact, hsum6, hu6]
    apply hα_mono
    · omega
    · omega
  -- Row Doubling (`growth.tex` lines 100–138): `X = K^r (K ⊳ K^{δ - 1})`
  let W := rowApp s K (rowPow s K (δ - 1))
  let X := rowComp s (rowPow s K r) W
  have hW_fix1 : Fix s W 1 := by
    have h0 : Fix s (rowPow s K (δ - 1)) 0 := fun _ ht => by omega
    have hf1 := fix_rowApp (a := K) h0
    have hK0 : J s K 0 = 1 := by
      have h := hα_step 0 (Nat.zero_le _)
      rw [hα0, hα1] at h
      exact h
    rw [hK0] at hf1
    exact hf1
  have hW0 : J s W 0 = 0 := hW_fix1 0 (Nat.zero_lt_one)
  have hW_K : ∀ z, J s W (J s K z) = J s (rowPow s K δ) z := by
    intro z
    dsimp only [W]
    rw [J_rowApp_apply, ← J_rowPow_succ]
    have hδ_sub : (δ - 1) + 1 = δ := by omega
    rw [hδ_sub]
  have hX0 : J s X 0 = alphaSeq s N r := by
    dsimp only [X]
    rw [J_rowComp, hW0]
    rfl
  have hX1 : J s X 1 = alphaSeq s N (r + δ) := by
    have hK0 : J s K 0 = 1 := by
      have h := hα_step 0 (Nat.zero_le _)
      rw [hα0, hα1] at h
      exact h
    dsimp only [X]
    rw [J_rowComp, ← hK0, hW_K 0, ← J_rowPow_add]
    rfl
  have hX_α2 : J s X (jStar hLT N) = s - 1 := by
    have hK1 : J s K 1 = jStar hLT N := by
      have h := hα_step 1 (by omega)
      rw [hα1, hα2] at h
      exact h
    dsimp only [X]
    rw [J_rowComp, ← hK1, hW_K 1]
    have h1_eq : (1 : Nat) = J s (rowPow s K 1) 0 := hα1.symm
    conv => lhs; rw [h1_eq, ← J_rowPow_add, ← J_rowPow_add]
    have hidx_r : r + (δ + 1) = r + δ + 1 := by omega
    try rw [hidx_r]
    exact hα_top
  let vPt : Nat → Nat := fun i => J s X (jStar hLT i)
  let wRow : Nat → Nat := fun i => rowApp s X (rescaledU s i)
  have hv0 : vPt 0 = alphaSeq s N (r + δ) := by
    dsimp only [vPt]
    rw [jStar_zero, hX1]
  have hvN : vPt N = s - 1 := hX_α2
  have hv_strictMono : ∀ i₁ i₂, i₁ < i₂ → i₂ ≤ N → vPt i₁ < vPt i₂ := by
    intro i₁ i₂ h12 hi₂
    dsimp only [vPt]
    have hj_lt : jStar hLT i₁ < jStar hLT i₂ := jStar_strictMono hLT h12
    have hj_le_N : jStar hLT i₁ ≤ jStar hLT N :=
      Nat.le_of_lt (jStar_strictMono hLT (Nat.lt_of_lt_of_le h12 hi₂))
    have hunsat : J s X (jStar hLT i₁) < s := by
      have hle := J_mono s X hj_le_N
      rw [hX_α2] at hle
      omega
    exact J_strictMono hj_lt hunsat
  have hw_triple : ∀ i, i < N → IsOrbitTriple s (wRow i) (alphaSeq s N r) (vPt i) (vPt (i + 1)) := by
    intro i hiN
    have hi1_le_Nb : i + 1 ≤ N * b := by
      have : N * 1 ≤ N * b := Nat.mul_le_mul_left N hb_pos
      omega
    have hj_lt_s : jStar hLT (i + 1) < s := by
      have hle : jStar hLT (i + 1) ≤ jStar hLT (N * b) := by
        rcases Nat.eq_or_lt_of_le hi1_le_Nb with heq | hlt
        · rw [heq]; exact Nat.le_refl _
        · exact Nat.le_of_lt (jStar_strictMono hLT hlt)
      dsimp only [s, workLevel]
      omega
    have hU := rescaledU_orbitTriple hLT hj_lt_s
    have htr := orbitTriple_transport X hU
    rw [hX0] at htr
    exact htr
  -- Constructive row doubling (`0 ≤ i ≤ N`)
  have h_double : ∀ i, i ≤ N →
      doublePts s (alphaSeq s N r) vPt wRow i 0 = alphaSeq s N r ∧
      doublePts s (alphaSeq s N r) vPt wRow i (2 ^ i) = vPt i ∧
      (∀ a b, a < b → b ≤ 2 ^ i →
        doublePts s (alphaSeq s N r) vPt wRow i a <
          doublePts s (alphaSeq s N r) vPt wRow i b) ∧
      (∀ j, j < 2 ^ i →
        (∀ c, c ≤ H → J s (doubleRows s L wRow i j) (B.coord c) = (C 1).coord c) ∧
        J s (doubleRows s L wRow i j) (doublePts s (alphaSeq s N r) vPt wRow i j) =
          doublePts s (alphaSeq s N r) vPt wRow i (j + 1)) := by
    intro i hiN
    induction i with
    | zero =>
      refine ⟨rfl, rfl, ?_, ?_⟩
      · intro a b hab hb1
        have ha0 : a = 0 := by omega
        have hb_eq1 : b = 1 := by omega
        subst ha0; subst hb_eq1
        change alphaSeq s N r < vPt 0
        rw [hv0]
        exact hα_strictMono r (r + δ) (by omega) (by omega)
      · intro j hj1
        have hj0 : j = 0 := by omega
        subst hj0
        refine ⟨?_, ?_⟩
        · intro c hcH
          change J s L (B.coord c) = (C 1).coord c
          rw [← hC0_eq_B, ← (C 0).act_coord L (hC_step_unsat 0 (by omega)) hcH,
            hC_act_L 0 (by omega)]
        · change J s L (alphaSeq s N r) = vPt 0
          rw [hv0]
          exact hL_above_H r hH_le_r (Nat.le_refl r)
    | succ i ih =>
      rcases ih (by omega) with ⟨hpt0, hptEnd, hptMono, hrows⟩
      rcases hw_triple i (by omega) with ⟨hw_crit, hw_r, hw_vi⟩
      have hw_fix_r : Fix s (wRow i) (alphaSeq s N r) :=
        fix_of_le_crit (by rw [hw_crit]; exact Nat.le_refl _)
      have h_upper_pt : ∀ k, k ≤ 2 ^ i →
          doublePts s (alphaSeq s N r) vPt wRow (i + 1) (2 ^ i + k) =
            J s (wRow i) (doublePts s (alphaSeq s N r) vPt wRow i k) := by
        intro k hk
        rcases Nat.eq_zero_or_pos k with rfl | hk_pos
        · simp only [doublePts, Nat.add_zero, Nat.le_refl, ↓reduceIte]
          rw [hptEnd, hpt0, hw_r]
        · have hnot : ¬ (2 ^ i + k ≤ 2 ^ i) := by omega
          simp only [doublePts, hnot, ↓reduceIte, Nat.add_sub_cancel_left]
      have h_lower_pt : ∀ k, k ≤ 2 ^ i →
          doublePts s (alphaSeq s N r) vPt wRow (i + 1) k =
            doublePts s (alphaSeq s N r) vPt wRow i k := by
        intro k hk
        simp only [doublePts, hk, ↓reduceIte]
      have hpt0_next : doublePts s (alphaSeq s N r) vPt wRow (i + 1) 0 = alphaSeq s N r := by
        rw [h_lower_pt 0 (Nat.zero_le _), hpt0]
      have hptEnd_next :
          doublePts s (alphaSeq s N r) vPt wRow (i + 1) (2 ^ (i + 1)) = vPt (i + 1) := by
        have h2pow : 2 ^ (i + 1) = 2 ^ i + 2 ^ i := by rw [Nat.pow_succ]; omega
        rw [h2pow, h_upper_pt (2 ^ i) (Nat.le_refl _), hptEnd, hw_vi]
      have hvi1_lt_s : vPt (i + 1) < s := by
        rcases Nat.eq_or_lt_of_le (show i + 1 ≤ N by omega) with heq | hlt
        · rw [heq, hvN]; omega
        · exact Nat.lt_trans (hv_strictMono (i + 1) N hlt (Nat.le_refl N))
            (by rw [hvN]; omega)
      have hstep_next : ∀ k, k < 2 ^ (i + 1) →
          doublePts s (alphaSeq s N r) vPt wRow (i + 1) k <
            doublePts s (alphaSeq s N r) vPt wRow (i + 1) (k + 1) := by
        intro k hk
        have h2pow : 2 ^ (i + 1) = 2 ^ i + 2 ^ i := by rw [Nat.pow_succ]; omega
        rcases Nat.lt_or_ge k (2 ^ i) with hk_lo | hk_hi
        · rw [h_lower_pt k (Nat.le_of_lt hk_lo), h_lower_pt (k + 1) hk_lo]
          exact hptMono k (k + 1) (Nat.lt_succ_self k) hk_lo
        · let u := k - 2 ^ i
          have hk_eq : k = 2 ^ i + u := by omega
          have hk1_eq : k + 1 = 2 ^ i + (u + 1) := by omega
          have hu_lt : u < 2 ^ i := by omega
          rw [hk1_eq, hk_eq, h_upper_pt u (Nat.le_of_lt hu_lt), h_upper_pt (u + 1) hu_lt]
          have hlt_u := hptMono u (u + 1) (Nat.lt_succ_self u) hu_lt
          have hle_end := Nat.le_of_lt (hptMono u (2 ^ i) hu_lt (Nat.le_refl _))
          have hunsat_u : J s (wRow i) (doublePts s (alphaSeq s N r) vPt wRow i u) < s := by
            have hle_J := J_mono s (wRow i) hle_end
            rw [hptEnd, hw_vi] at hle_J
            omega
          exact J_strictMono hlt_u hunsat_u
      have hmono_next : ∀ a b, a < b → b ≤ 2 ^ (i + 1) →
          doublePts s (alphaSeq s N r) vPt wRow (i + 1) a <
            doublePts s (alphaSeq s N r) vPt wRow (i + 1) b := by
        intro a b hab hb
        induction b with
        | zero => omega
        | succ b ihb =>
          rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hab) with rfl | hlt
          · exact hstep_next a (by omega)
          · exact Nat.lt_trans (ihb hlt (by omega)) (hstep_next b (by omega))
      refine ⟨hpt0_next, hptEnd_next, hmono_next, ?_⟩
      intro j hj
      have h2pow : 2 ^ (i + 1) = 2 ^ i + 2 ^ i := by rw [Nat.pow_succ]; omega
      rcases Nat.lt_or_ge j (2 ^ i) with hj_lo | hj_hi
      · simp only [doubleRows, hj_lo, ↓reduceIte]
        rw [h_lower_pt j (Nat.le_of_lt hj_lo), h_lower_pt (j + 1) hj_lo]
        exact hrows j hj_lo
      · have hnot_lt : ¬ (j < 2 ^ i) := by omega
        simp only [doubleRows, hnot_lt, ↓reduceIte]
        let u := j - 2 ^ i
        have hj_eq : j = 2 ^ i + u := by omega
        have hj1_eq : j + 1 = 2 ^ i + (u + 1) := by omega
        have hu_lt : u < 2 ^ i := by omega
        rcases hrows u hu_lt with ⟨hu_B, hu_pt⟩
        refine ⟨?_, ?_⟩
        · intro c hcH
          have hBc_lt_r : B.coord c < alphaSeq s N r := by
            rw [hB_coord c hcH]
            exact hα_strictMono c r (by omega) (by omega)
          have hC1c_lt_r : (C 1).coord c < alphaSeq s N r := by
            have hle1 : (C 1).coord c ≤ (C 1).coord H := (C 1).mono hcH (Nat.le_refl H)
            rw [hC_coord 1 H (by omega) (Nat.le_refl H), hcIdx_top 1 (by omega)] at hle1
            have hlt_idx : H + 1 * δ < r := by
              have : 1 * δ < f * δ :=
                (Nat.mul_lt_mul_right hδ_pos).mpr (by omega : 1 < f)
              omega
            exact Nat.lt_of_le_of_lt hle1 (hα_strictMono _ r hlt_idx (by omega))
          have hfix_Bc : J s (wRow i) (B.coord c) = B.coord c := hw_fix_r _ hBc_lt_r
          have hfix_C1c : J s (wRow i) ((C 1).coord c) = (C 1).coord c := hw_fix_r _ hC1c_lt_r
          conv => lhs; arg 3; rw [← hfix_Bc]
          rw [J_rowApp_apply]
          change J s (wRow i) (J s (doubleRows s L wRow i u) (B.coord c)) = (C 1).coord c
          rw [hu_B c hcH, hfix_C1c]
        · have hsub_u : j - 2 ^ i = u := rfl
          rw [hsub_u, hj1_eq, hj_eq, h_upper_pt u (Nat.le_of_lt hu_lt), h_upper_pt (u + 1) hu_lt,
            J_rowApp_apply, hu_pt]
  -- Extract the length-`D = 2^N` list (`growth.tex` eq. (12.2))
  let D := 2 ^ N
  have hD_def : D = 2 ^ N := rfl
  rcases h_double N (Nat.le_refl N) with ⟨ht0, htD_vN, htMono, hArows⟩
  have htD : doublePts s (alphaSeq s N r) vPt wRow N D = s - 1 := by
    change doublePts s (alphaSeq s N r) vPt wRow N (2 ^ N) = s - 1
    rw [htD_vN, hvN]
  -- Edge-prepending loop (`0 ≤ j ≤ D`, `growth.tex` lines 139–160)
  have h_prepend : ∀ j, j ≤ D →
      ∃ (E : Nat → Column s H) (Pj Qj : Nat),
        E 0 = B ∧
        (∀ u, u < j + f → IsEdge (E u) (E (u + 1))) ∧
        (E (j + f)).coord H = doublePts s (alphaSeq s N r) vPt wRow N j ∧
        Pj < 2 ^ s ∧
        Qj < 2 ^ s ∧
        Fix s Pj ((E j).coord 0) ∧
        (∀ m, m < f → ∀ i, i ≤ H → J s Pj ((E (j + m)).coord i) = (E (j + m + 1)).coord i) ∧
        Fix s Qj ((E j).coord 1) ∧
        (∀ i, i ≤ 5 → J s Qj ((E j).coord (i + 1)) = (E (j + 1)).coord i) ∧
        J s Qj ((E (j + 1)).coord 5) ≤ (E (j + 1)).coord 6 := by
    intro j hjD
    induction j with
    | zero =>
      refine ⟨C, L % 2 ^ s, Qraw % 2 ^ s, hC0_eq_B, ?_, ?_,
        Nat.mod_lt _ (pow2_pos s), Nat.mod_lt _ (pow2_pos s), ?_, ?_, ?_, ?_, ?_⟩
      · intro u huf
        rw [Nat.zero_add] at huf
        exact hC_edges u huf
      · rw [Nat.zero_add, hC_coord f H (Nat.le_refl f) (Nat.le_refl H),
          hcIdx_top f (Nat.le_refl f)]
        rw [ht0, hr_eq]
      · rw [hC0_eq_B, hB_coord 0 (Nat.zero_le H), hα0]
        intro t ht
        omega
      · intro m hmf i hiH
        rw [Nat.zero_add, J_mod_left,
          ← (C m).act_coord L (hC_step_unsat m hmf) hiH, hC_act_L m hmf]
      · intro t ht
        rw [J_mod_left]
        exact hQ_fix t ht
      · intro i hi5
        rw [J_mod_left, Nat.zero_add]
        exact hQ_map i hi5
      · rw [J_mod_left, Nat.zero_add]
        exact hQ_step
    | succ j ih =>
      rcases ih (by omega) with
        ⟨E, Pj, Qj, hE0, hEedges, hEtop, _, _, hFixP, hMapP, hFixQ, hMapQ, hStepQ⟩
      rcases hArows j hjD with ⟨hAj_B, hAj_t⟩
      let Aj := doubleRows s L wRow N j
      change ∀ c, c ≤ H → J s Aj (B.coord c) = (C 1).coord c at hAj_B
      change J s Aj (doublePts s (alphaSeq s N r) vPt wRow N j) =
        doublePts s (alphaSeq s N r) vPt wRow N (j + 1) at hAj_t
      have ht_j1_lt_s : doublePts s (alphaSeq s N r) vPt wRow N (j + 1) < s := by
        rcases Nat.eq_or_lt_of_le hjD with heq | hlt
        · rw [heq, htD]; omega
        · exact Nat.lt_trans (htMono (j + 1) D hlt (Nat.le_refl D)) (by rw [htD]; omega)
      have hEu_top_le : ∀ u, u ≤ j + f →
          (E u).coord H ≤ doublePts s (alphaSeq s N r) vPt wRow N j := by
        intro u huj
        have hmono_chain : ∀ a b, a ≤ b → b ≤ j + f → (E a).coord H ≤ (E b).coord H := by
          intro a b hab hbj
          induction b with
          | zero =>
            have ha0 : a = 0 := by omega
            subst ha0
            exact Nat.le_refl _
          | succ b ihb =>
            rcases Nat.eq_or_lt_of_le hab with rfl | hlt
            · exact Nat.le_refl _
            · have h1 := ihb (by omega) (by omega)
              have h2 := (hEedges b (by omega)).1
              have h3 := (E (b + 1)).mono (Nat.zero_le H) (Nat.le_refl H)
              omega
        rw [← hEtop]
        exact hmono_chain u (j + f) huj (Nat.le_refl _)
      have hEu_unsat : ∀ u, u ≤ j + f → J s Aj ((E u).coord H) < s := by
        intro u huj
        have hle := J_mono s Aj (hEu_top_le u huj)
        rw [hAj_t] at hle
        exact Nat.lt_of_le_of_lt hle ht_j1_lt_s
      let E' : Nat → Column s H := fun k =>
        match k with
        | 0 => B
        | u + 1 =>
          if huj : u ≤ j + f then (E u).act Aj (hEu_unsat u huj)
          else B
      have hE'_succ : ∀ u (huj : u ≤ j + f),
          E' (u + 1) = (E u).act Aj (hEu_unsat u huj) := by
        intro u huj
        simp only [E', huj, ↓reduceDIte]
      have hE'1_eq_C1 : E' 1 = C 1 := by
        rw [hE'_succ 0 (Nat.zero_le _)]
        apply Column.ext
        intro i hiH
        rw [(E 0).act_coord Aj _ hiH, hE0]
        exact hAj_B i hiH
      let P' := rowApp s Aj Pj
      let Q' := rowApp s Aj Qj
      refine ⟨E', P', Q', rfl, ?_, ?_,
        rowApp_lt s _ _, rowApp_lt s _ _, ?_, ?_, ?_, ?_, ?_⟩
      · intro u hu
        cases u with
        | zero =>
          change IsEdge B (E' 1)
          rw [hE'1_eq_C1]
          exact hEdge_B_C1
        | succ u' =>
          have hu' : u' < j + f := by omega
          rw [hE'_succ u' (Nat.le_of_lt hu'), hE'_succ (u' + 1) hu']
          exact edge_transport Aj (hEedges u' hu') (hEu_unsat (u' + 1) hu')
      · have heq_idx : j + 1 + f = (j + f) + 1 := by omega
        rw [heq_idx, hE'_succ (j + f) (Nat.le_refl _),
          (E (j + f)).act_coord Aj _ (Nat.le_refl H), hEtop, hAj_t]
      · have heq_j1 : E' (j + 1) = (E j).act Aj (hEu_unsat j (Nat.le_add_right j f)) :=
          hE'_succ j (Nat.le_add_right j f)
        rw [heq_j1, (E j).act_coord Aj _ (Nat.zero_le H)]
        exact fix_rowApp hFixP
      · intro m hmf i hiH
        have hidx2 : j + 1 + m + 1 = (j + m + 1) + 1 := by omega
        have hidx1 : j + 1 + m = (j + m) + 1 := by omega
        rw [hidx2, hidx1,
          hE'_succ (j + m) (by omega), hE'_succ (j + m + 1) (by omega),
          (E (j + m)).act_coord Aj _ hiH,
          (E (j + m + 1)).act_coord Aj _ hiH]
        dsimp only [P']
        rw [J_rowApp_apply, hMapP m hmf i hiH]
      · rw [hE'_succ j (Nat.le_add_right j f), (E j).act_coord Aj _ (by omega)]
        exact fix_rowApp hFixQ
      · intro i hi5
        have hidx2 : j + 1 + 1 = (j + 1) + 1 := rfl
        rw [hidx2, hE'_succ j (Nat.le_add_right j f),
          hE'_succ (j + 1) (by omega),
          (E j).act_coord Aj _ (by omega),
          (E (j + 1)).act_coord Aj _ (by omega)]
        dsimp only [Q']
        rw [J_rowApp_apply, hMapQ i hi5]
      · rw [hE'_succ (j + 1) (by omega),
          (E (j + 1)).act_coord Aj _ (by omega),
          (E (j + 1)).act_coord Aj _ hH6]
        dsimp only [Q']
        rw [J_rowApp_apply]
        exact J_mono s Aj hStepQ
  -- Instantiate at `j = D = 2^N` (`D ≥ 16 ≥ 1`) (`growth.tex` lines 149–160)
  rcases h_prepend D (Nat.le_refl D) with
    ⟨E, PD, QD, hE0, hEedges, _, hPD_lt, hQD_lt, hFixPD, hMapPD, hFixQD, hMapQD, hStepQD⟩
  have hD_pos : 1 ≤ D := pow2_pos N
  have hE_avail : ∀ u, 1 ≤ u → u ≤ D + f → IsAvailable B (E u) := by
    intro u hu1 huf
    induction u with
    | zero => omega
    | succ u' ih =>
      rcases Nat.eq_zero_or_pos u' with rfl | hu'_pos
      · have h01 := hEedges 0 (by omega)
        rw [hE0] at h01
        exact h01
      · exact edge_trans (ih hu'_pos (by omega)) (hEedges u' (by omega))
  let C0' := E D
  let C1' := E (D + 1)
  let C2' := E (D + 2)
  change Fix s PD (C0'.coord 0) at hFixPD
  change Fix s QD (C0'.coord 1) at hFixQD
  have hC0'_avail : IsAvailable B C0' := hE_avail D hD_pos (Nat.le_add_right D f)
  have hBH_lt_C0'0 : B.coord H < C0'.coord 0 := hC0'_avail.1
  have hEdge_C0'_C1' : IsEdge C0' C1' := hEedges D (by omega)
  have hEdge_C1'_C2' : IsEdge C1' C2' := hEedges (D + 1) (by omega)
  let Ac : Column s 5 :=
    Column.ofFn s 5 (fun i => C0'.coord (i + 1))
      (fun i j hij hj => C0'.strictMono (i + 1) (j + 1) (by omega) (by omega))
      (fun i hi => C0'.lt_s (i + 1) (by omega))
  let cCell : PosCell B := {
    p := C0'.coord 0
    A := Ac
    above_base := hBH_lt_C0'0
    p_lt_a := by
      rw [Column.ofFn_coord _ _ _ (Nat.zero_le 5)]
      exact C0'.strictMono 0 1 (Nat.zero_lt_one) (by omega)
  }
  let Ad : Column s 5 :=
    Column.ofFn s 5 (fun i => C1'.coord (i + 1))
      (fun i j hij hj => C1'.strictMono (i + 1) (j + 1) (by omega) (by omega))
      (fun i hi => C1'.lt_s (i + 1) (by omega))
  let dCell : PosCell B := {
    p := C1'.coord 0
    A := Ad
    above_base := by
      have h1 : C0'.coord 0 ≤ C0'.coord H := C0'.mono (Nat.zero_le H) (Nat.le_refl H)
      have h2 : C0'.coord H < C1'.coord 0 := hEdge_C0'_C1'.1
      omega
    p_lt_a := by
      rw [Column.ofFn_coord _ _ _ (Nat.zero_le 5)]
      exact C1'.strictMono 0 1 (Nat.zero_lt_one) (by omega)
  }
  have hPD_act : InActSet B PD := by
    refine ⟨hPD_lt, ?_⟩
    intro t ht
    exact hFixPD t (by omega)
  have hQD_act : InActSet B QD := by
    refine ⟨hQD_lt, ?_⟩
    intro t ht
    have hlt1 : C0'.coord 0 < C0'.coord 1 := C0'.strictMono 0 1 (Nat.zero_lt_one) (by omega)
    exact hFixQD t (by omega)
  have hc_elig_C1' : CellEligible hH6 B cCell C1' := by
    refine ⟨?_, QD, hQD_act, ?_, ?_, hStepQD⟩
    · change Ac.coord 5 < C1'.coord 0
      rw [Column.ofFn_coord _ _ _ (Nat.le_refl 5)]
      exact Nat.lt_of_le_of_lt (C0'.mono hH6 (Nat.le_refl H)) hEdge_C0'_C1'.1
    · change Fix s QD (Ac.coord 0)
      rw [Column.ofFn_coord _ _ _ (Nat.zero_le 5)]
      exact hFixQD
    · intro i hi5
      change J s QD (Ac.coord i) = C1'.coord i
      rw [Column.ofFn_coord _ _ _ hi5]
      exact hMapQD i hi5
  have hc_elig_C2' : CellEligible hH6 B cCell C2' :=
    cellEligible_of_edge hH6 hc_elig_C1' hEdge_C1'_C2'
  have hC1'_unsat : J s PD (C1'.coord H) < s := by
    have hm1 := hMapPD 1 (by omega) H (Nat.le_refl H)
    change J s PD (C1'.coord H) = C2'.coord H at hm1
    rw [hm1]
    exact C2'.lt_s H (Nat.le_refl H)
  have hC1'_act_PD : C1'.act PD hC1'_unsat = C2' := by
    apply Column.ext
    intro i hiH
    rw [C1'.act_coord PD _ hiH]
    exact hMapPD 1 (by omega) i hiH
  have hc_unsat : J s PD (cCell.A.coord 5) < s := by
    change J s PD (Ac.coord 5) < s
    rw [Column.ofFn_coord _ _ _ (Nat.le_refl 5)]
    have hm0 := hMapPD 0 (by omega) 6 hH6
    change J s PD (C0'.coord 6) = C1'.coord 6 at hm0
    rw [hm0]
    exact C1'.lt_s 6 hH6
  have hPc_eq_d : cCell.act PD hc_unsat = dCell := by
    apply PosCell.ext
    · change J s PD (C0'.coord 0) = C1'.coord 0
      exact hMapPD 0 (by omega) 0 (Nat.zero_le H)
    · apply Column.ext
      intro i hi5
      change (Ac.act PD hc_unsat).coord i = Ad.coord i
      rw [Ac.act_coord PD hc_unsat hi5,
        Column.ofFn_coord _ _ _ hi5,
        Column.ofFn_coord _ _ _ hi5]
      exact hMapPD 0 (by omega) (i + 1) (by omega)
  have hd_elig_C2' : CellEligible hH6 B dCell C2' := by
    have htr := cellEligible_transport hH6 hPD_act hc_elig_C1' hC1'_unsat
    dsimp only at htr
    rw [hPc_eq_d, hC1'_act_PD] at htr
    exact htr
  have hc_lt_d : PosCellLt cCell dCell := by
    change Ac.coord 5 < C1'.coord 0
    rw [Column.ofFn_coord _ _ _ (Nat.le_refl 5)]
    exact Nat.lt_of_le_of_lt (C0'.mono hH6 (Nat.le_refl H)) hEdge_C0'_C1'.1
  let Tcol : Nat → Column s H := fun i => E (D + 2 + i)
  have hSync_unsat : ∀ i, i < ell → J s PD ((Tcol i).coord H) < s := by
    intro i hi_ell
    have hm := hMapPD (2 + i) (by omega) H (Nat.le_refl H)
    have hidx2 : D + (2 + i) + 1 = D + 2 + (i + 1) := by omega
    have hidx1 : D + (2 + i) = D + 2 + i := by omega
    rw [hidx2, hidx1] at hm
    change J s PD ((Tcol i).coord H) = (Tcol (i + 1)).coord H at hm
    rw [hm]
    exact (Tcol (i + 1)).lt_s H (Nat.le_refl H)
  have hSync : ∀ i (hi : i < ell), (Tcol i).act PD (hSync_unsat i hi) = Tcol (i + 1) := by
    intro i hi_ell
    apply Column.ext
    intro c hcH
    rw [(Tcol i).act_coord PD _ hcH]
    have hm := hMapPD (2 + i) (by omega) c hcH
    have hidx2 : D + (2 + i) + 1 = D + 2 + (i + 1) := by omega
    have hidx1 : D + (2 + i) = D + 2 + i := by omega
    rw [hidx2, hidx1] at hm
    exact hm
  let tr : Trial s ell H := {
    hell_pos := hell_pos
    hH6 := hH6
    hell_le_H := hell_le_H
    B := B
    hBase := hBase
    T := Tcol
    hAvail := fun i hi => hE_avail (D + 2 + i) (by omega) (by omega)
    hChain := fun i hi => by
      change IsEdge (E (D + 2 + i)) (E (D + 2 + (i + 1)))
      have hidx : D + 2 + (i + 1) = (D + 2 + i) + 1 := by omega
      rw [hidx]
      exact hEedges (D + 2 + i) (by omega)
    P := PD
    hP_act := hPD_act
    c := cCell
    d := dCell
    hc_elig := hc_elig_C2'
    hd_elig := hd_elig_C2'
    hSync_unsat := hSync_unsat
    hSync := hSync
    hFixP := hFixPD
    hc_unsat := hc_unsat
    hPc_eq_d := hPc_eq_d
    hc_lt_d := hc_lt_d
  }
  refine ⟨tr, ?_⟩
  have hH1 : 1 ≤ H := by omega
  let Wtrunc : Nat → Column s (H - 1) := fun k => (E k).trunc hH1
  have hWtrunc_0 : Wtrunc 0 = B.trunc hH1 := by
    dsimp only [Wtrunc]
    rw [hE0]
  have hWtrunc_edges : ∀ k, k < D → IsEdge (Wtrunc k) (Wtrunc (k + 1)) :=
    fun k hkD => edge_trunc hH1 (hEedges k (by omega))
  have hChain_D : EdgeChain (B.trunc hH1) D (Wtrunc D) :=
    fn_to_edgeChain_local (B.trunc hH1) Wtrunc hWtrunc_0 D hWtrunc_edges
  have heVal_D_le : eVal hH1 B D ≤ C0'.coord (H - 1) := by
    have hle := eVal_le_of_chain hH1 B hChain_D
    dsimp only [Wtrunc] at hle
    rw [(E D).trunc_coord hH1 (Nat.le_refl _)] at hle
    exact hle
  have hC0'H1_lt_C2'0 : C0'.coord (H - 1) < C2'.coord 0 := by
    have h1 : C0'.coord (H - 1) < C0'.coord H := C0'.strictMono (H - 1) H (by omega) (Nat.le_refl H)
    have h2 : C0'.coord H < C1'.coord 0 := hEdge_C0'_C1'.1
    have h3 : C1'.coord 0 ≤ C1'.coord H := C1'.mono (Nat.zero_le H) (Nat.le_refl H)
    have h4 : C1'.coord H < C2'.coord 0 := hEdge_C1'_C2'.1
    omega
  have heVal_D_lt : eVal hH1 B D < (tr.T 0).coord 0 := by
    change eVal hH1 B D < C2'.coord 0
    omega
  intro x hxD
  exact eVal_initial_segment hH1 B hxD (Nat.le_of_lt (C2'.lt_s 0 (Nat.zero_le H))) heVal_D_lt

/-! ### 7. Choosing the Scale and `Proposition 12.1` (`growth.tex` lines 162–176) -/

/-- Sharp scale inequality `2 * N^3 ≤ 2^N` for `N ≥ 16` (`growth.tex` lines 167–169). -/
theorem two_mul_cube_le_two_pow : ∀ n : Nat, 16 ≤ n → 2 * n * n * n ≤ 2 ^ n
  | 0, h => by omega
  | n + 1, h => by
    rcases Nat.eq_or_lt_of_le h with heq | hgt
    · have hn15 : n = 15 := by omega
      subst hn15
      decide
    · have ih := two_mul_cube_le_two_pow n (by omega)
      have h3n1 : 3 * n + 1 ≤ n * n := by
        have : 4 * n ≤ n * n := Nat.mul_le_mul_right n (by omega : 4 ≤ n)
        omega
      have h3n2 : 3 * (n * n) + (3 * n + 1) ≤ (n * n) * n := by
        have h4 : (n * n) * 4 ≤ (n * n) * n := Nat.mul_le_mul_left (n * n) (by omega : 4 ≤ n)
        omega
      have hcube_expand : (n + 1) * (n + 1) * (n + 1) =
          (n * n) * n + (3 * (n * n) + (3 * n + 1)) := by
        have hsq : (n + 1) * (n + 1) = n * n + 2 * n + 1 := by
          rw [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
          omega
        rw [hsq, Nat.add_mul, Nat.add_mul, Nat.mul_add, Nat.mul_add,
          Nat.one_mul, Nat.mul_one, Nat.mul_one]
        have h2nn : 2 * n * n = 2 * (n * n) := Nat.mul_assoc 2 n n
        omega
      have h2n3_eq : 2 * n * n * n = (n * n) * n + (n * n) * n := by
        have h1 : 2 * n * n * n = 2 * ((n * n) * n) := by simp only [Nat.mul_assoc]
        omega
      have hcube_le : (n + 1) * (n + 1) * (n + 1) ≤ 2 * n * n * n := by
        rw [hcube_expand, h2n3_eq]
        omega
      rw [Nat.pow_succ]
      have h2_lhs : 2 * (n + 1) * (n + 1) * (n + 1) = 2 * ((n + 1) * (n + 1) * (n + 1)) := by
        simp only [Nat.mul_assoc]
      rw [h2_lhs]
      omega

private theorem lt_scaleN : ∀ m : Nat, m < scaleN m
  | 0 => by decide
  | m + 1 => by
    have ih := lt_scaleN m
    rw [scaleN_succ]
    have hge2 : 2 ≤ scaleN m := scaleN_ge_two m
    have hmul : scaleN m * 2 ≤ scaleN m * scaleN m := Nat.mul_le_mul_left _ hge2
    omega

/-- Explicit threshold `k_0 = b * N_0 + 2` from `growth.tex` lines 163–164, where `N_0` is the
    first allowed scale `2^(2^m)` at least `max 16 b` (computed constructively via `findBelow`). -/
def prop12Threshold (hLT : LT) (ell H : Nat) : Nat :=
  let b := bVal hLT ell H
  let m₀ := findBelow (max 16 b + 1) (fun m => max 16 b ≤ scaleN m)
  b * scaleN m₀ + 2

theorem prop12Threshold_pos (hLT : LT) (ell H : Nat) :
    1 ≤ prop12Threshold hLT ell H := by
  simp only [prop12Threshold]
  omega

/-- `Proposition 12.1` (`proposition_12_1_small`, `growth.tex` lines 10–14):
    Under `LT`, given `ell ≥ 1` and `H ≥ max 6 ell`, there exists `k₀ ≥ 1` (`prop12Threshold`)
    such that for every `k ≥ k₀`, there is a level `s ≤ q(k) - 1` and a `Trial s ell H`
    admitting every `x ≤ k`. -/
theorem proposition_12_1_small (hLT : LT) {ell H : Nat}
    (hell_pos : 1 ≤ ell) (hH : max 6 ell ≤ H) :
    ∃ k₀ : Nat, 1 ≤ k₀ ∧
      ∀ k : Nat, k₀ ≤ k →
        ∃ (s : Nat) (tr : Trial s ell H),
          s ≤ qThresh hLT k - 1 ∧
          ∀ x : Nat, x ≤ k → tr.Admits x := by
  have hH6 : 6 ≤ H := Nat.le_trans (Nat.le_max_left 6 ell) hH
  have hell_le_H : ell ≤ H := Nat.le_trans (Nat.le_max_right 6 ell) hH
  let b := bVal hLT ell H
  have hb_pos : 1 ≤ b := bVal_pos hLT ell H
  let B0 := max 16 b + 1
  let m₀ := findBelow B0 (fun m => max 16 b ≤ scaleN m)
  have hm₀_le_top : m₀ ≤ max 16 b :=
    findBelow_lt_of_exists (Nat.lt_succ_self (max 16 b))
      (Nat.le_of_lt (lt_scaleN (max 16 b)))
  have hm₀_lt_B0 : m₀ < B0 := Nat.lt_succ_of_le hm₀_le_top
  have hm₀_spec : max 16 b ≤ scaleN m₀ := findBelow_spec hm₀_lt_B0
  let k₀ := b * scaleN m₀ + 2
  have hk₀_def : k₀ = b * scaleN m₀ + 2 := rfl
  refine ⟨k₀, by omega, ?_⟩
  intro k hk
  -- Constructively find the least `m₁ > m₀` with `k - 2 < b * scaleN m₁` via `findBelow`
  let B1 := m₀ + k + 2
  let m₁ := findBelow B1 (fun m' => m₀ < m' ∧ k - 2 < b * scaleN m')
  have hm₁_witness : m₀ < m₀ + k + 1 ∧ k - 2 < b * scaleN (m₀ + k + 1) := by
    refine ⟨by omega, ?_⟩
    have hlt1 : m₀ + k + 1 < scaleN (m₀ + k + 1) := lt_scaleN _
    have hle_b : 1 * scaleN (m₀ + k + 1) ≤ b * scaleN (m₀ + k + 1) :=
      Nat.mul_le_mul_right _ hb_pos
    omega
  have hm₁_le : m₁ ≤ m₀ + k + 1 :=
    findBelow_lt_of_exists (Nat.lt_succ_self (m₀ + k + 1)) hm₁_witness
  have hm₁_lt_B1 : m₁ < B1 := Nat.lt_succ_of_le hm₁_le
  rcases findBelow_spec hm₁_lt_B1 with ⟨hm₀_lt_m₁, hk_lt_next⟩
  change m₀ < m₁ at hm₀_lt_m₁
  change k - 2 < b * scaleN m₁ at hk_lt_next
  let m := m₁ - 1
  have hm₁_eq : m₁ = m + 1 := by omega
  have hm₀_le_m : m₀ ≤ m := by omega
  let N := scaleN m
  have hN_def : N = scaleN m := rfl
  have hN_ge_N₀ : scaleN m₀ ≤ N := by
    dsimp only [N, scaleN]
    exact pow2_mono (pow2_mono hm₀_le_m)
  have hN_ge_max16 : max 16 b ≤ N := Nat.le_trans hm₀_spec hN_ge_N₀
  have hN16 : 16 ≤ N := Nat.le_trans (Nat.le_max_left 16 b) hN_ge_max16
  have hbN : b ≤ N := Nat.le_trans (Nat.le_max_right 16 b) hN_ge_max16
  have hN_ge_max4 : max 4 b ≤ N :=
    Nat.max_le.mpr ⟨by omega, hbN⟩
  have hbN_le_km2 : b * N ≤ k - 2 := by
    rcases Nat.eq_or_lt_of_le hm₀_le_m with h_eq | h_gt
    · rw [hN_def, ← h_eq]
      omega
    · rcases Nat.lt_or_ge (k - 2) (b * N) with hbad | hok
      · exfalso
        exact findBelow_min (show m < m₁ by omega) ⟨h_gt, hbad⟩
      · exact hok
  have hk_lt_bNN : k - 2 < b * (N * N) := by
    rw [hm₁_eq, scaleN_succ] at hk_lt_next
    exact hk_lt_next
  -- Bound `k ≤ 2^N` (`growth.tex` lines 167–169)
  have hk_le_2N : k ≤ 2 ^ N := by
    have hk_le_bNN2 : k ≤ b * (N * N) + 2 := by omega
    have hbNN_le : b * (N * N) ≤ N * (N * N) := Nat.mul_le_mul_right (N * N) hbN
    have hN3_ge2 : 2 ≤ N * (N * N) := by
      have h1 : 16 * 16 ≤ N * N := Nat.mul_le_mul hN16 hN16
      have h2 : 16 * (16 * 16) ≤ N * (N * N) := Nat.mul_le_mul hN16 h1
      omega
    have h2N3 : 2 * N * N * N = N * (N * N) + N * (N * N) := by
      have : 2 * N * N * N = 2 * (N * (N * N)) := by simp only [Nat.mul_assoc]
      omega
    have hcube_pow : 2 * N * N * N ≤ 2 ^ N := two_mul_cube_le_two_pow N hN16
    omega
  -- Bound `s = workLevel hLT b N = q(N * b + 1) ≤ q(k) - 1` (`growth.tex` lines 170–173)
  let s := workLevel hLT b N
  have hs_le_qk : s ≤ qThresh hLT k - 1 := by
    dsimp only [s]
    rw [workLevel_eq_qThresh]
    have hk_ge2 : 2 ≤ k := by omega
    have hNb1_lt_k : N * b + 1 < k := by
      rw [Nat.mul_comm N b]
      omega
    have hq_lt : qThresh hLT (N * b + 1) < qThresh hLT k :=
      qThresh_strictMono hLT hNb1_lt_k
    omega
  rcases trial_at_fixed_scale hLT hell_pos hH6 hell_le_H hN_ge_max4 with ⟨tr, htr_admits⟩
  refine ⟨s, tr, hs_le_qk, ?_⟩
  intro x hxk
  exact htr_admits x (Nat.le_trans hxk hk_le_2N)

end LaverScalingEngine
