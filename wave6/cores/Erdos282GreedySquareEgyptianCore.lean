/-!
# Erdos Problem 282 (Squares Variant): Zero-Mathlib Exact Arithmetic & Falsification Core

Standalone `Init`-only Lean 4 formalization supporting the outside audit of
`Erdos282.erdos_282.variants.sq` (`FormalConjectures/ErdosProblems/282.lean` at
commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`).

Main kernel-verified results (zero Mathlib imports, zero `sorry`, zero `native_decide`, zero custom axioms):
1. Exact cross-multiplied rational order and arithmetic (`PosRat`), proving `0` in `{n | IsSquare n}`
   is strictly excluded for `x > 0` under `1 / x <= n` (whereas `1 / n <= x` under `1 / 0 = 0` traps at `0`).
2. Soundness, minimality, and sharp `x < 1 / 9` (`m >= 4`) memoryless collision-freedom of the ceiling
   square-root operator `ceilSqrtRatio`: for all `0 < p` with `9 * p < q`, `m = ceilSqrtRatio p q >= 4`,
   the step remainder `(p * m^2 - q) / (q * m^2)` satisfies `0 <= r' < 1 / m^2 < 1 / 9`, and the next
   chosen root satisfies `m' >= m + 1` automatically without history tracking, while unreduced numerators
   obey `p * m^2 - q < p * (2 * m - 1)`.
3. Exact list-history greedy state machine (`greedyUsedRem`) mirroring `Erdos282.greedyUnitFractionRem`,
   proving the Master Prefix-Erasure Theorem, the exact step-0 interval-folding shift from
   `[1, 2)` onto `[0, 1)` (together with breakdown at `x = 2`), and an `O(1)`-jump certified trace
   verifier (`certifyGreedyTrace_sound`) proving exact multi-step termination up to `121212^2`.
4. Exact telescoping Euler-Basel upper and lower bounds over `Nat`, establishing both the unique `m = 2`
   gap (`sum_{k=2}^N 1/k^2 < 1 - 1/N < 1` for all `N >= 2`) and the universal absence of interior greedy
   tail-exhaustion traps for all `m >= 3`: `1 / (m - 1)^2 < 1 / m - 1 / (2 * m^2 + 1) < sum_{k=m}^{2*m^2} 1/k^2`.
5. Complete refutation of the naive `k`-th power `[0, zeta(k) - 1)` generalization decoy for cubes `{n^3}`
   at `x = 1 / 10` (`sum_{k=3}^N 1/k^3 < 1/12 < 1/10 < 1/8 < 1/8 + 1/27`), alongside exact finite greedy
   termination certificates, Yi Yu two-term unit-fraction greedy prefix witnesses, and Graham (1964)
   non-greedy smooth square decompositions of `1/2` and `1/3`.
-/

namespace Erdos282GreedySquareEgyptianCore

/-! ## Section 1: Exact Cross-Multiplied Non-Negative Rational Arithmetic -/

structure PosRat where
  num : Nat
  den : Nat
deriving DecidableEq

def ratLt (a b : PosRat) : Prop :=
  a.num * b.den < b.num * a.den

def ratLe (a b : PosRat) : Prop :=
  a.num * b.den ≤ b.num * a.den

def ratEq (a b : PosRat) : Prop :=
  a.num * b.den = b.num * a.den

instance (a b : PosRat) : Decidable (ratLt a b) :=
  inferInstanceAs (Decidable (a.num * b.den < b.num * a.den))

instance (a b : PosRat) : Decidable (ratLe a b) :=
  inferInstanceAs (Decidable (a.num * b.den ≤ b.num * a.den))

instance (a b : PosRat) : Decidable (ratEq a b) :=
  inferInstanceAs (Decidable (a.num * b.den = b.num * a.den))

def ratAdd (a b : PosRat) : PosRat :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den⟩

def unitSq (k : Nat) : PosRat :=
  ⟨1, k * k⟩

def unitCube (k : Nat) : PosRat :=
  ⟨1, k * k * k⟩

theorem ratAdd_den_pos {a b : PosRat} (ha : 0 < a.den) (hb : 0 < b.den) :
    0 < (ratAdd a b).den :=
  Nat.mul_pos ha hb

theorem unitSq_den_pos {k : Nat} (hk : 0 < k) : 0 < (unitSq k).den :=
  Nat.mul_pos hk hk

theorem unitCube_den_pos {k : Nat} (hk : 0 < k) : 0 < (unitCube k).den :=
  Nat.mul_pos (Nat.mul_pos hk hk) hk

theorem ratEq_refl (a : PosRat) : ratEq a a := rfl

theorem ratEq_symm {a b : PosRat} (h : ratEq a b) : ratEq b a :=
  Eq.symm h

theorem ratLe_refl (a : PosRat) : ratLe a a :=
  Nat.le_refl _

theorem ratLe_of_lt {a b : PosRat} (h : ratLt a b) : ratLe a b :=
  Nat.le_of_lt h

theorem ratLt_irrefl (a : PosRat) : ¬ ratLt a a :=
  Nat.lt_irrefl _

theorem ratEq_trans {a b c : PosRat} (hb : 0 < b.den)
    (hab : ratEq a b) (hbc : ratEq b c) : ratEq a c := by
  unfold ratEq at *
  have h1 : a.num * b.den * c.den = b.num * a.den * c.den := by rw [hab]
  have h2 : b.num * a.den * c.den = b.num * c.den * a.den := by
    rw [Nat.mul_assoc, Nat.mul_comm a.den c.den, ← Nat.mul_assoc]
  have h3 : b.num * c.den * a.den = c.num * b.den * a.den := by rw [hbc]
  have h4 : a.num * c.den * b.den = c.num * a.den * b.den := by
    have lhs_eq : a.num * c.den * b.den = a.num * b.den * c.den := by
      rw [Nat.mul_assoc, Nat.mul_comm c.den b.den, ← Nat.mul_assoc]
    have rhs_eq : c.num * b.den * a.den = c.num * a.den * b.den := by
      rw [Nat.mul_assoc, Nat.mul_comm b.den a.den, ← Nat.mul_assoc]
    rw [lhs_eq, h1, h2, h3, rhs_eq]
  exact Nat.eq_of_mul_eq_mul_right hb h4

theorem ratLt_trans {a b c : PosRat} (hc : 0 < c.den)
    (hab : ratLt a b) (hbc : ratLt b c) : ratLt a c := by
  unfold ratLt at *
  have h1s : a.num * b.den * c.den < b.num * a.den * c.den :=
    Nat.mul_lt_mul_of_pos_right hab hc
  have h2 : b.num * a.den * c.den = b.num * c.den * a.den := by
    rw [Nat.mul_assoc, Nat.mul_comm a.den c.den, ← Nat.mul_assoc]
  have h3 : b.num * c.den * a.den ≤ c.num * b.den * a.den :=
    Nat.mul_le_mul_right a.den (Nat.le_of_lt hbc)
  have hcomb : a.num * c.den * b.den < c.num * a.den * b.den := by
    have lhs_eq : a.num * c.den * b.den = a.num * b.den * c.den := by
      rw [Nat.mul_assoc, Nat.mul_comm c.den b.den, ← Nat.mul_assoc]
    have rhs_eq : c.num * b.den * a.den = c.num * a.den * b.den := by
      rw [Nat.mul_assoc, Nat.mul_comm b.den a.den, ← Nat.mul_assoc]
    rw [lhs_eq, ← rhs_eq]
    rw [h2] at h1s
    exact Nat.lt_of_lt_of_le h1s h3
  exact Nat.lt_of_mul_lt_mul_right hcomb

theorem ratLt_of_le_of_lt {a b c : PosRat} (ha : 0 < a.den)
    (hab : ratLe a b) (hbc : ratLt b c) : ratLt a c := by
  unfold ratLe ratLt at *
  have h1 : a.num * b.den * c.den ≤ b.num * a.den * c.den :=
    Nat.mul_le_mul_right c.den hab
  have h2 : b.num * a.den * c.den = b.num * c.den * a.den := by
    rw [Nat.mul_assoc, Nat.mul_comm a.den c.den, ← Nat.mul_assoc]
  have h3 : b.num * c.den * a.den < c.num * b.den * a.den :=
    Nat.mul_lt_mul_of_pos_right hbc ha
  have hcomb : a.num * c.den * b.den < c.num * a.den * b.den := by
    have lhs_eq : a.num * c.den * b.den = a.num * b.den * c.den := by
      rw [Nat.mul_assoc, Nat.mul_comm c.den b.den, ← Nat.mul_assoc]
    have rhs_eq : c.num * b.den * a.den = c.num * a.den * b.den := by
      rw [Nat.mul_assoc, Nat.mul_comm b.den a.den, ← Nat.mul_assoc]
    rw [lhs_eq, ← rhs_eq]
    rw [h2] at h1
    exact Nat.lt_of_le_of_lt h1 h3
  exact Nat.lt_of_mul_lt_mul_right hcomb

theorem ratLt_of_lt_of_le {a b c : PosRat} (hc : 0 < c.den)
    (hab : ratLt a b) (hbc : ratLe b c) : ratLt a c := by
  unfold ratLe ratLt at *
  have h1 : a.num * b.den * c.den < b.num * a.den * c.den :=
    Nat.mul_lt_mul_of_pos_right hab hc
  have h2 : b.num * a.den * c.den = b.num * c.den * a.den := by
    rw [Nat.mul_assoc, Nat.mul_comm a.den c.den, ← Nat.mul_assoc]
  have h3 : b.num * c.den * a.den ≤ c.num * b.den * a.den :=
    Nat.mul_le_mul_right a.den hbc
  have hcomb : a.num * c.den * b.den < c.num * a.den * b.den := by
    have lhs_eq : a.num * c.den * b.den = a.num * b.den * c.den := by
      rw [Nat.mul_assoc, Nat.mul_comm c.den b.den, ← Nat.mul_assoc]
    have rhs_eq : c.num * b.den * a.den = c.num * a.den * b.den := by
      rw [Nat.mul_assoc, Nat.mul_comm b.den a.den, ← Nat.mul_assoc]
    rw [lhs_eq, ← rhs_eq]
    rw [h2] at h1
    exact Nat.lt_of_lt_of_le h1 h3
  exact Nat.lt_of_mul_lt_mul_right hcomb

theorem ratLt_of_lt_of_eq {a b c : PosRat} (hc : 0 < c.den)
    (hab : ratLt a b) (hbc : ratEq b c) : ratLt a c :=
  ratLt_of_lt_of_le hc hab (Nat.le_of_eq hbc)

theorem ratLt_of_eq_of_lt {a b c : PosRat} (ha : 0 < a.den)
    (hab : ratEq a b) (hbc : ratLt b c) : ratLt a c :=
  ratLt_of_le_of_lt ha (Nat.le_of_eq hab) hbc

theorem ratAdd_lt_add {a b c d : PosRat}
    (ha : 0 < a.den) (hb : 0 < b.den) (hc : 0 < c.den) (hd : 0 < d.den)
    (hac : ratLt a c) (hbd : ratLt b d) :
    ratLt (ratAdd a b) (ratAdd c d) := by
  unfold ratLt ratAdd at *
  dsimp only
  rw [Nat.add_mul, Nat.add_mul]
  have h1 : a.num * b.den * (c.den * d.den) < c.num * d.den * (a.den * b.den) := by
    have e1 : a.num * b.den * (c.den * d.den) = (a.num * c.den) * (b.den * d.den) := by
      simp only [Nat.mul_comm, Nat.mul_left_comm]
    have e2 : c.num * d.den * (a.den * b.den) = (c.num * a.den) * (b.den * d.den) := by
      simp only [Nat.mul_comm, Nat.mul_left_comm]
    rw [e1, e2]
    exact Nat.mul_lt_mul_of_pos_right hac (Nat.mul_pos hb hd)
  have h2 : b.num * a.den * (c.den * d.den) < d.num * c.den * (a.den * b.den) := by
    have e1 : b.num * a.den * (c.den * d.den) = (b.num * d.den) * (a.den * c.den) := by
      simp only [Nat.mul_comm, Nat.mul_left_comm]
    have e2 : d.num * c.den * (a.den * b.den) = (d.num * b.den) * (a.den * c.den) := by
      simp only [Nat.mul_comm, Nat.mul_left_comm]
    rw [e1, e2]
    exact Nat.mul_lt_mul_of_pos_right hbd (Nat.mul_pos ha hc)
  exact Nat.add_lt_add h1 h2

theorem unitSq_strict_anti {j k : Nat} (hj : 0 < j) (hjk : j < k) :
    ratLt (unitSq k) (unitSq j) := by
  unfold ratLt unitSq
  dsimp only
  rw [Nat.one_mul, Nat.one_mul]
  have h1 : j * j < j * k := Nat.mul_lt_mul_of_pos_left hjk hj
  have h2 : j * k < k * k := Nat.mul_lt_mul_of_pos_right hjk (Nat.lt_trans hj hjk)
  exact Nat.lt_trans h1 h2

theorem unitCube_strict_anti {j k : Nat} (hj : 0 < j) (hjk : j < k) :
    ratLt (unitCube k) (unitCube j) := by
  unfold ratLt unitCube
  dsimp only
  rw [Nat.one_mul, Nat.one_mul]
  have hk : 0 < k := Nat.lt_trans hj hjk
  have hsq : j * j < k * k :=
    Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hjk hj) (Nat.mul_lt_mul_of_pos_right hjk hk)
  have h1 : j * j * j < k * k * j := Nat.mul_lt_mul_of_pos_right hsq hj
  have h2 : k * k * j < k * k * k := Nat.mul_lt_mul_of_pos_left hjk (Nat.mul_pos hk hk)
  exact Nat.lt_trans h1 h2

/-! ## Section 2: Ceiling Square-Root Operator & Memoryless Small-Tail Dynamics -/

def ceilSqrtAux (p q fuel m : Nat) : Nat :=
  match fuel with
  | 0 => m
  | fuel' + 1 =>
      if q ≤ p * m * m then m else ceilSqrtAux p q fuel' (m + 1)

def ceilSqrtRatio (p q : Nat) : Nat :=
  if p == 0 || q == 0 then 0 else ceilSqrtAux p q q 1

theorem zero_sq_ineligible_under_inv_bound {p q : Nat} (_hp : 0 < p) (hq : 0 < q) :
    ¬ (q ≤ p * 0 * 0) := by
  simp only [Nat.mul_zero]
  omega

theorem corrupted_zero_div_orientation_accepts_zero (p q : Nat) :
    0 * q ≤ p * 1 := by
  simp only [Nat.zero_mul]
  exact Nat.zero_le _

private theorem ceilSqrtAux_ge_start (p q fuel m : Nat) :
    m ≤ ceilSqrtAux p q fuel m := by
  induction fuel generalizing m with
  | zero => exact Nat.le_refl m
  | succ fuel' ih =>
      unfold ceilSqrtAux
      split
      · exact Nat.le_refl m
      · exact Nat.le_trans (Nat.le_succ m) (ih (m + 1))

private theorem ceilSqrtAux_spec (p q fuel m : Nat)
    (hreach : q ≤ p * (m + fuel) * (m + fuel)) :
    q ≤ p * (ceilSqrtAux p q fuel m) * (ceilSqrtAux p q fuel m) := by
  induction fuel generalizing m with
  | zero =>
      unfold ceilSqrtAux
      simpa only [Nat.add_zero] using hreach
  | succ fuel' ih =>
      unfold ceilSqrtAux
      split
      · assumption
      · apply ih (m + 1)
        have heq : m + 1 + fuel' = m + (fuel' + 1) := by omega
        rw [heq]
        exact hreach

private theorem ceilSqrtAux_min (p q fuel m k : Nat)
    (hbefore : ∀ j, j < m → p * j * j < q)
    (hk : k < ceilSqrtAux p q fuel m) :
    p * k * k < q := by
  induction fuel generalizing m with
  | zero =>
      unfold ceilSqrtAux at hk
      exact hbefore k hk
  | succ fuel' ih =>
      unfold ceilSqrtAux at hk
      split at hk
      · exact hbefore k hk
      · rename_i hnot
        apply ih (m + 1) _ hk
        intro j hj
        by_cases hjm : j < m
        · exact hbefore j hjm
        · have hjeq : j = m := by omega
          subst hjeq
          omega

theorem ceilSqrtRatio_pos {p q : Nat} (hp : 0 < p) (hq : 0 < q) :
    1 ≤ ceilSqrtRatio p q := by
  unfold ceilSqrtRatio
  have hcond : (p == 0 || q == 0) = false := by
    cases p <;> cases q <;> first | omega | rfl
  rw [hcond]
  exact ceilSqrtAux_ge_start p q q 1

theorem ceilSqrtRatio_spec {p q : Nat} (hp : 0 < p) (hq : 0 < q) :
    q ≤ p * (ceilSqrtRatio p q) * (ceilSqrtRatio p q) := by
  unfold ceilSqrtRatio
  have hcond : (p == 0 || q == 0) = false := by
    cases p <;> cases q <;> first | omega | rfl
  rw [hcond]
  apply ceilSqrtAux_spec
  have h1 : q ≤ 1 * (1 + q) := by omega
  have h2 : 1 * (1 + q) ≤ p * (1 + q) := Nat.mul_le_mul_right (1 + q) hp
  have h3 : p * (1 + q) ≤ p * (1 + q) * (1 + q) :=
    Nat.le_mul_of_pos_right _ (by omega)
  exact Nat.le_trans h1 (Nat.le_trans h2 h3)

theorem ceilSqrtRatio_min {p q m : Nat} (hp : 0 < p) (hq : 0 < q)
    (hm : m < ceilSqrtRatio p q) :
    p * m * m < q := by
  unfold ceilSqrtRatio at hm
  have hcond : (p == 0 || q == 0) = false := by
    cases p <;> cases q <;> first | omega | rfl
  rw [hcond] at hm
  apply ceilSqrtAux_min p q q 1 m _ hm
  intro j hj
  have hj0 : j = 0 := by omega
  subst hj0
  simp only [Nat.mul_zero]
  exact hq

theorem ceilSqrtRatio_eq_one_of_ge {p q : Nat} (hq : 0 < q) (hge : q ≤ p) :
    ceilSqrtRatio p q = 1 := by
  have hp : 0 < p := Nat.lt_of_lt_of_le hq hge
  have hlo : 1 ≤ ceilSqrtRatio p q := ceilSqrtRatio_pos hp hq
  by_cases hgt : 1 < ceilSqrtRatio p q
  · have hbad : p * 1 * 1 < q := ceilSqrtRatio_min hp hq hgt
    omega
  · omega

theorem ceilSqrtRatio_ge_two_of_lt {p q : Nat} (hp : 0 < p) (hlt : p < q) :
    2 ≤ ceilSqrtRatio p q := by
  have hq : 0 < q := Nat.lt_trans hp hlt
  have hspec : q ≤ p * (ceilSqrtRatio p q) * (ceilSqrtRatio p q) := ceilSqrtRatio_spec hp hq
  have hpos := ceilSqrtRatio_pos hp hq
  by_cases h1 : ceilSqrtRatio p q = 1
  · have hval : p * (ceilSqrtRatio p q) * (ceilSqrtRatio p q) = p := by rw [h1]; omega
    omega
  · omega

theorem ceilSqrtRatio_ge_three_of_lt_quarter {p q : Nat} (hp : 0 < p) (hlt : 4 * p < q) :
    3 ≤ ceilSqrtRatio p q := by
  have hq : 0 < q := by omega
  have hspec : q ≤ p * (ceilSqrtRatio p q) * (ceilSqrtRatio p q) := ceilSqrtRatio_spec hp hq
  have hge2 := ceilSqrtRatio_ge_two_of_lt (p := p) (q := q) hp (by omega)
  by_cases h2 : ceilSqrtRatio p q = 2
  · have hval : p * (ceilSqrtRatio p q) * (ceilSqrtRatio p q) = 4 * p := by rw [h2]; omega
    rw [hval] at hspec
    omega
  · omega

theorem ceilSqrtRatio_ge_four_of_lt_ninth {p q : Nat} (hp : 0 < p) (hlt : 9 * p < q) :
    4 ≤ ceilSqrtRatio p q := by
  have hq : 0 < q := by omega
  have hspec : q ≤ p * (ceilSqrtRatio p q) * (ceilSqrtRatio p q) := ceilSqrtRatio_spec hp hq
  have hge3 := ceilSqrtRatio_ge_three_of_lt_quarter (p := p) (q := q) hp (by omega)
  by_cases h3 : ceilSqrtRatio p q = 3
  · have hval : p * (ceilSqrtRatio p q) * (ceilSqrtRatio p q) = 9 * p := by rw [h3]; omega
    rw [hval] at hspec
    omega
  · omega

theorem poly_collision_free_ge_four {m : Nat} (hm : 4 ≤ m) :
    m * m + 2 ≤ 2 * ((m - 1) * (m - 1)) := by
  have hk : ∃ k, m = k + 4 := ⟨m - 4, by omega⟩
  obtain ⟨k, rfl⟩ := hk
  have hsub : k + 4 - 1 = k + 3 := by omega
  rw [hsub]
  simp only [Nat.mul_add, Nat.add_mul]
  simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  simp only [← Nat.mul_assoc]
  omega

theorem small_tail_rem_lt_q {p q : Nat} (hp : 0 < p) (hlt : 9 * p < q) :
    q ≤ p * (ceilSqrtRatio p q) * (ceilSqrtRatio p q) ∧
    p * (ceilSqrtRatio p q) * (ceilSqrtRatio p q) - q < q := by
  have hq : 0 < q := by omega
  have hm4 : 4 ≤ ceilSqrtRatio p q := ceilSqrtRatio_ge_four_of_lt_ninth hp hlt
  have hspec : q ≤ p * (ceilSqrtRatio p q) * (ceilSqrtRatio p q) := ceilSqrtRatio_spec hp hq
  have hmin : p * (ceilSqrtRatio p q - 1) * (ceilSqrtRatio p q - 1) < q :=
    ceilSqrtRatio_min hp hq (by omega)
  have hpoly : ceilSqrtRatio p q * ceilSqrtRatio p q + 2 ≤
      2 * ((ceilSqrtRatio p q - 1) * (ceilSqrtRatio p q - 1)) :=
    poly_collision_free_ge_four hm4
  have hpm : p * (ceilSqrtRatio p q * ceilSqrtRatio p q + 2) ≤
      p * (2 * ((ceilSqrtRatio p q - 1) * (ceilSqrtRatio p q - 1))) :=
    Nat.mul_le_mul_left p hpoly
  have e1 : p * (ceilSqrtRatio p q * ceilSqrtRatio p q + 2) =
      p * (ceilSqrtRatio p q) * (ceilSqrtRatio p q) + 2 * p := by
    simp only [Nat.mul_add]
    simp only [Nat.mul_comm, Nat.mul_left_comm]
  have e2 : p * (2 * ((ceilSqrtRatio p q - 1) * (ceilSqrtRatio p q - 1))) =
      2 * (p * (ceilSqrtRatio p q - 1) * (ceilSqrtRatio p q - 1)) := by
    simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  rw [e1, e2] at hpm
  exact ⟨hspec, by omega⟩

theorem small_tail_rem_lt_chosen_unit {p q : Nat} (hp : 0 < p) (hlt : 9 * p < q) :
    let m := ceilSqrtRatio p q
    q ≤ p * m * m ∧ (p * m * m - q) * (m * m) < q * (m * m) := by
  have hbase := small_tail_rem_lt_q hp hlt
  have hm4 : 4 ≤ ceilSqrtRatio p q := ceilSqrtRatio_ge_four_of_lt_ninth hp hlt
  have hmsq : 0 < ceilSqrtRatio p q * ceilSqrtRatio p q := Nat.mul_pos (by omega) (by omega)
  exact ⟨hbase.1, Nat.mul_lt_mul_of_pos_right hbase.2 hmsq⟩

theorem small_tail_invariant_preserved {p q : Nat} (hp : 0 < p) (hlt : 9 * p < q) :
    let m := ceilSqrtRatio p q
    9 * (p * m * m - q) < q * (m * m) := by
  dsimp only
  have hm4 : 4 ≤ ceilSqrtRatio p q := ceilSqrtRatio_ge_four_of_lt_ninth hp hlt
  have hrem_lt_q : p * ceilSqrtRatio p q * ceilSqrtRatio p q - q < q :=
    (small_tail_rem_lt_q hp hlt).2
  have hmsq_ge16 : 16 ≤ ceilSqrtRatio p q * ceilSqrtRatio p q := Nat.mul_le_mul hm4 hm4
  have h1 : 9 * (p * ceilSqrtRatio p q * ceilSqrtRatio p q - q) < 9 * q :=
    Nat.mul_lt_mul_of_pos_left hrem_lt_q (by omega)
  have h2 : 9 * q ≤ 16 * q := Nat.mul_le_mul_right q (by omega)
  have h3 : 16 * q ≤ (ceilSqrtRatio p q * ceilSqrtRatio p q) * q :=
    Nat.mul_le_mul_right q hmsq_ge16
  rw [Nat.mul_comm q (ceilSqrtRatio p q * ceilSqrtRatio p q)]
  omega

theorem small_tail_next_root_strictly_grows {p q : Nat} (hp : 0 < p) (hlt : 9 * p < q)
    (hrem_pos : 0 < p * (ceilSqrtRatio p q) * (ceilSqrtRatio p q) - q) :
    let m := ceilSqrtRatio p q
    m + 1 ≤ ceilSqrtRatio (p * m * m - q) (q * (m * m)) := by
  dsimp only
  have hm4 : 4 ≤ ceilSqrtRatio p q := ceilSqrtRatio_ge_four_of_lt_ninth hp hlt
  have hq : 0 < q := by omega
  have hmsq : 0 < ceilSqrtRatio p q * ceilSqrtRatio p q := Nat.mul_pos (by omega) (by omega)
  have hq' : 0 < q * (ceilSqrtRatio p q * ceilSqrtRatio p q) := Nat.mul_pos hq hmsq
  have hspec' := ceilSqrtRatio_spec hrem_pos hq'
  have hrem_lt : p * ceilSqrtRatio p q * ceilSqrtRatio p q - q < q :=
    (small_tail_rem_lt_q hp hlt).2
  cases Nat.lt_or_ge (ceilSqrtRatio (p * ceilSqrtRatio p q * ceilSqrtRatio p q - q)
      (q * (ceilSqrtRatio p q * ceilSqrtRatio p q))) (ceilSqrtRatio p q + 1) with
  | inr hge => exact hge
  | inl hlt_m =>
      have hm'_le : ceilSqrtRatio (p * ceilSqrtRatio p q * ceilSqrtRatio p q - q)
          (q * (ceilSqrtRatio p q * ceilSqrtRatio p q)) ≤ ceilSqrtRatio p q := by omega
      have hm'sq_le := Nat.mul_le_mul hm'_le hm'_le
      have h1 : (p * ceilSqrtRatio p q * ceilSqrtRatio p q - q) *
          ceilSqrtRatio (p * ceilSqrtRatio p q * ceilSqrtRatio p q - q)
            (q * (ceilSqrtRatio p q * ceilSqrtRatio p q)) *
          ceilSqrtRatio (p * ceilSqrtRatio p q * ceilSqrtRatio p q - q)
            (q * (ceilSqrtRatio p q * ceilSqrtRatio p q)) ≤
          (p * ceilSqrtRatio p q * ceilSqrtRatio p q - q) *
            (ceilSqrtRatio p q * ceilSqrtRatio p q) := by
        rw [Nat.mul_assoc]
        exact Nat.mul_le_mul_left _ hm'sq_le
      have h2 : (p * ceilSqrtRatio p q * ceilSqrtRatio p q - q) *
            (ceilSqrtRatio p q * ceilSqrtRatio p q) <
          q * (ceilSqrtRatio p q * ceilSqrtRatio p q) :=
        Nat.mul_lt_mul_of_pos_right hrem_lt hmsq
      omega

theorem unreduced_numerator_lt_two_m_minus_one {p q : Nat} (hp : 0 < p) (hq : 0 < q) :
    p * (ceilSqrtRatio p q) * (ceilSqrtRatio p q) - q < p * (2 * ceilSqrtRatio p q - 1) := by
  have hm1 : 1 ≤ ceilSqrtRatio p q := ceilSqrtRatio_pos hp hq
  have hmin : p * (ceilSqrtRatio p q - 1) * (ceilSqrtRatio p q - 1) < q :=
    ceilSqrtRatio_min hp hq (by omega)
  have hk : ∃ k, ceilSqrtRatio p q = k + 1 := ⟨ceilSqrtRatio p q - 1, by omega⟩
  obtain ⟨k, hmk⟩ := hk
  rw [hmk] at hmin ⊢
  have hsub1 : k + 1 - 1 = k := by omega
  have hsub2 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  rw [hsub1] at hmin
  rw [hsub2]
  have hexp : p * (k + 1) * (k + 1) = p * k * k + p * (2 * k + 1) := by
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one]
    simp only [Nat.mul_comm, Nat.mul_left_comm]
    simp only [← Nat.mul_assoc]
    omega
  have hp_pos : 0 < p * (2 * k + 1) := Nat.mul_pos hp (by omega)
  rw [hexp]
  omega

theorem unit_fraction_rem_next_root_sq_ge {q m : Nat} (hq : 0 < q) (hm : 1 ≤ m) :
    q * (m * m) ≤ (ceilSqrtRatio 1 (q * (m * m))) * (ceilSqrtRatio 1 (q * (m * m))) := by
  have hmsq : 0 < m * m := Nat.mul_pos hm hm
  have hprod : 0 < q * (m * m) := Nat.mul_pos hq hmsq
  have hspec := ceilSqrtRatio_spec (by omega : 0 < 1) hprod
  simpa only [Nat.one_mul] using hspec

def greedyCursorStep (p q mPrev : Nat) : Nat × Nat × Nat :=
  if p == 0 || q == 0 then (0, 1, mPrev)
  else
    let mUnc := ceilSqrtRatio p q
    let m := if mPrev + 1 ≤ mUnc then mUnc else mPrev + 1
    let pRaw := p * (m * m) - q
    if pRaw == 0 then (0, 1, m)
    else
      let qRaw := q * (m * m)
      let g := Nat.gcd pRaw qRaw
      (pRaw / g, qRaw / g, m)

theorem greedyCursorStep_zero (q mPrev : Nat) :
    greedyCursorStep 0 q mPrev = (0, 1, mPrev) := rfl

theorem greedyCursorStep_root_strict_growth {p q mPrev : Nat} (hp : 0 < p) (hq : 0 < q) :
    mPrev + 1 ≤ (greedyCursorStep p q mPrev).2.2 := by
  unfold greedyCursorStep
  have hc : (p == 0 || q == 0) = false := by
    cases p <;> cases q <;> first | omega | rfl
  by_cases hcmp : mPrev + 1 ≤ ceilSqrtRatio p q
  · cases hz : (p * (ceilSqrtRatio p q * ceilSqrtRatio p q) - q == 0) <;>
      simp [hc, hcmp, hz]
  · cases hz : (p * ((mPrev + 1) * (mPrev + 1)) - q == 0) <;>
      simp [hc, hcmp, hz]

/-! ## Section 3: List-History Greedy State Machine (`A \ {n}` Mirror), Prefix Erasure & `[1, 2) -> [0, 1)` Folding -/

def listMax : List Nat → Nat
  | [] => 0
  | hd :: tl =>
      if listMax tl ≤ hd then hd else listMax tl

def listHas (xs : List Nat) (n : Nat) : Bool :=
  match xs with
  | [] => false
  | hd :: tl => (n == hd) || listHas tl n

private theorem mem_le_listMax {u : Nat} {xs : List Nat} (h : u ∈ xs) :
    u ≤ listMax xs := by
  induction xs with
  | nil => nomatch h
  | cons hd tl ih =>
      unfold listMax
      cases h with
      | head => split <;> omega
      | tail _ htl =>
          have h1 := ih htl
          split <;> omega

private theorem listHas_false_of_gt_listMax {n : Nat} {xs : List Nat}
    (hgt : listMax xs < n) :
    listHas xs n = false := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
      unfold listMax at hgt
      unfold listHas
      have hhd : hd < n := by split at hgt <;> omega
      have htl_max : listMax tl < n := by split at hgt <;> omega
      have hne : (n == hd) = false := beq_false_of_ne (by omega)
      rw [hne, ih htl_max]
      rfl

private theorem listHas_append (a b : List Nat) (n : Nat) :
    listHas (a ++ b) n = (listHas a n || listHas b n) := by
  induction a with
  | nil => simp [listHas]
  | cons hd tl ih =>
      simp only [List.cons_append, listHas, ih, Bool.or_assoc]

private theorem listHas_false_of_forall_lt {used : List Nat} {p q n : Nat}
    (_hp : 0 < p) (hall : ∀ u ∈ used, p * u < q) (hge : q ≤ p * n) :
    listHas used n = false := by
  induction used with
  | nil => rfl
  | cons hd tl ih =>
      unfold listHas
      have hhd : p * hd < q := hall hd (List.Mem.head tl)
      have hne_val : n ≠ hd := by
        intro heq
        subst heq
        omega
      rw [beq_false_of_ne hne_val, ih (fun u hu => hall u (List.Mem.tail hd hu))]
      rfl

def minUnusedSqRootAux (p q : Nat) (used : List Nat) (fuel m : Nat) : Nat :=
  match fuel with
  | 0 => m
  | fuel' + 1 =>
      if !(listHas used (m * m)) && decide (q ≤ p * m * m) then m
      else minUnusedSqRootAux p q used fuel' (m + 1)

def minUnusedSqRoot (p q : Nat) (used : List Nat) : Nat :=
  if p == 0 || q == 0 then 0 else minUnusedSqRootAux p q used (q + listMax used + 2) 1

def greedyUsedRem (used : List Nat) (p q t : Nat) : PosRat :=
  if p == 0 || q == 0 then ⟨0, 1⟩
  else
    let m := minUnusedSqRoot p q used
    let n := m * m
    let p_rem := p * n - q
    let q_rem := q * n
    let g := Nat.gcd p_rem q_rem
    let p' := if p_rem == 0 then 0 else p_rem / g
    let q' := if p_rem == 0 then 1 else q_rem / g
    match t with
    | 0 => ⟨p', q'⟩
    | t' + 1 => greedyUsedRem (n :: used) p' q' t'

theorem greedyUsedRem_zero (used : List Nat) (q t : Nat) :
    greedyUsedRem used 0 q t = ⟨0, 1⟩ := by
  unfold greedyUsedRem
  rfl

private theorem minUnusedSqRoot_eq_one_of_ge {p q : Nat} (hq : 0 < q) (hge : q ≤ p) :
    minUnusedSqRoot p q [] = 1 := by
  unfold minUnusedSqRoot
  have hc : (p == 0 || q == 0) = false := by
    cases p <;> cases q <;> first | omega | rfl
  rw [hc]
  have hfuel : q + listMax [] + 2 = (q + 1) + 1 := rfl
  rw [hfuel]
  unfold minUnusedSqRootAux
  have hle : decide (q ≤ p * 1 * 1) = true := decide_eq_true (by omega)
  have hhas : listHas [] (1 * 1) = false := rfl
  rw [hhas, hle]
  rfl

theorem greedyUsedRem_sq_one_step_zero {q : Nat} (hq : 0 < q) :
    greedyUsedRem [] q q 0 = ⟨0, 1⟩ := by
  unfold greedyUsedRem
  have hc : (q == 0 || q == 0) = false := by
    cases q <;> first | omega | rfl
  rw [hc, minUnusedSqRoot_eq_one_of_ge hq (Nat.le_refl q)]
  dsimp only
  have hsub : (q * (1 * 1) - q == 0) = true := by
    have hz : q * (1 * 1) - q = 0 := by omega
    rw [hz]; rfl
  rw [hsub]
  rfl

theorem greedyUsedRem_sq_one_all_steps {q : Nat} (hq : 0 < q) (t : Nat) :
    greedyUsedRem [] q q t = ⟨0, 1⟩ := by
  cases t with
  | zero => exact greedyUsedRem_sq_one_step_zero hq
  | succ t' =>
      unfold greedyUsedRem
      have hc : (q == 0 || q == 0) = false := by
        cases q <;> first | omega | rfl
      rw [hc, minUnusedSqRoot_eq_one_of_ge hq (Nat.le_refl q)]
      dsimp only
      have hsub : (q * (1 * 1) - q == 0) = true := by
        have hz : q * (1 * 1) - q = 0 := by omega
        rw [hz]; rfl
      rw [hsub]
      exact greedyUsedRem_zero [1 * 1] 1 t'

private theorem minUnusedSqRootAux_fuel_stabilize (p q : Nat) (used : List Nat)
    (fuel1 fuel2 m k : Nat)
    (hk1 : k ≤ fuel1) (hk2 : k ≤ fuel2)
    (hvalid : (!(listHas used ((m + k) * (m + k))) && decide (q ≤ p * (m + k) * (m + k))) = true) :
    minUnusedSqRootAux p q used fuel1 m = minUnusedSqRootAux p q used fuel2 m := by
  induction k generalizing fuel1 fuel2 m with
  | zero =>
      have hv0 : (!(listHas used (m * m)) && decide (q ≤ p * m * m)) = true := by
        simpa only [Nat.add_zero] using hvalid
      cases fuel1 <;> cases fuel2
      · rfl
      · unfold minUnusedSqRootAux; rw [hv0]; rfl
      · unfold minUnusedSqRootAux; rw [hv0]; rfl
      · unfold minUnusedSqRootAux; rw [hv0]; rfl
  | succ k' ih =>
      cases fuel1 with
      | zero => omega
      | succ f1 =>
          cases fuel2 with
          | zero => omega
          | succ f2 =>
              unfold minUnusedSqRootAux
              cases hnow : (!(listHas used (m * m)) && decide (q ≤ p * m * m)) with
              | true => rfl
              | false =>
                  apply ih f1 f2 (m + 1) (by omega) (by omega)
                  have heq : m + 1 + k' = m + (k' + 1) := by omega
                  rw [heq]
                  exact hvalid

private theorem minUnusedSqRootAux_append_small (p q : Nat) (base extra : List Nat)
    (fuel m : Nat) (hp : 0 < p) (hextra : ∀ u ∈ extra, p * u < q) :
    minUnusedSqRootAux p q (base ++ extra) fuel m = minUnusedSqRootAux p q base fuel m := by
  induction fuel generalizing m with
  | zero => rfl
  | succ f' ih =>
      unfold minUnusedSqRootAux
      by_cases hle : q ≤ p * m * m
      · have hce : listHas extra (m * m) = false :=
          listHas_false_of_forall_lt hp hextra (by rw [← Nat.mul_assoc]; exact hle)
        have happ : listHas (base ++ extra) (m * m) = listHas base (m * m) := by
          rw [listHas_append, hce, Bool.or_false]
        have hdec : decide (q ≤ p * m * m) = true := decide_eq_true hle
        rw [happ, hdec]
        cases listHas base (m * m) with
        | false => rfl
        | true => exact ih (m + 1)
      · have hdec : decide (q ≤ p * m * m) = false := decide_eq_false hle
        rw [hdec, Bool.and_false, Bool.and_false]
        exact ih (m + 1)

private theorem listMax_le_append_left (base extra : List Nat) :
    listMax base ≤ listMax (base ++ extra) := by
  induction base with
  | nil => exact Nat.zero_le _
  | cons hd tl ih =>
      simp only [List.cons_append, listMax]
      split <;> split <;> omega

theorem minUnusedSqRoot_append_small {p q : Nat} (base extra : List Nat)
    (hp : 0 < p) (hq : 0 < q) (hextra : ∀ u ∈ extra, p * u < q) :
    minUnusedSqRoot p q (base ++ extra) = minUnusedSqRoot p q base := by
  unfold minUnusedSqRoot
  have hc : (p == 0 || q == 0) = false := by
    cases p <;> cases q <;> first | omega | rfl
  rw [hc]
  rw [minUnusedSqRootAux_append_small p q base extra (q + listMax (base ++ extra) + 2) 1 hp hextra]
  let k := q + listMax base
  have hk1 : k ≤ q + listMax (base ++ extra) + 2 := by
    have hmax := listMax_le_append_left base extra
    omega
  have hk2 : k ≤ q + listMax base + 2 := by omega
  apply minUnusedSqRootAux_fuel_stabilize p q base _ _ 1 k hk1 hk2
  have hgt_max : listMax base < (1 + k) * (1 + k) := by
    have h1 : listMax base < 1 + k := by omega
    have h2 : 1 + k ≤ (1 + k) * (1 + k) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hc_false : listHas base ((1 + k) * (1 + k)) = false :=
    listHas_false_of_gt_listMax hgt_max
  have hle : q ≤ p * (1 + k) * (1 + k) := by
    have h1 : q ≤ 1 * (1 + k) := by omega
    have h2 : 1 * (1 + k) ≤ p * (1 + k) := Nat.mul_le_mul_right _ hp
    have h3 : p * (1 + k) ≤ p * (1 + k) * (1 + k) := Nat.le_mul_of_pos_right _ (by omega)
    exact Nat.le_trans h1 (Nat.le_trans h2 h3)
  have hdec : decide (q ≤ p * (1 + k) * (1 + k)) = true := decide_eq_true hle
  rw [hc_false, hdec]
  rfl

theorem minUnusedSqRoot_spec_ge {p q : Nat} (used : List Nat) (hp : 0 < p) (hq : 0 < q) :
    q ≤ p * (minUnusedSqRoot p q used * minUnusedSqRoot p q used) := by
  unfold minUnusedSqRoot
  have hc : (p == 0 || q == 0) = false := by
    cases p <;> cases q <;> first | omega | rfl
  rw [hc]
  have hvalid_end : q ≤ p * ((1 + (q + listMax used)) * (1 + (q + listMax used))) ∧
      listHas used ((1 + (q + listMax used)) * (1 + (q + listMax used))) = false := by
    constructor
    · have h1 : q ≤ p * (1 + (q + listMax used)) :=
        Nat.le_trans (by omega : q ≤ 1 * (1 + (q + listMax used))) (Nat.mul_le_mul_right _ hp)
      rw [← Nat.mul_assoc]
      exact Nat.le_trans h1 (Nat.le_mul_of_pos_right _ (by omega))
    · apply listHas_false_of_gt_listMax
      have h1 : listMax used < 1 + (q + listMax used) := by omega
      have h2 : 1 + (q + listMax used) ≤ (1 + (q + listMax used)) * (1 + (q + listMax used)) :=
        Nat.le_mul_of_pos_right _ (by omega)
      omega
  have haux : ∀ fuel m k, k ≤ fuel →
      q ≤ p * ((m + k) * (m + k)) →
      listHas used ((m + k) * (m + k)) = false →
      q ≤ p * (minUnusedSqRootAux p q used fuel m * minUnusedSqRootAux p q used fuel m) := by
    intro fuel
    induction fuel with
    | zero =>
        intro m k hk hqle _
        have hk0 : k = 0 := by omega
        subst hk0
        unfold minUnusedSqRootAux
        simpa only [Nat.add_zero] using hqle
    | succ f' ih =>
        intro m k hk hqle hcf
        unfold minUnusedSqRootAux
        cases hhas : listHas used (m * m) with
        | false =>
            by_cases hle : q ≤ p * m * m
            · have hd : decide (q ≤ p * m * m) = true := decide_eq_true hle
              simp only [hd, Bool.not_false, Bool.and_self]
              rw [← Nat.mul_assoc]
              exact hle
            · have hd : decide (q ≤ p * m * m) = false := decide_eq_false hle
              simp only [hd, Bool.and_false]
              cases k with
              | zero =>
                  rw [Nat.add_zero, ← Nat.mul_assoc] at hqle
                  exact False.elim (hle hqle)
              | succ k' =>
                  apply ih (m + 1) k' (by omega)
                  · have heq : m + 1 + k' = m + (k' + 1) := by omega
                    rw [heq]; exact hqle
                  · have heq : m + 1 + k' = m + (k' + 1) := by omega
                    rw [heq]; exact hcf
        | true =>
            simp only [Bool.not_true, Bool.false_and]
            cases k with
            | zero =>
                rw [Nat.add_zero] at hcf
                rw [hhas] at hcf
                contradiction
            | succ k' =>
                apply ih (m + 1) k' (by omega)
                · have heq : m + 1 + k' = m + (k' + 1) := by omega
                  rw [heq]; exact hqle
                · have heq : m + 1 + k' = m + (k' + 1) := by omega
                  rw [heq]; exact hcf
  exact haux (q + listMax used + 2) 1 (q + listMax used) (by omega) hvalid_end.1 hvalid_end.2

private theorem cross_lt_of_bound {B_num B_den p q u : Nat}
    (_hBd : 0 < B_den) (hq : 0 < q) (hbound : p * B_den ≤ B_num * q) (hbu : B_num * u < B_den) :
    p * u < q := by
  cases Nat.lt_or_ge (p * u) q with
  | inl hlt => exact hlt
  | inr hqu =>
      have h1 : B_den * q ≤ B_den * (p * u) := Nat.mul_le_mul_left B_den hqu
      have h2 : B_den * (p * u) = (p * B_den) * u := by
        rw [← Nat.mul_assoc, Nat.mul_comm B_den p]
      have h3 : (p * B_den) * u ≤ (B_num * q) * u := Nat.mul_le_mul_right u hbound
      have h4 : (B_num * q) * u = (B_num * u) * q := by
        rw [Nat.mul_assoc, Nat.mul_comm q u, ← Nat.mul_assoc]
      have h5 : (B_num * u) * q < B_den * q := Nat.mul_lt_mul_of_pos_right hbu hq
      omega

theorem greedyUsedRem_prefix_erasure {B_num B_den : Nat} (_hBn : 0 < B_num) (hBd : 0 < B_den)
    {extra : List Nat} (hextra : ∀ u ∈ extra, B_num * u < B_den) :
    ∀ (t : Nat) (base : List Nat) (p q : Nat),
      p * B_den ≤ B_num * q →
      greedyUsedRem (base ++ extra) p q t = greedyUsedRem base p q t := by
  intro t
  induction t with
  | zero =>
      intro base p q hbound
      unfold greedyUsedRem
      cases hpz : (p == 0 || q == 0) with
      | true => rfl
      | false =>
          have hp : 0 < p := by
            cases p with
            | zero => simp at hpz
            | succ _ => exact Nat.succ_pos _
          have hq : 0 < q := by
            cases q with
            | zero => simp [Bool.or_true] at hpz
            | succ _ => exact Nat.succ_pos _
          have hex_pq : ∀ u ∈ extra, p * u < q :=
            fun u hu => cross_lt_of_bound hBd hq hbound (hextra u hu)
          rw [minUnusedSqRoot_append_small base extra hp hq hex_pq]
  | succ t' ih =>
      intro base p q hbound
      unfold greedyUsedRem
      cases hpz : (p == 0 || q == 0) with
      | true => rfl
      | false =>
          have hp : 0 < p := by
            cases p with
            | zero => simp at hpz
            | succ _ => exact Nat.succ_pos _
          have hq : 0 < q := by
            cases q with
            | zero => simp [Bool.or_true] at hpz
            | succ _ => exact Nat.succ_pos _
          have hex_pq : ∀ u ∈ extra, p * u < q :=
            fun u hu => cross_lt_of_bound hBd hq hbound (hextra u hu)
          rw [minUnusedSqRoot_append_small base extra hp hq hex_pq]
          dsimp only
          let m := minUnusedSqRoot p q base
          let n := m * m
          let p_rem := p * n - q
          let q_rem := q * n
          let g := Nat.gcd p_rem q_rem
          cases hrem0 : (p_rem == 0) with
          | true =>
              simp [greedyUsedRem_zero]
          | false =>
              have hcons : n :: (base ++ extra) = (n :: base) ++ extra := rfl
              rw [hcons]
              apply ih (n :: base)
              have hrem_pos : 0 < p_rem := by
                cases hp_eq : p_rem with
                | zero => rw [hp_eq] at hrem0; contradiction
                | succ _ => omega
              have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left q_rem hrem_pos
              have hdvd_p : g ∣ p_rem := Nat.gcd_dvd_left p_rem q_rem
              have hdvd_q : g ∣ q_rem := Nat.gcd_dvd_right p_rem q_rem
              have hraw : p_rem * B_den ≤ B_num * q_rem := by
                have h1 : p_rem ≤ p * n := Nat.sub_le _ _
                have h2 : p_rem * B_den ≤ (p * n) * B_den := Nat.mul_le_mul_right B_den h1
                have h3 : (p * n) * B_den = (p * B_den) * n := by
                  rw [Nat.mul_assoc, Nat.mul_comm n B_den, ← Nat.mul_assoc]
                have h4 : (p * B_den) * n ≤ (B_num * q) * n := Nat.mul_le_mul_right n hbound
                have h5 : (B_num * q) * n = B_num * q_rem := Nat.mul_assoc _ _ _
                rw [h3] at h2
                rw [h5] at h4
                exact Nat.le_trans h2 h4
              cases Nat.lt_or_ge (B_num * (q_rem / g)) ((p_rem / g) * B_den) with
              | inr hge => exact hge
              | inl hgt =>
                  have hmul_g : (B_num * (q_rem / g)) * g < ((p_rem / g) * B_den) * g :=
                    Nat.mul_lt_mul_of_pos_right hgt hg_pos
                  have el : (B_num * (q_rem / g)) * g = B_num * q_rem := by
                    rw [Nat.mul_assoc, Nat.div_mul_cancel hdvd_q]
                  have er : ((p_rem / g) * B_den) * g = p_rem * B_den := by
                    rw [Nat.mul_assoc, Nat.mul_comm B_den g, ← Nat.mul_assoc,
                        Nat.div_mul_cancel hdvd_p]
                  omega

theorem greedyUsedRem_coprime_interval_fold {p q : Nat}
    (hq : 0 < q) (hgt : q < p) (hlt2 : p < 2 * q) (hcop : Nat.gcd (p - q) q = 1) (t : Nat) :
    greedyUsedRem [] p q (t + 1) = greedyUsedRem [] (p - q) q t := by
  have lhs_step : greedyUsedRem [] p q (t + 1) = greedyUsedRem [1] (p - q) q t := by
    conv => lhs; unfold greedyUsedRem
    have hc : (p == 0 || q == 0) = false := by
      cases p <;> cases q <;> first | omega | rfl
    rw [hc, minUnusedSqRoot_eq_one_of_ge hq (Nat.le_of_lt hgt)]
    dsimp only
    simp only [Nat.mul_one]
    have hsub_pos : (p - q == 0) = false := by
      cases h : p - q <;> first | omega | rfl
    rw [hsub_pos, hcop, Nat.div_one, Nat.div_one]
    rfl
  rw [lhs_step]
  have happ : ([1] : List Nat) = ([] : List Nat) ++ [1] := rfl
  rw [happ]
  apply greedyUsedRem_prefix_erasure (B_num := p - q) (B_den := q) (by omega) hq
  · intro u hu
    cases hu with
    | head => omega
    | tail _ htl => nomatch htl
  · exact Nat.le_refl _

theorem shift_identity_breaks_at_two :
    greedyUsedRem [] 2 1 1 = ⟨3, 4⟩ ∧ greedyUsedRem [] (2 - 1) 1 0 = ⟨0, 1⟩ := by
  decide

/-! ### `O(1)`-Jump Certified Greedy Trace Verifier & Soundness Theorem -/

def allBelowRejected (p q : Nat) (used : List Nat) : Nat → Bool
  | 0 => true
  | j + 1 =>
      ((decide (p * (j + 1) * (j + 1) < q)) || listHas used ((j + 1) * (j + 1))) &&
      allBelowRejected p q used j

/-- `O(1)` root certificate: short-circuits via `p * (m - 1)^2 < q` on large jump steps (`m = 121212`),
and falls back to `allBelowRejected` only during small consecutive prefixes (`m <= 6`). -/
def certifyMinRoot (p q : Nat) (used : List Nat) (m : Nat) : Bool :=
  decide (0 < p) && decide (0 < q) && decide (1 ≤ m) &&
  !(listHas used (m * m)) && decide (q ≤ p * m * m) &&
  (decide (p * (m - 1) * (m - 1) < q) || allBelowRejected p q used (m - 1))

private theorem allBelowRejected_spec {p q : Nat} {used : List Nat} {k j : Nat}
    (hall : allBelowRejected p q used k = true) (hj1 : 1 ≤ j) (hjk : j ≤ k) :
    p * j * j < q ∨ listHas used (j * j) = true := by
  induction k with
  | zero => omega
  | succ k' ih =>
      unfold allBelowRejected at hall
      by_cases hjeq : j = k' + 1
      · subst hjeq
        cases h1 : decide (p * (k' + 1) * (k' + 1) < q) with
        | true => exact Or.inl (of_decide_eq_true h1)
        | false =>
            rw [h1, Bool.false_or] at hall
            cases h2 : listHas used ((k' + 1) * (k' + 1)) with
            | true => exact Or.inr rfl
            | false => rw [h2] at hall; contradiction
      · have hrest : allBelowRejected p q used k' = true := by
          cases hleft : ((decide (p * (k' + 1) * (k' + 1) < q)) || listHas used ((k' + 1) * (k' + 1))) with
          | false => rw [hleft, Bool.false_and] at hall; contradiction
          | true => rw [hleft, Bool.true_and] at hall; exact hall
        exact ih hrest (by omega)

theorem certifyMinRoot_sound {p q : Nat} {used : List Nat} {m : Nat}
    (hcert : certifyMinRoot p q used m = true) :
    minUnusedSqRoot p q used = m := by
  unfold certifyMinRoot at hcert
  have hp : 0 < p := by
    cases h : decide (0 < p) with
    | true => exact of_decide_eq_true h
    | false => rw [h] at hcert; simp at hcert
  have hq : 0 < q := by
    cases h : decide (0 < q) with
    | true => exact of_decide_eq_true h
    | false => rw [h] at hcert; simp at hcert
  have hm1 : 1 ≤ m := by
    cases h : decide (1 ≤ m) with
    | true => exact of_decide_eq_true h
    | false => rw [h] at hcert; simp at hcert
  have hnot_used : listHas used (m * m) = false := by
    cases h : listHas used (m * m) with
    | false => rfl
    | true => rw [h] at hcert; simp at hcert
  have hge : q ≤ p * m * m := by
    cases h : decide (q ≤ p * m * m) with
    | true => exact of_decide_eq_true h
    | false => rw [h] at hcert; simp at hcert
  have hbelow : ∀ j, 1 ≤ j → j < m → p * j * j < q ∨ listHas used (j * j) = true := by
    cases hjump : decide (p * (m - 1) * (m - 1) < q) with
    | true =>
        have hjlt := of_decide_eq_true hjump
        intro j _ hjm
        apply Or.inl
        have hjle : j ≤ m - 1 := by omega
        have hsq : j * j ≤ (m - 1) * (m - 1) := Nat.mul_le_mul hjle hjle
        have hmul : p * (j * j) ≤ p * ((m - 1) * (m - 1)) := Nat.mul_le_mul_left p hsq
        rw [← Nat.mul_assoc, ← Nat.mul_assoc] at hmul
        omega
    | false =>
        have hall : allBelowRejected p q used (m - 1) = true := by
          rw [hjump, Bool.false_or] at hcert
          cases h : allBelowRejected p q used (m - 1) with
          | true => rfl
          | false => rw [h] at hcert; simp at hcert
        intro j hj1 hjm
        exact allBelowRejected_spec hall hj1 (by omega)
  -- Also prove `m <= 1 + q + listMax used` so fuel `q + listMax used + 2` always reaches `m`!
  have hm_bound : m ≤ 1 + q + listMax used := by
    cases Nat.lt_or_ge (1 + q + listMax used) m with
    | inr hle => exact hle
    | inl hbig =>
        let w := 1 + q + listMax used
        have hw1 : 1 ≤ w := by omega
        have hwm : w < m := hbig
        have hw_gt_max : listMax used < w * w := by
          have h1 : listMax used < w := by omega
          have h2 : w ≤ w * w := Nat.le_mul_of_pos_right w (by omega)
          omega
        have hw_unused : listHas used (w * w) = false := listHas_false_of_gt_listMax hw_gt_max
        have hw_ge : q ≤ p * w * w := by
          have h1 : q ≤ 1 * w := by omega
          have h2 : 1 * w ≤ p * w := Nat.mul_le_mul_right w hp
          have h3 : p * w ≤ p * w * w := Nat.le_mul_of_pos_right _ (by omega)
          exact Nat.le_trans h1 (Nat.le_trans h2 h3)
        cases hbelow w hw1 hwm with
        | inl hlt => omega
        | inr hused => rw [hw_unused] at hused; contradiction
  unfold minUnusedSqRoot
  have hc : (p == 0 || q == 0) = false := by
    cases p <;> cases q <;> first | omega | rfl
  rw [hc]
  -- Step upward from `cur = 1` to `m` inside fuel `F = q + listMax used + 2` (`m - 1 < F`)
  have hwalk : ∀ steps cur fuel,
      cur + steps = m →
      steps < fuel →
      1 ≤ cur →
      minUnusedSqRootAux p q used fuel cur = m := by
    intro steps
    induction steps with
    | zero =>
        intro cur fuel hsum hflt _
        have hcur : cur = m := by omega
        subst hcur
        cases fuel with
        | zero => omega
        | succ f' =>
            unfold minUnusedSqRootAux
            have hd : decide (q ≤ p * cur * cur) = true := decide_eq_true hge
            rw [hnot_used, hd]
            rfl
    | succ s' ih =>
        intro cur fuel hsum hflt hcur1
        cases fuel with
        | zero => omega
        | succ f' =>
            unfold minUnusedSqRootAux
            have hcur_lt : cur < m := by omega
            have hfail : (!(listHas used (cur * cur)) && decide (q ≤ p * cur * cur)) = false := by
              cases hbelow cur hcur1 hcur_lt with
              | inl hlt =>
                  have hd : decide (q ≤ p * cur * cur) = false := decide_eq_false (by omega)
                  rw [hd, Bool.and_false]
              | inr hused =>
                  rw [hused]; rfl
            rw [hfail]
            exact ih (cur + 1) f' (by omega) (by omega) (by omega)
  exact hwalk (m - 1) 1 (q + listMax used + 2) (by omega) (by omega) (by omega)

def certifyGreedyTrace (used : List Nat) (p q : Nat) : List Nat → Bool
  | [] => false
  | [m] =>
      certifyMinRoot p q used m && (p * (m * m) - q == 0)
  | m :: m2 :: rest =>
      certifyMinRoot p q used m &&
      let n := m * m
      let p_rem := p * n - q
      let q_rem := q * n
      !(p_rem == 0) &&
      let g := Nat.gcd p_rem q_rem
      certifyGreedyTrace (n :: used) (p_rem / g) (q_rem / g) (m2 :: rest)

theorem certifyGreedyTrace_sound {used : List Nat} {p q : Nat} {roots : List Nat}
    (hok : certifyGreedyTrace used p q roots = true) :
    greedyUsedRem used p q (roots.length - 1) = ⟨0, 1⟩ := by
  induction roots generalizing used p q with
  | nil => contradiction
  | cons m tail ih =>
      cases tail with
      | nil =>
          unfold certifyGreedyTrace at hok
          have hroot : certifyMinRoot p q used m = true := by
            cases hr : certifyMinRoot p q used m with
            | true => rfl
            | false => rw [hr, Bool.false_and] at hok; contradiction
          have hzero : (p * (m * m) - q == 0) = true := by
            rw [hroot, Bool.true_and] at hok
            exact hok
          have hp : 0 < p := by
            unfold certifyMinRoot at hroot
            cases h : decide (0 < p) with
            | true => exact of_decide_eq_true h
            | false => rw [h] at hroot; simp at hroot
          have hq : 0 < q := by
            unfold certifyMinRoot at hroot
            cases h : decide (0 < q) with
            | true => exact of_decide_eq_true h
            | false => rw [h] at hroot; simp at hroot
          unfold greedyUsedRem
          have hc : (p == 0 || q == 0) = false := by
            cases p <;> cases q <;> first | omega | rfl
          rw [hc, certifyMinRoot_sound hroot]
          dsimp only
          rw [hzero]
          rfl
      | cons m2 rest =>
          unfold certifyGreedyTrace at hok
          have hroot : certifyMinRoot p q used m = true := by
            cases h : certifyMinRoot p q used m with
            | true => rfl
            | false => rw [h] at hok; simp at hok
          dsimp only at hok
          rw [hroot, Bool.true_and] at hok
          have hnz : (p * (m * m) - q == 0) = false := by
            cases h : (p * (m * m) - q == 0) with
            | false => rfl
            | true => rw [h] at hok; simp at hok
          rw [hnz, Bool.not_false, Bool.true_and] at hok
          have hp : 0 < p := by
            unfold certifyMinRoot at hroot
            cases h : decide (0 < p) with
            | true => exact of_decide_eq_true h
            | false => rw [h] at hroot; simp at hroot
          have hq : 0 < q := by
            unfold certifyMinRoot at hroot
            cases h : decide (0 < q) with
            | true => exact of_decide_eq_true h
            | false => rw [h] at hroot; simp at hroot
          have hlen : (m :: m2 :: rest).length - 1 = ((m2 :: rest).length - 1) + 1 := rfl
          rw [hlen]
          unfold greedyUsedRem
          have hc : (p == 0 || q == 0) = false := by
            cases p <;> cases q <;> first | omega | rfl
          rw [hc, certifyMinRoot_sound hroot]
          dsimp only
          rw [hnz]
          exact ih hok

/-! ## Section 4: Exact Telescoping Basel Bounds, Unique `m = 2` Gap & Absence of Interior Traps -/

def sqRangeSum (start len : Nat) : PosRat :=
  match len with
  | 0 => unitSq start
  | len' + 1 => ratAdd (sqRangeSum start len') (unitSq (start + len' + 1))

theorem sqRangeSum_den_pos {start : Nat} (hs : 0 < start) (len : Nat) :
    0 < (sqRangeSum start len).den := by
  induction len with
  | zero => exact unitSq_den_pos hs
  | succ len' ih =>
      unfold sqRangeSum
      exact ratAdd_den_pos ih (unitSq_den_pos (by omega))

theorem unitSq_lt_upper_tele_term {k : Nat} (hk : 2 ≤ k) :
    ratLt (unitSq k) ⟨1, (k - 1) * k⟩ := by
  have hshift : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  obtain ⟨j, rfl⟩ := hshift
  unfold ratLt unitSq
  dsimp only
  have hsub : j + 2 - 1 = j + 1 := by omega
  rw [hsub, Nat.one_mul, Nat.one_mul]
  simp only [Nat.mul_add, Nat.mul_comm]
  omega

theorem lower_tele_term_lt_unitSq {k : Nat} (hk : 1 ≤ k) :
    ratLt ⟨1, k * (k + 1)⟩ (unitSq k) := by
  have hshift : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  obtain ⟨j, rfl⟩ := hshift
  unfold ratLt unitSq
  dsimp only
  rw [Nat.one_mul, Nat.one_mul]
  simp only [Nat.mul_add, Nat.mul_comm]
  omega

private theorem tele_diff_step_eq {a n : Nat} (_ha : 1 ≤ a) (han : a ≤ n) :
    ratEq (ratAdd ⟨n - a, a * n⟩ ⟨1, n * (n + 1)⟩) ⟨n + 1 - a, a * (n + 1)⟩ := by
  have hd : ∃ d, n = a + d := ⟨n - a, by omega⟩
  obtain ⟨d, rfl⟩ := hd
  unfold ratEq ratAdd
  dsimp only
  have hs1 : a + d - a = d := by omega
  have hs2 : a + d + 1 - a = d + 1 := by omega
  rw [hs1, hs2, Nat.one_mul]
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one]
  simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  simp only [← Nat.mul_assoc]
  omega

theorem sqRangeSum_lt_upper_telescope {m : Nat} (hm : 2 ≤ m) (len : Nat) :
    ratLt (sqRangeSum m len) ⟨m + len - (m - 1), (m - 1) * (m + len)⟩ := by
  induction len with
  | zero =>
      unfold sqRangeSum
      have hsub : m - (m - 1) = 1 := by omega
      simp only [Nat.add_zero]
      rw [hsub]
      exact unitSq_lt_upper_tele_term hm
  | succ len' ih =>
      unfold sqRangeSum
      let S := sqRangeSum m len'
      let k := m + len' + 1
      have hS_den : 0 < S.den := sqRangeSum_den_pos (by omega) len'
      have hu_den : 0 < (unitSq k).den := unitSq_den_pos (by omega)
      have hb1_den : 0 < (m - 1) * (m + len') := Nat.mul_pos (by omega) (by omega)
      have hb2_den : 0 < (m + len') * (m + len' + 1) := Nat.mul_pos (by omega) (by omega)
      have hterm : ratLt (unitSq k) ⟨1, (m + len') * (m + len' + 1)⟩ := by
        have h1 := unitSq_lt_upper_tele_term (k := k) (by omega)
        have hsub : k - 1 = m + len' := by omega
        rw [hsub] at h1
        exact h1
      have hsum_lt := ratAdd_lt_add hS_den hu_den hb1_den hb2_den ih hterm
      have htele := tele_diff_step_eq (a := m - 1) (n := m + len') (by omega) (by omega)
      have hend_den : 0 < (m - 1) * (m + len' + 1) := Nat.mul_pos (by omega) (by omega)
      have hexpr : m + (len' + 1) = m + len' + 1 := by omega
      rw [hexpr]
      exact ratLt_of_lt_of_eq hend_den hsum_lt htele

theorem unique_m2_gap_strict_lt_one (len : Nat) :
    ratLt (sqRangeSum 2 len) ⟨1, 1⟩ := by
  have htele := sqRangeSum_lt_upper_telescope (m := 2) (by omega) len
  have hlt1 : ratLt ⟨2 + len - (2 - 1), (2 - 1) * (2 + len)⟩ ⟨1, 1⟩ := by
    unfold ratLt
    dsimp only
    have h1 : 2 - 1 = 1 := rfl
    rw [h1, Nat.one_mul, Nat.mul_one, Nat.one_mul]
    omega
  exact ratLt_trans (by decide) htele hlt1

theorem lower_telescope_lt_sqRangeSum {m : Nat} (hm : 1 ≤ m) (len : Nat) :
    ratLt ⟨m + len + 1 - m, m * (m + len + 1)⟩ (sqRangeSum m len) := by
  induction len with
  | zero =>
      unfold sqRangeSum
      simp only [Nat.add_zero]
      have hsub : m + 1 - m = 1 := by omega
      rw [hsub]
      exact lower_tele_term_lt_unitSq hm
  | succ len' ih =>
      unfold sqRangeSum
      let S := sqRangeSum m len'
      let k := m + len' + 1
      have hS_den : 0 < S.den := sqRangeSum_den_pos (by omega) len'
      have hu_den : 0 < (unitSq k).den := unitSq_den_pos (by omega)
      have ha1_den : 0 < m * (m + len' + 1) := Nat.mul_pos (by omega) (by omega)
      have ha2_den : 0 < (m + len' + 1) * (m + len' + 1 + 1) := Nat.mul_pos (by omega) (by omega)
      have hterm : ratLt ⟨1, (m + len' + 1) * (m + len' + 1 + 1)⟩ (unitSq k) :=
        lower_tele_term_lt_unitSq (k := k) (by omega)
      have hsum_lt := ratAdd_lt_add ha1_den ha2_den hS_den hu_den ih hterm
      have htele := tele_diff_step_eq (a := m) (n := m + len' + 1) hm (by omega)
      have hstart_den : 0 < m * (m + len' + 1 + 1) := Nat.mul_pos (by omega) (by omega)
      have hexpr1 : m + (len' + 1) + 1 = m + len' + 1 + 1 := by omega
      rw [hexpr1]
      exact ratLt_of_eq_of_lt hstart_den (ratEq_symm htele) hsum_lt

theorem poly_no_interior_gap_bridge {m : Nat} (hm : 3 ≤ m) :
    ratLt (unitSq (m - 1)) ⟨2 * m * m + 1 - m, m * (2 * m * m + 1)⟩ := by
  have hk : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
  obtain ⟨k, rfl⟩ := hk
  unfold ratLt unitSq
  dsimp only
  have hsub1 : k + 3 - 1 = k + 2 := by omega
  have hsub2 : 2 * (k + 3) * (k + 3) + 1 - (k + 3) = 2 * (k * k) + 11 * k + 16 := by
    have he : 2 * (k + 3) * (k + 3) + 1 = (2 * (k * k) + 11 * k + 16) + (k + 3) := by
      simp only [Nat.mul_add, Nat.add_mul]
      simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      simp only [← Nat.mul_assoc]
      omega
    rw [he]
    omega
  rw [hsub1, hsub2, Nat.one_mul]
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one]
  simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  simp only [← Nat.mul_assoc]
  omega

theorem no_interior_greedy_gap_ge_three {m : Nat} (hm : 3 ≤ m) :
    ratLt (unitSq (m - 1)) (sqRangeSum m (2 * m * m - m)) := by
  have hm_le : m ≤ 2 * m * m := by
    have h1 : m ≤ m * m := Nat.le_mul_of_pos_right m (by omega)
    have h2 : m * m ≤ 2 * (m * m) := by omega
    rw [Nat.mul_assoc]
    exact Nat.le_trans h1 h2
  have hbridge := poly_no_interior_gap_bridge hm
  have htele := lower_telescope_lt_sqRangeSum (m := m) (by omega) (2 * m * m - m)
  have hlen_eq : m + (2 * m * m - m) + 1 = 2 * m * m + 1 := by omega
  rw [hlen_eq] at htele
  have hend_den : 0 < (sqRangeSum m (2 * m * m - m)).den :=
    sqRangeSum_den_pos (by omega) (2 * m * m - m)
  exact ratLt_trans hend_den hbridge htele

/-! ## Section 5: Cube Power-Set Generalization Decoy Refutation (`{n^3}`) & Exact Finite Certificates -/

def cubeRangeSum (start len : Nat) : PosRat :=
  match len with
  | 0 => unitCube start
  | len' + 1 => ratAdd (cubeRangeSum start len') (unitCube (start + len' + 1))

theorem cubeRangeSum_den_pos {start : Nat} (hs : 0 < start) (len : Nat) :
    0 < (cubeRangeSum start len).den := by
  induction len with
  | zero => exact unitCube_den_pos hs
  | succ len' ih =>
      unfold cubeRangeSum
      exact ratAdd_den_pos ih (unitCube_den_pos (by omega))

theorem unitCube_lt_upper_tele_term {k : Nat} (hk : 2 ≤ k) :
    ratLt (unitCube k) ⟨1, (k - 1) * k * (k + 1)⟩ := by
  have hshift : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  obtain ⟨j, rfl⟩ := hshift
  unfold ratLt unitCube
  dsimp only
  have hsub : j + 2 - 1 = j + 1 := by omega
  rw [hsub, Nat.one_mul, Nat.one_mul]
  have hquad : (j + 1) * (j + 2 + 1) < (j + 2) * (j + 2) := by
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_comm]
    omega
  have hmul : (j + 2) * ((j + 1) * (j + 2 + 1)) < (j + 2) * ((j + 2) * (j + 2)) :=
    Nat.mul_lt_mul_of_pos_left hquad (by omega)
  have el : (j + 1) * (j + 2) * (j + 2 + 1) = (j + 2) * ((j + 1) * (j + 2 + 1)) := by
    rw [Nat.mul_comm (j + 1) (j + 2), Nat.mul_assoc]
  have er : (j + 2) * (j + 2) * (j + 2) = (j + 2) * ((j + 2) * (j + 2)) :=
    Nat.mul_assoc _ _ _
  rw [el, er]
  exact hmul

private theorem cube_tele_from_three_eq {n : Nat} (hn : 3 ≤ n) :
    ratEq
      (ratAdd ⟨n * (n + 1) - 6, 12 * n * (n + 1)⟩ ⟨1, n * (n + 1) * (n + 2)⟩)
      ⟨(n + 1) * (n + 2) - 6, 12 * (n + 1) * (n + 2)⟩ := by
  have hd : ∃ d, n = d + 3 := ⟨n - 3, by omega⟩
  obtain ⟨d, rfl⟩ := hd
  unfold ratEq ratAdd
  dsimp only
  have s1 : (d + 3) * (d + 3 + 1) - 6 = d * d + 7 * d + 6 := by
    have he : (d + 3) * (d + 3 + 1) = (d * d + 7 * d + 6) + 6 := by
      simp only [Nat.mul_add, Nat.mul_comm]
      omega
    rw [he]; omega
  have s2 : (d + 3 + 1) * (d + 3 + 2) - 6 = d * d + 9 * d + 14 := by
    have he : (d + 3 + 1) * (d + 3 + 2) = (d * d + 9 * d + 14) + 6 := by
      simp only [Nat.mul_add, Nat.mul_comm]
      omega
    rw [he]; omega
  rw [s1, s2, Nat.one_mul]
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one]
  simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  simp only [← Nat.mul_assoc]
  omega

theorem cubeRangeSum_from_three_lt_tele (len : Nat) :
    ratLt (cubeRangeSum 3 len)
      ⟨(3 + len) * (3 + len + 1) - 6, 12 * (3 + len) * (3 + len + 1)⟩ := by
  induction len with
  | zero =>
      unfold cubeRangeSum unitCube ratLt
      dsimp only
      decide
  | succ len' ih =>
      unfold cubeRangeSum
      let S := cubeRangeSum 3 len'
      let n := 3 + len'
      have hS_den : 0 < S.den := cubeRangeSum_den_pos (by omega) len'
      have hu_den : 0 < (unitCube (n + 1)).den := unitCube_den_pos (by omega)
      have hb1_den : 0 < 12 * n * (n + 1) := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
      have hb2_den : 0 < n * (n + 1) * (n + 2) := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
      have hterm : ratLt (unitCube (n + 1)) ⟨1, n * (n + 1) * (n + 2)⟩ := by
        have h1 := unitCube_lt_upper_tele_term (k := n + 1) (by omega)
        have hsub : n + 1 - 1 = n := by omega
        rw [hsub] at h1
        exact h1
      have hsum := ratAdd_lt_add hS_den hu_den hb1_den hb2_den ih hterm
      have htele := cube_tele_from_three_eq (n := n) (by omega)
      have hend_den : 0 < 12 * (n + 1) * (n + 2) :=
        Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
      have hres := ratLt_of_lt_of_eq hend_den hsum htele
      have hex1 : 3 + (len' + 1) = n + 1 := by omega
      have hex2 : 3 + (len' + 1) + 1 = n + 2 := by omega
      rw [hex2, hex1]
      exact hres

theorem cubeRangeSum_from_three_lt_one_twelfth (len : Nat) :
    ratLt (cubeRangeSum 3 len) ⟨1, 12⟩ := by
  have h1 := cubeRangeSum_from_three_lt_tele len
  let n := 3 + len
  have h2 : ratLt ⟨n * (n + 1) - 6, 12 * n * (n + 1)⟩ ⟨1, 12⟩ := by
    unfold ratLt
    dsimp only
    rw [Nat.one_mul, Nat.mul_assoc 12 n (n + 1), Nat.mul_comm 12 (n * (n + 1))]
    have hn12 : 12 ≤ n * (n + 1) := Nat.mul_le_mul (by omega : 3 ≤ n) (by omega : 4 ≤ n + 1)
    omega
  exact ratLt_trans (by decide : 0 < (⟨1, 12⟩ : PosRat).den) h1 h2

theorem cube_decoy_one_tenth_refutation (len : Nat) :
    ratLt ⟨1, 10⟩ (ratAdd (unitCube 2) (unitCube 3)) ∧
    ratLt ⟨1, 10⟩ (unitCube 2) ∧
    ratLt ⟨1, 10⟩ (unitCube 1) ∧
    ratLt (cubeRangeSum 3 len) ⟨1, 10⟩ := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  have h12 := cubeRangeSum_from_three_lt_one_twelfth len
  exact ratLt_trans (by decide : 0 < (⟨1, 10⟩ : PosRat).den) h12 (by decide)

/-! ### Exact Finite Greedy Termination, Collision, Prefix & Non-Greedy Certificates -/

theorem cert_term_one_quarter : greedyUsedRem [] 1 4 0 = ⟨0, 1⟩ :=
  certifyGreedyTrace_sound (roots := [2]) (by decide)

theorem cert_term_one_ninth : greedyUsedRem [] 1 9 0 = ⟨0, 1⟩ :=
  certifyGreedyTrace_sound (roots := [3]) (by decide)

theorem cert_term_five_sixteenths : greedyUsedRem [] 5 16 1 = ⟨0, 1⟩ :=
  certifyGreedyTrace_sound (roots := [2, 4]) (by decide)

theorem cert_term_one_twentieth : greedyUsedRem [] 1 20 1 = ⟨0, 1⟩ :=
  certifyGreedyTrace_sound (roots := [5, 10]) (by decide)

theorem cert_term_five_eighteenths : greedyUsedRem [] 5 18 1 = ⟨0, 1⟩ :=
  certifyGreedyTrace_sound (roots := [2, 6]) (by decide)

theorem cert_term_three_tenths : greedyUsedRem [] 3 10 2 = ⟨0, 1⟩ :=
  certifyGreedyTrace_sound (roots := [2, 5, 10]) (by decide)

theorem cert_term_seven_eighteenths : greedyUsedRem [] 7 18 2 = ⟨0, 1⟩ :=
  certifyGreedyTrace_sound (roots := [2, 3, 6]) (by decide)

theorem cert_term_three_twentieths : greedyUsedRem [] 3 20 3 = ⟨0, 1⟩ :=
  certifyGreedyTrace_sound (roots := [3, 6, 10, 30]) (by decide)

theorem cert_term_five_twentyfourths : greedyUsedRem [] 5 24 3 = ⟨0, 1⟩ :=
  certifyGreedyTrace_sound (roots := [3, 4, 6, 12]) (by decide)

theorem cert_term_eleven_twentyfourths : greedyUsedRem [] 11 24 4 = ⟨0, 1⟩ :=
  certifyGreedyTrace_sound (roots := [2, 3, 4, 6, 12]) (by decide)

theorem cert_term_two_fifths : greedyUsedRem [] 2 5 4 = ⟨0, 1⟩ :=
  certifyGreedyTrace_sound (roots := [2, 3, 6, 10, 30]) (by decide)

theorem cert_term_one_sixth : greedyUsedRem [] 1 6 4 = ⟨0, 1⟩ :=
  certifyGreedyTrace_sound (roots := [3, 5, 9, 18, 90]) (by decide)

theorem cert_term_five_twelfths : greedyUsedRem [] 5 12 5 = ⟨0, 1⟩ :=
  certifyGreedyTrace_sound (roots := [2, 3, 5, 9, 18, 90]) (by decide)

theorem cert_term_one_eighth : greedyUsedRem [] 1 8 5 = ⟨0, 1⟩ :=
  certifyGreedyTrace_sound (roots := [3, 9, 26, 126, 1036, 121212]) (by decide)

theorem cert_term_three_eighths : greedyUsedRem [] 3 8 6 = ⟨0, 1⟩ :=
  certifyGreedyTrace_sound (roots := [2, 3, 9, 26, 126, 1036, 121212]) (by decide)

theorem cert_term_three_sixteenths : greedyUsedRem [] 3 16 6 = ⟨0, 1⟩ :=
  certifyGreedyTrace_sound (roots := [3, 4, 9, 26, 126, 1036, 121212]) (by decide)

theorem cert_term_seven_sixteenths : greedyUsedRem [] 7 16 7 = ⟨0, 1⟩ :=
  certifyGreedyTrace_sound (roots := [2, 3, 4, 9, 26, 126, 1036, 121212]) (by decide)

theorem cert_term_shifted_five_quarters : greedyUsedRem [] 5 4 1 = ⟨0, 1⟩ :=
  certifyGreedyTrace_sound (roots := [1, 2]) (by decide)

theorem cert_term_shifted_seven_fifths : greedyUsedRem [] 7 5 5 = ⟨0, 1⟩ :=
  certifyGreedyTrace_sound (roots := [1, 2, 3, 6, 10, 30]) (by decide)

theorem cert_term_shifted_seventeen_twelfths : greedyUsedRem [] 17 12 6 = ⟨0, 1⟩ :=
  certifyGreedyTrace_sound (roots := [1, 2, 3, 5, 9, 18, 90]) (by decide)

theorem cert_term_shifted_eleven_eighths : greedyUsedRem [] 11 8 7 = ⟨0, 1⟩ :=
  certifyGreedyTrace_sound (roots := [1, 2, 3, 9, 26, 126, 1036, 121212]) (by decide)

/-- Negative Control NC2 & NC7 Witness: on `x = 1/2`, the first five greedy step transitions
produce reduced numerators `[1, 5, 11, 131, 31]`, refuting Fibonacci numerator descent `p_{t+1} < p_t`. -/
theorem cert_half_numerator_nondescent :
    certifyMinRoot 1 2 [] 2 = true ∧
    certifyMinRoot 1 4 [4] 3 = true ∧
    certifyMinRoot 5 36 [9, 4] 4 = true ∧
    certifyMinRoot 11 144 [16, 9, 4] 5 = true ∧
    certifyMinRoot 131 3600 [25, 16, 9, 4] 6 = true ∧
    (131 * 36 - 3600) / Nat.gcd (131 * 36 - 3600) (3600 * 36) = 31 := by
  decide

/-- Negative Control NC6 Witness: `x = 2/9 < 1/4` collides at step 1 if distinctness is omitted
(`2/9 - 1/9 = 1/9`, `ceilSqrtRatio 1 9 = 3` repeats `3^2 = 9`, whereas `greedyUsedRem` picks `4^2 = 16`
leaving `7/144`), proving `1/9` (`m >= 4`) is the sharp memoryless collision-free threshold! -/
theorem cert_sharp_threshold_two_ninths_collision :
    ratLt ⟨2, 9⟩ ⟨1, 4⟩ ∧
    ceilSqrtRatio 2 9 = 3 ∧
    ceilSqrtRatio 1 9 = 3 ∧
    greedyUsedRem [] 2 9 0 = ⟨1, 9⟩ ∧
    greedyUsedRem [] 2 9 1 = ⟨7, 144⟩ := by
  decide

/-- Yi Yu (Dec 2026) Two-Term `N = 80 = 5 * 4^2` Unit-Fraction Greedy Prefix Certificate:
`1 / 80 = 1 / 10^2 + 1 / 20^2` (2-term shortest representation), yet greedy step 0 picks `9^2 = 81`
leaving unit fraction `1 / 6480`, and step 1 picks `81^2 = 6561` leaving unit fraction `1 / 524880`. -/
theorem cert_yiyu_n80_two_step_unit_prefix :
    ratEq (ratAdd (unitSq 10) (unitSq 20)) ⟨1, 80⟩ ∧
    certifyMinRoot 1 80 [] 9 = true ∧
    1 * 81 - 80 = 1 ∧ 80 * 81 = 6480 ∧
    certifyMinRoot 1 6480 [81] 81 = true ∧
    (1 * 6561 - 6480) / Nat.gcd (1 * 6561 - 6480) (6480 * 6561) = 1 ∧
    (6480 * 6561) / Nat.gcd (1 * 6561 - 6480) (6480 * 6561) = 524880 := by
  decide

/-- Graham (1964, Pacific J. Math. 14, p. 92) explicit 7-term smooth square representation of `1 / 3`:
`1/3 = 1/2^2 + 1/4^2 + 1/10^2 + 1/12^2 + 1/20^2 + 1/30^2 + 1/60^2` (common denominator `3600`). -/
theorem cert_graham_1964_one_third_seven_squares :
    900 + 225 + 36 + 25 + 9 + 4 + 1 = 1200 ∧
    1200 * 3 = 3600 ∧
    2 * 2 * 900 = 3600 ∧
    4 * 4 * 225 = 3600 ∧
    10 * 10 * 36 = 3600 ∧
    12 * 12 * 25 = 3600 ∧
    20 * 20 * 9 = 3600 ∧
    30 * 30 * 4 = 3600 ∧
    60 * 60 * 1 = 3600 := by
  decide

/-- Graham (1964, Pacific J. Math. 14, p. 92) explicit 10-term smooth square representation of `1 / 2`:
`1/2 = 1/2^2 + 1/3^2 + 1/4^2 + 1/5^2 + 1/6^2 + 1/15^2 + 1/18^2 + 1/36^2 + 1/60^2 + 1/180^2`
(common denominator `32400 = 180^2`), branching from greedy after `31 / 3600` (`m = 15` vs greedy `m = 11`). -/
theorem cert_graham_1964_one_half_ten_squares :
    8100 + 3600 + 2025 + 1296 + 900 + 144 + 100 + 25 + 9 + 1 = 16200 ∧
    16200 * 2 = 32400 ∧
    15 * 15 * 144 = 32400 ∧
    18 * 18 * 100 = 32400 ∧
    36 * 36 * 25 = 32400 ∧
    60 * 60 * 9 = 32400 ∧
    180 * 180 * 1 = 32400 ∧
    certifyMinRoot 31 3600 [36, 25, 16, 9, 4] 11 = true := by
  decide

end Erdos282GreedySquareEgyptianCore
