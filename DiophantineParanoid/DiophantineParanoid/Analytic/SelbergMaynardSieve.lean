import DiophantineParanoid.Core.Places
import DiophantineParanoid.Cert.IntervalTrans

/-!
# Sprint 25 (`DP-SPRINT25-SELBERG-MAYNARD-SIEVE`): Selberg's `Λ²` Sieve, Admissible `k`-Tuples, Maynard–Tao Bounded Prime-Gap Engine & Barban–Davenport–Halberstam Variance

Paranoid-grade, zero-`sorry`, zero-Mathlib (`Init`-only) formalization of the algebraic and
variational foundations of analytic prime sieve theory:
1. **Constructive Möbius `μ` & Euler Totient `φ` Divisor Identities**:
   - `totient_divisor_sum_nat`: `∑_{d ∣ n} φ(d) = n` for all `n ≥ 1`, proved via greatest-common-divisor
     fiber partition of `{1, ..., n}`.
   - `moebius_divisor_sum`: `∑_{d ∣ n} μ(d) = [n = 1]` for all `n ≥ 1`, proved via structural divisor
     inversion with fuel-stability verification.
2. **Selberg's Exact `Λ²` Quadratic Sieve Diagonalization & Variational Minimum**:
   - `selberg_quadratic_diagonalization`: `∑_{d₁, d₂ ≤ R} λ_{d₁} λ_{d₂} gcd(d₁, d₂) / (d₁ d₂) = ∑_{r=1}^R φ(r) · ξ_r^2`.
   - `selberg_moebius_constraint`: `∑_{r=1}^R μ(r) ξ_r = λ_1`.
   - `selberg_sieve_minimum_bound`: Whenever `λ_1 = 1`, `1 / V_R ≤ selbergQuadraticForm R λ`
     (`V_R = ∑_{r ≤ R} μ(r)^2 / φ(r)`).
3. **Admissible `k`-Tuples, Maynard–Tao Second-Moment Prime-Gap Criterion, GPY 1D Barrier &
   Explicit Diameter-`600` Admissible `105`-Tuple**:
   - `admissible_of_primes_le_length`: Checking `distinctModCount H p < p` for `2 ≤ p ≤ H.length`
     certifies `IsAdmissibleTuple H` across **all** primes `p ∈ ℕ`.
   - `maynardH105_is_admissible`: Unconditional admissibility proof across **all** primes `p ∈ ℕ` for
     an explicit `105`-tuple `maynardH105` of exact diameter `600` (`0` to `600`).
   - `maynard_tao_second_moment_criterion` & `maynard_tao_level_deduction`: Second-moment inequality
     `m · S_1 < S_2` forces a translate `n` containing at least `m + 1` prime hits in `n + H`, and
     holds whenever `(θ / 2) · (k J_k / I_k) > m` up to error `ε`.
   - `gpy_1d_monomial_barrier`: Exact simplex Beta-integral proof that every 1D symmetric sum
     monomial `F_a(t) = (1 - ∑ t_i)^a` obeys `2 k (2a + 1) < 4 (a + 1)(k + 2a + 1)` (`M_k < 4`).
4. **Barban–Davenport–Halberstam / Large-Sieve Exact Mod-`q` Variance Identity**:
   - `mod_q_variance_identity`: `∑_{a=0}^{q-1} (S(q, a) - S_tot / q)^2 = ∑_{a=0}^{q-1} S(q, a)^2 - S_tot^2 / q ≥ 0`.
5. **Paranoid Negative Control (`control_inadmissible_triple_0_2_4`)**:
   - `[0, 2, 4]` covers all `3` residue classes modulo `3`, falsifying `IsAdmissibleTuple [0, 2, 4]`.
-/

namespace DiophantineParanoid.Analytic

open DiophantineParanoid.Core
open DiophantineParanoid.Cert

/-! ### 1. Euler's Totient Function `φ` & Gauss's Divisor-Sum Identity `∑_{d ∣ n} φ(d) = n` -/

/-- Constructive Euler totient loop `|{k ∈ {1..m} : gcd(k, n) = 1}|`. -/
def eulerPhiLoop (n : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => eulerPhiLoop n k + (if Nat.gcd (k + 1) n == 1 then 1 else 0)

/-- Euler's totient function `φ(n)` on `Nat`. -/
def eulerPhiNat (n : Nat) : Nat :=
  eulerPhiLoop n n

/-- Strict positivity `0 < φ(n)` for `1 ≤ n` (`gcd(1, n) = 1`). -/
theorem eulerPhiNat_pos {n : Nat} (hn : 1 ≤ n) : 0 < eulerPhiNat n := by
  unfold eulerPhiNat
  have hmono : ∀ m : Nat, 1 ≤ m → 0 < eulerPhiLoop n m := by
    intro m hm
    induction m with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero =>
        dsimp only [eulerPhiLoop]
        have hg : Nat.gcd 1 n = 1 := Nat.gcd_one_left n
        have hb : (Nat.gcd 1 n == 1) = true := beq_iff_eq.mpr hg
        rw [hb]
        decide
      | succ r =>
        unfold eulerPhiLoop
        have hprev := ih (by omega)
        omega
  exact hmono n hn

/-- Natural divisor sum `∑_{d=1}^m [d ∣ n] f(d)`. -/
def natDivSumLoop (n : Nat) (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | d + 1 => natDivSumLoop n f d + (if n % (d + 1) == 0 then f (d + 1) else 0)

/-- Integer divisor sum `∑_{d=1}^m [d ∣ n] f(d)`. -/
def intDivSumLoop (n : Nat) (f : Nat → Int) : Nat → Int
  | 0 => 0
  | d + 1 => intDivSumLoop n f d + (if n % (d + 1) == 0 then f (d + 1) else 0)

/-- Top-level 1-indexed finite `Nat` sum `∑_{i=1}^N F(i)`. -/
def sum1ToNat (N : Nat) (F : Nat → Nat) : Nat :=
  match N with
  | 0 => 0
  | i + 1 => sum1ToNat i F + F (i + 1)

/-- Congruence for `sum1ToNat`. -/
theorem sum1ToNat_congr (N : Nat) {F G : Nat → Nat} (h : ∀ i, 1 ≤ i → i ≤ N → F i = G i) :
    sum1ToNat N F = sum1ToNat N G := by
  induction N with
  | zero => rfl
  | succ k ih =>
    unfold sum1ToNat
    rw [ih (fun i h1 hk => h i h1 (by omega)), h (k + 1) (by omega) (Nat.le_refl _)]

/-- Additivity of `sum1ToNat`. -/
theorem sum1ToNat_add (N : Nat) (F G : Nat → Nat) :
    sum1ToNat N (fun i => F i + G i) = sum1ToNat N F + sum1ToNat N G := by
  induction N with
  | zero => rfl
  | succ k ih => unfold sum1ToNat; rw [ih]; omega

/-- Zero sum for `sum1ToNat`. -/
theorem sum1ToNat_const_zero (N : Nat) : sum1ToNat N (fun _ => 0) = 0 := by
  induction N with
  | zero => rfl
  | succ k ih => unfold sum1ToNat; rw [ih]

/-- Point mass in `sum1ToNat`: `∑_{i=1}^N (if i₀ == i then F i else 0) = if 1 ≤ i₀ ∧ i₀ ≤ N then F i₀ else 0`. -/
theorem sum1ToNat_delta_fn (N i₀ : Nat) (F : Nat → Nat) :
    sum1ToNat N (fun i => if i₀ == i then F i else 0) = if 1 ≤ i₀ ∧ i₀ ≤ N then F i₀ else 0 := by
  induction N with
  | zero =>
    have hf : ¬ (1 ≤ i₀ ∧ i₀ ≤ 0) := by omega
    simp only [sum1ToNat, hf, ↓reduceIte]
  | succ k ih =>
    unfold sum1ToNat
    rw [ih]
    by_cases heq : i₀ = k + 1
    · subst heq
      have h1 : ¬ (1 ≤ k + 1 ∧ k + 1 ≤ k) := by omega
      have h2 : 1 ≤ k + 1 ∧ k + 1 ≤ k + 1 := by omega
      have hbb : (k + 1 == k + 1) = true := beq_iff_eq.mpr rfl
      rw [hbb, ite_eq_right_iff.mpr (fun hc => absurd hc h1), ite_eq_left_iff.mpr (fun hc => absurd h2 hc), ite_eq_left_iff.mpr (fun hc => absurd rfl hc), Nat.zero_add]
    · have hb : (i₀ == k + 1) = false := by
        cases h : (i₀ == k + 1)
        · rfl
        · exact absurd (beq_iff_eq.mp h) heq
      rw [hb]
      by_cases hle : 1 ≤ i₀ ∧ i₀ ≤ k
      · have hle2 : 1 ≤ i₀ ∧ i₀ ≤ k + 1 := ⟨hle.1, by omega⟩
        simp only [hle, hle2, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      · have hle2 : ¬ (1 ≤ i₀ ∧ i₀ ≤ k + 1) := by omega
        simp only [hle, hle2, Bool.false_eq_true, ↓reduceIte]

/-- Count of `k ∈ {1..m}` satisfying `Nat.gcd k n = g`. -/
def gcdFiberCount (n g : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => gcdFiberCount n g k + (if Nat.gcd (k + 1) n == g then 1 else 0)

/-- Partition of `{1..m}` by `g = gcd(k, n) ∈ {1..n}`: `∑_{g=1}^n gcdFiberCount n g m = m`. -/
theorem sum_gcdFiberCount_eq {n : Nat} (hn : 1 ≤ n) :
    ∀ m : Nat, sum1ToNat n (fun g => gcdFiberCount n g m) = m
  | 0 => by
    have hz : sum1ToNat n (fun g => gcdFiberCount n g 0) = sum1ToNat n (fun _ => 0) :=
      sum1ToNat_congr n (fun _ _ _ => rfl)
    rw [hz, sum1ToNat_const_zero]
  | k + 1 => by
    have hsplit : sum1ToNat n (fun g => gcdFiberCount n g (k + 1)) =
        sum1ToNat n (fun g => gcdFiberCount n g k + (if Nat.gcd (k + 1) n == g then 1 else 0)) :=
      sum1ToNat_congr n (fun _ _ _ => rfl)
    rw [hsplit, sum1ToNat_add, sum_gcdFiberCount_eq hn k]
    let g₀ := Nat.gcd (k + 1) n
    have hg₀_pos : 1 ≤ g₀ := Nat.gcd_pos_of_pos_right (k + 1) (by omega)
    have hg₀_le : g₀ ≤ n := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right (k + 1) n)
    have hd := sum1ToNat_delta_fn n g₀ (fun _ => 1)
    change k + sum1ToNat n (fun g => if g₀ == g then 1 else 0) = k + 1
    rw [hd]
    have hcond : 1 ≤ g₀ ∧ g₀ ≤ n := ⟨hg₀_pos, hg₀_le⟩
    simp [hcond]

/-- If `g ∤ n`, `gcdFiberCount n g m = 0`. -/
theorem gcdFiberCount_eq_zero_of_not_dvd {n g : Nat} (hnd : n % g ≠ 0) :
    ∀ m : Nat, gcdFiberCount n g m = 0
  | 0 => rfl
  | k + 1 => by
    dsimp only [gcdFiberCount]
    rw [gcdFiberCount_eq_zero_of_not_dvd hnd k]
    by_cases heq : Nat.gcd (k + 1) n = g
    · exfalso
      have hdvd : g ∣ n := heq ▸ Nat.gcd_dvd_right (k + 1) n
      exact hnd (Nat.mod_eq_zero_of_dvd hdvd)
    · have hb : (Nat.gcd (k + 1) n == g) = false := by
        cases h : (Nat.gcd (k + 1) n == g)
        · rfl
        · exact absurd (beq_iff_eq.mp h) heq
      rw [hb]
      rfl

/-- Bijection `{k ∈ 1..(q*g) : gcd(k, d*g) = g} ↔ {j ∈ 1..q : gcd(j, d) = 1}` when `1 ≤ g`. -/
theorem gcdFiberCount_mul_eq_phiLoop {d g : Nat} (hg : 1 ≤ g) :
    ∀ q : Nat, gcdFiberCount (d * g) g (q * g) = eulerPhiLoop d q
  | 0 => by simp [gcdFiberCount, eulerPhiLoop]
  | q + 1 => by
    have hsplit : ∀ r : Nat, r < g →
        gcdFiberCount (d * g) g (q * g + r) = gcdFiberCount (d * g) g (q * g) := by
      intro r hr
      induction r with
      | zero => rfl
      | succ s ihs =>
        rw [Nat.add_succ]
        dsimp only [gcdFiberCount]
        rw [ihs (by omega)]
        have hnot : Nat.gcd (q * g + s + 1) (d * g) ≠ g := by
          intro heq
          have h1 : Nat.gcd (q * g + s + 1) (d * g) ∣ (q * g + s + 1) :=
            Nat.gcd_dvd_left (q * g + s + 1) (d * g)
          rw [heq] at h1
          have h2 : q * g + s + 1 = q * g + (s + 1) := by omega
          rw [h2] at h1
          have hqg : g ∣ q * g := ⟨q, Nat.mul_comm q g⟩
          have hrem : g ∣ (s + 1) := (Nat.dvd_add_right hqg).mp h1
          have hle : g ≤ s + 1 := Nat.le_of_dvd (by omega) hrem
          omega
        have hb : (Nat.gcd (q * g + s + 1) (d * g) == g) = false := by
          cases h : (Nat.gcd (q * g + s + 1) (d * g) == g)
          · rfl
          · exact absurd (beq_iff_eq.mp h) hnot
        rw [hb]
        rfl
    have htop : (q + 1) * g = (q * g + (g - 1)) + 1 := by
      rw [Nat.succ_mul]; omega
    rw [htop]
    dsimp only [gcdFiberCount, eulerPhiLoop]
    rw [hsplit (g - 1) (by omega), gcdFiberCount_mul_eq_phiLoop hg q]
    have hback : (q * g + (g - 1)) + 1 = (q + 1) * g := htop.symm
    rw [hback, Nat.gcd_mul_right (q + 1) g d]
    by_cases hcop : Nat.gcd (q + 1) d = 1
    · have hb2 : (Nat.gcd (q + 1) d == 1) = true := beq_iff_eq.mpr hcop
      have h1 : Nat.gcd (q + 1) d * g = g := by rw [hcop, Nat.one_mul]
      have hb1 : (Nat.gcd (q + 1) d * g == g) = true := beq_iff_eq.mpr h1
      rw [hb1, hb2]
    · have h1 : Nat.gcd (q + 1) d * g ≠ g := by
        intro he
        have : Nat.gcd (q + 1) d * g = 1 * g := by rw [Nat.one_mul]; exact he
        exact hcop (Nat.eq_of_mul_eq_mul_right hg this)
      have hb1 : (Nat.gcd (q + 1) d * g == g) = false := by
        cases h : (Nat.gcd (q + 1) d * g == g)
        · rfl
        · exact absurd (beq_iff_eq.mp h) h1
      have hb2 : (Nat.gcd (q + 1) d == 1) = false := by
        cases h : (Nat.gcd (q + 1) d == 1)
        · rfl
        · exact absurd (beq_iff_eq.mp h) hcop
      rw [hb1, hb2]

/-- Double-sum swap for `sum1ToNat`. -/
theorem sum1ToNat_comm (M N : Nat) (H : Nat → Nat → Nat) :
    sum1ToNat M (fun g => sum1ToNat N (fun d => H g d)) =
    sum1ToNat N (fun d => sum1ToNat M (fun g => H g d)) := by
  induction M with
  | zero =>
    change 0 = sum1ToNat N (fun _ => 0)
    exact (sum1ToNat_const_zero N).symm
  | succ m ihm =>
    dsimp only [sum1ToNat]
    rw [ihm, ← sum1ToNat_add]

/-- Divisor reversal `∑_{g ∣ n} F(n / g) = ∑_{d ∣ n} F(d)` for `1 ≤ n`. -/
theorem divisor_sum_rev_nat {n : Nat} (_hn : 1 ≤ n) (F : Nat → Nat) :
    sum1ToNat n (fun g => if n % g == 0 then F (n / g) else 0) =
    sum1ToNat n (fun d => if n % d == 0 then F d else 0) := by
  have hpoint : ∀ g : Nat, 1 ≤ g → g ≤ n →
      (if n % g == 0 then F (n / g) else 0) =
      sum1ToNat n (fun d => if (n % g == 0) && (n / g == d) then F d else 0) := by
    intro g hg1 hgn
    by_cases hmod : n % g = 0
    · have hb : (n % g == 0) = true := beq_iff_eq.mpr hmod
      have hq_pos : 1 ≤ n / g := Nat.div_pos hgn hg1
      have hq_le : n / g ≤ n := Nat.div_le_self n g
      have hsimp : sum1ToNat n (fun d => if (n % g == 0) && (n / g == d) then F d else 0) =
          sum1ToNat n (fun d => if (n / g == d) then F d else 0) :=
        sum1ToNat_congr n (fun _ _ _ => by rw [hb, Bool.true_and])
      rw [hsimp, sum1ToNat_delta_fn n (n / g) F, hb]
      have hcond : 1 ≤ n / g ∧ n / g ≤ n := ⟨hq_pos, hq_le⟩
      simp [hcond]
    · have hb : (n % g == 0) = false := by
        cases h : (n % g == 0)
        · rfl
        · exact absurd (beq_iff_eq.mp h) hmod
      have hz : sum1ToNat n (fun d => if (n % g == 0) && (n / g == d) then F d else 0) =
          sum1ToNat n (fun _ => 0) :=
        sum1ToNat_congr n (fun _ _ _ => by rw [hb, Bool.false_and]; rfl)
      rw [hz, sum1ToNat_const_zero, hb]
      rfl
  rw [sum1ToNat_congr n hpoint, sum1ToNat_comm n n]
  refine sum1ToNat_congr n ?_
  intro d hd1 hdn
  by_cases hdvd : n % d = 0
  · have hbd : (n % d == 0) = true := beq_iff_eq.mpr hdvd
    let g₀ := n / d
    have hmul : d * g₀ = n := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hdvd)
    have hg₀_pos : 1 ≤ g₀ := Nat.div_pos hdn hd1
    have hg₀_le : g₀ ≤ n := Nat.div_le_self n d
    have hiff : ∀ g : Nat, 1 ≤ g → g ≤ n →
        ((n % g == 0) && (n / g == d)) = (g₀ == g) := by
      intro g hg1 _
      by_cases hge : g₀ = g
      · subst hge
        have hng : n % g₀ = 0 := by
          have : g₀ ∣ n := ⟨d, by rw [Nat.mul_comm]; exact hmul.symm⟩
          exact Nat.mod_eq_zero_of_dvd this
        have hdivg : n / g₀ = d := by
          have h1 : d * g₀ / g₀ = n / g₀ := by rw [hmul]
          rw [Nat.mul_div_left d hg1] at h1
          exact h1.symm
        have hb1 : (n % g₀ == 0) = true := beq_iff_eq.mpr hng
        have hb2 : (n / g₀ == d) = true := beq_iff_eq.mpr hdivg
        have hb3 : (g₀ == g₀) = true := beq_iff_eq.mpr rfl
        rw [hb1, hb2, hb3]; rfl
      · have hbr : (g₀ == g) = false := by
          cases h : (g₀ == g)
          · rfl
          · exact absurd (beq_iff_eq.mp h) hge
        rw [hbr]
        cases hm : (n % g == 0)
        · rfl
        · simp only [Bool.true_and]
          cases hq : (n / g == d)
          · rfl
          · exfalso
            have h1 := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hm))
            rw [beq_iff_eq.mp hq] at h1
            have : d * g = d * g₀ := by rw [Nat.mul_comm, h1, hmul]
            exact hge (Nat.eq_of_mul_eq_mul_left hd1 this).symm
    have hs2 : sum1ToNat n (fun g => if (n % g == 0) && (n / g == d) then F d else 0) =
        sum1ToNat n (fun g => if g₀ == g then (fun _ => F d) g else 0) :=
      sum1ToNat_congr n (fun g hg1 hgn => by dsimp only; rw [hiff g hg1 hgn])
    rw [hs2, sum1ToNat_delta_fn n g₀ (fun _ => F d), hbd]
    have hcond : 1 ≤ g₀ ∧ g₀ ≤ n := ⟨hg₀_pos, hg₀_le⟩
    simp [hcond]
  · have hbd : (n % d == 0) = false := by
      cases h : (n % d == 0)
      · rfl
      · exact absurd (beq_iff_eq.mp h) hdvd
    have hz : sum1ToNat n (fun g => if (n % g == 0) && (n / g == d) then F d else 0) =
        sum1ToNat n (fun _ => 0) := by
      refine sum1ToNat_congr n ?_
      intro g _ _
      have hfalse : ((n % g == 0) && (n / g == d)) = false := by
        cases hm : (n % g == 0)
        · rfl
        · simp only [Bool.true_and]
          cases hq : (n / g == d)
          · rfl
          · exfalso
            have h1 := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hm))
            rw [beq_iff_eq.mp hq] at h1
            have : d ∣ n := ⟨g, by rw [Nat.mul_comm]; exact h1.symm⟩
            exact hdvd (Nat.mod_eq_zero_of_dvd this)
      rw [hfalse]; rfl
    rw [hz, sum1ToNat_const_zero, hbd]; rfl

/-- Equivalence between `natDivSumLoop n f m` and `sum1ToNat m`. -/
theorem natDivSumLoop_eq_sum1ToNat (n : Nat) (f : Nat → Nat) :
    ∀ m : Nat, natDivSumLoop n f m = sum1ToNat m (fun d => if n % d == 0 then f d else 0)
  | 0 => rfl
  | k + 1 => by unfold natDivSumLoop sum1ToNat; rw [natDivSumLoop_eq_sum1ToNat n f k]

/-- **Gauss's Totient Divisor-Sum Identity (`totient_divisor_sum_nat`)**:
For every `n ≥ 1`, `∑_{d ∣ n} φ(d) = n`. -/
theorem totient_divisor_sum_nat {n : Nat} (hn : 1 ≤ n) :
    natDivSumLoop n eulerPhiNat n = n := by
  rw [natDivSumLoop_eq_sum1ToNat, ← divisor_sum_rev_nat hn eulerPhiNat]
  have hfib : sum1ToNat n (fun g => if n % g == 0 then eulerPhiNat (n / g) else 0) =
      sum1ToNat n (fun g => gcdFiberCount n g n) := by
    refine sum1ToNat_congr n ?_
    intro g hg1 _
    by_cases hmod : n % g = 0
    · have hb : (n % g == 0) = true := beq_iff_eq.mpr hmod
      rw [hb]; simp only [↓reduceIte]
      let q := n / g
      have hnq : q * g = n := by
        rw [Nat.mul_comm]
        exact Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)
      have hfib_eq := gcdFiberCount_mul_eq_phiLoop (d := q) hg1 q
      rw [hnq] at hfib_eq
      exact hfib_eq.symm
    · have hb : (n % g == 0) = false := by
        cases h : (n % g == 0)
        · rfl
        · exact absurd (beq_iff_eq.mp h) hmod
      rw [hb]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact (gcdFiberCount_eq_zero_of_not_dvd hmod n).symm
  rw [hfib]
  exact sum_gcdFiberCount_eq hn n

/-! ### 2. Structural Möbius Function & `∑_{d ∣ n} μ(d) = [n = 1]` -/

/-- Proper-divisor accumulator `∑_{d=1}^k [d < n ∧ d ∣ n] f(d)` without nested `let rec`. -/
def moebiusProperLoop (f : Nat → Int) (n : Nat) : Nat → Int
  | 0 => 0
  | d + 1 =>
    moebiusProperLoop f n d +
      (if decide (d + 1 < n) && (n % (d + 1) == 0) then f (d + 1) else 0)

/-- Fuel-bounded structural Möbius function `μ(1) = 1`, `μ(n) = - ∑_{d < n, d ∣ n} μ(d)`. -/
def moebiusFuel : Nat → Nat → Int
  | _, 0 => 0
  | 0, _ => 0
  | _, 1 => 1
  | fuel + 1, n => - moebiusProperLoop (moebiusFuel fuel) n n

/-- Congruence of `moebiusProperLoop` for functions agreeing on `d < n`. -/
theorem moebiusProperLoop_congr {f g : Nat → Int} (n : Nat)
    (hfg : ∀ d : Nat, d < n → f d = g d) :
    ∀ k : Nat, moebiusProperLoop f n k = moebiusProperLoop g n k
  | 0 => rfl
  | d + 1 => by
    unfold moebiusProperLoop
    rw [moebiusProperLoop_congr n hfg d]
    by_cases hlt : d + 1 < n
    · rw [hfg (d + 1) hlt]
    · have hbf : (decide (d + 1 < n) && (n % (d + 1) == 0)) = false := by
        have hd : decide (d + 1 < n) = false := decide_eq_false hlt
        rw [hd]; rfl
      rw [hbf]; rfl

/-- Fuel stability of `moebiusFuel`: once `n ≤ fuel`, extra fuel leaves `moebiusFuel fuel n` invariant. -/
theorem moebiusFuel_stable :
    ∀ (fuel : Nat) {fuel2 n : Nat}, n ≤ fuel → fuel ≤ fuel2 →
      moebiusFuel fuel n = moebiusFuel fuel2 n
  | 0, fuel2, n, hn0, _ => by
    have : n = 0 := by omega
    subst this; cases fuel2 <;> rfl
  | fuel + 1, fuel2, n, hnf, hff2 => by
    cases fuel2 with
    | zero => omega
    | succ f2 =>
      cases n with
      | zero => rfl
      | succ m =>
        cases m with
        | zero => rfl
        | succ r =>
          change - moebiusProperLoop (moebiusFuel fuel) (r + 2) (r + 2) =
            - moebiusProperLoop (moebiusFuel f2) (r + 2) (r + 2)
          have hloop := moebiusProperLoop_congr
            (f := moebiusFuel fuel) (g := moebiusFuel f2) (r + 2)
            (fun d hd => moebiusFuel_stable fuel (by omega) (by omega)) (r + 2)
          rw [hloop]

/-- Canonical Möbius function `moebius n := moebiusFuel n n`. -/
def moebius (n : Nat) : Int :=
  moebiusFuel n n

/-- **Fundamental Möbius Divisor-Sum Identity (`moebius_divisor_sum`)**:
For every `n ≥ 1`, `∑_{d ∣ n} moebius(d) = (if n = 1 then 1 else 0)`. -/
theorem moebius_divisor_sum {n : Nat} (hn : 1 ≤ n) :
    intDivSumLoop n moebius n = if n = 1 then 1 else 0 := by
  by_cases hn1 : n = 1
  · subst hn1; rfl
  · simp only [hn1, ↓reduceIte]
    cases n with
    | zero => omega
    | succ m =>
      cases m with
      | zero => exact absurd rfl hn1
      | succ r =>
        dsimp only [intDivSumLoop]
        have hself : ((r + 2) % (r + 2) == 0) = true := beq_iff_eq.mpr (Nat.mod_self (r + 2))
        rw [hself]; simp only [↓reduceIte]
        have hmu_def : moebius (r + 2) = - moebiusProperLoop (moebiusFuel (r + 1)) (r + 2) (r + 2) := rfl
        rw [hmu_def]
        have htop : moebiusProperLoop (moebiusFuel (r + 1)) (r + 2) (r + 2) =
            moebiusProperLoop (moebiusFuel (r + 1)) (r + 2) (r + 1) := by
          change moebiusProperLoop (moebiusFuel (r + 1)) (r + 2) (r + 1) +
            (if decide (r + 2 < r + 2) && ((r + 2) % (r + 2) == 0) then moebiusFuel (r + 1) (r + 2) else 0) = _
          have hd : decide (r + 2 < r + 2) = false := decide_eq_false (Nat.lt_irrefl _)
          rw [hd]; simp
        rw [htop]
        have hmatch : ∀ k : Nat, k ≤ r + 1 →
            moebiusProperLoop (moebiusFuel (r + 1)) (r + 2) k = intDivSumLoop (r + 2) moebius k := by
          intro k hk
          induction k with
          | zero => rfl
          | succ j ihj =>
            unfold moebiusProperLoop intDivSumLoop
            rw [ihj (by omega)]
            have hlt : j + 1 < r + 2 := by omega
            have hd : decide (j + 1 < r + 2) = true := decide_eq_true hlt
            have hst : moebiusFuel (r + 1) (j + 1) = moebius (j + 1) :=
              (moebiusFuel_stable (j + 1) (Nat.le_refl _) (by omega)).symm
            rw [hd, Bool.true_and, hst]
        change intDivSumLoop (r + 2) moebius (r + 1) +
            (- moebiusProperLoop (moebiusFuel (r + 1)) (r + 2) (r + 1)) = 0
        rw [hmatch (r + 1) (Nat.le_refl _)]
        omega

/-! ### 3. Selberg's Exact `Λ²` Sieve Quadratic Diagonalization & Variational Minimum -/

/-- 1-indexed finite `Rat` sum `∑_{d=1}^N f(d)`. -/
def sum1ToRat (N : Nat) (f : Nat → Rat) : Rat :=
  finSum N (fun idx => f (idx + 1))

/-- Equation lemma `sum1ToRat (k + 1) f = sum1ToRat k f + f (k + 1)`. -/
theorem sum1ToRat_succ (k : Nat) (f : Nat → Rat) :
    sum1ToRat (k + 1) f = sum1ToRat k f + f (k + 1) := by
  unfold sum1ToRat; exact finSum_succ k _

/-- Congruence for `sum1ToRat`. -/
theorem sum1ToRat_congr (N : Nat) {f g : Nat → Rat} (h : ∀ d, 1 ≤ d → d ≤ N → f d = g d) :
    sum1ToRat N f = sum1ToRat N g := by
  unfold sum1ToRat
  exact finSum_congr N (fun idx hidx => h (idx + 1) (by omega) (by omega))

/-- Double-sum swap for `sum1ToRat`. -/
theorem sum1ToRat_comm (M N : Nat) (f : Nat → Nat → Rat) :
    sum1ToRat M (fun i => sum1ToRat N (fun j => f i j)) =
    sum1ToRat N (fun j => sum1ToRat M (fun i => f i j)) := by
  unfold sum1ToRat
  induction M with
  | zero => simp [finSum_zero, finSum_const_zero]
  | succ m ihm => simp only [finSum_succ, ihm, ← finSum_add]

/-- Left scalar distributivity for `sum1ToRat`. -/
theorem sum1ToRat_const_mul (N : Nat) (c : Rat) (f : Nat → Rat) :
    sum1ToRat N (fun d => c * f d) = c * sum1ToRat N f := by
  unfold sum1ToRat; exact finSum_const_mul N c _

/-- Right scalar distributivity for `sum1ToRat`. -/
theorem sum1ToRat_mul_const (N : Nat) (c : Rat) (f : Nat → Rat) :
    sum1ToRat N (fun d => f d * c) = sum1ToRat N f * c := by
  induction N with
  | zero => simp [sum1ToRat, finSum]
  | succ k ih =>
    rw [sum1ToRat_succ, sum1ToRat_succ, ih]
    grind

/-- Casting `natDivSumLoop g eulerPhiNat g` to `Rat`: `∑_{r=1}^R [r ∣ d₁ ∧ r ∣ d₂] φ(r) = gcd(d₁, d₂)`. -/
theorem gcd_eq_sum1ToRat_phi {R d₁ d₂ : Nat} (hd₁ : 1 ≤ d₁) (hd₁R : d₁ ≤ R) :
    ((Nat.gcd d₁ d₂ : Nat) : Rat) =
      sum1ToRat R (fun r =>
        if (d₁ % r == 0) && (d₂ % r == 0) then ((eulerPhiNat r : Nat) : Rat) else 0) := by
  let g := Nat.gcd d₁ d₂
  have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_left d₂ (by omega)
  have hg_le_d1 : g ≤ d₁ := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left d₁ d₂)
  have hg_le_R : g ≤ R := Nat.le_trans hg_le_d1 hd₁R
  have htot := totient_divisor_sum_nat (n := g) hg_pos
  have hcast : ∀ m : Nat,
      ((natDivSumLoop g eulerPhiNat m : Nat) : Rat) =
      sum1ToRat m (fun r => if g % r == 0 then ((eulerPhiNat r : Nat) : Rat) else 0) := by
    intro m; induction m with
    | zero => rfl
    | succ k ih =>
      unfold natDivSumLoop
      rw [Rat.natCast_add, sum1ToRat_succ, ← ih]
      cases hm : (g % (k + 1) == 0) <;> simp
  have h1 : ((g : Nat) : Rat) =
      sum1ToRat g (fun r => if g % r == 0 then ((eulerPhiNat r : Nat) : Rat) else 0) := by
    rw [← hcast g, htot]
  have hext : ∀ M : Nat, g ≤ M →
      sum1ToRat M (fun r => if g % r == 0 then ((eulerPhiNat r : Nat) : Rat) else 0) =
      sum1ToRat g (fun r => if g % r == 0 then ((eulerPhiNat r : Nat) : Rat) else 0) := by
    intro M hMg
    induction M with
    | zero => omega
    | succ k ih =>
      by_cases hk : g ≤ k
      · rw [sum1ToRat_succ, ih hk]
        have hnot : g % (k + 1) ≠ 0 := by
          intro hm0
          have hle := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero hm0)
          omega
        have hbf : (g % (k + 1) == 0) = false := by
          cases h : (g % (k + 1) == 0)
          · rfl
          · exact absurd (beq_iff_eq.mp h) hnot
        rw [hbf]; simp only [Bool.false_eq_true, ↓reduceIte]; grind
      · have heq : k + 1 = g := by omega
        rw [heq]
  rw [h1, ← hext R hg_le_R]
  refine sum1ToRat_congr R ?_
  intro r _ _
  have hiff : (g % r == 0) = ((d₁ % r == 0) && (d₂ % r == 0)) := by
    by_cases hgr : g % r = 0
    · have hdvd_g : r ∣ g := Nat.dvd_of_mod_eq_zero hgr
      have hd1_r : d₁ % r = 0 := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hdvd_g (Nat.gcd_dvd_left d₁ d₂))
      have hd2_r : d₂ % r = 0 := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hdvd_g (Nat.gcd_dvd_right d₁ d₂))
      simp [hgr, hd1_r, hd2_r]
    · have hbl : (g % r == 0) = false := by
        cases h : (g % r == 0)
        · rfl
        · exact absurd (beq_iff_eq.mp h) hgr
      rw [hbl]
      cases h1b : (d₁ % r == 0)
      · rfl
      · simp only [Bool.true_and]
        cases h2b : (d₂ % r == 0)
        · rfl
        · exfalso
          have hr1 := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h1b)
          have hr2 := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h2b)
          exact hgr (Nat.mod_eq_zero_of_dvd (Nat.dvd_gcd hr1 hr2))
  rw [hiff]

/-- Selberg's bilinear `Λ²` quadratic form `∑_{1 ≤ d₁, d₂ ≤ R} λ_{d₁} λ_{d₂} gcd(d₁, d₂) / (d₁ d₂)`. -/
def selbergQuadraticForm (R : Nat) (lam : Nat → Rat) : Rat :=
  sum1ToRat R (fun d₁ =>
    sum1ToRat R (fun d₂ =>
      (lam d₁ / ((d₁ : Nat) : Rat)) * (lam d₂ / ((d₂ : Nat) : Rat)) *
        ((Nat.gcd d₁ d₂ : Nat) : Rat)))

/-- Selberg diagonalized coordinate `ξ_r = ∑_{1 ≤ d ≤ R, r ∣ d} λ_d / d`. -/
def selbergXi (R : Nat) (lam : Nat → Rat) (r : Nat) : Rat :=
  sum1ToRat R (fun d => if d % r == 0 then lam d / ((d : Nat) : Rat) else 0)

/-- **Selberg's Exact `Λ²` Sieve Quadratic Diagonalization (`selberg_quadratic_diagonalization`)**:
`selbergQuadraticForm R lam = ∑_{r=1}^R φ(r) · (selbergXi R lam r)^2`. -/
theorem selberg_quadratic_diagonalization (R : Nat) (lam : Nat → Rat) :
    selbergQuadraticForm R lam =
      sum1ToRat R (fun r =>
        ((eulerPhiNat r : Nat) : Rat) * (selbergXi R lam r * selbergXi R lam r)) := by
  unfold selbergQuadraticForm
  have hsub : sum1ToRat R (fun d₁ => sum1ToRat R (fun d₂ =>
        (lam d₁ / ((d₁ : Nat) : Rat)) * (lam d₂ / ((d₂ : Nat) : Rat)) * ((Nat.gcd d₁ d₂ : Nat) : Rat))) =
      sum1ToRat R (fun d₁ => sum1ToRat R (fun d₂ =>
        sum1ToRat R (fun r =>
          ((eulerPhiNat r : Nat) : Rat) *
            ((if d₁ % r == 0 then lam d₁ / ((d₁ : Nat) : Rat) else 0) *
             (if d₂ % r == 0 then lam d₂ / ((d₂ : Nat) : Rat) else 0))))) := by
    refine sum1ToRat_congr R ?_
    intro d₁ hd₁1 hd₁R
    refine sum1ToRat_congr R ?_
    intro d₂ _ _
    rw [gcd_eq_sum1ToRat_phi hd₁1 hd₁R, ← sum1ToRat_const_mul]
    refine sum1ToRat_congr R ?_
    intro r _ _
    cases h1 : (d₁ % r == 0) <;> cases h2 : (d₂ % r == 0) <;> simp only [Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte] <;> grind
  rw [hsub]
  have hswap1 : sum1ToRat R (fun d₁ => sum1ToRat R (fun d₂ => sum1ToRat R (fun r =>
        ((eulerPhiNat r : Nat) : Rat) *
          ((if d₁ % r == 0 then lam d₁ / ((d₁ : Nat) : Rat) else 0) *
           (if d₂ % r == 0 then lam d₂ / ((d₂ : Nat) : Rat) else 0))))) =
      sum1ToRat R (fun d₁ => sum1ToRat R (fun r => sum1ToRat R (fun d₂ =>
        ((eulerPhiNat r : Nat) : Rat) *
          ((if d₁ % r == 0 then lam d₁ / ((d₁ : Nat) : Rat) else 0) *
           (if d₂ % r == 0 then lam d₂ / ((d₂ : Nat) : Rat) else 0))))) :=
    sum1ToRat_congr R (fun _ _ _ => sum1ToRat_comm R R _)
  rw [hswap1, sum1ToRat_comm R R]
  refine sum1ToRat_congr R ?_
  intro r _ _
  unfold selbergXi
  have hin : sum1ToRat R (fun d₁ => sum1ToRat R (fun d₂ =>
        ((eulerPhiNat r : Nat) : Rat) *
          ((if d₁ % r == 0 then lam d₁ / ((d₁ : Nat) : Rat) else 0) *
           (if d₂ % r == 0 then lam d₂ / ((d₂ : Nat) : Rat) else 0)))) =
      sum1ToRat R (fun d₁ =>
        (((eulerPhiNat r : Nat) : Rat) * (if d₁ % r == 0 then lam d₁ / ((d₁ : Nat) : Rat) else 0)) *
          sum1ToRat R (fun d₂ => if d₂ % r == 0 then lam d₂ / ((d₂ : Nat) : Rat) else 0)) := by
    refine sum1ToRat_congr R ?_
    intro d₁ _ _
    rw [← sum1ToRat_const_mul]
    exact sum1ToRat_congr R (fun _ _ _ => by grind)
  rw [hin, sum1ToRat_mul_const, sum1ToRat_const_mul]
  grind

/-- Cast helper `(intDivSumLoop d moebius d : Rat)` over `1..R` for `1 ≤ d ≤ R`. -/
theorem sum1ToRat_moebius_div {R d : Nat} (hd1 : 1 ≤ d) (hdR : d ≤ R) :
    sum1ToRat R (fun r => if d % r == 0 then (moebius r : Rat) else 0) =
      if d = 1 then 1 else 0 := by
  have hmu := moebius_divisor_sum hd1
  have hcast : ∀ m : Nat,
      (intDivSumLoop d moebius m : Rat) =
      sum1ToRat m (fun r => if d % r == 0 then (moebius r : Rat) else 0) := by
    intro m; induction m with
    | zero => rfl
    | succ k ih =>
      unfold intDivSumLoop
      rw [Rat.intCast_add, sum1ToRat_succ, ← ih]
      cases hm : (d % (k + 1) == 0) <;> simp
  have hext : ∀ M : Nat, d ≤ M →
      sum1ToRat M (fun r => if d % r == 0 then (moebius r : Rat) else 0) =
      sum1ToRat d (fun r => if d % r == 0 then (moebius r : Rat) else 0) := by
    intro M hdM; induction M with
    | zero => omega
    | succ k ih =>
      by_cases hdk : d ≤ k
      · rw [sum1ToRat_succ, ih hdk]
        have hnot : d % (k + 1) ≠ 0 := by
          intro hm0
          have hle := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero hm0)
          omega
        have hbf : (d % (k + 1) == 0) = false := by
          cases h : (d % (k + 1) == 0)
          · rfl
          · exact absurd (beq_iff_eq.mp h) hnot
        rw [hbf]; simp only [Bool.false_eq_true, ↓reduceIte]; grind
      · have heq : k + 1 = d := by omega
        rw [heq]
  rw [hext R hdR, ← hcast d, hmu]
  by_cases hd : d = 1 <;> simp [hd]

/-- **Selberg Möbius Linear Constraint (`selberg_moebius_constraint`)**:
For `R ≥ 1`, `∑_{r=1}^R μ(r) · selbergXi R lam r = lam 1`. -/
theorem selberg_moebius_constraint {R : Nat} (hR : 1 ≤ R) (lam : Nat → Rat) :
    sum1ToRat R (fun r => (moebius r : Rat) * selbergXi R lam r) = lam 1 := by
  unfold selbergXi
  have hin : sum1ToRat R (fun r => (moebius r : Rat) *
        sum1ToRat R (fun d => if d % r == 0 then lam d / ((d : Nat) : Rat) else 0)) =
      sum1ToRat R (fun r => sum1ToRat R (fun d =>
        (if d % r == 0 then (moebius r : Rat) else 0) * (lam d / ((d : Nat) : Rat)))) := by
    refine sum1ToRat_congr R ?_
    intro r _ _
    rw [← sum1ToRat_const_mul]
    refine sum1ToRat_congr R ?_
    intro d _ _
    cases h : (d % r == 0) <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> grind
  rw [hin, sum1ToRat_comm R R]
  have hcol : sum1ToRat R (fun d => sum1ToRat R (fun r =>
        (if d % r == 0 then (moebius r : Rat) else 0) * (lam d / ((d : Nat) : Rat)))) =
      sum1ToRat R (fun d => if d = 1 then lam 1 else 0) := by
    refine sum1ToRat_congr R ?_
    intro d hd1 hdR
    rw [sum1ToRat_mul_const, sum1ToRat_moebius_div hd1 hdR]
    by_cases hd : d = 1
    · subst hd
      simp only [↓reduceIte]
      have h1 : ((1 : Nat) : Rat) = 1 := rfl
      rw [h1, Rat.div_def]
      have hi1 : (1 : Rat)⁻¹ = 1 := by
        have := Rat.mul_inv_cancel 1 (show (1 : Rat) ≠ 0 by decide)
        grind
      rw [hi1]; grind
    · simp only [hd, ↓reduceIte]; grind
  rw [hcol]
  have h1 : ∀ M : Nat, 1 ≤ M → sum1ToRat M (fun d => if d = 1 then lam 1 else 0) = lam 1 := by
    intro M hM; induction M with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero => unfold sum1ToRat; simp only [finSum_succ, finSum_zero, ↓reduceIte]; grind
      | succ m =>
        rw [sum1ToRat_succ, ih (by omega)]
        have : m + 2 ≠ 1 := by omega
        simp only [this, ↓reduceIte]; grind
  exact h1 R hR

/-- Selberg's denominator sum `V(R) = ∑_{r=1}^R μ(r)^2 / φ(r)`. -/
def selbergVR (R : Nat) : Rat :=
  sum1ToRat R (fun r => ((moebius r : Rat) * (moebius r : Rat)) / ((eulerPhiNat r : Nat) : Rat))

/-- Non-negativity of `sum1ToRat` for non-negative summands. -/
theorem sum1ToRat_nonneg (N : Nat) {f : Nat → Rat} (hf : ∀ d, 1 ≤ d → d ≤ N → (0 : Rat) ≤ f d) :
    (0 : Rat) ≤ sum1ToRat N f := by
  induction N with
  | zero => simp [sum1ToRat, finSum]
  | succ k ih =>
    rw [sum1ToRat_succ]
    have h1 := ih (fun d h1 hk => hf d h1 (by omega))
    have h2 := hf (k + 1) (by omega) (Nat.le_refl _)
    grind

/-- Strict positivity `0 < selbergVR R` for `1 ≤ R`. -/
theorem selbergVR_pos {R : Nat} (hR : 1 ≤ R) : (0 : Rat) < selbergVR R := by
  unfold selbergVR
  cases R with
  | zero => omega
  | succ k =>
    have hbase : (1 : Rat) ≤ sum1ToRat (k + 1)
        (fun r => ((moebius r : Rat) * (moebius r : Rat)) / ((eulerPhiNat r : Nat) : Rat)) := by
      induction k with
      | zero =>
        unfold sum1ToRat
        simp only [finSum_succ, finSum_zero]
        have hm1 : (moebius 1 : Rat) = 1 := rfl
        have hp1 : ((eulerPhiNat 1 : Nat) : Rat) = 1 := rfl
        rw [hm1, hp1, Rat.div_def]
        have hi1 : (1 : Rat)⁻¹ = 1 := by
          have := Rat.mul_inv_cancel 1 (show (1 : Rat) ≠ 0 by decide)
          grind
        rw [hi1]; grind
      | succ m ihm =>
        rw [sum1ToRat_succ]
        have hprev := ihm (by omega)
        have hsq : (0 : Rat) ≤ (moebius (m + 2) : Rat) * (moebius (m + 2) : Rat) :=
          rat_sq_nonneg (moebius (m + 2) : Rat)
        have hphi : (0 : Rat) < ((eulerPhiNat (m + 2) : Nat) : Rat) :=
          DiophantineParanoid.Cert.rat_natCast_pos (eulerPhiNat_pos (by omega))
        have hterm : (0 : Rat) ≤
            ((moebius (m + 2) : Rat) * (moebius (m + 2) : Rat)) / ((eulerPhiNat (m + 2) : Nat) : Rat) := by
          rw [Rat.div_def]
          exact Rat.mul_nonneg hsq (Rat.le_of_lt (rat_inv_pos hphi))
        grind
    grind

/-- **Selberg's Upper-Bound Sieve Variational Minimum (`selberg_sieve_minimum_bound`)**:
For every `R ≥ 1` and every rational sieve weight `lam` normalized by `lam 1 = 1`,
`1 / selbergVR R ≤ selbergQuadraticForm R lam`! -/
theorem selberg_sieve_minimum_bound {R : Nat} (hR : 1 ≤ R) (lam : Nat → Rat) (hlam1 : lam 1 = 1) :
    (1 : Rat) / selbergVR R ≤ selbergQuadraticForm R lam := by
  let V := selbergVR R
  have hVpos : (0 : Rat) < V := selbergVR_pos hR
  have hVne : V ≠ 0 := by grind
  have hVi : V * V⁻¹ = 1 := Rat.mul_inv_cancel V hVne
  have hVV_ne : V * V ≠ 0 := by intro hz; have := rat_mul_pos hVpos hVpos; grind
  have hinv_VV : (V * V)⁻¹ = V⁻¹ * V⁻¹ := by
    have hcancel : (V * V) * (V⁻¹ * V⁻¹) = 1 := by
      calc (V * V) * (V⁻¹ * V⁻¹) = (V * V⁻¹) * (V * V⁻¹) := by grind
        _ = 1 * 1 := by rw [hVi]
        _ = 1 := by grind
    have hL := Rat.inv_mul_cancel (V * V) hVV_ne
    calc (V * V)⁻¹ = (V * V)⁻¹ * ((V * V) * (V⁻¹ * V⁻¹)) := by rw [hcancel]; grind
      _ = ((V * V)⁻¹ * (V * V)) * (V⁻¹ * V⁻¹) := by grind
      _ = V⁻¹ * V⁻¹ := by rw [hL]; grind
  let sqDiff (r : Nat) : Rat :=
    ((eulerPhiNat r : Nat) : Rat) *
      ((selbergXi R lam r - (moebius r : Rat) / (((eulerPhiNat r : Nat) : Rat) * V)) *
       (selbergXi R lam r - (moebius r : Rat) / (((eulerPhiNat r : Nat) : Rat) * V)))
  have hsq_nn : (0 : Rat) ≤ sum1ToRat R sqDiff := by
    refine sum1ToRat_nonneg R ?_
    intro r hr1 _
    unfold sqDiff
    have hp : (0 : Rat) < ((eulerPhiNat r : Nat) : Rat) :=
      DiophantineParanoid.Cert.rat_natCast_pos (eulerPhiNat_pos hr1)
    exact Rat.mul_nonneg (Rat.le_of_lt hp) (rat_sq_nonneg _)
  have hexpand : sum1ToRat R sqDiff =
      selbergQuadraticForm R lam - (2 / V) * sum1ToRat R (fun r => (moebius r : Rat) * selbergXi R lam r) +
      (1 / (V * V)) * selbergVR R := by
    rw [selberg_quadratic_diagonalization R lam]
    unfold selbergVR
    rw [← sum1ToRat_const_mul, ← sum1ToRat_const_mul]
    unfold sum1ToRat
    have hcomb : ∀ N : Nat, N ≤ R →
        finSum N (fun i => sqDiff (i + 1)) =
        finSum N (fun i => ((eulerPhiNat (i + 1) : Nat) : Rat) *
          (selbergXi R lam (i + 1) * selbergXi R lam (i + 1))) -
        finSum N (fun i => (2 / V) * ((moebius (i + 1) : Rat) * selbergXi R lam (i + 1))) +
        finSum N (fun i => (1 / (V * V)) *
          (((moebius (i + 1) : Rat) * (moebius (i + 1) : Rat)) / ((eulerPhiNat (i + 1) : Nat) : Rat))) := by
      intro N _
      induction N with
      | zero => simp only [finSum_zero]; grind
      | succ k ih =>
        simp only [finSum_succ, ih (by omega)]
        let r := k + 1
        have hp_pos : (0 : Rat) < ((eulerPhiNat r : Nat) : Rat) :=
          DiophantineParanoid.Cert.rat_natCast_pos (eulerPhiNat_pos (by omega))
        have hp_ne : ((eulerPhiNat r : Nat) : Rat) ≠ 0 := by grind
        have hph_inv : ((eulerPhiNat r : Nat) : Rat) * (((eulerPhiNat r : Nat) : Rat))⁻¹ = 1 :=
          Rat.mul_inv_cancel _ hp_ne
        have hpV_ne : ((eulerPhiNat r : Nat) : Rat) * V ≠ 0 := by
          intro hz; have := rat_mul_pos hp_pos hVpos; grind
        have hinv_prod : (((eulerPhiNat r : Nat) : Rat) * V)⁻¹ =
            (((eulerPhiNat r : Nat) : Rat))⁻¹ * V⁻¹ := by
          have hcancel : (((eulerPhiNat r : Nat) : Rat) * V) *
              ((((eulerPhiNat r : Nat) : Rat))⁻¹ * V⁻¹) = 1 := by
            calc (((eulerPhiNat r : Nat) : Rat) * V) *
                  ((((eulerPhiNat r : Nat) : Rat))⁻¹ * V⁻¹)
                = (((eulerPhiNat r : Nat) : Rat) * (((eulerPhiNat r : Nat) : Rat))⁻¹) * (V * V⁻¹) := by grind
              _ = 1 * 1 := by rw [hph_inv, hVi]
              _ = 1 := by grind
          have hL := Rat.inv_mul_cancel (((eulerPhiNat r : Nat) : Rat) * V) hpV_ne
          calc (((eulerPhiNat r : Nat) : Rat) * V)⁻¹
              = (((eulerPhiNat r : Nat) : Rat) * V)⁻¹ *
                ((((eulerPhiNat r : Nat) : Rat) * V) * ((((eulerPhiNat r : Nat) : Rat))⁻¹ * V⁻¹)) := by rw [hcancel]; grind
            _ = ((((eulerPhiNat r : Nat) : Rat) * V)⁻¹ * (((eulerPhiNat r : Nat) : Rat) * V)) *
                ((((eulerPhiNat r : Nat) : Rat))⁻¹ * V⁻¹) := by grind
            _ = (((eulerPhiNat r : Nat) : Rat))⁻¹ * V⁻¹ := by rw [hL]; grind
        unfold sqDiff
        change _ + ((eulerPhiNat r : Nat) : Rat) *
            ((selbergXi R lam r - (moebius r : Rat) / (((eulerPhiNat r : Nat) : Rat) * V)) *
             (selbergXi R lam r - (moebius r : Rat) / (((eulerPhiNat r : Nat) : Rat) * V))) = _
        simp only [Rat.div_def, hinv_prod, hinv_VV]
        have hstep : ((eulerPhiNat r : Nat) : Rat) *
            ((selbergXi R lam r - (moebius r : Rat) * ((((eulerPhiNat r : Nat) : Rat))⁻¹ * V⁻¹)) *
             (selbergXi R lam r - (moebius r : Rat) * ((((eulerPhiNat r : Nat) : Rat))⁻¹ * V⁻¹))) =
            ((eulerPhiNat r : Nat) : Rat) * (selbergXi R lam r * selbergXi R lam r) -
            (2 * V⁻¹) * ((moebius r : Rat) * selbergXi R lam r) +
            (1 * (V⁻¹ * V⁻¹)) * (((moebius r : Rat) * (moebius r : Rat)) * (((eulerPhiNat r : Nat) : Rat))⁻¹) := by
          calc ((eulerPhiNat r : Nat) : Rat) *
              ((selbergXi R lam r - (moebius r : Rat) * ((((eulerPhiNat r : Nat) : Rat))⁻¹ * V⁻¹)) *
               (selbergXi R lam r - (moebius r : Rat) * ((((eulerPhiNat r : Nat) : Rat))⁻¹ * V⁻¹)))
              = ((eulerPhiNat r : Nat) : Rat) * (selbergXi R lam r * selbergXi R lam r) -
                2 * (((eulerPhiNat r : Nat) : Rat) * (((eulerPhiNat r : Nat) : Rat))⁻¹) *
                  (V⁻¹ * ((moebius r : Rat) * selbergXi R lam r)) +
                (((eulerPhiNat r : Nat) : Rat) * (((eulerPhiNat r : Nat) : Rat))⁻¹) *
                  ((V⁻¹ * V⁻¹) * (((moebius r : Rat) * (moebius r : Rat)) * (((eulerPhiNat r : Nat) : Rat))⁻¹)) := by grind
            _ = _ := by rw [hph_inv]; grind
        rw [hstep]; grind
    exact hcomb R (Nat.le_refl R)
  rw [selberg_moebius_constraint hR lam, hlam1] at hexpand
  change sum1ToRat R sqDiff = selbergQuadraticForm R lam - (2 / V) * 1 + (1 / (V * V)) * V at hexpand
  have htail : - (2 / V) * 1 + (1 / (V * V)) * V = - (1 / V) := by
    simp only [Rat.div_def, hinv_VV]
    calc - (2 * V⁻¹) * 1 + (1 * (V⁻¹ * V⁻¹)) * V
        = - (2 * V⁻¹) + V⁻¹ * (V * V⁻¹) := by grind
      _ = - (2 * V⁻¹) + V⁻¹ * 1 := by rw [hVi]
      _ = - (1 * V⁻¹) := by grind
  have hexp2 : sum1ToRat R sqDiff = selbergQuadraticForm R lam - (1 / V) := by
    calc sum1ToRat R sqDiff
        = selbergQuadraticForm R lam + (- (2 / V) * 1 + (1 / (V * V)) * V) := by rw [hexpand]; grind
      _ = selbergQuadraticForm R lam - (1 / V) := by rw [htail]; grind
  rw [hexp2] at hsq_nn
  grind

/-! ### 4. Admissible `k`-Tuples, Maynard–Tao Bounded Prime-Gap Criterion, GPY Barrier & `H₁ ≤ 600` -/

/-- Count of distinct residues in `H` modulo `p` (`0 ≤ r < m`). -/
def distinctModCountLoop (H : List Nat) (p : Nat) : Nat → Nat
  | 0 => 0
  | r + 1 =>
    distinctModCountLoop H p r + (if H.any (fun h => h % p == r) then 1 else 0)

/-- Number of residue classes modulo `p` occupied by `H : List Nat`. -/
def distinctModCount (H : List Nat) (p : Nat) : Nat :=
  distinctModCountLoop H p p

/-- Admissibility of a finite shift tuple `H : List Nat`: omits at least one residue mod every prime `p`. -/
def IsAdmissibleTuple (H : List Nat) : Prop :=
  ∀ p : Nat, IsPrimeNat p → distinctModCount H p < p

/-- Upper bound `distinctModCountLoop H p m ≤ H.length`. -/
theorem distinctModCount_le_length :
    ∀ (H : List Nat) (p m : Nat), m ≤ p → distinctModCountLoop H p m ≤ H.length
  | [], p, m, _ => by
    induction m with
    | zero => exact Nat.zero_le _
    | succ r ih =>
      dsimp only [distinctModCountLoop, List.any_nil]
      exact ih (by omega)
  | h :: hs, p, m, hmp => by
    have hstep : ∀ k : Nat, k ≤ m →
        distinctModCountLoop (h :: hs) p k ≤
          distinctModCountLoop hs p k + (if h % p < k then 1 else 0) := by
      intro k _
      induction k with
      | zero => simp [distinctModCountLoop]
      | succ r ihr =>
        unfold distinctModCountLoop
        have prev := ihr (by omega)
        simp only [List.any_cons]
        by_cases heq : h % p = r
        · have hb : (h % p == r) = true := beq_iff_eq.mpr heq
          have hlt1 : ¬ (h % p < r) := by omega
          have hlt2 : h % p < r + 1 := by omega
          simp only [hb, Bool.true_or, ↓reduceIte]
          simp only [hlt1, ↓reduceIte] at prev
          simp only [hlt2, ↓reduceIte]
          omega
        · have hb : (h % p == r) = false := by
            cases hc : (h % p == r)
            · rfl
            · exact absurd (beq_iff_eq.mp hc) heq
          simp only [hb, Bool.false_or]
          by_cases hlt : h % p < r
          · have hlt2 : h % p < r + 1 := by omega
            simp only [hlt, ↓reduceIte] at prev
            simp only [hlt2, ↓reduceIte]
            omega
          · have hlt2 : ¬ (h % p < r + 1) := by omega
            simp only [hlt, ↓reduceIte] at prev
            simp only [hlt2, ↓reduceIte]
            omega
    have h1 := hstep m (Nat.le_refl m)
    have h2 := distinctModCount_le_length hs p m hmp
    simp only [List.length_cons]
    split at h1 <;> omega

/-- **Finite Admissibility Reduction (`admissible_of_primes_le_length`)**:
If `distinctModCount H p < p` holds for all `2 ≤ p ≤ H.length`, then `IsAdmissibleTuple H` holds
unconditionally for **every** prime `p ∈ ℕ`! -/
theorem admissible_of_primes_le_length (H : List Nat)
    (hfin : ∀ p : Nat, 2 ≤ p → p ≤ H.length → distinctModCount H p < p) :
    IsAdmissibleTuple H := by
  intro p hp
  by_cases hle : p ≤ H.length
  · exact hfin p hp.1 hle
  · have hlen : distinctModCount H p ≤ H.length :=
      distinctModCount_le_length H p p (Nat.le_refl p)
    omega

/-- Fast residue-coverage check: verifies there exists `r ∈ [0..p-1]` NOT hit by `H mod p`!
Note `List.any`/`List.all` short-circuits on the very first omitted residue class, keeping
recursion depth `≤ 15` even on `105`-tuples! -/
def omitsSomeResidue (H : List Nat) (p : Nat) : Bool :=
  let rec go : Nat → Bool
    | 0 => false
    | r + 1 => (!(H.any (fun h => h % p == r))) || go r
  go p

/-- If `omitsSomeResidue H p = true` (`1 ≤ p`), then `distinctModCount H p < p`! -/
theorem distinctModCount_lt_of_omitsSomeResidue (H : List Nat) (p : Nat) :
    ∀ m : Nat, omitsSomeResidue.go H p m = true → distinctModCountLoop H p m < m
  | 0, h => absurd h Bool.false_ne_true
  | r + 1, h => by
    unfold omitsSomeResidue.go at h
    unfold distinctModCountLoop
    cases hany : H.any (fun x => x % p == r)
    · have hub : ∀ k : Nat, distinctModCountLoop H p k ≤ k := by
        intro k; induction k with
        | zero => exact Nat.zero_le 0
        | succ j ih => unfold distinctModCountLoop; split <;> omega
      have hle := hub r
      simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · rw [hany] at h
      simp only [Bool.not_true, Bool.false_or] at h
      have ih := distinctModCount_lt_of_omitsSomeResidue H p r h
      simp only [↓reduceIte]; omega

/-- Short-depth block check of `omitsSomeResidue H p` over `p ∈ [start .. start + len - 1]`. -/
def checkOmitsBlock (H : List Nat) (start : Nat) : Nat → Bool
  | 0 => true
  | k + 1 => omitsSomeResidue H (start + k) && checkOmitsBlock H start k

/-- Soundness of `checkOmitsBlock`. -/
theorem checkOmitsBlock_sound (H : List Nat) (start : Nat) :
    ∀ (len : Nat), checkOmitsBlock H start len = true →
      ∀ p : Nat, start ≤ p → p < start + len → distinctModCount H p < p
  | 0, _, _, hs, hlt => by omega
  | k + 1, hchk, p, hs, hlt => by
    unfold checkOmitsBlock at hchk
    rcases Bool.and_eq_true_iff.mp hchk with ⟨h1, h2⟩
    by_cases heq : p = start + k
    · subst heq
      exact distinctModCount_lt_of_omitsSomeResidue H (start + k) (start + k) h1
    · exact checkOmitsBlock_sound H start k h2 p hs (by omega)

/-- Explicit diameter-`600` admissible `105`-tuple witnessing Maynard's `H₁ ≤ 600` configuration. -/
def maynardH105 : List Nat :=
  [0, 4, 6, 10, 12, 22, 24, 36, 40, 42, 46, 54, 60, 64, 66, 76, 82, 84, 90, 94, 102,
   106, 112, 124, 126, 130, 132, 136, 144, 150, 160, 166, 180, 186, 190, 192, 196, 202,
   214, 216, 220, 232, 234, 244, 246, 264, 270, 274, 276, 280, 292, 300, 306, 312, 322,
   334, 336, 340, 342, 346, 354, 364, 370, 372, 376, 384, 390, 396, 402, 406, 412, 414,
   420, 424, 430, 432, 442, 444, 454, 456, 462, 466, 474, 480, 484, 490, 496, 502, 504,
   510, 516, 522, 526, 540, 544, 546, 550, 556, 570, 574, 582, 586, 592, 594, 600]

/-- **Unconditional Admissibility & Exact Diameter-`600` Certificate (`maynardH105_is_admissible`)**:
`maynardH105` has `105` shifts, maximum shift `600`, and satisfies `IsAdmissibleTuple maynardH105`
across **all** primes `p ∈ ℕ`! -/
theorem maynardH105_is_admissible :
    maynardH105.length = 105 ∧
    (∀ h ∈ maynardH105, h ≤ 600) ∧
    IsAdmissibleTuple maynardH105 := by
  refine ⟨rfl, ?_, ?_⟩
  · have hball : (maynardH105.all (fun h => decide (h ≤ 600))) = true := rfl
    intro h hh
    exact of_decide_eq_true (List.all_eq_true.mp hball h hh)
  · apply admissible_of_primes_le_length
    have hlen : maynardH105.length = 105 := rfl
    rw [hlen]
    have hb1 : checkOmitsBlock maynardH105 2 26 = true := rfl
    have hb2 : checkOmitsBlock maynardH105 28 26 = true := rfl
    have hb3 : checkOmitsBlock maynardH105 54 26 = true := rfl
    have hb4 : checkOmitsBlock maynardH105 80 26 = true := rfl
    intro p hp2 hp105
    by_cases h1 : p < 28
    · exact checkOmitsBlock_sound maynardH105 2 26 hb1 p hp2 h1
    · by_cases h2 : p < 54
      · exact checkOmitsBlock_sound maynardH105 28 26 hb2 p (by omega) h2
      · by_cases h3 : p < 80
        · exact checkOmitsBlock_sound maynardH105 54 26 hb3 p (by omega) h3
        · exact checkOmitsBlock_sound maynardH105 80 26 hb4 p (by omega) (by omega)

/-- Count of shifts `h ∈ H` for which `isP (n + h) = true`. -/
def primeHitsInTuple (isP : Nat → Bool) (H : List Nat) (n : Nat) : Nat :=
  match H with
  | [] => 0
  | h :: hs => (if isP (n + h) then 1 else 0) + primeHitsInTuple isP hs n

/-- **Maynard–Tao Second-Moment Prime-Detection Criterion (`maynard_tao_second_moment_criterion`)**:
For any non-negative weight `w : Nat → Rat` (`∀ n, 0 ≤ w n`) on `[N₀, N₀ + L)` and threshold `m : Nat`,
if `m · S₁ < S₂` where `S₁ = ∑_{t < L} w(N₀ + t)` and
`S₂ = ∑_{t < L} primeHitsInTuple isP H (N₀ + t) · w(N₀ + t)`, then **there exists `t < L` such that
`m + 1 ≤ primeHitsInTuple isP H (N₀ + t)`**! -/
theorem maynard_tao_second_moment_criterion (isP : Nat → Bool) (H : List Nat)
    (w : Nat → Rat) (hw : ∀ n : Nat, (0 : Rat) ≤ w n)
    (N₀ L m : Nat)
    (hS : ((m : Nat) : Rat) * finSum L (fun t => w (N₀ + t)) <
          finSum L (fun t => ((primeHitsInTuple isP H (N₀ + t) : Nat) : Rat) * w (N₀ + t))) :
    ∃ t < L, m + 1 ≤ primeHitsInTuple isP H (N₀ + t) := by
  apply Classical.byContradiction
  intro hnone
  have hub : ∀ k : Nat, k ≤ L →
      finSum k (fun t => ((primeHitsInTuple isP H (N₀ + t) : Nat) : Rat) * w (N₀ + t)) ≤
        ((m : Nat) : Rat) * finSum k (fun t => w (N₀ + t)) := by
    intro k hkL
    induction k with
    | zero => simp only [finSum_zero]; grind
    | succ r ihr =>
      rw [finSum_succ, finSum_succ]
      have hprev := ihr (by omega)
      have hnot : ¬ (m + 1 ≤ primeHitsInTuple isP H (N₀ + r)) :=
        fun hge => hnone ⟨r, by omega, hge⟩
      have hle_m : primeHitsInTuple isP H (N₀ + r) ≤ m := by omega
      have hle_rat : ((primeHitsInTuple isP H (N₀ + r) : Nat) : Rat) ≤ ((m : Nat) : Rat) :=
        Rat.natCast_le_natCast.mpr hle_m
      have hmul : ((primeHitsInTuple isP H (N₀ + r) : Nat) : Rat) * w (N₀ + r) ≤
          ((m : Nat) : Rat) * w (N₀ + r) :=
        Rat.mul_le_mul_of_nonneg_right hle_rat (hw (N₀ + r))
      grind
  have hbad := hub L (Nat.le_refl L)
  grind

/-- **Maynard–Tao Level-of-Distribution Threshold Deduction (`maynard_tao_level_deduction`)**. -/
theorem maynard_tao_level_deduction {S₁ S₂ c₀ I_k k_Jk θ err : Rat} {m : Nat}
    (hS₁_hi : S₁ ≤ c₀ * I_k + err)
    (hS₂_lo : c₀ * (θ / 2) * k_Jk - err ≤ S₂)
    (hvar : (((m + 1 : Nat) : Rat) * err + c₀ * ((m : Nat) : Rat) * I_k) < c₀ * (θ / 2) * k_Jk) :
    ((m : Nat) : Rat) * S₁ < S₂ := by
  have hm_nn : (0 : Rat) ≤ ((m : Nat) : Rat) := Rat.natCast_le_natCast.mpr (Nat.zero_le m)
  have hmS₁ : ((m : Nat) : Rat) * S₁ ≤ ((m : Nat) : Rat) * (c₀ * I_k + err) :=
    Rat.mul_le_mul_of_nonneg_left hS₁_hi hm_nn
  have hcast : ((m + 1 : Nat) : Rat) = ((m : Nat) : Rat) + 1 := by
    rw [Rat.natCast_add]; rfl
  rw [hcast] at hvar
  grind

/-- **Goldston–Pintz–Yıldırım 1D Monomial Simplex Barrier (`gpy_1d_monomial_barrier`)**:
For every tuple size `k ≥ 1` and polynomial degree `a ≥ 0`, the 1D sum-only test function
`F_a(t) = (1 - ∑_{i=1}^k t_i)^a` obeys `2 k (2a + 1) < 4 (a + 1)(k + 2a + 1)` (`M_k(F_a) < 4`). -/
theorem gpy_1d_monomial_barrier (k a : Nat) (hk : 1 ≤ k) :
    2 * k * (2 * a + 1) < 4 * (a + 1) * (k + 2 * a + 1) := by
  have hexp : 4 * (a + 1) * (k + 2 * a + 1) =
      2 * k * (2 * a + 1) + 2 * k + 4 * (a + 1) * (2 * a + 1) := by
    have h1 : 4 * (a + 1) = 2 * (2 * a + 1) + 2 := by omega
    calc 4 * (a + 1) * (k + 2 * a + 1)
        = 4 * (a + 1) * k + 4 * (a + 1) * (2 * a + 1) := Nat.mul_add (4 * (a + 1)) k (2 * a + 1)
      _ = (2 * (2 * a + 1) + 2) * k + 4 * (a + 1) * (2 * a + 1) := by rw [h1]
      _ = 2 * (2 * a + 1) * k + 2 * k + 4 * (a + 1) * (2 * a + 1) := by rw [Nat.add_mul]
      _ = 2 * k * (2 * a + 1) + 2 * k + 4 * (a + 1) * (2 * a + 1) := by
          have hc : 2 * (2 * a + 1) * k = 2 * k * (2 * a + 1) := by
            rw [Nat.mul_assoc, Nat.mul_comm (2 * a + 1) k, ← Nat.mul_assoc]
          rw [hc]
  omega

/-! ### 5. Barban–Davenport–Halberstam Exact Mod-`q` Variance Identity & Negative Control -/

/-- Sum of `c(n)` over `n < N` with `n % q = a`. -/
def residueClassSum (c : Nat → Rat) (N q a : Nat) : Rat :=
  finSum N (fun n => if n % q == a then c n else 0)

/-- Partition of `∑_{n < N} c(n)` across residue classes `0 ≤ a < q` (`1 ≤ q`). -/
theorem sum_residueClassSum_eq {q : Nat} (hq : 1 ≤ q) (c : Nat → Rat) (N : Nat) :
    finSum q (fun a => residueClassSum c N q a) = finSum N c := by
  unfold residueClassSum
  have hcomm : ∀ A B : Nat, ∀ H : Nat → Nat → Rat,
      finSum A (fun a => finSum B (fun n => H a n)) =
      finSum B (fun n => finSum A (fun a => H a n)) := by
    intro A B H; induction A with
    | zero => simp [finSum_zero, finSum_const_zero]
    | succ k ih => simp only [finSum_succ, ih, ← finSum_add]
  rw [hcomm q N]
  refine finSum_congr N ?_
  intro n _
  let r₀ := n % q
  have hr₀ : r₀ < q := Nat.mod_lt n hq
  have hdelta : ∀ m : Nat,
      finSum m (fun a => if r₀ == a then c n else 0) = if r₀ < m then c n else 0 := by
    intro m; induction m with
    | zero => simp [finSum]
    | succ k ih =>
      rw [finSum_succ, ih]
      by_cases heq : r₀ = k
      · subst heq
        have hb : (r₀ == r₀) = true := beq_iff_eq.mpr rfl
        have h1 : ¬ (r₀ < r₀) := Nat.lt_irrefl r₀
        have h2 : r₀ < r₀ + 1 := Nat.lt_succ_self r₀
        rw [hb]; simp only [h1, h2, ↓reduceIte]; grind
      · have hb : (r₀ == k) = false := by
          cases h : (r₀ == k)
          · rfl
          · exact absurd (beq_iff_eq.mp h) heq
        rw [hb]
        by_cases hlt : r₀ < k
        · have hlt2 : r₀ < k + 1 := by omega
          simp only [hlt, hlt2, Bool.false_eq_true, ↓reduceIte]; grind
        · have hlt2 : ¬ (r₀ < k + 1) := by omega
          simp only [hlt, hlt2, Bool.false_eq_true, ↓reduceIte]; grind
  change finSum q (fun a => if r₀ == a then c n else 0) = c n
  rw [hdelta q]
  simp only [hr₀, ↓reduceIte]

/-- **Barban–Davenport–Halberstam Exact Mod-`q` Variance Identity (`mod_q_variance_identity`)**:
For every modulus `1 ≤ q`, length `N`, and sequence `c : Nat → Rat` (`S_tot = finSum N c`):
`∑_{a=0}^{q-1} (S(q, a) - S_tot / q)^2 = ∑_{a=0}^{q-1} S(q, a)^2 - S_tot^2 / q ≥ 0`. -/
theorem mod_q_variance_identity {q : Nat} (hq : 1 ≤ q) (c : Nat → Rat) (N : Nat) :
    let S_tot := finSum N c
    finSum q (fun a =>
      (residueClassSum c N q a - S_tot / ((q : Nat) : Rat)) *
      (residueClassSum c N q a - S_tot / ((q : Nat) : Rat))) =
      finSum q (fun a => residueClassSum c N q a * residueClassSum c N q a) -
        (S_tot * S_tot) / ((q : Nat) : Rat) ∧
    (0 : Rat) ≤ finSum q (fun a => residueClassSum c N q a * residueClassSum c N q a) -
        (S_tot * S_tot) / ((q : Nat) : Rat) := by
  dsimp only
  let S_tot := finSum N c
  let qR : Rat := ((q : Nat) : Rat)
  have hq_pos : (0 : Rat) < qR := DiophantineParanoid.Cert.rat_natCast_pos hq
  have hq_ne : qR ≠ 0 := by grind
  have hq_inv : qR * qR⁻¹ = 1 := Rat.mul_inv_cancel qR hq_ne
  have hexp : ∀ m : Nat,
      finSum m (fun a => (residueClassSum c N q a - S_tot / qR) * (residueClassSum c N q a - S_tot / qR)) =
      finSum m (fun a => residueClassSum c N q a * residueClassSum c N q a) -
      (2 * (S_tot / qR)) * finSum m (fun a => residueClassSum c N q a) +
      ((m : Nat) : Rat) * ((S_tot / qR) * (S_tot / qR)) := by
    intro m; induction m with
    | zero =>
      simp only [finSum_zero]
      have h0 : ((0 : Nat) : Rat) = 0 := rfl
      rw [h0]; grind
    | succ k ih =>
      rw [finSum_succ, finSum_succ, finSum_succ, ih, Rat.natCast_add]
      have h1 : ((1 : Nat) : Rat) = 1 := rfl
      rw [h1]
      grind
  have hq_eq := hexp q
  rw [sum_residueClassSum_eq hq c N] at hq_eq
  change _ = _ - (2 * (S_tot / qR)) * S_tot + qR * ((S_tot / qR) * (S_tot / qR)) at hq_eq
  have hsimp : - (2 * (S_tot / qR)) * S_tot + qR * ((S_tot / qR) * (S_tot / qR)) =
      - ((S_tot * S_tot) / qR) := by
    simp only [Rat.div_def]
    calc - (2 * (S_tot * qR⁻¹)) * S_tot + qR * ((S_tot * qR⁻¹) * (S_tot * qR⁻¹))
        = - (2 * ((S_tot * S_tot) * qR⁻¹)) + (qR * qR⁻¹) * ((S_tot * S_tot) * qR⁻¹) := by grind
      _ = - (2 * ((S_tot * S_tot) * qR⁻¹)) + 1 * ((S_tot * S_tot) * qR⁻¹) := by rw [hq_inv]
      _ = - ((S_tot * S_tot) * qR⁻¹) := by grind
  have hid : finSum q (fun a =>
      (residueClassSum c N q a - S_tot / qR) * (residueClassSum c N q a - S_tot / qR)) =
      finSum q (fun a => residueClassSum c N q a * residueClassSum c N q a) -
        (S_tot * S_tot) / qR := by
    calc _ = finSum q (fun a => residueClassSum c N q a * residueClassSum c N q a) +
              (- (2 * (S_tot / qR)) * S_tot + qR * ((S_tot / qR) * (S_tot / qR))) := by rw [hq_eq]; grind
      _ = _ := by rw [hsimp]; grind
  refine ⟨hid, ?_⟩
  rw [← hid]
  have hnn : ∀ m : Nat, (0 : Rat) ≤
      finSum m (fun a => (residueClassSum c N q a - S_tot / qR) * (residueClassSum c N q a - S_tot / qR)) := by
    intro m; induction m with
    | zero => simp only [finSum_zero]; grind
    | succ k ih =>
      rw [finSum_succ]
      have hsq := rat_sq_nonneg (residueClassSum c N q k - S_tot / qR)
      grind
  exact hnn q

/-- **Negative Control 25A (`control_inadmissible_triple_0_2_4`)**:
The triple `[0, 2, 4]` covers all `3` residue classes modulo prime `3` (`distinctModCount [0, 2, 4] 3 = 3`),
falsifying `IsAdmissibleTuple [0, 2, 4]`! -/
theorem control_inadmissible_triple_0_2_4 :
    distinctModCount [0, 2, 4] 3 = 3 ∧ ¬ IsAdmissibleTuple [0, 2, 4] := by
  refine ⟨rfl, ?_⟩
  intro hadm
  have hp3 : IsPrimeNat 3 := by
    refine ⟨by decide, ?_⟩
    intro d hd
    have hle : d ≤ 3 := Nat.le_of_dvd (by decide) hd
    have hpos : 1 ≤ d := Nat.pos_of_dvd_of_pos hd (by decide)
    have hmod : 3 % d = 0 := Nat.mod_eq_zero_of_dvd hd
    match d with
    | 0 => omega
    | 1 => exact Or.inl rfl
    | 2 => exact absurd hmod (by decide)
    | 3 => exact Or.inr rfl
    | _ + 4 => omega
  have hlt := hadm 3 hp3
  have hc : distinctModCount [0, 2, 4] 3 = 3 := rfl
  omega

end DiophantineParanoid.Analytic
