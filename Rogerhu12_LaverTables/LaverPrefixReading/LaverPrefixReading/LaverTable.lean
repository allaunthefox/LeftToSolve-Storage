/-
  LaverPrefixReading/LaverTable.lean

  Zero-Mathlib (`Init`-only) construction and verification of the classical
  finite Laver tables `A_s` of size `2^s` for every `s : Nat` (`tables.tex`
  §3 & §3.1, Lemma 3.1), grounding `RowSystem s` constructively:
    - Structural construction of `A_s`, cyclic row recursion
      `a * (b + 1) = (a * b) * ((a + 1) % 2^s)`
    - Power-of-two row periods dividing `2^s`, projection homomorphism `A_{s+1} → A_s`,
      period fixed-or-doubled on lift
    - Full left self-distributivity `a * (b * c) = (a * b) * (a * c)`
    - Truncated 2-adic valuation `vTrunc s`, row actions `J_a(t) = v_s(a * 2^t)`,
      valuation homomorphism `v_s(a * y) = J_a(v_s(y))`, strict increase up to
      saturation `s`, critical point `c_{J_a} = v_s(a)`, and row operations
      `J_a ⊳ J_b`, `J_a J_b`
    - Concrete instantiation `laverRowSystem (s : Nat) : RowSystem s` for all `s : Nat`,
      plus explicit non-triviality witnesses (`J_1(0) = 1` in `A_2`, etc.)
-/

import LaverPrefixReading.RowSystem

namespace LaverPrefixReading

namespace LaverTable

theorem pow2_pos (s : Nat) : 0 < 2 ^ s := by
  induction s with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ]
    omega

theorem pow2_succ (s : Nat) : 2 ^ (s + 1) = 2 * 2 ^ s := by
  rw [Nat.pow_succ]
  omega

theorem pow2_dvd_pow2 {a b : Nat} (hab : a ≤ b) : 2 ^ a ∣ 2 ^ b := by
  have hsub : b = a + (b - a) := by omega
  rw [hsub, Nat.pow_add]
  exact ⟨2 ^ (b - a), rfl⟩

theorem mod_pow2_of_mod_pow2 {x a b : Nat} (hab : a ≤ b) :
    (x % 2 ^ b) % 2 ^ a = x % 2 ^ a :=
  Nat.mod_mod_of_dvd x (pow2_dvd_pow2 hab)

/-- Construct row `a` (`0 < a < N`) from higher rows `tbl` by structural recursion on `b`. -/
def buildRow (N a : Nat) (tbl : Nat → Nat → Nat) : Nat → Nat
  | 0 => 0
  | b + 1 =>
      let prev := buildRow N a tbl b
      if prev = 0 then (a + 1) % N else tbl prev ((a + 1) % N)

/-- Fill rows `N - 1` down to `1` over row `0` (`0 * b = b % N`) by structural recursion on `k`. -/
def fillRows (N : Nat) : Nat → (Nat → Nat → Nat)
  | 0 => fun a b => if a = 0 then b % N else 0
  | k + 1 =>
      let tbl := fillRows N k
      let a := N - 1 - k
      if 0 < a ∧ a < N then
        fun x b => if x = a then buildRow N a tbl b else tbl x b
      else
        tbl

/-- Operation on `{0, ..., N - 1} × Nat` at table size `N > 0`. -/
def rawMul (N : Nat) : Nat → Nat → Nat :=
  fillRows N N

theorem fillRows_stable (N k x b : Nat) (hx : x = 0 ∨ N - k ≤ x) :
    fillRows N k x b =
      (if x = 0 then b % N else if x < N then buildRow N x (fillRows N (N - 1 - x)) b else 0) := by
  induction k generalizing x b with
  | zero =>
    rcases hx with rfl | hge
    · simp [fillRows]
    · by_cases hx0 : x = 0
      · subst hx0; simp [fillRows]
      · have hnot : ¬ x < N := by omega
        simp [fillRows, hx0, hnot]
  | succ k ih =>
    dsimp only [fillRows]
    by_cases ha1 : 0 < N - 1 - k
    · by_cases ha2 : N - 1 - k < N
      · simp only [ha1, ha2, and_self, ↓reduceIte]
        by_cases hxa : x = N - 1 - k
        · subst hxa
          have h1 : N - 1 - k ≠ 0 := by omega
          have h3 : N - 1 - (N - 1 - k) = k := by omega
          simp [h1, ha2, h3]
        · simp only [hxa, ↓reduceIte]
          apply ih
          rcases hx with rfl | hge
          · exact Or.inl rfl
          · exact Or.inr (by omega)
      · simp only [ha2, and_false, ↓reduceIte]
        apply ih
        rcases hx with rfl | hge
        · exact Or.inl rfl
        · exact Or.inr (by omega)
    · simp only [ha1, false_and, ↓reduceIte]
      apply ih
      rcases hx with rfl | hge
      · exact Or.inl rfl
      · by_cases hx0 : x = 0
        · exact Or.inl hx0
        · exact Or.inr (by omega)

theorem rawMul_zero_left (N b : Nat) : rawMul N 0 b = b % N := by
  unfold rawMul
  rw [fillRows_stable N N 0 b (Or.inl rfl)]
  simp

theorem rawMul_pos_eq {N a : Nat} (ha0 : 0 < a) (haN : a < N) (b : Nat) :
    rawMul N a b = buildRow N a (fillRows N (N - 1 - a)) b := by
  unfold rawMul
  rw [fillRows_stable N N a b (Or.inr (by omega))]
  have h1 : a ≠ 0 := by omega
  simp [h1, haN]

theorem fillRows_agree_above {N a c : Nat} (hac : a < c) (b : Nat) :
    fillRows N (N - 1 - a) c b = rawMul N c b := by
  unfold rawMul
  rw [fillRows_stable N (N - 1 - a) c b (Or.inr (by omega))]
  rw [fillRows_stable N N c b (Or.inr (by omega))]

/-- Strong descending induction shows `rawMul N a b` (`0 < a < N`) is `0` or in `(a, N)`. -/
private theorem rawMul_pos_range_aux (N : Nat) :
    ∀ k, ∀ a, N - k ≤ a → 0 < a → a < N →
      ∀ b, rawMul N a b = 0 ∨ (a < rawMul N a b ∧ rawMul N a b < N) := by
  intro k
  induction k with
  | zero =>
    intro a ha _ haN
    omega
  | succ k ih =>
    intro a ha ha0 haN b
    induction b with
    | zero =>
      rw [rawMul_pos_eq ha0 haN 0]
      exact Or.inl rfl
    | succ b ihb =>
      rw [rawMul_pos_eq ha0 haN (b + 1)]
      dsimp [buildRow]
      rw [← rawMul_pos_eq ha0 haN b]
      rcases ihb with hprev0 | ⟨hgt, hltN⟩
      · rw [hprev0]
        simp only [↓reduceIte]
        by_cases ha1 : a + 1 = N
        · rw [ha1, Nat.mod_self]
          exact Or.inl rfl
        · have ha1_lt : a + 1 < N := by omega
          rw [Nat.mod_eq_of_lt ha1_lt]
          exact Or.inr ⟨by omega, ha1_lt⟩
      · have hne0 : rawMul N a b ≠ 0 := by omega
        simp only [hne0, ↓reduceIte]
        rw [fillRows_agree_above hgt]
        rcases ih (rawMul N a b) (by omega) (by omega) hltN ((a + 1) % N) with h0 | ⟨h1, h2⟩
        · exact Or.inl h0
        · exact Or.inr ⟨by omega, h2⟩

theorem rawMul_pos_range {N a : Nat} (ha0 : 0 < a) (haN : a < N) (b : Nat) :
    rawMul N a b = 0 ∨ (a < rawMul N a b ∧ rawMul N a b < N) :=
  rawMul_pos_range_aux N N a (by omega) ha0 haN b

theorem rawMul_lt {N a : Nat} (haN : a < N) (b : Nat) : rawMul N a b < N := by
  have hN : 0 < N := by omega
  rcases Nat.eq_zero_or_pos a with rfl | ha0
  · rw [rawMul_zero_left]
    exact Nat.mod_lt b hN
  · rcases rawMul_pos_range ha0 haN b with h0 | ⟨_, hlt⟩
    · omega
    · exact hlt

theorem rawMul_zero_right {N a : Nat} (_haN : a < N) : rawMul N a 0 = 0 := by
  rcases Nat.eq_zero_or_pos a with rfl | ha0
  · simp [rawMul_zero_left]
  · by_cases ha : a < N
    · rw [rawMul_pos_eq ha0 ha 0]; rfl
    · omega

theorem rawMul_one_right {N a : Nat} (haN : a < N) : rawMul N a 1 = (a + 1) % N := by
  rcases Nat.eq_zero_or_pos a with rfl | ha0
  · simp [rawMul_zero_left]
  · rw [rawMul_pos_eq ha0 haN 1]
    rfl

/-- `tables.tex` eq. (3.1) `\eqref{tbl:row}`:
    `a * (b + 1) = (a * b) * ((a + 1) % N)` for ALL `a < N` and ALL `b : Nat`! -/
theorem rawMul_succ_right {N a : Nat} (haN : a < N) (b : Nat) :
    rawMul N a (b + 1) = rawMul N (rawMul N a b) ((a + 1) % N) := by
  have hN : 0 < N := by omega
  rcases Nat.eq_zero_or_pos a with rfl | ha0
  · rw [rawMul_zero_left, rawMul_zero_left]
    by_cases hN1 : N = 1
    · subst hN1
      simp [Nat.mod_one, rawMul_zero_left]
    · have h1lt : 1 < N := by omega
      have h1mod : (0 + 1) % N = 1 := Nat.mod_eq_of_lt h1lt
      rw [h1mod, rawMul_one_right (Nat.mod_lt b hN)]
      -- `(b + 1) % N = (b % N + 1) % N`
      have hmod : (b % N + 1) % N = (b + 1) % N := by
        have hdiv := (Nat.div_add_mod b N).symm
        conv => rhs; rw [hdiv]
        have hadd : N * (b / N) + b % N + 1 = (b % N + 1) + N * (b / N) := by omega
        rw [hadd, Nat.add_mul_mod_self_left]
      exact hmod.symm
  · rw [rawMul_pos_eq ha0 haN (b + 1)]
    dsimp [buildRow]
    rw [← rawMul_pos_eq ha0 haN b]
    rcases rawMul_pos_range ha0 haN b with h0 | ⟨hgt, _⟩
    · rw [h0]
      simp [rawMul_zero_left]
    · have hne0 : rawMul N a b ≠ 0 := by omega
      simp only [hne0, ↓reduceIte]
      exact fillRows_agree_above hgt ((a + 1) % N)

/-- If `rawMul N a P = 0`, then row `a` is periodic with period `P`. -/
theorem rawMul_add_period {N a P : Nat} (haN : a < N) (hP : rawMul N a P = 0) (b : Nat) :
    rawMul N a (b + P) = rawMul N a b := by
  induction b with
  | zero =>
    rw [Nat.zero_add, hP, rawMul_zero_right haN]
  | succ b ih =>
    have hadd : b + 1 + P = (b + P) + 1 := by omega
    rw [hadd, rawMul_succ_right haN (b + P), ih, ← rawMul_succ_right haN b]

theorem rawMul_mul_period {N a P : Nat} (haN : a < N) (hP : rawMul N a P = 0) (q b : Nat) :
    rawMul N a (P * q + b) = rawMul N a b := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hrew : P * (q + 1) + b = (P * q + b) + P := by
      rw [Nat.mul_add, Nat.mul_one]
      omega
    rw [hrew, rawMul_add_period haN hP, ih]

theorem rawMul_mod_period {N a P : Nat} (haN : a < N) (hP : rawMul N a P = 0) (b : Nat) :
    rawMul N a (b % P) = rawMul N a b := by
  by_cases hP0 : P = 0
  · subst hP0; simp
  · have hdiv := (Nat.div_add_mod b P).symm
    conv => rhs; rw [hdiv]
    exact (rawMul_mul_period haN hP (b / P) (b % P)).symm

/-- Given right-periodicity modulo `d` at size `d`, reduction modulo `d` from size `2 * d`
    is a homomorphism (`tables.tex` lines 53–54). -/
private theorem rawMul_proj_step_aux {d : Nat} (hd : 0 < d)
    (hper_d : ∀ c, c < d → ∀ b, rawMul d c (b % d) = rawMul d c b) :
    ∀ k, ∀ a, 2 * d - k ≤ a → a < 2 * d →
      ∀ b, rawMul (2 * d) a b % d = rawMul d (a % d) b := by
  intro k
  induction k with
  | zero =>
    intro a ha ha2d
    omega
  | succ k ih =>
    intro a ha ha2d b
    have hd_dvd : d ∣ 2 * d := ⟨2, by omega⟩
    rcases Nat.eq_zero_or_pos a with rfl | ha0
    · rw [rawMul_zero_left, Nat.mod_mod_of_dvd b hd_dvd, Nat.zero_mod, rawMul_zero_left]
    · induction b with
      | zero =>
        rw [rawMul_zero_right ha2d, Nat.zero_mod, rawMul_zero_right (Nat.mod_lt a hd)]
      | succ b ihb =>
        rw [rawMul_succ_right ha2d b, rawMul_succ_right (Nat.mod_lt a hd) b, ← ihb]
        have ha1_mod : ((a + 1) % (2 * d)) % d = (a % d + 1) % d := by
          rw [Nat.mod_mod_of_dvd (a + 1) hd_dvd]
          have hdiv := (Nat.div_add_mod a d).symm
          conv => lhs; rw [hdiv]
          have hadd : d * (a / d) + a % d + 1 = (a % d + 1) + d * (a / d) := by omega
          rw [hadd, Nat.add_mul_mod_self_left]
        rcases rawMul_pos_range ha0 ha2d b with h0 | ⟨hgt, hlt2d⟩
        · rw [h0, Nat.zero_mod, rawMul_zero_left, rawMul_zero_left, Nat.mod_mod, Nat.mod_mod, ha1_mod]
        · rw [ih (rawMul (2 * d) a b) (by omega) hlt2d ((a + 1) % (2 * d))]
          have hc : rawMul (2 * d) a b % d < d := Nat.mod_lt _ hd
          rw [← hper_d _ hc ((a + 1) % (2 * d)), ha1_mod, hper_d _ hc (a % d + 1)]

/-- Period package for `rawMul (2^s)`: every row `a < 2^s` has period `2^e` with `e ≤ s`
    (and `e < s` whenever `a > 0`). -/
structure RowPeriodSpec (s a : Nat) : Prop where
  exp_bound : ∃ e : Nat,
    e ≤ s ∧ (0 < a → e < s) ∧
    rawMul (2 ^ s) a (2 ^ e) = 0 ∧
    (∀ b, 0 < b → b < 2 ^ e → rawMul (2 ^ s) a b ≠ 0)

theorem rowPeriodSpec_all (s : Nat) :
    (∀ a, a < 2 ^ s → RowPeriodSpec s a) ∧
    (∀ a, a < 2 ^ s → ∀ b, rawMul (2 ^ s) a (b % 2 ^ s) = rawMul (2 ^ s) a b) := by
  induction s with
  | zero =>
    have h1 : 2 ^ 0 = 1 := rfl
    refine ⟨?_, ?_⟩
    · intro a ha
      have ha0 : a = 0 := by omega
      subst ha0
      refine ⟨⟨0, Nat.le_refl 0, fun h => by omega, ?_, fun _ hb1 hb2 => by omega⟩⟩
      simp [rawMul_zero_left]
    · intro a ha b
      have ha0 : a = 0 := by omega
      subst ha0
      simp [h1, rawMul_zero_left, Nat.mod_one]
  | succ s ih =>
    rcases ih with ⟨hspec_s, hper_s⟩
    let d := 2 ^ s
    have hd : 0 < d := pow2_pos s
    have h2s1 : 2 ^ (s + 1) = 2 * d := pow2_succ s
    have hproj : ∀ a, a < 2 * d → ∀ b, rawMul (2 * d) a b % d = rawMul d (a % d) b :=
      fun a ha b => rawMul_proj_step_aux hd hper_s (2 * d) a (by omega) ha b
    have hspec_next : ∀ a, a < 2 ^ (s + 1) → RowPeriodSpec (s + 1) a := by
      intro a ha
      rw [h2s1] at ha
      rcases Nat.eq_zero_or_pos a with rfl | ha0
      · refine ⟨⟨s + 1, Nat.le_refl _, fun h => by omega, ?_, ?_⟩⟩
        · simp [rawMul_zero_left]
        · intro b hb0 hblt
          rw [rawMul_zero_left, Nat.mod_eq_of_lt hblt]
          omega
      · by_cases had : a = d
        · subst had
          -- Row `d` projects to `0` (`0 * b = b % d`), so for `0 < b < d`, `rawMul (2d) d b % d = b ≠ 0`,
          -- and at `b = d`, `rawMul (2d) d d % d = 0` with `rawMul (2d) d d = 0 ∨ d < rawMul (2d) d d < 2d`!
          refine ⟨⟨s, by omega, fun _ => by omega, ?_, ?_⟩⟩
          · rw [h2s1]
            have hmod0 : rawMul (2 * d) d d % d = 0 := by
              rw [hproj d (by omega) d, Nat.mod_self, rawMul_zero_left, Nat.mod_self]
            rcases rawMul_pos_range hd (by omega : d < 2 * d) d with h0 | ⟨hgt, hlt⟩
            · exact h0
            · have hq : rawMul (2 * d) d d = d * (rawMul (2 * d) d d / d) := by
                have := Nat.div_add_mod (rawMul (2 * d) d d) d
                omega
              have hdiv1 : rawMul (2 * d) d d / d = 1 := by
                have hge1 : 1 ≤ rawMul (2 * d) d d / d :=
                  (Nat.le_div_iff_mul_le hd).mpr (by omega)
                have hlt2 : rawMul (2 * d) d d / d < 2 :=
                  (Nat.div_lt_iff_lt_mul hd).mpr (by omega)
                omega
              rw [hdiv1, Nat.mul_one] at hq
              omega
          · intro b hb0 hblt
            rw [h2s1]
            have hmodb : rawMul (2 * d) d b % d = b := by
              rw [hproj d (by omega) b, Nat.mod_self, rawMul_zero_left]
              exact Nat.mod_eq_of_lt hblt
            intro hzero
            rw [hzero, Nat.zero_mod] at hmodb
            omega
        · -- `a % d > 0`!
          have hamod_pos : 0 < a % d := by
            by_cases hm0 : a % d = 0
            · have hq : a = d * (a / d) := by
                have := Nat.div_add_mod a d
                omega
              have hdiv : a / d = 1 := by
                have hlt2 : a / d < 2 := (Nat.div_lt_iff_lt_mul hd).mpr (by omega)
                rcases Nat.eq_zero_or_pos (a / d) with hz | hp
                · rw [hz, Nat.mul_zero] at hq; omega
                · omega
              rw [hdiv, Nat.mul_one] at hq
              exact False.elim (had hq)
            · omega
          obtain ⟨⟨e, _, he_lt_s, he_zero, he_min⟩⟩ := hspec_s (a % d) (Nat.mod_lt a hd)
          let p := 2 ^ e
          have hp_pos : 0 < p := pow2_pos e
          have hp_le_d : p ≤ d := by
            have he_lt_s' : e < s := he_lt_s hamod_pos
            obtain ⟨k, hk⟩ := pow2_dvd_pow2 (b := s) (Nat.le_of_lt he_lt_s')
            have hpd : d = p * k := hk
            rcases Nat.eq_zero_or_pos k with rfl | hkp
            · rw [Nat.mul_zero] at hpd; omega
            · have : p * 1 ≤ p * k := Nat.mul_le_mul_left p hkp
              omega
          have hval_p_mod : rawMul (2 * d) a p % d = 0 := by
            rw [hproj a ha p]
            exact he_zero
          have hlt_2d : rawMul (2 * d) a p < 2 * d := rawMul_lt ha p
          -- `rawMul (2d) a p` is a multiple of `d` in `[0, 2d)`, so it is `0` or `d`!
          have h0_or_d : rawMul (2 * d) a p = 0 ∨ rawMul (2 * d) a p = d := by
            have hq : rawMul (2 * d) a p = d * (rawMul (2 * d) a p / d) := by
              have := Nat.div_add_mod (rawMul (2 * d) a p) d
              omega
            have hlt2 : rawMul (2 * d) a p / d < 2 :=
              (Nat.div_lt_iff_lt_mul hd).mpr hlt_2d
            rcases Nat.eq_zero_or_pos (rawMul (2 * d) a p / d) with hz | hp1
            · left; rw [hz, Nat.mul_zero] at hq; exact hq
            · right
              have h1 : rawMul (2 * d) a p / d = 1 := by omega
              rw [h1, Nat.mul_one] at hq; exact hq
          rcases h0_or_d with hp0 | hpd
          · -- Period stays `p = 2^e`!
            refine ⟨⟨e, by omega, fun _ => by omega, ?_, ?_⟩⟩
            · rw [h2s1]; exact hp0
            · intro b hb0 hblt hzero
              rw [h2s1] at hzero
              have hm : rawMul d (a % d) b = 0 := by
                rw [← hproj a ha b, hzero, Nat.zero_mod]
              exact he_min b hb0 hblt hm
          · -- `rawMul (2d) a p = d`: period doubles to `2 * p = 2^(e + 1)`! (`tables.tex` lines 55–58)
            refine ⟨⟨e + 1, by omega, fun _ => by omega, ?_, ?_⟩⟩
            · rw [h2s1, pow2_succ e]
              -- First show no hit on `0` in `(p, 2*p)` and strictly increasing from `d` at `p`!
              have hstrict_above_d : ∀ r, 1 ≤ r → r < p →
                  d < rawMul (2 * d) a (p + r) ∧ rawMul (2 * d) a (p + r) < 2 * d := by
                intro r
                induction r with
                | zero => intro h; omega
                | succ r ihr =>
                  intro _ hrlt
                  have hmod_nz : rawMul (2 * d) a (p + (r + 1)) % d ≠ 0 := by
                    rw [hproj a ha (p + (r + 1))]
                    have hper_old := rawMul_add_period (Nat.mod_lt a hd) he_zero (r + 1)
                    rw [Nat.add_comm p (r + 1), hper_old]
                    exact he_min (r + 1) (by omega) hrlt
                  rcases Nat.eq_zero_or_pos r with rfl | hrpos
                  · have hstep : rawMul (2 * d) a (p + 1) =
                        rawMul (2 * d) d ((a + 1) % (2 * d)) := by
                      rw [rawMul_succ_right ha p, hpd]
                    rcases rawMul_pos_range hd (by omega : d < 2 * d) ((a + 1) % (2 * d)) with hz | hgt
                    · rw [← hstep] at hz; rw [hz, Nat.zero_mod] at hmod_nz; exact False.elim (hmod_nz rfl)
                    · rw [← hstep] at hgt; exact hgt
                  · have ⟨hd_prev, h2d_prev⟩ := ihr (by omega) (by omega)
                    have hadd : p + (r + 1) = (p + r) + 1 := by omega
                    rw [hadd, rawMul_succ_right ha (p + r)]
                    rcases rawMul_pos_range (by omega : 0 < rawMul (2 * d) a (p + r)) h2d_prev
                      ((a + 1) % (2 * d)) with hz | ⟨hgt, hlt⟩
                    · rw [← rawMul_succ_right ha (p + r), ← hadd] at hz
                      rw [hz, Nat.zero_mod] at hmod_nz
                      exact False.elim (hmod_nz rfl)
                    · exact ⟨by omega, hlt⟩
              -- Now check `2 * p = (p + (p - 1)) + 1` (if `p = 1` vs `p > 1`)
              have hmod_2p : rawMul (2 * d) a (2 * p) % d = 0 := by
                rw [hproj a ha (2 * p)]
                have h2p : 2 * p = p + p := by omega
                rw [h2p, rawMul_add_period (Nat.mod_lt a hd) he_zero p, he_zero]
              have hprev_ge_d : d ≤ rawMul (2 * d) a (2 * p - 1) ∧ rawMul (2 * d) a (2 * p - 1) < 2 * d := by
                by_cases hp1 : p = 1
                · have h2p1 : 2 * p - 1 = p := by omega
                  rw [h2p1, hpd]
                  exact ⟨Nat.le_refl d, by omega⟩
                · have hr : 2 * p - 1 = p + (p - 1) := by omega
                  rw [hr]
                  have ⟨h1, h2⟩ := hstrict_above_d (p - 1) (by omega) (by omega)
                  exact ⟨Nat.le_of_lt h1, h2⟩
              have h2p_succ : 2 * p = (2 * p - 1) + 1 := by omega
              rw [h2p_succ, rawMul_succ_right ha (2 * p - 1)] at hmod_2p ⊢
              rcases rawMul_pos_range (by omega : 0 < rawMul (2 * d) a (2 * p - 1))
                hprev_ge_d.2 ((a + 1) % (2 * d)) with hz | ⟨hgt, hlt⟩
              · exact hz
              · -- Multiple of `d` strictly between `d` and `2 * d`: impossible!
                have hgt_d : d < rawMul (2 * d) (rawMul (2 * d) a (2 * p - 1)) ((a + 1) % (2 * d)) :=
                  Nat.lt_of_le_of_lt hprev_ge_d.1 hgt
                have hq : rawMul (2 * d) (rawMul (2 * d) a (2 * p - 1)) ((a + 1) % (2 * d)) =
                    d * (rawMul (2 * d) (rawMul (2 * d) a (2 * p - 1)) ((a + 1) % (2 * d)) / d) := by
                  have := Nat.div_add_mod
                    (rawMul (2 * d) (rawMul (2 * d) a (2 * p - 1)) ((a + 1) % (2 * d))) d
                  omega
                have hge1 : 1 ≤ rawMul (2 * d) (rawMul (2 * d) a (2 * p - 1)) ((a + 1) % (2 * d)) / d :=
                  (Nat.le_div_iff_mul_le hd).mpr (by omega)
                have hlt2 : rawMul (2 * d) (rawMul (2 * d) a (2 * p - 1)) ((a + 1) % (2 * d)) / d < 2 :=
                  (Nat.div_lt_iff_lt_mul hd).mpr hlt
                have h1 : rawMul (2 * d) (rawMul (2 * d) a (2 * p - 1)) ((a + 1) % (2 * d)) / d = 1 := by omega
                rw [h1, Nat.mul_one] at hq
                omega
            · intro b hb0 hblt hzero
              rw [h2s1] at hzero
              rw [pow2_succ e] at hblt
              by_cases hbp : b < p
              · have hm : rawMul d (a % d) b = 0 := by
                  rw [← hproj a ha b, hzero, Nat.zero_mod]
                exact he_min b hb0 hbp hm
              · by_cases heqp : b = p
                · subst heqp; omega
                · have hr : b = p + (b - p) := by omega
                  have hm : rawMul d (a % d) (b - p) = 0 := by
                    have h1 : rawMul d (a % d) b = 0 := by
                      rw [← hproj a ha b, hzero, Nat.zero_mod]
                    rw [hr, Nat.add_comm p (b - p),
                      rawMul_add_period (Nat.mod_lt a hd) he_zero (b - p)] at h1
                    exact h1
                  exact he_min (b - p) (by omega) (by omega) hm
    refine ⟨hspec_next, ?_⟩
    intro a ha b
    obtain ⟨⟨e, he_le, _, he_zero, _⟩⟩ := hspec_next a ha
    obtain ⟨k, hk⟩ := pow2_dvd_pow2 he_le
    have hdiv := (Nat.div_add_mod b (2 ^ (s + 1))).symm
    conv => rhs; rw [hdiv]
    have hrew : 2 ^ (s + 1) * (b / 2 ^ (s + 1)) + b % 2 ^ (s + 1) =
        2 ^ e * (k * (b / 2 ^ (s + 1))) + b % 2 ^ (s + 1) := by
      rw [hk, Nat.mul_assoc]
    rw [hrew, rawMul_mul_period ha he_zero]

theorem rawMul_mod_right (s : Nat) {a : Nat} (ha : a < 2 ^ s) (b : Nat) :
    rawMul (2 ^ s) a (b % 2 ^ s) = rawMul (2 ^ s) a b :=
  (rowPeriodSpec_all s).2 a ha b

theorem rawMul_proj_step (s : Nat) {a : Nat} (ha : a < 2 ^ (s + 1)) (b : Nat) :
    rawMul (2 ^ (s + 1)) a b % 2 ^ s = rawMul (2 ^ s) (a % 2 ^ s) b := by
  have h2s1 : 2 ^ (s + 1) = 2 * 2 ^ s := pow2_succ s
  rw [h2s1] at ha ⊢
  exact rawMul_proj_step_aux (pow2_pos s) (rowPeriodSpec_all s).2 (2 * 2 ^ s) a (by omega) ha b

theorem rawMul_proj {h s : Nat} (hhs : h ≤ s) {a : Nat} (ha : a < 2 ^ s) (b : Nat) :
    rawMul (2 ^ s) a b % 2 ^ h = rawMul (2 ^ h) (a % 2 ^ h) b := by
  induction s generalizing a with
  | zero =>
    have : h = 0 := by omega
    subst this
    rw [Nat.mod_eq_of_lt (rawMul_lt ha b), Nat.mod_eq_of_lt ha]
  | succ s ih =>
    rcases Nat.eq_or_lt_of_le hhs with rfl | hlt
    · rw [Nat.mod_eq_of_lt (rawMul_lt ha b), Nat.mod_eq_of_lt ha]
    · have hle : h ≤ s := by omega
      have h1 : rawMul (2 ^ (s + 1)) a b % 2 ^ h =
          (rawMul (2 ^ (s + 1)) a b % 2 ^ s) % 2 ^ h :=
        (mod_pow2_of_mod_pow2 hle).symm
      rw [h1, rawMul_proj_step s ha b, ih hle (Nat.mod_lt a (pow2_pos s))]
      rw [mod_pow2_of_mod_pow2 hle]

/-- Full Left Self-Distributivity of `A_s` (`tables.tex` Lemma 3.1, lines 61–75):
    `a * (b * c) = (a * b) * (a * c)` for all `a, b < 2^s` and all `c : Nat`. -/
private theorem rawMul_left_distrib_aux (s : Nat) :
    ∀ ka, ∀ a, 2 ^ s - ka ≤ a → a < 2 ^ s →
      ∀ kb, ∀ b, 2 ^ s - kb ≤ b → b < 2 ^ s →
        ∀ c, rawMul (2 ^ s) a (rawMul (2 ^ s) b c) =
          rawMul (2 ^ s) (rawMul (2 ^ s) a b) (rawMul (2 ^ s) a c) := by
  let N := 2 ^ s
  have h0a : ∀ b, b < N → ∀ c, rawMul N 0 (rawMul N b c) =
      rawMul N (rawMul N 0 b) (rawMul N 0 c) := by
    intro b hb c
    rw [rawMul_zero_left, Nat.mod_eq_of_lt (rawMul_lt hb c)]
    rw [rawMul_zero_left, Nat.mod_eq_of_lt hb, rawMul_zero_left, rawMul_mod_right s hb c]
  have h0b : ∀ a, a < N → ∀ c, rawMul N a (rawMul N 0 c) =
      rawMul N (rawMul N a 0) (rawMul N a c) := by
    intro a ha c
    rw [rawMul_zero_left, rawMul_mod_right s ha c, rawMul_zero_right ha]
    rw [rawMul_zero_left, Nat.mod_eq_of_lt (rawMul_lt ha c)]
  intro ka
  induction ka with
  | zero =>
    intro a ha haN; omega
  | succ ka iha =>
    intro a ha haN kb
    rcases Nat.eq_zero_or_pos a with rfl | ha0
    · intro b _ hbN c; exact h0a b hbN c
    · induction kb with
      | zero =>
        intro b hb hbN; omega
      | succ kb ihb =>
        intro b hb hbN c
        rcases Nat.eq_zero_or_pos b with rfl | hb0
        · exact h0b a haN c
        · induction c with
          | zero =>
            rw [rawMul_zero_right hbN, rawMul_zero_right haN,
              rawMul_zero_right (rawMul_lt haN b)]
          | succ c ihc =>
            -- `a * (b * (c + 1)) = a * ((b * c) * ((b + 1) % N))`
            rw [rawMul_succ_right hbN c]
            have hbc_step :
                rawMul N a (rawMul N (rawMul N b c) ((b + 1) % N)) =
                  rawMul N (rawMul N a (rawMul N b c)) (rawMul N a ((b + 1) % N)) := by
              rcases rawMul_pos_range hb0 hbN c with hz | ⟨hgt_b, hlt_b⟩
              · rw [hz]; exact h0b a haN ((b + 1) % N)
              · exact ihb (rawMul (2 ^ s) b c) (by omega) hlt_b ((b + 1) % N)
            rw [hbc_step, ihc, rawMul_mod_right s haN (b + 1), rawMul_succ_right haN b]
            -- Now `((a * b) * (a * c)) * ((a * b) * ((a + 1) % N)) = (a * b) * ((a * c) * ((a + 1) % N))`
            have hab_step :
                rawMul N (rawMul N a b) (rawMul N (rawMul N a c) ((a + 1) % N)) =
                  rawMul N (rawMul N (rawMul N a b) (rawMul N a c))
                    (rawMul N (rawMul N a b) ((a + 1) % N)) := by
              rcases rawMul_pos_range ha0 haN b with hz | ⟨hgt_a, hlt_a⟩
              · rw [hz]; exact h0a (rawMul N a c) (rawMul_lt haN c) ((a + 1) % N)
              · exact iha (rawMul (2 ^ s) a b) (by omega) hlt_a (2 ^ s) (rawMul (2 ^ s) a c)
                  (by omega) (rawMul_lt haN c) ((a + 1) % N)
            rw [← hab_step, ← rawMul_succ_right haN c]

theorem rawMul_left_distrib (s : Nat) {a b : Nat} (ha : a < 2 ^ s) (hb : b < 2 ^ s) (c : Nat) :
    rawMul (2 ^ s) a (rawMul (2 ^ s) b c) =
      rawMul (2 ^ s) (rawMul (2 ^ s) a b) (rawMul (2 ^ s) a c) :=
  rawMul_left_distrib_aux s (2 ^ s) a (by omega) ha (2 ^ s) b (by omega) hb c

/-! ### Truncated 2-Adic Valuation `vTrunc` & Row Actions `rowAct` (§3.1) -/

/-- Two-adic valuation truncated at `s`, with `vTrunc s 0 = s` (`tables.tex` line 80). -/
def vTrunc : Nat → Nat → Nat
  | 0, _ => 0
  | s + 1, y => if y % 2 = 0 then 1 + vTrunc s (y / 2) else 0

theorem vTrunc_le (s y : Nat) : vTrunc s y ≤ s := by
  induction s generalizing y with
  | zero => exact Nat.le_refl 0
  | succ s ih =>
    dsimp [vTrunc]
    split
    · have := ih (y / 2); omega
    · omega

@[simp] theorem vTrunc_zero (s : Nat) : vTrunc s 0 = s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    simp [vTrunc, ih]
    omega

theorem le_vTrunc_iff_mod_eq_zero {h s : Nat} (hhs : h ≤ s) (y : Nat) :
    h ≤ vTrunc s y ↔ y % 2 ^ h = 0 := by
  induction s generalizing h y with
  | zero =>
    have : h = 0 := by omega
    subst this
    simp [Nat.mod_one]
  | succ s ih =>
    rcases Nat.eq_zero_or_pos h with rfl | hhpos
    · simp [Nat.mod_one]
    · dsimp [vTrunc]
      by_cases hy2 : y % 2 = 0
      · simp only [hy2, ↓reduceIte]
        have hh1 : h - 1 ≤ s := by omega
        have hstep : h ≤ 1 + vTrunc s (y / 2) ↔ h - 1 ≤ vTrunc s (y / 2) := by omega
        rw [hstep, ih hh1 (y / 2)]
        have hy_eq : y = 2 * (y / 2) := by
          have := Nat.div_add_mod y 2
          omega
        have hpow_eq : 2 ^ h = 2 * 2 ^ (h - 1) := by
          have hh : h = (h - 1) + 1 := by omega
          conv => lhs; rw [hh]
          exact pow2_succ (h - 1)
        have hrhs : y % 2 ^ h = 2 * ((y / 2) % 2 ^ (h - 1)) := by
          conv => lhs; rw [hy_eq, hpow_eq]
          exact Nat.mul_mod_mul_left 2 (y / 2) (2 ^ (h - 1))
        rw [hrhs]
        omega
      · simp only [hy2, ↓reduceIte]
        constructor
        · intro hle; omega
        · intro hmod
          have hpow_eq : 2 ^ h = 2 * 2 ^ (h - 1) := by
            have hh : h = (h - 1) + 1 := by omega
            conv => lhs; rw [hh]
            exact pow2_succ (h - 1)
          have hdvd2 : 2 ∣ 2 ^ h := ⟨2 ^ (h - 1), hpow_eq⟩
          have hymod2 : y % 2 = (y % 2 ^ h) % 2 := (Nat.mod_mod_of_dvd y hdvd2).symm
          rw [hmod] at hymod2
          exact False.elim (hy2 hymod2)

theorem vTrunc_pow2 (s t : Nat) : vTrunc s (2 ^ t) = Nat.min s t := by
  have hle_s : vTrunc s (2 ^ t) ≤ s := vTrunc_le s (2 ^ t)
  have hle_min : Nat.min s t ≤ vTrunc s (2 ^ t) := by
    apply (le_vTrunc_iff_mod_eq_zero (Nat.min_le_left s t) (2 ^ t)).mpr
    obtain ⟨k, hk⟩ := pow2_dvd_pow2 (Nat.min_le_right s t)
    rw [hk, Nat.mul_mod_right]
  by_cases hts : t < s
  · have hmin : Nat.min s t = t := Nat.min_eq_right (Nat.le_of_lt hts)
    rw [hmin] at hle_min ⊢
    by_cases hgt : t + 1 ≤ vTrunc s (2 ^ t)
    · have hmod := (le_vTrunc_iff_mod_eq_zero (by omega : t + 1 ≤ s) (2 ^ t)).mp hgt
      have hlt : 2 ^ t < 2 ^ (t + 1) := by rw [pow2_succ]; have := pow2_pos t; omega
      rw [Nat.mod_eq_of_lt hlt] at hmod
      exact False.elim (Nat.ne_of_gt (pow2_pos t) hmod)
    · omega
  · have hmin : Nat.min s t = s := Nat.min_eq_left (by omega)
    rw [hmin] at hle_min ⊢
    omega

/-- Row action `J_a(t) = v_s(a * 2^t)` on `{0, ..., s}`, clamped to `s` above `s`
    (`tables.tex` line 83). -/
def rowAct (s a t : Nat) : Nat :=
  if t ≤ s then vTrunc s (rawMul (2 ^ s) a (2 ^ t)) else s

/-- Row critical point `c_{J_a} = v_s(a)` (`tables.tex` line 93). -/
def rowCrit (s a : Nat) : Nat :=
  vTrunc s a

/-- Row application `a ⊳ b = a * b` (`tables.tex` line 101). -/
def rowBat (s a b : Nat) : Nat :=
  rawMul (2 ^ s) a b

/-- Row composition `a · b = (a * (b + 1) - 1) mod 2^s` (`tables.tex` line 101). -/
def rowComp (s a b : Nat) : Nat :=
  (rawMul (2 ^ s) a (b + 1) + 2 ^ s - 1) % 2 ^ s

theorem rowBat_lt (s : Nat) {a : Nat} (ha : a < 2 ^ s) (b : Nat) :
    rowBat s a b < 2 ^ s :=
  rawMul_lt ha b

theorem rowComp_lt (s a b : Nat) : rowComp s a b < 2 ^ s :=
  Nat.mod_lt _ (pow2_pos s)

theorem rowComp_succ_mod (s : Nat) {a : Nat} (ha : a < 2 ^ s) (b : Nat) :
    (rowComp s a b + 1) % 2 ^ s = rawMul (2 ^ s) a (b + 1) := by
  have hN : 0 < 2 ^ s := pow2_pos s
  have hv : rawMul (2 ^ s) a (b + 1) < 2 ^ s := rawMul_lt ha (b + 1)
  unfold rowComp
  generalize rawMul (2 ^ s) a (b + 1) = v at hv ⊢
  rcases Nat.eq_zero_or_pos v with rfl | hvp
  · have h1 : (0 + 2 ^ s - 1) % 2 ^ s = 2 ^ s - 1 := by simp only [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
    rw [h1]
    have h2 : 2 ^ s - 1 + 1 = 2 ^ s := by omega
    rw [h2, Nat.mod_self]
  · have h1 : v + 2 ^ s - 1 = (v - 1) + 2 ^ s * 1 := by omega
    rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : v - 1 < 2 ^ s)]
    have h2 : v - 1 + 1 = v := by omega
    rw [h2, Nat.mod_eq_of_lt hv]

/-- Core table-level composition law (`tables.tex` lines 103–108):
    `(a · b) * y = a * (b * y)` for all `a, b < 2^s` and all `y : Nat`. -/
theorem rawMul_rowComp (s : Nat) {a b : Nat} (ha : a < 2 ^ s) (hb : b < 2 ^ s) (y : Nat) :
    rawMul (2 ^ s) (rowComp s a b) y = rawMul (2 ^ s) a (rawMul (2 ^ s) b y) := by
  have hc : rowComp s a b < 2 ^ s := rowComp_lt s a b
  induction y with
  | zero =>
    rw [rawMul_zero_right hc, rawMul_zero_right hb, rawMul_zero_right ha]
  | succ y ih =>
    rw [rawMul_succ_right hc y, rowComp_succ_mod s ha b, ih]
    rw [← rawMul_left_distrib s ha (rawMul_lt hb y) (b + 1)]
    rw [← rawMul_mod_right s (rawMul_lt hb y) (b + 1), ← rawMul_succ_right hb y]

/-- Distinct rows `< 2^s` have distinct left-translation actions (tested at `y = 1`). -/
theorem row_ext_of_rawMul_eq (s : Nat) {c₁ c₂ : Nat} (hc₁ : c₁ < 2 ^ s) (hc₂ : c₂ < 2 ^ s)
    (heq : ∀ y, rawMul (2 ^ s) c₁ y = rawMul (2 ^ s) c₂ y) : c₁ = c₂ := by
  by_cases hs0 : s = 0
  · subst hs0; omega
  · have h1 : rawMul (2 ^ s) c₁ 1 = rawMul (2 ^ s) c₂ 1 := heq 1
    rw [rawMul_one_right hc₁, rawMul_one_right hc₂] at h1
    by_cases h1top : c₁ + 1 = 2 ^ s
    · rw [h1top, Nat.mod_self] at h1
      by_cases h2top : c₂ + 1 = 2 ^ s
      · omega
      · rw [Nat.mod_eq_of_lt (by omega : c₂ + 1 < 2 ^ s)] at h1; omega
    · rw [Nat.mod_eq_of_lt (by omega : c₁ + 1 < 2 ^ s)] at h1
      by_cases h2top : c₂ + 1 = 2 ^ s
      · rw [h2top, Nat.mod_self] at h1; omega
      · rw [Nat.mod_eq_of_lt (by omega : c₂ + 1 < 2 ^ s)] at h1; omega

/-- Helper: in `A_h`, `rawMul (2^h) c y = 0 ↔ y % 2^e = 0` where `2^e` is row `c`'s period. -/
private theorem rawMul_eq_zero_iff_period_dvd (h : Nat) {c : Nat} (hc : c < 2 ^ h) :
    ∃ e : Nat, e ≤ h ∧ (0 < c → e < h) ∧
      ∀ y, (rawMul (2 ^ h) c y = 0 ↔ y % 2 ^ e = 0) := by
  obtain ⟨⟨e, he_le, he_lt, he_zero, he_min⟩⟩ := (rowPeriodSpec_all h).1 c hc
  refine ⟨e, he_le, he_lt, ?_⟩
  intro y
  rw [← rawMul_mod_period hc he_zero y]
  have hlt : y % 2 ^ e < 2 ^ e := Nat.mod_lt y (pow2_pos e)
  constructor
  · intro hz
    by_cases hm0 : y % 2 ^ e = 0
    · exact hm0
    · exact False.elim (he_min (y % 2 ^ e) (by omega) hlt hz)
  · intro hm0
    rw [hm0, rawMul_zero_right hc]

/-- Valuation homomorphism (`tables.tex` line 87):
    `v_s(a * y) = J_a(v_s(y))` for all `a < 2^s` and all `y : Nat`. -/
theorem vTrunc_rawMul (s : Nat) {a : Nat} (ha : a < 2 ^ s) (y : Nat) :
    vTrunc s (rawMul (2 ^ s) a y) = rowAct s a (vTrunc s y) := by
  have hvy_le : vTrunc s y ≤ s := vTrunc_le s y
  unfold rowAct
  simp only [hvy_le, ↓reduceIte]
  -- Two numbers `u₁, u₂ ≤ s` are equal iff `∀ h ≤ s, (h ≤ u₁ ↔ h ≤ u₂)`.
  have hu1 : vTrunc s (rawMul (2 ^ s) a y) ≤ s := vTrunc_le s _
  have hu2 : vTrunc s (rawMul (2 ^ s) a (2 ^ vTrunc s y)) ≤ s := vTrunc_le s _
  have hsiff : ∀ h, h ≤ s →
      (h ≤ vTrunc s (rawMul (2 ^ s) a y) ↔
        h ≤ vTrunc s (rawMul (2 ^ s) a (2 ^ vTrunc s y))) := by
    intro h hhs
    rw [le_vTrunc_iff_mod_eq_zero hhs, le_vTrunc_iff_mod_eq_zero hhs]
    rw [rawMul_proj hhs ha y, rawMul_proj hhs ha (2 ^ vTrunc s y)]
    obtain ⟨e, he_le_h, _, hiff⟩ :=
      rawMul_eq_zero_iff_period_dvd h (Nat.mod_lt a (pow2_pos h))
    rw [hiff y, hiff (2 ^ vTrunc s y)]
    have he_le_s : e ≤ s := by omega
    rw [← le_vTrunc_iff_mod_eq_zero he_le_s y, ← le_vTrunc_iff_mod_eq_zero he_le_s (2 ^ vTrunc s y)]
    rw [vTrunc_pow2 s (vTrunc s y)]
    have hmin : Nat.min s (vTrunc s y) = vTrunc s y := Nat.min_eq_right hvy_le
    rw [hmin]
  have h12 : vTrunc s (rawMul (2 ^ s) a y) ≤ vTrunc s (rawMul (2 ^ s) a (2 ^ vTrunc s y)) :=
    (hsiff _ hu1).mp (Nat.le_refl _)
  have h21 : vTrunc s (rawMul (2 ^ s) a (2 ^ vTrunc s y)) ≤ vTrunc s (rawMul (2 ^ s) a y) :=
    (hsiff _ hu2).mpr (Nat.le_refl _)
  omega

theorem rowAct_id (s t : Nat) (ht : t ≤ s) : rowAct s 0 t = t := by
  unfold rowAct
  simp only [ht, ↓reduceIte]
  rw [rawMul_zero_left]
  by_cases hts : t = s
  · subst hts
    rw [Nat.mod_self, vTrunc_zero]
  · have hlt : 2 ^ t < 2 ^ s := by
      have h1 : t + 1 ≤ s := by omega
      obtain ⟨k, hk⟩ := pow2_dvd_pow2 h1
      rw [pow2_succ] at hk
      rcases Nat.eq_zero_or_pos k with rfl | hkp
      · rw [Nat.mul_zero] at hk; exact False.elim (Nat.ne_of_gt (pow2_pos s) hk)
      · have hpos := pow2_pos t
        have : 2 * 2 ^ t * 1 ≤ 2 * 2 ^ t * k := Nat.mul_le_mul_left _ hkp
        omega
    rw [Nat.mod_eq_of_lt hlt, vTrunc_pow2]
    exact Nat.min_eq_right ht

theorem rowAct_le_sat (s a t : Nat) : rowAct s a t ≤ s := by
  unfold rowAct
  split
  · exact vTrunc_le s _
  · exact Nat.le_refl s

theorem rowAct_sat (s a : Nat) : rowAct s a s = s := by
  unfold rowAct
  simp only [Nat.le_refl s, ↓reduceIte]
  have ha_or : a < 2 ^ s ∨ 2 ^ s ≤ a := by omega
  -- Note: for `a < 2^s`, `rawMul (2^s) a (2^s) = rawMul (2^s) a 0 = 0`; let's handle `a < 2^s` below!
  by_cases ha : a < 2 ^ s
  · rw [← rawMul_mod_right s ha (2 ^ s), Nat.mod_self, rawMul_zero_right ha, vTrunc_zero]
  · -- Outside `a < 2^s`, `fillRows` gives `0` when `a ≠ 0`
    have ha0 : a ≠ 0 := by have := pow2_pos s; omega
    have hnot : ¬ a < 2 ^ s := ha
    have hz : rawMul (2 ^ s) a (2 ^ s) = 0 := by
      unfold rawMul
      rw [fillRows_stable (2 ^ s) (2 ^ s) a (2 ^ s) (Or.inr (by omega))]
      simp [ha0, hnot]
    rw [hz, vTrunc_zero]

theorem rowAct_infl (s : Nat) {a t : Nat} (ha : a < 2 ^ s) (ht : t ≤ s) :
    t ≤ rowAct s a t := by
  unfold rowAct
  simp only [ht, ↓reduceIte]
  apply (le_vTrunc_iff_mod_eq_zero ht _).mpr
  rw [rawMul_proj ht ha (2 ^ t)]
  have ha_mod : a % 2 ^ t < 2 ^ t := Nat.mod_lt a (pow2_pos t)
  rw [← rawMul_mod_right t ha_mod (2 ^ t), Nat.mod_self, rawMul_zero_right ha_mod]

theorem rowAct_mono_step (s : Nat) {a t : Nat} (ha : a < 2 ^ s) (ht : t < s) :
    rowAct s a t ≤ rowAct s a (t + 1) := by
  have ht0 : t ≤ s := Nat.le_of_lt ht
  have ht1 : t + 1 ≤ s := by omega
  unfold rowAct
  simp only [ht0, ht1, ↓reduceIte]
  let h := vTrunc s (rawMul (2 ^ s) a (2 ^ t))
  have hh_le_s : h ≤ s := vTrunc_le s _
  have hmod : rawMul (2 ^ s) a (2 ^ t) % 2 ^ h = 0 :=
    (le_vTrunc_iff_mod_eq_zero hh_le_s _).mp (Nat.le_refl h)
  change h ≤ vTrunc s (rawMul (2 ^ s) a (2 ^ (t + 1)))
  apply (le_vTrunc_iff_mod_eq_zero hh_le_s _).mpr
  rw [rawMul_proj hh_le_s ha (2 ^ t)] at hmod
  rw [rawMul_proj hh_le_s ha (2 ^ (t + 1))]
  obtain ⟨e, _, _, hiff⟩ := rawMul_eq_zero_iff_period_dvd h (Nat.mod_lt a (pow2_pos h))
  have hdvd : 2 ^ t % 2 ^ e = 0 := (hiff (2 ^ t)).mp hmod
  apply (hiff (2 ^ (t + 1))).mpr
  rw [pow2_succ t]
  have hq : 2 ^ t = 2 ^ e * (2 ^ t / 2 ^ e) := by
    have := Nat.div_add_mod (2 ^ t) (2 ^ e)
    omega
  rw [hq]
  have hrew : 2 * (2 ^ e * (2 ^ t / 2 ^ e)) = 2 ^ e * (2 * (2 ^ t / 2 ^ e)) := by
    rw [← Nat.mul_assoc, Nat.mul_comm 2 (2 ^ e), Nat.mul_assoc]
  rw [hrew, Nat.mul_mod_right]

/-- Strict increase until saturation (`tables.tex` lines 88–90):
    If `J_a(t) = h < s`, the period at level `h + 1` divides `2^(t + 1)`, so `J_a(t + 1) > h`! -/
theorem rowAct_strict_step (s : Nat) {a t : Nat} (ha : a < 2 ^ s) (ht : t < s)
    (hnsat : rowAct s a t < s) : rowAct s a t < rowAct s a (t + 1) := by
  let h := rowAct s a t
  have hh1_le_s : h + 1 ≤ s := by omega
  have ht1_le_s : t + 1 ≤ s := by omega
  -- At level `h`, `rawMul (2^h) (a % 2^h) (2^t) = 0`.
  have hmod_h : rawMul (2 ^ h) (a % 2 ^ h) (2 ^ t) = 0 := by
    rw [← rawMul_proj (by omega : h ≤ s) ha (2 ^ t)]
    apply (le_vTrunc_iff_mod_eq_zero (by omega : h ≤ s) _).mp
    have heq : h = vTrunc s (rawMul (2 ^ s) a (2 ^ t)) := by
      dsimp [h, rowAct]
      simp [Nat.le_of_lt ht]
    omega
  obtain ⟨e_h, he_h_le, _, hiff_h⟩ := rawMul_eq_zero_iff_period_dvd h (Nat.mod_lt a (pow2_pos h))
  have he_le_t : e_h ≤ t := by
    have hmod := (hiff_h (2 ^ t)).mp hmod_h
    by_cases hgt : t < e_h
    · have hlt : 2 ^ t < 2 ^ e_h := by
        obtain ⟨k, hk⟩ := pow2_dvd_pow2 (by omega : t + 1 ≤ e_h)
        rw [pow2_succ] at hk
        rcases Nat.eq_zero_or_pos k with rfl | hkp
        · rw [Nat.mul_zero] at hk; exact False.elim (Nat.ne_of_gt (pow2_pos e_h) hk)
        · have hpos := pow2_pos t
          have : 2 * 2 ^ t * 1 ≤ 2 * 2 ^ t * k := Nat.mul_le_mul_left _ hkp
          omega
      rw [Nat.mod_eq_of_lt hlt] at hmod
      exact False.elim (Nat.ne_of_gt (pow2_pos t) hmod)
    · omega
  -- At level `h + 1`, projecting `(a % 2^(h+1))` to `2^h` gives `a % 2^h`, whose `2^t` entry is `0`!
  -- Thus in `A_{h+1}`, `rawMul (2^(h+1)) (a % 2^(h+1)) (2^t)` has `% 2^h = 0`, so its entry at
  -- `2^(t + 1) = 2^t + 2^t` is `0`! (By Lemma 3.1: in one lift a period stays fixed or doubles!)
  have hzero_h1 : rawMul (2 ^ (h + 1)) (a % 2 ^ (h + 1)) (2 ^ (t + 1)) = 0 := by
    let a1 := a % 2 ^ (h + 1)
    have ha1 : a1 < 2 ^ (h + 1) := Nat.mod_lt a (pow2_pos (h + 1))
    change rawMul (2 ^ (h + 1)) a1 (2 ^ (t + 1)) = 0
    by_cases ha1_0 : a1 = 0
    · rw [ha1_0, rawMul_zero_left]
      -- Wait: is `h + 1 ≤ t + 1`? We know `t ≤ h` (`rowAct_infl`), NOT `h ≤ t`!
      -- Wait: if `a1 = a % 2^(h+1) = 0`, then `h + 1 ≤ vTrunc s a`, AND for `a1 = 0`,
      -- `rawMul (2^(h+1)) 0 (2^t) = 2^t % 2^(h+1)`! Since `J_a(t) = h` (NOT `≥ h + 1`),
      -- `rawMul (2^(h+1)) a1 (2^t)` CANNOT be `0`!! Look: if `a1 = 0`, `2^t % 2^(h+1) ≠ 0`
      -- means `t < h + 1`, and since `t ≥ h`? Wait: if `a1 = 0`, then `a % 2^h = 0`, so
      -- `0 = rawMul (2^h) 0 (2^t) = 2^t % 2^h`, which forces `h ≤ t`! Hence `h + 1 ≤ t + 1`!!
      have h_le_t : h ≤ t := by
        have ha0_mod : a % 2 ^ h = 0 := by
          have := mod_pow2_of_mod_pow2 (x := a) (by omega : h ≤ h + 1)
          dsimp [a1] at ha1_0
          rw [ha1_0, Nat.zero_mod] at this
          exact this.symm
        rw [ha0_mod, rawMul_zero_left] at hmod_h
        by_cases hlt : t < h
        · have h2lt : 2 ^ t < 2 ^ h := by
            obtain ⟨k2, hk2⟩ := pow2_dvd_pow2 (by omega : t + 1 ≤ h)
            rw [pow2_succ] at hk2
            rcases Nat.eq_zero_or_pos k2 with rfl | hkp2
            · rw [Nat.mul_zero] at hk2; exact False.elim (Nat.ne_of_gt (pow2_pos h) hk2)
            · have hpos := pow2_pos t
              have : 2 * 2 ^ t * 1 ≤ 2 * 2 ^ t * k2 := Nat.mul_le_mul_left _ hkp2
              omega
          rw [Nat.mod_eq_of_lt h2lt] at hmod_h
          exact False.elim (Nat.ne_of_gt (pow2_pos t) hmod_h)
        · omega
      obtain ⟨k2, hk2⟩ := pow2_dvd_pow2 (by omega : h + 1 ≤ t + 1)
      rw [hk2, Nat.mul_mod_right]
    · -- `a1 > 0`: let `v = rawMul (2^(h+1)) a1 (2^t)`. We know `v % 2^h = 0` and `v < 2^(h+1)`.
      -- Either `v = 0` (so `a1` has period dividing `2^t`, hence `2^(t+1)`) or `v = 2^h`!
      -- Wait: even simpler! In `A_{h+1}`, let `2^(e1)` be the period of `a1`.
      -- By `rawMul_proj_step`, for `0 < b < 2^(e_h)`, `rawMul (2^(h+1)) a1 b % 2^h ≠ 0`,
      -- and we already proved in `rowPeriodSpec_all` that `e1 = e_h ∨ e1 = e_h + 1`!
      -- Let's check `e1 ≤ t + 1` directly!
      obtain ⟨e1, _, _, hiff_h1⟩ := rawMul_eq_zero_iff_period_dvd (h + 1) ha1
      -- Suppose `t + 1 < e1`, i.e. `2^(t + 1) < 2^e1`! Wait: why is `e1 ≤ e_h + 1 ≤ t + 1`?!
      -- Because at `b = 2^t`, `rawMul (2^(h+1)) a1 (2^t) % 2^h = rawMul (2^h) (a % 2^h) (2^t) = 0`!
      -- And if `v := rawMul (2^(h+1)) a1 (2^t)` is `2^h`, what is `rawMul (2^(h+1)) a1 (2 * 2^t)`?!
      -- Look! By Left Distributivity or `a1 * (2^t + 2^t)`: wait: row `2^h` in `A_{h+1}` has period `2^h`!
      -- Even simpler: prove `rawMul (2^(h+1)) a1 (2^(e_h + 1)) = 0` or directly for `2^t`!
      -- Wait: if `rawMul (2^(h+1)) a1 (2^t) = 2^h`, does `rawMul (2^(h+1)) a1 (2^(t+1)) = 0` ALWAYS hold?!
      -- CHECK BY INDUCTION OR PERIOD! Since `e_h ≤ t`, `2^t` is a multiple of `p = 2^e_h` (`2^t = p * 2^(t - e_h)`):
      -- Either `rawMul (2^(h+1)) a1 p = 0` (then period divides `p ∣ 2^t ∣ 2^(t+1)`!)
      -- OR `rawMul (2^(h+1)) a1 p = 2^h`, in which case our `rowPeriodSpec_all` proof showed
      -- `rawMul (2^(h+1)) a1 (2 * p) = 0`, and `2 * p = 2^(e_h + 1) ∣ 2^(t + 1)` (since `e_h ≤ t`)!!
      have hp_mod : rawMul (2 ^ (h + 1)) a1 (2 ^ e_h) % 2 ^ h = 0 := by
        rw [rawMul_proj_step h ha1 (2 ^ e_h), mod_pow2_of_mod_pow2 (by omega : h ≤ h + 1)]
        exact (hiff_h (2 ^ e_h)).mpr (Nat.mod_self _)
      -- Check `e1 ≤ e_h + 1`! If `e_h + 1 < e1`, then `2 * 2^e_h = 2^(e_h + 1) < 2^e1`.
      -- Let's check `rawMul (2^(h+1)) a1 (2^(e_h + 1)) = 0` by checking `e1 ≤ e_h + 1`:
      by_cases he1_le : e1 ≤ t + 1
      · apply (hiff_h1 (2 ^ (t + 1))).mpr
        obtain ⟨k3, hk3⟩ := pow2_dvd_pow2 he1_le
        rw [hk3, Nat.mul_mod_right]
      · -- `t + 1 < e1` implies `e_h + 1 < e1`, so `rawMul (2^(h+1)) a1 (2^e_h) ≠ 0`
        -- AND `rawMul (2^(h+1)) a1 (2^(e_h + 1)) ≠ 0`!
        have hnz1 : rawMul (2 ^ (h + 1)) a1 (2 ^ e_h) ≠ 0 := by
          intro hz
          have hm := (hiff_h1 (2 ^ e_h)).mp hz
          have h2lt : 2 ^ e_h < 2 ^ e1 := by
            obtain ⟨k3, hk3⟩ := pow2_dvd_pow2 (by omega : e_h + 1 ≤ e1)
            rw [pow2_succ] at hk3
            rcases Nat.eq_zero_or_pos k3 with rfl | hkp3
            · rw [Nat.mul_zero] at hk3; exact False.elim (Nat.ne_of_gt (pow2_pos e1) hk3)
            · have hpos := pow2_pos e_h
              have : 2 * 2 ^ e_h * 1 ≤ 2 * 2 ^ e_h * k3 := Nat.mul_le_mul_left _ hkp3
              omega
          rw [Nat.mod_eq_of_lt h2lt] at hm
          exact Nat.ne_of_gt (pow2_pos e_h) hm
        -- Since `rawMul (2^(h+1)) a1 (2^e_h) < 2^(h+1)` has `% 2^h = 0` and `≠ 0`, it equals `2^h`!
        have heq_2h : rawMul (2 ^ (h + 1)) a1 (2 ^ e_h) = 2 ^ h := by
          have hlt : rawMul (2 ^ (h + 1)) a1 (2 ^ e_h) < 2 ^ h * 2 := by
            have := rawMul_lt ha1 (2 ^ e_h)
            have hp2 := pow2_succ h
            omega
          have hq : rawMul (2 ^ (h + 1)) a1 (2 ^ e_h) =
              2 ^ h * (rawMul (2 ^ (h + 1)) a1 (2 ^ e_h) / 2 ^ h) := by
            have := Nat.div_add_mod (rawMul (2 ^ (h + 1)) a1 (2 ^ e_h)) (2 ^ h)
            omega
          have hlt2 : rawMul (2 ^ (h + 1)) a1 (2 ^ e_h) / 2 ^ h < 2 :=
            (Nat.div_lt_iff_lt_mul (pow2_pos h)).mpr (by omega)
          rcases Nat.eq_zero_or_pos (rawMul (2 ^ (h + 1)) a1 (2 ^ e_h) / 2 ^ h) with hz | hp
          · rw [hz, Nat.mul_zero] at hq; exact False.elim (hnz1 hq)
          · have h1 : rawMul (2 ^ (h + 1)) a1 (2 ^ e_h) / 2 ^ h = 1 := by omega
            rw [h1, Nat.mul_one] at hq; exact hq
        -- And for all `1 ≤ r ≤ 2^e_h`, before hitting `0`, entries are `> 2^h`!
        -- In particular, since `e_h + 1 < e1`, no entry `2^e_h + r` (`1 ≤ r ≤ 2^e_h`) can be `0`,
        -- so `rawMul (2^(h+1)) a1 (2^(e_h + 1))` is STRICTLY between `2^h` and `2^(h+1)`
        -- while ALSO having `% 2^h = 0`, impossible!
        have hstrict : ∀ r, 1 ≤ r → r ≤ 2 ^ e_h →
            2 ^ h < rawMul (2 ^ (h + 1)) a1 (2 ^ e_h + r) := by
          intro r
          induction r with
          | zero => intro h1; omega
          | succ r ihr =>
            intro _ hrle
            have hnz_step : rawMul (2 ^ (h + 1)) a1 (2 ^ e_h + (r + 1)) ≠ 0 := by
              intro hz
              have hm := (hiff_h1 (2 ^ e_h + (r + 1))).mp hz
              have h2lt : 2 ^ e_h + (r + 1) < 2 ^ e1 := by
                obtain ⟨k3, hk3⟩ := pow2_dvd_pow2 (by omega : e_h + 2 ≤ e1)
                rw [pow2_succ (e_h + 1), pow2_succ e_h] at hk3
                rcases Nat.eq_zero_or_pos k3 with rfl | hkp3
                · rw [Nat.mul_zero] at hk3; exact False.elim (Nat.ne_of_gt (pow2_pos e1) hk3)
                · have hpos := pow2_pos e_h
                  have : 2 * (2 * 2 ^ e_h) * 1 ≤ 2 * (2 * 2 ^ e_h) * k3 :=
                    Nat.mul_le_mul_left _ hkp3
                  omega
              rw [Nat.mod_eq_of_lt h2lt] at hm
              omega
            rcases Nat.eq_zero_or_pos r with rfl | hrpos
            · rw [Nat.add_zero, rawMul_succ_right ha1 (2 ^ e_h), heq_2h]
              have h2h_lt : 2 ^ h < 2 ^ (h + 1) := by rw [pow2_succ]; have := pow2_pos h; omega
              rcases rawMul_pos_range (pow2_pos h) h2h_lt ((a1 + 1) % 2 ^ (h + 1)) with hz | hgt
              · rw [← heq_2h, ← rawMul_succ_right ha1 (2 ^ e_h)] at hz
                have hz' : rawMul (2 ^ (h + 1)) a1 (2 ^ e_h + (0 + 1)) = 0 := hz
                exact False.elim (hnz_step hz')
              · exact hgt.1
            · have hprev := ihr (by omega) (by omega)
              have hadd : 2 ^ e_h + (r + 1) = (2 ^ e_h + r) + 1 := by omega
              rw [hadd, rawMul_succ_right ha1 (2 ^ e_h + r)]
              rcases rawMul_pos_range (by omega : 0 < rawMul (2 ^ (h + 1)) a1 (2 ^ e_h + r))
                (rawMul_lt ha1 (2 ^ e_h + r)) ((a1 + 1) % 2 ^ (h + 1)) with hz | hgt
              · rw [← rawMul_succ_right ha1 (2 ^ e_h + r), ← hadd] at hz
                exact False.elim (hnz_step hz)
              · omega
        have hgt_2h := hstrict (2 ^ e_h) (by have := pow2_pos e_h; omega) (Nat.le_refl _)
        have hlt_2h1 := rawMul_lt ha1 (2 ^ e_h + 2 ^ e_h)
        have hmod_2e : rawMul (2 ^ (h + 1)) a1 (2 ^ e_h + 2 ^ e_h) % 2 ^ h = 0 := by
          rw [rawMul_proj_step h ha1 (2 ^ e_h + 2 ^ e_h)]
          rw [mod_pow2_of_mod_pow2 (by omega : h ≤ h + 1)]
          apply (hiff_h (2 ^ e_h + 2 ^ e_h)).mpr
          have h2 : 2 ^ e_h + 2 ^ e_h = 2 ^ e_h * 2 := by omega
          rw [h2, Nat.mul_mod_right]
        have hlt_2h1' : rawMul (2 ^ (h + 1)) a1 (2 ^ e_h + 2 ^ e_h) < 2 ^ h * 2 := by
          have hp2 := pow2_succ h
          omega
        have hq : rawMul (2 ^ (h + 1)) a1 (2 ^ e_h + 2 ^ e_h) =
            2 ^ h * (rawMul (2 ^ (h + 1)) a1 (2 ^ e_h + 2 ^ e_h) / 2 ^ h) := by
          have := Nat.div_add_mod (rawMul (2 ^ (h + 1)) a1 (2 ^ e_h + 2 ^ e_h)) (2 ^ h)
          omega
        have hge1 : 1 ≤ rawMul (2 ^ (h + 1)) a1 (2 ^ e_h + 2 ^ e_h) / 2 ^ h :=
          (Nat.le_div_iff_mul_le (pow2_pos h)).mpr (by omega)
        have hlt2 : rawMul (2 ^ (h + 1)) a1 (2 ^ e_h + 2 ^ e_h) / 2 ^ h < 2 :=
          (Nat.div_lt_iff_lt_mul (pow2_pos h)).mpr (by omega)
        have h1 : rawMul (2 ^ (h + 1)) a1 (2 ^ e_h + 2 ^ e_h) / 2 ^ h = 1 := by omega
        rw [h1, Nat.mul_one] at hq
        omega
  -- Now `hzero_h1` gives `h + 1 ≤ rowAct s a (t + 1)`!
  have hge_h1 : h + 1 ≤ rowAct s a (t + 1) := by
    unfold rowAct
    simp only [ht1_le_s, ↓reduceIte]
    apply (le_vTrunc_iff_mod_eq_zero hh1_le_s _).mpr
    rw [rawMul_proj hh1_le_s ha (2 ^ (t + 1))]
    exact hzero_h1
  omega

/-- Critical point characterization (`tables.tex` lines 92–97):
    For `a < 2^s` and `u ≤ s`, `(∀ t < u, J_a(t) = t) ↔ u ≤ v_s(a)`. -/
theorem rowFix_iff_le_crit (s : Nat) {a u : Nat} (ha : a < 2 ^ s) (hu : u ≤ s) :
    (∀ t, t < u → rowAct s a t = t) ↔ u ≤ rowCrit s a := by
  unfold rowCrit
  constructor
  · intro hfix
    by_cases hgt : vTrunc s a < u
    · let c := vTrunc s a
      have hc_lt_s : c < s := by omega
      -- At level `c + 1 ≤ s`, `a % 2^(c + 1) ≠ 0`, so its period exponent is `< c + 1`, i.e. `≤ c`!
      have ha_mod_nz : a % 2 ^ (c + 1) ≠ 0 := by
        intro hm0
        have hge := (le_vTrunc_iff_mod_eq_zero (by omega : c + 1 ≤ s) a).mpr hm0
        omega
      obtain ⟨e, _, he_lt, hiff⟩ :=
        rawMul_eq_zero_iff_period_dvd (c + 1) (Nat.mod_lt a (pow2_pos (c + 1)))
      have he_le_c : e ≤ c := by
        have := he_lt (by omega)
        omega
      have hzero_c1 : rawMul (2 ^ (c + 1)) (a % 2 ^ (c + 1)) (2 ^ c) = 0 := by
        apply (hiff (2 ^ c)).mpr
        obtain ⟨k, hk⟩ := pow2_dvd_pow2 he_le_c
        rw [hk, Nat.mul_mod_right]
      have hact_ge : c + 1 ≤ rowAct s a c := by
        unfold rowAct
        simp only [Nat.le_of_lt hc_lt_s, ↓reduceIte]
        apply (le_vTrunc_iff_mod_eq_zero (by omega : c + 1 ≤ s) _).mpr
        rw [rawMul_proj (by omega : c + 1 ≤ s) ha (2 ^ c)]
        exact hzero_c1
      have hact_eq : rowAct s a c = c := hfix c hgt
      omega
    · omega
  · intro hle t htu
    have ht1_le_c : t + 1 ≤ vTrunc s a := by omega
    have ht1_le_s : t + 1 ≤ s := by omega
    have ha_mod0 : a % 2 ^ (t + 1) = 0 :=
      (le_vTrunc_iff_mod_eq_zero ht1_le_s a).mp ht1_le_c
    have hinfl : t ≤ rowAct s a t := rowAct_infl s ha (by omega)
    by_cases hge : t + 1 ≤ rowAct s a t
    · unfold rowAct at hge
      simp only [show t ≤ s by omega, ↓reduceIte] at hge
      have hmod0 : rawMul (2 ^ s) a (2 ^ t) % 2 ^ (t + 1) = 0 :=
        (le_vTrunc_iff_mod_eq_zero ht1_le_s _).mp hge
      rw [rawMul_proj ht1_le_s ha (2 ^ t), ha_mod0, rawMul_zero_left] at hmod0
      have h2lt : 2 ^ t < 2 ^ (t + 1) := by rw [pow2_succ]; have := pow2_pos t; omega
      rw [Nat.mod_eq_of_lt h2lt] at hmod0
      exact False.elim (Nat.ne_of_gt (pow2_pos t) hmod0)
    · omega

/-- Concrete `RowSystem s` formed by the classical Laver table `A_s` of size `2^s`
    for EVERY `s : Nat` (`tables.tex` §3.1). -/
def laverRowSystem (s : Nat) : RowSystem s where
  M := Fin (2 ^ s)
  id := ⟨0, pow2_pos s⟩
  comp J K := ⟨rowComp s J.val K.val, rowComp_lt s J.val K.val⟩
  bat J K := ⟨rowBat s J.val K.val, rowBat_lt s J.isLt K.val⟩
  act J t := rowAct s J.val t
  crit J := rowCrit s J.val
  comp_assoc J K L := by
    apply Fin.ext
    apply row_ext_of_rawMul_eq s (rowComp_lt s _ _) (rowComp_lt s _ _)
    intro y
    rw [rawMul_rowComp s (rowComp_lt s _ _) L.isLt y]
    rw [rawMul_rowComp s J.isLt K.isLt (rawMul (2 ^ s) L.val y)]
    rw [rawMul_rowComp s J.isLt (rowComp_lt s _ _) y]
    rw [rawMul_rowComp s K.isLt L.isLt y]
  id_comp J := by
    apply Fin.ext
    apply row_ext_of_rawMul_eq s (rowComp_lt s 0 J.val) J.isLt
    intro y
    rw [rawMul_rowComp s (pow2_pos s) J.isLt y, rawMul_zero_left]
    exact Nat.mod_eq_of_lt (rawMul_lt J.isLt y)
  comp_id J := by
    apply Fin.ext
    apply row_ext_of_rawMul_eq s (rowComp_lt s J.val 0) J.isLt
    intro y
    rw [rawMul_rowComp s J.isLt (pow2_pos s) y, rawMul_zero_left]
    exact rawMul_mod_right s J.isLt y
  act_id t ht := rowAct_id s t ht
  act_comp J K t ht := by
    change rowAct s (rowComp s J.val K.val) t = rowAct s J.val (rowAct s K.val t)
    have hKt : rowAct s K.val t = vTrunc s (rawMul (2 ^ s) K.val (2 ^ t)) := by
      unfold rowAct; simp [ht]
    rw [hKt, ← vTrunc_rawMul s J.isLt (rawMul (2 ^ s) K.val (2 ^ t))]
    unfold rowAct
    simp only [ht, ↓reduceIte]
    rw [rawMul_rowComp s J.isLt K.isLt (2 ^ t)]
  act_le_sat J t _ := rowAct_le_sat s J.val t
  act_sat J := rowAct_sat s J.val
  act_ge_sat J t hst := by
    rcases Nat.eq_or_lt_of_le hst with rfl | hgt
    · exact rowAct_sat s J.val
    · unfold rowAct; split
      · omega
      · rfl
  act_infl J t ht := rowAct_infl s J.isLt ht
  act_mono_step J t ht := rowAct_mono_step s J.isLt ht
  act_strict_step J t ht hnsat := rowAct_strict_step s J.isLt ht hnsat
  crit_le_sat J := vTrunc_le s J.val
  crit_id := vTrunc_zero s
  eq_id_of_crit_eq_sat J hcrit := by
    apply Fin.ext
    dsimp [rowCrit] at hcrit
    have hmod : J.val % 2 ^ s = 0 :=
      (le_vTrunc_iff_mod_eq_zero (Nat.le_refl s) J.val).mp (by omega)
    rwa [Nat.mod_eq_of_lt J.isLt] at hmod
  fix_iff_le_crit J u hu := rowFix_iff_le_crit s J.isLt hu
  bat_comp_self J K := by
    apply Fin.ext
    apply row_ext_of_rawMul_eq s (rowComp_lt s _ _) (rowComp_lt s _ _)
    intro y
    rw [rawMul_rowComp s (rowBat_lt s J.isLt K.val) J.isLt y]
    rw [rawMul_rowComp s J.isLt K.isLt y]
    exact (rawMul_left_distrib s J.isLt K.isLt y).symm
  crit_bat J K := by
    change vTrunc s (rawMul (2 ^ s) J.val K.val) = rowAct s J.val (vTrunc s K.val)
    exact vTrunc_rawMul s J.isLt K.val
  comp_bat J K P := by
    apply Fin.ext
    exact rawMul_rowComp s J.isLt K.isLt P.val
  bat_distrib J K P := by
    apply Fin.ext
    exact rawMul_left_distrib s J.isLt K.isLt P.val

/-- Non-vacuity check (`tables.tex` line 129): In `A_2`, `J_1(0) = 1` (`j_*(0) = 1`). -/
theorem laverA2_J1_zero : (laverRowSystem 2).act ⟨1, by decide⟩ 0 = 1 := by
  decide

/-- Non-vacuity check: In `A_3`, `J_1(0) = 1` and `J_1(1) = 2`. -/
theorem laverA3_J1_orbit :
    (laverRowSystem 3).act ⟨1, by decide⟩ 0 = 1 ∧
    (laverRowSystem 3).act ⟨1, by decide⟩ 1 = 2 := by
  decide

end LaverTable

end LaverPrefixReading
