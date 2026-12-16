/-
  LaverScalingEngine/Section3Tables.lean
  Zero-Mathlib (`Init`-only) formalization of Section 3 (`Lemma 3.1` and §3.1)
  of `lt-n-huge-en.tex` (`source-en/tables.tex`):
  - Descending-row structural construction of finite tables `buildTableAux` and `A_s` (`laver`)
  - Strict row increase before return to zero, exact period `rowPeriod`, divisibility `d_a ∣ 2^s`
  - Monogenic cyclic-power recognition (`lemma_3_1_monogenic`): in any left-distributive
    system with two-sided absorber/left-unit `I`, if `g^{[1]}, ..., g^{[t]}` first hits `I` at `t`,
    then `t = 2^s` and `i ↦ g^{[i]}` is an injective homomorphism from `A_s`
  - Uniqueness of `A_s`, left-distributivity, projection homomorphisms `A_{s+1} → A_s`,
    and period persistence/doubling
  - Truncated valuation action `J_a(t) = v_s(a * 2^t)`, `v_s(a * y) = J_a(v_s(y))`,
    strict increase up to saturation, critical points `c_{J_a} = v_s(a)`, `Fix(J, u) ↔ u ≤ c_J`
  - Row operations `J ⊳ K` (`rowApp`) and `J K` (`rowComp`), identities (3.2)–(3.4)
  - Period sequence `p_n`, hypothesis `LT`, threshold `q(k)`, `j_*(t) = q(t+1) - 1`, and (3.5)
-/

import LaverScalingEngine.Basic

universe u

namespace LaverScalingEngine

/-! ### 1. Structural Table Construction of Prescribed Size `N ≥ 1` -/

/-- Construct a single row starting from column `0 → 0` by iterating `prev ↦ table prev aNext`. -/
def buildRow (aNext : Nat) (table : Nat → Nat → Nat) : Nat → Nat
  | 0 => 0
  | b + 1 => table (buildRow aNext table b) aNext

/-- Construct rows `N - 1, N - 2, ..., N - k` in descending order above base identity row `0`. -/
def buildTableAux (N : Nat) : Nat → Nat → Nat → Nat
  | 0, _, c => c % N
  | k + 1, r, c =>
    let prev := buildTableAux N k
    let a := N - 1 - k
    if r = a then
      buildRow ((a + 1) % N) prev c
    else
      prev r c

/-- Table of size `N` obtained after finalizing all rows `N - 1, ..., 1` above row `0`. -/
def sizeTable (N a b : Nat) : Nat :=
  buildTableAux N (N - 1) (a % N) b

/-- Finite classical Laver table `A_s` of size `2^s` on `{0, ..., 2^s - 1}` (cyclic mod `2^s`). -/
def laver (s a b : Nat) : Nat :=
  sizeTable (2 ^ s) a b

theorem buildTableAux_zero_row (N k c : Nat) (hk : k ≤ N - 1) :
    buildTableAux N k 0 c = c % N := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hne : (0 = N - 1 - k) = False := eq_false (by omega)
    simp only [buildTableAux, hne, ↓reduceIte]
    exact ih (by omega)

theorem buildTableAux_preserve {N k₁ k₂ r : Nat}
    (hk₁ : k₁ ≤ k₂) (hk₂ : k₂ ≤ N - 1) (hr : r = 0 ∨ N - k₁ ≤ r) (c : Nat) :
    buildTableAux N k₂ r c = buildTableAux N k₁ r c := by
  induction k₂ with
  | zero =>
    have hk0 : k₁ = 0 := by omega
    subst hk0
    rfl
  | succ k₂ ih =>
    rcases Nat.eq_or_lt_of_le hk₁ with rfl | hlt
    · rfl
    · have hne : r ≠ N - 1 - k₂ := by
        rcases hr with rfl | hge <;> omega
      have hne_eq : (r = N - 1 - k₂) = False := eq_false hne
      simp only [buildTableAux, hne_eq, ↓reduceIte]
      exact ih (by omega) (by omega)

theorem buildTableAux_row_eq {N k : Nat} (hk : k + 1 ≤ N - 1) (c : Nat) :
    buildTableAux N (N - 1) (N - 1 - k) c =
      buildRow ((N - 1 - k + 1) % N) (buildTableAux N k) c := by
  have hpres :=
    buildTableAux_preserve (N := N) (k₁ := k + 1) (k₂ := N - 1) (r := N - 1 - k)
      hk (Nat.le_refl _) (Or.inr (by omega)) c
  rw [hpres]
  simp only [buildTableAux, ↓reduceIte]

/-- Structural specification of a finalized nonzero row `1 ≤ r < N` in a table of size `N`. -/
def RowWellFormed (N : Nat) (row : Nat → Nat) (r : Nat) : Prop :=
  row 0 = 0 ∧
  (∀ c, row c < N) ∧
  (∀ c, row c = 0 ∨ r < row c) ∧
  ∃ d : Nat,
    1 ≤ d ∧ d ≤ N - r ∧
    row d = 0 ∧
    (∀ c, 1 ≤ c → c < d → r < row c) ∧
    (∀ c, 1 ≤ c → c + 1 < d → row c < row (c + 1)) ∧
    (∀ c, row (c + d) = row c)

private theorem buildRow_periodic {aNext : Nat} {table : Nat → Nat → Nat} {d : Nat}
    (hd : buildRow aNext table d = 0) :
    ∀ c, buildRow aNext table (c + d) = buildRow aNext table c
  | 0 => by
    rw [Nat.zero_add]
    exact hd
  | c + 1 => by
    simp only [Nat.succ_add, buildRow]
    rw [buildRow_periodic hd c]

private theorem buildRow_wellFormed {N a : Nat} {prev : Nat → Nat → Nat}
    (ha_pos : 1 ≤ a) (ha_lt : a < N)
    (hprev0 : ∀ c, prev 0 c = c % N)
    (hprev_gt : ∀ r, a < r → r < N → RowWellFormed N (prev r) r) :
    RowWellFormed N (buildRow ((a + 1) % N) prev) a := by
  have h_step : ∀ c, buildRow ((a + 1) % N) prev c = 0 →
      buildRow ((a + 1) % N) prev (c + 1) = (a + 1) % N := by
    intro c hc0
    change prev (buildRow ((a + 1) % N) prev c) ((a + 1) % N) = (a + 1) % N
    rw [hc0, hprev0]
    exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega))
  have h_advance : ∀ c, a < buildRow ((a + 1) % N) prev c → buildRow ((a + 1) % N) prev c < N →
      (buildRow ((a + 1) % N) prev (c + 1) = 0 ∨
        (buildRow ((a + 1) % N) prev c < buildRow ((a + 1) % N) prev (c + 1) ∧
          buildRow ((a + 1) % N) prev (c + 1) < N)) := by
    intro c hgt hlt
    rcases hprev_gt (buildRow ((a + 1) % N) prev c) hgt hlt with ⟨_, hbound, hor, _⟩
    have hb1 : buildRow ((a + 1) % N) prev (c + 1) < N := hbound ((a + 1) % N)
    rcases hor ((a + 1) % N) with hz | hinc
    · exact Or.inl hz
    · exact Or.inr ⟨hinc, hb1⟩
  have h_climb : ∀ c, 1 ≤ c →
      (∃ j, 1 ≤ j ∧ j ≤ c ∧ buildRow ((a + 1) % N) prev j = 0) ∨
      (a + c ≤ buildRow ((a + 1) % N) prev c ∧ buildRow ((a + 1) % N) prev c < N ∧
        (∀ j, 1 ≤ j → j ≤ c → a < buildRow ((a + 1) % N) prev j) ∧
        (∀ j, 1 ≤ j → j < c →
          buildRow ((a + 1) % N) prev j < buildRow ((a + 1) % N) prev (j + 1))) := by
    intro c hc1
    induction c with
    | zero => omega
    | succ c ih =>
      rcases Nat.eq_zero_or_pos c with rfl | hcpos
      · have hr1 : buildRow ((a + 1) % N) prev 1 = (a + 1) % N := h_step 0 rfl
        rcases Nat.eq_or_lt_of_le (show a + 1 ≤ N by omega) with heqN | hltN
        · left
          refine ⟨1, Nat.le_refl 1, Nat.le_refl 1, ?_⟩
          rw [hr1, heqN, Nat.mod_self]
        · right
          have haNext : (a + 1) % N = a + 1 := Nat.mod_eq_of_lt hltN
          rw [hr1, haNext]
          refine ⟨Nat.le_refl _, hltN, ?_, ?_⟩
          · intro j hj1 hjle
            have hj : j = 1 := by omega
            subst hj
            have hr1' : buildRow (a + 1) prev 1 = a + 1 := by
              rw [← haNext]
              exact hr1
            rw [hr1']
            omega
          · intro j hj1 hjlt
            omega
      · rcases ih hcpos with ⟨j, hj1, hjc, hj0⟩ | ⟨hge, hltN, hall_gt, hall_inc⟩
        · exact Or.inl ⟨j, hj1, by omega, hj0⟩
        · have hgt_c : a < buildRow ((a + 1) % N) prev c := hall_gt c hcpos (Nat.le_refl c)
          rcases h_advance c hgt_c hltN with hz1 | ⟨hinc1, hlt1⟩
          · exact Or.inl ⟨c + 1, by omega, Nat.le_refl _, hz1⟩
          · right
            refine ⟨by omega, hlt1, ?_, ?_⟩
            · intro j hj1 hjle
              rcases Nat.eq_or_lt_of_le hjle with rfl | hjlt
              · omega
              · exact hall_gt j hj1 (by omega)
            · intro j hj1 hjlt
              rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hjlt) with rfl | hjlt'
              · exact hinc1
              · exact hall_inc j hj1 hjlt'
  have hex_zero : ∃ j, 1 ≤ j ∧ j ≤ N - a ∧ buildRow ((a + 1) % N) prev j = 0 := by
    rcases h_climb (N - a) (by omega) with hex | ⟨hge, hltN, _, _⟩
    · exact hex
    · omega
  let P : Nat → Prop := fun j => 1 ≤ j ∧ buildRow ((a + 1) % N) prev j = 0
  have hexP : ∃ j, P j := by
    rcases hex_zero with ⟨j, hj1, _, hj0⟩
    exact ⟨j, hj1, hj0⟩
  let d := natFind P hexP
  have hd_spec : P d := natFind_spec hexP
  have hd1 : 1 ≤ d := hd_spec.1
  have hd0 : buildRow ((a + 1) % N) prev d = 0 := hd_spec.2
  have hd_le : d ≤ N - a := by
    rcases hex_zero with ⟨j, hj1, hjle, hj0⟩
    exact Nat.le_trans (natFind_le hexP ⟨hj1, hj0⟩) hjle
  have hd_min : ∀ j, 1 ≤ j → j < d → buildRow ((a + 1) % N) prev j ≠ 0 := by
    intro j hj1 hjd h0
    exact natFind_min hexP hjd ⟨hj1, h0⟩
  have hper : ∀ c, buildRow ((a + 1) % N) prev (c + d) = buildRow ((a + 1) % N) prev c :=
    buildRow_periodic hd0
  have h_before_d :
      (∀ c, 1 ≤ c → c < d →
        a < buildRow ((a + 1) % N) prev c ∧ buildRow ((a + 1) % N) prev c < N) ∧
      (∀ c, 1 ≤ c → c + 1 < d →
        buildRow ((a + 1) % N) prev c < buildRow ((a + 1) % N) prev (c + 1)) := by
    rcases Nat.eq_or_lt_of_le hd1 with heq1 | hgt1
    · exact ⟨fun _ h1 h2 => by omega, fun _ h1 h2 => by omega⟩
    · rcases h_climb (d - 1) (by omega) with ⟨j, hj1, hjle, hj0⟩ | ⟨_, hltN, hgt_all, hinc_all⟩
      · exfalso
        exact hd_min j hj1 (by omega) hj0
      · refine ⟨?_, ?_⟩
        · intro c hc1 hcd
          have hgt : a < buildRow ((a + 1) % N) prev c := hgt_all c hc1 (by omega)
          have hmono_upto : ∀ m, c ≤ m → m ≤ d - 1 →
              buildRow ((a + 1) % N) prev c ≤ buildRow ((a + 1) % N) prev m := by
            intro m hcm hmd
            induction m with
            | zero => omega
            | succ m ihm =>
              rcases Nat.eq_or_lt_of_le hcm with rfl | hltm
              · exact Nat.le_refl _
              · have h1 := ihm (by omega) (by omega)
                have h2 := hinc_all m (by omega) (by omega)
                omega
          have hle_last := hmono_upto (d - 1) (by omega) (Nat.le_refl _)
          exact ⟨hgt, Nat.lt_of_le_of_lt hle_last hltN⟩
        · intro c hc1 hc1d
          exact hinc_all c hc1 (by omega)
  have h_mod_d : ∀ c, buildRow ((a + 1) % N) prev c = buildRow ((a + 1) % N) prev (c % d) := by
    intro c
    have hdiv : c = (c % d) + d * (c / d) := by
      have := Nat.div_add_mod c d
      omega
    conv => lhs; rw [hdiv]
    generalize c / d = q
    induction q with
    | zero => simp
    | succ q ihq =>
      rw [Nat.mul_succ, ← Nat.add_assoc, hper, ihq]
  refine ⟨rfl, ?_, ?_, d, hd1, hd_le, hd0, ?_, h_before_d.2, hper⟩
  · intro c
    rw [h_mod_d c]
    have hrem_lt : c % d < d := Nat.mod_lt c (by omega)
    rcases Nat.eq_zero_or_pos (c % d) with hz | hpos
    · rw [hz, buildRow]; omega
    · exact (h_before_d.1 (c % d) hpos hrem_lt).2
  · intro c
    rw [h_mod_d c]
    have hrem_lt : c % d < d := Nat.mod_lt c (by omega)
    rcases Nat.eq_zero_or_pos (c % d) with hz | hpos
    · rw [hz]; exact Or.inl rfl
    · exact Or.inr (h_before_d.1 (c % d) hpos hrem_lt).1
  · intro c hc1 hcd
    exact (h_before_d.1 c hc1 hcd).1

private theorem buildTableAux_rows_wellFormed {N : Nat} (_hN : 1 ≤ N) :
    ∀ (k : Nat), k ≤ N - 1 →
      ∀ r, N - k ≤ r → r < N → RowWellFormed N (buildTableAux N k r) r
  | 0, _, r, hge, hlt => by omega
  | k + 1, hk1, r, hge, hlt => by
    have ih := buildTableAux_rows_wellFormed _hN k (by omega)
    rcases Nat.eq_or_lt_of_le (show N - 1 - k ≤ r by omega) with hr_eq | hr_gt
    · have hr_eq' : r = N - 1 - k := hr_eq.symm
      subst hr_eq'
      have heq_fn : buildTableAux N (k + 1) (N - 1 - k) =
          buildRow ((N - 1 - k + 1) % N) (buildTableAux N k) := by
        funext c
        simp only [buildTableAux, ↓reduceIte]
      rw [heq_fn]
      apply buildRow_wellFormed (by omega) (by omega)
      · intro c
        exact buildTableAux_zero_row N k c (by omega)
      · intro r' har' hr'N
        exact ih r' (by omega) hr'N
    · have hne : (r = N - 1 - k) = False := eq_false (by omega)
      have heq_fn : buildTableAux N (k + 1) r = buildTableAux N k r := by
        funext c
        simp only [buildTableAux, hne, ↓reduceIte]
      rw [heq_fn]
      exact ih r (by omega) hlt

theorem sizeTable_rowWellFormed {N a : Nat} (hN : 1 ≤ N) (ha1 : 1 ≤ a) (haN : a < N) :
    RowWellFormed N (sizeTable N a) a := by
  have heq : sizeTable N a = buildTableAux N (N - 1) a := by
    funext c
    simp only [sizeTable, Nat.mod_eq_of_lt haN]
  rw [heq]
  exact buildTableAux_rows_wellFormed hN (N - 1) (Nat.le_refl _) a (by omega) haN

theorem sizeTable_mod_left (N a b : Nat) : sizeTable N (a % N) b = sizeTable N a b := by
  simp only [sizeTable, Nat.mod_mod]

theorem sizeTable_zero_left {N : Nat} (_hN : 1 ≤ N) (b : Nat) :
    sizeTable N 0 b = b % N := by
  simp only [sizeTable, Nat.zero_mod]
  exact buildTableAux_zero_row N (N - 1) b (Nat.le_refl _)

theorem sizeTable_zero_right {N : Nat} (hN : 1 ≤ N) (a : Nat) :
    sizeTable N a 0 = 0 := by
  have hmod : a % N < N := Nat.mod_lt a hN
  rw [← sizeTable_mod_left]
  rcases Nat.eq_zero_or_pos (a % N) with hz | hpos
  · rw [hz, sizeTable_zero_left hN]
    exact Nat.zero_mod N
  · exact (sizeTable_rowWellFormed hN hpos hmod).1

theorem sizeTable_lt {N : Nat} (hN : 1 ≤ N) (a b : Nat) :
    sizeTable N a b < N := by
  have hmod : a % N < N := Nat.mod_lt a hN
  rw [← sizeTable_mod_left]
  rcases Nat.eq_zero_or_pos (a % N) with hz | hpos
  · rw [hz, sizeTable_zero_left hN]
    exact Nat.mod_lt b hN
  · exact (sizeTable_rowWellFormed hN hpos hmod).2.1 b

theorem sizeTable_zero_or_gt {N a : Nat} (hN : 1 ≤ N) (ha1 : 1 ≤ a) (haN : a < N) (b : Nat) :
    sizeTable N a b = 0 ∨ a < sizeTable N a b :=
  (sizeTable_rowWellFormed hN ha1 haN).2.2.1 b

theorem sizeTable_one_right {N a : Nat} (hN : 1 ≤ N) (haN : a < N) :
    sizeTable N a 1 = (a + 1) % N := by
  rcases Nat.eq_zero_or_pos a with rfl | hpos
  · rw [sizeTable_zero_left hN]
  · simp only [sizeTable, Nat.mod_eq_of_lt haN]
    let k := N - 1 - a
    have ha_eq : a = N - 1 - k := by omega
    rw [ha_eq, buildTableAux_row_eq (by omega)]
    simp only [buildRow]
    rw [buildTableAux_zero_row N k _ (by omega)]
    exact Nat.mod_eq_of_lt (Nat.mod_lt _ hN)

/-- Core index recursion (3.1): `a * (b + 1) = (a * b) * ((a + 1) % N)` for `a < N`. -/
theorem sizeTable_succ_right {N a : Nat} (hN : 1 ≤ N) (haN : a < N) (b : Nat) :
    sizeTable N a (b + 1) = sizeTable N (sizeTable N a b) ((a + 1) % N) := by
  rcases Nat.eq_zero_or_pos a with rfl | hpos
  · rw [sizeTable_zero_left hN, sizeTable_zero_left hN]
    have hr_lt : b % N < N := Nat.mod_lt b hN
    rcases Nat.eq_or_lt_of_le hN with h1 | hgt1
    · have hN1 : N = 1 := h1.symm
      subst hN1
      rw [Nat.mod_one, Nat.mod_one, sizeTable_zero_right hN]
    · have h1mod : (0 + 1) % N = 1 := Nat.mod_eq_of_lt hgt1
      rw [h1mod, sizeTable_one_right hN hr_lt]
      exact (Nat.mod_add_mod b N 1).symm
  · let k := N - 1 - a
    have hk : k + 1 ≤ N - 1 := by omega
    have ha_eq : a = N - 1 - k := by omega
    have h_lhs : sizeTable N a (b + 1) =
        buildTableAux N k (sizeTable N a b) ((a + 1) % N) := by
      have h1 : sizeTable N a (b + 1) = buildTableAux N (N - 1) (N - 1 - k) (b + 1) := by
        simp only [sizeTable, Nat.mod_eq_of_lt haN]
        rw [← ha_eq]
      have h2 : sizeTable N a b = buildTableAux N (N - 1) (N - 1 - k) b := by
        simp only [sizeTable, Nat.mod_eq_of_lt haN]
        rw [← ha_eq]
      rw [h1, h2, buildTableAux_row_eq hk (b + 1), buildTableAux_row_eq hk b]
      simp only [buildRow]
      have ha1_eq : (N - 1 - k + 1) % N = (a + 1) % N := by rw [← ha_eq]
      rw [ha1_eq]
    rw [h_lhs]
    have hv_lt : sizeTable N a b < N := sizeTable_lt hN a b
    have hv_or : sizeTable N a b = 0 ∨ N - k ≤ sizeTable N a b := by
      rcases sizeTable_zero_or_gt hN hpos haN b with hz | hgt
      · exact Or.inl hz
      · exact Or.inr (by omega)
    have hpres :=
      buildTableAux_preserve (N := N) (k₁ := k) (k₂ := N - 1) (r := sizeTable N a b)
        (by omega) (Nat.le_refl _) hv_or ((a + 1) % N)
    rw [← hpres]
    have hst : sizeTable N (sizeTable N a b) ((a + 1) % N) =
        buildTableAux N (N - 1) (sizeTable N a b) ((a + 1) % N) := by
      change buildTableAux N (N - 1) (sizeTable N a b % N) ((a + 1) % N) = _
      rw [Nat.mod_eq_of_lt hv_lt]
    rw [hst]

private theorem sizeRowPeriod_exists {N : Nat} (hN : 1 ≤ N) (a : Nat) :
    ∃ d, 1 ≤ d ∧ sizeTable N a d = 0 := by
  have hmod : a % N < N := Nat.mod_lt a hN
  rcases Nat.eq_zero_or_pos (a % N) with hz | hpos
  · refine ⟨N, hN, ?_⟩
    rw [← sizeTable_mod_left, hz, sizeTable_zero_left hN, Nat.mod_self]
  · rcases (sizeTable_rowWellFormed hN hpos hmod).2.2.2 with ⟨d, hd1, _, hd0, _⟩
    refine ⟨d, hd1, ?_⟩
    rw [← sizeTable_mod_left]
    exact hd0

/-- Least positive period of row `a` in `sizeTable N` (`N ≥ 1`). -/
def sizeRowPeriod (N : Nat) (hN : 1 ≤ N) (a : Nat) : Nat :=
  natFind (fun d => 1 ≤ d ∧ sizeTable N a d = 0) (sizeRowPeriod_exists hN a)

theorem sizeRowPeriod_pos {N : Nat} (hN : 1 ≤ N) (a : Nat) :
    1 ≤ sizeRowPeriod N hN a :=
  (natFind_spec (sizeRowPeriod_exists hN a)).1

theorem sizeRowPeriod_zero {N : Nat} (hN : 1 ≤ N) (a : Nat) :
    sizeTable N a (sizeRowPeriod N hN a) = 0 :=
  (natFind_spec (sizeRowPeriod_exists hN a)).2

theorem sizeRowPeriod_min {N : Nat} (hN : 1 ≤ N) (a : Nat)
    {c : Nat} (hc1 : 1 ≤ c) (hclt : c < sizeRowPeriod N hN a) :
    sizeTable N a c ≠ 0 := by
  intro h0
  exact natFind_min (sizeRowPeriod_exists hN a) hclt ⟨hc1, h0⟩

theorem sizeRowPeriod_le_of_zero {N : Nat} (hN : 1 ≤ N) {a d : Nat}
    (hd1 : 1 ≤ d) (hd0 : sizeTable N a d = 0) :
    sizeRowPeriod N hN a ≤ d :=
  natFind_le (sizeRowPeriod_exists hN a) ⟨hd1, hd0⟩

theorem sizeRowPeriod_mod_left {N : Nat} (hN : 1 ≤ N) (a : Nat) :
    sizeRowPeriod N hN (a % N) = sizeRowPeriod N hN a := by
  have h1 : sizeRowPeriod N hN (a % N) ≤ sizeRowPeriod N hN a := by
    apply sizeRowPeriod_le_of_zero hN (sizeRowPeriod_pos hN a)
    rw [sizeTable_mod_left]
    exact sizeRowPeriod_zero hN a
  have h2 : sizeRowPeriod N hN a ≤ sizeRowPeriod N hN (a % N) := by
    apply sizeRowPeriod_le_of_zero hN (sizeRowPeriod_pos hN (a % N))
    rw [← sizeTable_mod_left]
    exact sizeRowPeriod_zero hN (a % N)
  omega

theorem sizeRowPeriod_zero_row {N : Nat} (hN : 1 ≤ N) :
    sizeRowPeriod N hN 0 = N := by
  have hle : sizeRowPeriod N hN 0 ≤ N := by
    apply sizeRowPeriod_le_of_zero hN hN
    rw [sizeTable_zero_left hN, Nat.mod_self]
  rcases Nat.eq_or_lt_of_le hle with heq | hlt
  · exact heq
  · exfalso
    have hz := sizeRowPeriod_zero hN 0
    rw [sizeTable_zero_left hN, Nat.mod_eq_of_lt hlt] at hz
    have hpos := sizeRowPeriod_pos hN 0
    omega

theorem sizeRowPeriod_le_sub {N a : Nat} (hN : 1 ≤ N) (ha1 : 1 ≤ a) (haN : a < N) :
    sizeRowPeriod N hN a ≤ N - a := by
  rcases (sizeTable_rowWellFormed hN ha1 haN).2.2.2 with ⟨d, hd1, hdle, hd0, _⟩
  exact Nat.le_trans (sizeRowPeriod_le_of_zero hN hd1 hd0) hdle

theorem sizeRowPeriod_le {N : Nat} (hN : 1 ≤ N) (a : Nat) :
    sizeRowPeriod N hN a ≤ N := by
  rw [← sizeRowPeriod_mod_left hN a]
  have hlt : a % N < N := Nat.mod_lt a hN
  rcases Nat.eq_zero_or_pos (a % N) with hz | hpos
  · rw [hz, sizeRowPeriod_zero_row hN]
    exact Nat.le_refl N
  · have := sizeRowPeriod_le_sub hN hpos hlt
    omega

theorem sizeTable_add_period {N : Nat} (hN : 1 ≤ N) (a c : Nat) :
    sizeTable N a (c + sizeRowPeriod N hN a) = sizeTable N a c := by
  rw [← sizeTable_mod_left N a (c + sizeRowPeriod N hN a),
    ← sizeTable_mod_left N a c, ← sizeRowPeriod_mod_left hN a]
  have hlt : a % N < N := Nat.mod_lt a hN
  induction c with
  | zero =>
    rw [Nat.zero_add, sizeRowPeriod_zero hN, sizeTable_zero_right hN]
  | succ c ih =>
    rw [Nat.succ_add, sizeTable_succ_right hN hlt, sizeTable_succ_right hN hlt, ih]

theorem sizeTable_mod_period {N : Nat} (hN : 1 ≤ N) (a c : Nat) :
    sizeTable N a c = sizeTable N a (c % sizeRowPeriod N hN a) := by
  have hdiv : c = (c % sizeRowPeriod N hN a) + sizeRowPeriod N hN a * (c / sizeRowPeriod N hN a) := by
    have := Nat.div_add_mod c (sizeRowPeriod N hN a)
    omega
  conv => lhs; rw [hdiv]
  generalize c / sizeRowPeriod N hN a = q
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, sizeTable_add_period hN, ih]

theorem sizeTable_eq_zero_iff_period_dvd {N : Nat} (hN : 1 ≤ N) (a c : Nat) :
    sizeTable N a c = 0 ↔ sizeRowPeriod N hN a ∣ c := by
  let d := sizeRowPeriod N hN a
  have hd_pos : 1 ≤ d := sizeRowPeriod_pos hN a
  rw [sizeTable_mod_period hN a c]
  have hrem_lt : c % d < d := Nat.mod_lt c hd_pos
  constructor
  · intro hz
    rcases Nat.eq_zero_or_pos (c % d) with hrem0 | hrem_pos
    · exact Nat.dvd_of_mod_eq_zero hrem0
    · exact False.elim (sizeRowPeriod_min hN a hrem_pos hrem_lt hz)
  · intro hdvd
    rw [Nat.mod_eq_zero_of_dvd hdvd, sizeTable_zero_right hN]

theorem sizeTable_strictMono_before_period {N a : Nat}
    (hN : 1 ≤ N) (ha1 : 1 ≤ a) (haN : a < N)
    {c₁ c₂ : Nat} (hc₁ : 1 ≤ c₁) (h12 : c₁ < c₂) (hc₂ : c₂ < sizeRowPeriod N hN a) :
    sizeTable N a c₁ < sizeTable N a c₂ := by
  rcases (sizeTable_rowWellFormed hN ha1 haN).2.2.2 with ⟨d, hd1, _, hd0, _, hinc, _⟩
  have hper_le : sizeRowPeriod N hN a ≤ d := sizeRowPeriod_le_of_zero hN hd1 hd0
  have hstep : ∀ m, c₁ ≤ m → m < sizeRowPeriod N hN a → sizeTable N a c₁ ≤ sizeTable N a m := by
    intro m hcm hmp
    induction m with
    | zero => omega
    | succ m ihm =>
      rcases Nat.eq_or_lt_of_le hcm with rfl | hlt
      · exact Nat.le_refl _
      · have hle1 : sizeTable N a c₁ ≤ sizeTable N a m := ihm (by omega) (by omega)
        have hlt2 : sizeTable N a m < sizeTable N a (m + 1) := hinc m (by omega) (by omega)
        omega
  have hle_prev : sizeTable N a c₁ ≤ sizeTable N a (c₂ - 1) := hstep (c₂ - 1) (by omega) (by omega)
  have hlt_last : sizeTable N a (c₂ - 1) < sizeTable N a c₂ := by
    have heq : c₂ - 1 + 1 = c₂ := by omega
    rw [← heq]
    exact hinc (c₂ - 1) (by omega) (by omega)
  omega

/-! ### 2. Monogenic Cyclic-Power Recognition (`Lemma 3.1`, first direction) -/

/-- Left-associated cyclic powers `g^{[0]} = I`, `g^{[i+1]} = g^{[i]} * g`.
    Under `I * g = g`, we have `g^{[1]} = g`, matching `tables.tex` lines 3–4. -/
def cycPow {α : Type u} (op : α → α → α) (I g : α) : Nat → α
  | 0 => I
  | n + 1 => op (cycPow op I g n) g

private def rMulIter {α : Type u} (op : α → α → α) (g : α) : Nat → α → α
  | 0, x => x
  | k + 1, x => op (rMulIter op g k x) g

private theorem rMulIter_cycPow {α : Type u} (op : α → α → α) (I g : α) :
    ∀ k m : Nat, rMulIter op g k (cycPow op I g m) = cycPow op I g (m + k)
  | 0, _ => rfl
  | k + 1, m => by
    change op (rMulIter op g k (cycPow op I g m)) g = op (cycPow op I g (m + k)) g
    rw [rMulIter_cycPow op I g k m]

private theorem cycPow_periodic {α : Type u} {op : α → α → α} {I g : α} {t : Nat}
    (ht0 : cycPow op I g t = I) :
    ∀ n : Nat, cycPow op I g (n + t) = cycPow op I g n
  | 0 => by
    rw [Nat.zero_add]
    exact ht0
  | n + 1 => by
    simp only [Nat.succ_add, cycPow]
    rw [cycPow_periodic ht0 n]

private theorem cycPow_mod {α : Type u} {op : α → α → α} {I g : α} {t : Nat}
    (ht0 : cycPow op I g t = I) (n : Nat) :
    cycPow op I g n = cycPow op I g (n % t) := by
  rcases Nat.eq_zero_or_pos t with rfl | _
  · simp
  · have hdiv : n = (n % t) + t * (n / t) := by
      have := Nat.div_add_mod n t
      omega
    conv => lhs; rw [hdiv]
    generalize n / t = q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc, cycPow_periodic ht0, ih]

private theorem cycPow_inj_lt {α : Type u} {op : α → α → α} {I g : α} {t : Nat}
    (ht0 : cycPow op I g t = I)
    (hfirst : ∀ i, 1 ≤ i → i < t → cycPow op I g i ≠ I)
    {i j : Nat} (hi : i < t) (hj : j < t)
    (heq : cycPow op I g i = cycPow op I g j) : i = j := by
  rcases Nat.lt_trichotomy i j with hlt | hsame | hgt
  · exfalso
    have hshift := congrArg (rMulIter op g (t - j)) heq
    rw [rMulIter_cycPow, rMulIter_cycPow, show j + (t - j) = t by omega, ht0] at hshift
    exact hfirst (i + (t - j)) (by omega) (by omega) hshift
  · exact hsame
  · exfalso
    have hshift := congrArg (rMulIter op g (t - i)) heq.symm
    rw [rMulIter_cycPow, rMulIter_cycPow, show i + (t - i) = t by omega, ht0] at hshift
    exact hfirst (j + (t - i)) (by omega) (by omega) hshift

private theorem cycPow_op_eq_sizeTable {α : Type u} {op : α → α → α} {I g : α} {t : Nat}
    (hI_left : ∀ x, op I x = x)
    (hI_right : ∀ x, op x I = I)
    (hLD : ∀ x y z, op x (op y z) = op (op x y) (op x z))
    (ht1 : 1 ≤ t)
    (ht0 : cycPow op I g t = I) :
    ∀ a b : Nat, op (cycPow op I g a) (cycPow op I g b) = cycPow op I g (sizeTable t a b) := by
  have h_desc : ∀ k : Nat, k ≤ t - 1 →
      ∀ a : Nat, (a = 0 ∨ t - k ≤ a) → a < t →
        ∀ b : Nat, op (cycPow op I g a) (cycPow op I g b) = cycPow op I g (sizeTable t a b) := by
    intro k hk
    induction k with
    | zero =>
      intro a ha _ b
      have ha0 : a = 0 := by rcases ha with rfl | hge <;> omega
      subst ha0
      rw [cycPow, hI_left, sizeTable_zero_left ht1, ← cycPow_mod ht0]
    | succ k ih =>
      intro a ha hat
      rcases ha with rfl | hge
      · intro b
        rw [cycPow, hI_left, sizeTable_zero_left ht1, ← cycPow_mod ht0]
      · rcases Nat.eq_or_lt_of_le (show t - 1 - k ≤ a by omega) with ha_eq | ha_gt
        · have ha_eq' : a = t - 1 - k := ha_eq.symm
          subst ha_eq'
          let a₀ := t - 1 - k
          have ha₀_pos : 1 ≤ a₀ := by omega
          intro b
          induction b with
          | zero =>
            rw [cycPow, hI_right, sizeTable_zero_right ht1, cycPow]
          | succ b ihb =>
            rw [cycPow, hLD, ihb]
            have h_ag : op (cycPow op I g a₀) g = cycPow op I g ((a₀ + 1) % t) := by
              change cycPow op I g (a₀ + 1) = cycPow op I g ((a₀ + 1) % t)
              exact cycPow_mod ht0 (a₀ + 1)
            rw [h_ag]
            have hv_lt : sizeTable t a₀ b < t := sizeTable_lt ht1 a₀ b
            have hv_or : sizeTable t a₀ b = 0 ∨ t - k ≤ sizeTable t a₀ b := by
              rcases sizeTable_zero_or_gt ht1 ha₀_pos hat b with hz | hgt
              · exact Or.inl hz
              · exact Or.inr (by omega)
            rw [ih (by omega) (sizeTable t a₀ b) hv_or hv_lt ((a₀ + 1) % t)]
            rw [← sizeTable_succ_right ht1 hat b]
        · exact ih (by omega) a (Or.inr (by omega)) hat
  intro a b
  rw [cycPow_mod ht0 a, ← sizeTable_mod_left t a b]
  have hmod : a % t < t := Nat.mod_lt a ht1
  have hor : a % t = 0 ∨ t - (t - 1) ≤ a % t := by
    rcases Nat.eq_zero_or_pos (a % t) with hz | hpos
    · exact Or.inl hz
    · exact Or.inr (by omega)
  exact h_desc (t - 1) (Nat.le_refl _) (a % t) hor hmod b

private theorem lt_two_pow_self (m : Nat) : m < 2 ^ m := by
  induction m with
  | zero => decide
  | succ m ihm =>
    rw [Nat.pow_succ]
    omega

private theorem monogenic_first_hit_isPow2_aux :
    ∀ (n t : Nat), t ≤ n → 1 ≤ t →
      ∀ {α : Type u} (op : α → α → α) (I g : α),
        (∀ x, op I x = x) →
        (∀ x, op x I = I) →
        (∀ x y z, op x (op y z) = op (op x y) (op x z)) →
        cycPow op I g t = I →
        (∀ i, 1 ≤ i → i < t → cycPow op I g i ≠ I) →
        isPow2 t
  | 0, t, htn, ht1, _, _, _, _, _, _, _, _, _ => by omega
  | n + 1, t, htn, ht1, _, op, I, g, hIl, hIr, hLD, ht0, hfirst => by
    rcases Nat.eq_or_lt_of_le ht1 with ht_eq1 | _
    · rw [← ht_eq1]
      exact isPow2_one
    · have hop := cycPow_op_eq_sizeTable hIl hIr hLD ht1 ht0
      have hper_dvd : ∀ a, a < t → sizeRowPeriod t ht1 a ∣ t := by
        intro a hat
        apply (sizeTable_eq_zero_iff_period_dvd ht1 a t).mp
        have h1 : cycPow op I g (sizeTable t a t) = cycPow op I g 0 := by
          rw [← hop a t, ht0, hIr, cycPow]
        exact cycPow_inj_lt ht0 hfirst (sizeTable_lt ht1 a t) (by omega) h1
      have hper_pow2 : ∀ a, 1 ≤ a → a < t → isPow2 (sizeRowPeriod t ht1 a) := by
        intro a ha1 hat
        let g' := cycPow op I g ((a + 1) % t)
        have htrack : ∀ k, cycPow op I g' k = cycPow op I g (sizeTable t a k) := by
          intro k
          induction k with
          | zero => rw [cycPow, sizeTable_zero_right ht1, cycPow]
          | succ k ihk =>
            rw [cycPow, ihk, hop, ← sizeTable_succ_right ht1 hat k]
        let da := sizeRowPeriod t ht1 a
        have hda1 : 1 ≤ da := sizeRowPeriod_pos ht1 a
        have hda_lt : da < t := by
          have := sizeRowPeriod_le_sub ht1 ha1 hat
          omega
        have hda_hit : cycPow op I g' da = I := by
          rw [htrack da, sizeRowPeriod_zero ht1 a, cycPow]
        have hda_first : ∀ j, 1 ≤ j → j < da → cycPow op I g' j ≠ I := by
          intro j hj1 hjlt hbad
          rw [htrack j] at hbad
          have hidx0 : sizeTable t a j = 0 :=
            cycPow_inj_lt ht0 hfirst (sizeTable_lt ht1 a j) (by omega) hbad
          exact sizeRowPeriod_min ht1 a hj1 hjlt hidx0
        exact monogenic_first_hit_isPow2_aux n da (by omega) hda1 op I g' hIl hIr hLD hda_hit hda_first
      let kB := vTrunc t t
      let B := 2 ^ kB
      have hB_dvd : B ∣ t := dvd_pow_vTrunc t t
      have hkB_lt : kB < t := by
        rcases Nat.lt_or_ge kB t with hlt | hge
        · exact hlt
        · exfalso
          have h2t_dvd : 2 ^ t ∣ t := (pow2_dvd_iff_le_vTrunc t t t (Nat.le_refl t)).mpr hge
          have hle_t := Nat.le_of_dvd (by omega) h2t_dvd
          have := lt_two_pow_self t
          omega
      have h2B_ndvd : ¬ (2 * B ∣ t) := by
        intro hbad
        have hsucc : 2 ^ (kB + 1) = 2 * B := by
          change 2 ^ (kB + 1) = 2 * 2 ^ kB
          rw [Nat.pow_succ]
          omega
        apply not_dvd_succ_vTrunc hkB_lt
        rw [hsucc]
        exact hbad
      have hB_le : B ≤ t := Nat.le_of_dvd (by omega) hB_dvd
      rcases Nat.eq_or_lt_of_le hB_le with hBeq | hBlt
      · rw [← hBeq]
        exact isPow2_two_pow kB
      · exfalso
        rcases hB_dvd with ⟨q, hq⟩
        have hq_odd : q % 2 = 1 := by
          by_cases hqe : q % 2 = 0
          · exfalso
            apply h2B_ndvd
            rcases Nat.dvd_of_mod_eq_zero hqe with ⟨q', hq'⟩
            refine ⟨q', ?_⟩
            rw [hq, hq', ← Nat.mul_assoc, Nat.mul_comm B 2]
          · omega
        have hq_ge3 : 3 ≤ q := by
          have hq_gt1 : 1 < q := by
            rcases Nat.lt_or_ge 1 q with hgt | hle1
            · exact hgt
            · have : B * q ≤ B * 1 := Nat.mul_le_mul_left B hle1
              omega
          omega
        have hB_pos : 1 ≤ B := pow2_pos kB
        have ht_ge_3B : 3 * B ≤ t := by
          rw [hq, Nat.mul_comm B q]
          exact Nat.mul_le_mul_right B hq_ge3
        let a := t - 2 * B
        have hat : a < t := by omega
        have hB_dvd_a : B ∣ a := by
          refine ⟨q - 2, ?_⟩
          rw [Nat.mul_sub_left_distrib, ← hq]
          have : B * 2 = 2 * B := Nat.mul_comm B 2
          omega
        have hdc_dvd_a : ∀ c, a < c → c < t → sizeRowPeriod t ht1 c ∣ a := by
          intro c hac hct
          rcases hper_pow2 c (by omega) hct with ⟨kc, hkc⟩
          have hkc_dvd_t : 2 ^ kc ∣ t := by
            rw [← hkc]
            exact hper_dvd c hct
          have hkc_le : kc ≤ kB := by
            rcases Nat.lt_or_ge kc t with hlt | hge
            · exact (pow2_dvd_iff_le_vTrunc t t kc (Nat.le_of_lt hlt)).mp hkc_dvd_t
            · exfalso
              have h2t_dvd : 2 ^ t ∣ t := Nat.dvd_trans (pow2_dvd_pow2 hge) hkc_dvd_t
              have hle_t := Nat.le_of_dvd (by omega) h2t_dvd
              have := lt_two_pow_self t
              omega
          have hdc_dvd_B : sizeRowPeriod t ht1 c ∣ B := by
            rw [hkc]
            exact pow2_dvd_pow2 hkc_le
          exact Nat.dvd_trans hdc_dvd_B hB_dvd_a
        have hrun : ∀ k, 1 ≤ k → k ≤ 2 * B → sizeTable t a k = (a + k) % t := by
          intro k hk1 hk2B
          induction k with
          | zero => omega
          | succ k ihk =>
            rcases Nat.eq_zero_or_pos k with rfl | hkpos
            · exact sizeTable_one_right ht1 hat
            · have hprev : sizeTable t a k = a + k := by
                rw [ihk hkpos (by omega)]
                exact Nat.mod_eq_of_lt (by omega)
              rw [sizeTable_succ_right ht1 hat k, hprev]
              have hc_gt : a < a + k := by omega
              have hc_lt : a + k < t := by omega
              have ha1_mod : (a + 1) % t = a + 1 := Nat.mod_eq_of_lt (by omega)
              rw [ha1_mod]
              let pc := sizeRowPeriod t ht1 (a + k)
              have hdvd_c : pc ∣ a := hdc_dvd_a (a + k) hc_gt hc_lt
              rw [sizeTable_mod_period ht1 (a + k) (a + 1)]
              have hmod1 : (a + 1) % pc = 1 % pc := by
                rcases hdvd_c with ⟨m, hm⟩
                conv => lhs; arg 1; arg 1; rw [hm]
                rw [Nat.mul_add_mod]
              change sizeTable t (a + k) ((a + 1) % pc) = (a + (k + 1)) % t
              rw [hmod1, ← sizeTable_mod_period ht1 (a + k) 1, sizeTable_one_right ht1 hc_lt, Nat.add_assoc]
        have hzero_2B : sizeTable t a (2 * B) = 0 := by
          rw [hrun (2 * B) (by omega) (Nat.le_refl _)]
          have hsum : a + 2 * B = t := by omega
          rw [hsum, Nat.mod_self]
        have hnz_lt_2B : ∀ k, 1 ≤ k → k < 2 * B → sizeTable t a k ≠ 0 := by
          intro k hk1 hklt
          rw [hrun k hk1 (by omega), Nat.mod_eq_of_lt (by omega)]
          omega
        have hda_eq_2B : sizeRowPeriod t ht1 a = 2 * B := by
          have hle : sizeRowPeriod t ht1 a ≤ 2 * B :=
            sizeRowPeriod_le_of_zero ht1 (by omega) hzero_2B
          rcases Nat.eq_or_lt_of_le hle with heq | hlt
          · exact heq
          · exfalso
            exact hnz_lt_2B (sizeRowPeriod t ht1 a) (sizeRowPeriod_pos ht1 a) hlt
              (sizeRowPeriod_zero ht1 a)
        apply h2B_ndvd
        rw [← hda_eq_2B]
        exact hper_dvd a hat

/-- Power-of-two theorem from `Lemma 3.1` (`tables.tex` lines 38–47). -/
theorem monogenic_first_hit_isPow2 {α : Type u} (op : α → α → α) (I g : α)
    (hI_left : ∀ x, op I x = x)
    (hI_right : ∀ x, op x I = I)
    (hLD : ∀ x y z, op x (op y z) = op (op x y) (op x z))
    {t : Nat} (ht1 : 1 ≤ t)
    (ht0 : cycPow op I g t = I)
    (hfirst : ∀ i, 1 ≤ i → i < t → cycPow op I g i ≠ I) :
    isPow2 t :=
  monogenic_first_hit_isPow2_aux t t (Nat.le_refl t) ht1 op I g hI_left hI_right hLD ht0 hfirst

/-- Full monogenic cyclic-power recognition theorem (`Lemma 3.1`, `tables.tex` lines 9–11):
    if the first positive hit on `I` among `g^{[1]}, g^{[2]}, ...` is `g^{[t]}`, then `t = 2^s`
    and `i ↦ g^{[i]}` is an injective algebra homomorphism from `A_s`. -/
theorem lemma_3_1_monogenic {α : Type u} (op : α → α → α) (I g : α)
    (hI_left : ∀ x, op I x = x)
    (hI_right : ∀ x, op x I = I)
    (hLD : ∀ x y z, op x (op y z) = op (op x y) (op x z))
    {t : Nat} (ht1 : 1 ≤ t)
    (ht0 : cycPow op I g t = I)
    (hfirst : ∀ i, 1 ≤ i → i < t → cycPow op I g i ≠ I) :
    ∃ s : Nat,
      t = 2 ^ s ∧
      (∀ i j, i < 2 ^ s → j < 2 ^ s → cycPow op I g i = cycPow op I g j → i = j) ∧
      (∀ a b, op (cycPow op I g a) (cycPow op I g b) = cycPow op I g (laver s a b)) := by
  rcases monogenic_first_hit_isPow2 op I g hI_left hI_right hLD ht1 ht0 hfirst with ⟨s, hs⟩
  refine ⟨s, hs, ?_, ?_⟩
  · intro i j hi hj heq
    rw [← hs] at hi hj
    exact cycPow_inj_lt ht0 hfirst hi hj heq
  · intro a b
    have hop := cycPow_op_eq_sizeTable hI_left hI_right hLD ht1 ht0 a b
    rw [hs] at hop
    exact hop

/-! ### 3. Properties of the Classical Laver Tables `A_s` (`Lemma 3.1`, converse direction) -/

/-- Least positive period of row `a` in `A_s`. -/
def period (s a : Nat) : Nat :=
  sizeRowPeriod (2 ^ s) (pow2_pos s) a

theorem laver_lt (s a b : Nat) : laver s a b < 2 ^ s :=
  sizeTable_lt (pow2_pos s) a b

theorem laver_mod_left (s a b : Nat) : laver s (a % 2 ^ s) b = laver s a b :=
  sizeTable_mod_left (2 ^ s) a b

theorem laver_zero_left (s b : Nat) : laver s 0 b = b % 2 ^ s :=
  sizeTable_zero_left (pow2_pos s) b

theorem laver_zero_right (s a : Nat) : laver s a 0 = 0 :=
  sizeTable_zero_right (pow2_pos s) a

theorem laver_one_right_lt {s a : Nat} (ha : a < 2 ^ s) :
    laver s a 1 = (a + 1) % 2 ^ s :=
  sizeTable_one_right (pow2_pos s) ha

theorem laver_one_right (s a : Nat) : laver s a 1 = (a + 1) % 2 ^ s := by
  rw [← laver_mod_left, laver_one_right_lt (Nat.mod_lt a (pow2_pos s))]
  exact Nat.mod_add_mod a (2 ^ s) 1

theorem laver_succ_right_lt {s a : Nat} (ha : a < 2 ^ s) (b : Nat) :
    laver s a (b + 1) = laver s (laver s a b) ((a + 1) % 2 ^ s) :=
  sizeTable_succ_right (pow2_pos s) ha b

theorem laver_zero_or_gt {s a : Nat} (ha1 : 1 ≤ a) (ha : a < 2 ^ s) (b : Nat) :
    laver s a b = 0 ∨ a < laver s a b :=
  sizeTable_zero_or_gt (pow2_pos s) ha1 ha b

theorem period_pos (s a : Nat) : 1 ≤ period s a :=
  sizeRowPeriod_pos (pow2_pos s) a

theorem period_le (s a : Nat) : period s a ≤ 2 ^ s :=
  sizeRowPeriod_le (pow2_pos s) a

theorem period_le_of_zero {s a d : Nat} (hd1 : 1 ≤ d) (hd0 : laver s a d = 0) :
    period s a ≤ d :=
  sizeRowPeriod_le_of_zero (pow2_pos s) hd1 hd0

theorem period_le_sub {s a : Nat} (ha1 : 1 ≤ a) (ha : a < 2 ^ s) :
    period s a ≤ 2 ^ s - a :=
  sizeRowPeriod_le_sub (pow2_pos s) ha1 ha

theorem period_zero_row (s : Nat) : period s 0 = 2 ^ s :=
  sizeRowPeriod_zero_row (pow2_pos s)

theorem period_mod_left (s a : Nat) : period s (a % 2 ^ s) = period s a :=
  sizeRowPeriod_mod_left (pow2_pos s) a

theorem laver_period_zero (s a : Nat) : laver s a (period s a) = 0 :=
  sizeRowPeriod_zero (pow2_pos s) a

theorem laver_ne_zero_lt_period {s a c : Nat} (hc1 : 1 ≤ c) (hc : c < period s a) :
    laver s a c ≠ 0 :=
  sizeRowPeriod_min (pow2_pos s) a hc1 hc

theorem laver_add_period (s a c : Nat) : laver s a (c + period s a) = laver s a c :=
  sizeTable_add_period (pow2_pos s) a c

theorem laver_mod_period (s a c : Nat) : laver s a c = laver s a (c % period s a) :=
  sizeTable_mod_period (pow2_pos s) a c

theorem laver_eq_zero_iff_period_dvd (s a c : Nat) :
    laver s a c = 0 ↔ period s a ∣ c :=
  sizeTable_eq_zero_iff_period_dvd (pow2_pos s) a c

theorem laver_strictMono_before_period {s a : Nat} (ha1 : 1 ≤ a) (ha : a < 2 ^ s)
    {c₁ c₂ : Nat} (hc₁ : 1 ≤ c₁) (h12 : c₁ < c₂) (hc₂ : c₂ < period s a) :
    laver s a c₁ < laver s a c₂ :=
  sizeTable_strictMono_before_period (pow2_pos s) ha1 ha hc₁ h12 hc₂

/-- Simultaneous induction on `s` proving projection, period doubling, and `period s a ∣ 2^s`
    (`tables.tex` lines 53–59). -/
private theorem laver_lift_core :
    ∀ s : Nat,
      (∀ a, period s a ∣ 2 ^ s) ∧
      (∀ a b, laver s a (b % 2 ^ s) = laver s a b) ∧
      (s > 0 → ∀ a b, (laver s a b) % 2 ^ (s - 1) = laver (s - 1) a b) ∧
      (s > 0 → ∀ a, period s a = period (s - 1) a ∨ period s a = 2 * period (s - 1) a)
  | 0 => by
    have hp0 : ∀ a, period 0 a = 1 := by
      intro a
      have h1 := period_pos 0 a
      have h2 := period_le 0 a
      omega
    refine ⟨?_, ?_, fun h => by omega, fun h => by omega⟩
    · intro a; rw [hp0 a]; exact ⟨1, rfl⟩
    · intro a b
      have hb0 : b % 2 ^ 0 = 0 := Nat.mod_one b
      rw [hb0, laver_zero_right]
      have hl := laver_lt 0 a b
      omega
  | s + 1 => by
    rcases laver_lift_core s with ⟨hdvd_s, hmod_b_s, _, _⟩
    have hmod_step : ∀ x, (x % 2 ^ (s + 1)) % 2 ^ s = x % 2 ^ s := by
      intro x
      exact Nat.mod_mod_of_dvd x (pow2_dvd_pow2 (Nat.le_succ s))
    have hproj : ∀ a b, (laver (s + 1) a b) % 2 ^ s = laver s a b := by
      have hdesc : ∀ k : Nat, k ≤ 2 ^ (s + 1) - 1 →
          ∀ a, (a = 0 ∨ 2 ^ (s + 1) - k ≤ a) → a < 2 ^ (s + 1) →
            ∀ b, (laver (s + 1) a b) % 2 ^ s = laver s a b := by
        intro k hk
        induction k with
        | zero =>
          intro a ha _ b
          have ha0 : a = 0 := by rcases ha with rfl | hge <;> omega
          subst ha0
          rw [laver_zero_left, laver_zero_left, hmod_step]
        | succ k ih =>
          intro a ha hat
          rcases ha with rfl | hge
          · intro b
            rw [laver_zero_left, laver_zero_left, hmod_step]
          · rcases Nat.eq_or_lt_of_le (show 2 ^ (s + 1) - 1 - k ≤ a by omega) with ha_eq | ha_gt
            · have ha_eq' : a = 2 ^ (s + 1) - 1 - k := ha_eq.symm
              subst ha_eq'
              let a₀ := 2 ^ (s + 1) - 1 - k
              have ha₀_pos : 1 ≤ a₀ := by omega
              intro b
              induction b with
              | zero =>
                rw [laver_zero_right, laver_zero_right, Nat.zero_mod]
              | succ b ihb =>
                rw [laver_succ_right_lt hat]
                have hv_lt : laver (s + 1) a₀ b < 2 ^ (s + 1) := laver_lt (s + 1) a₀ b
                have hv_or : laver (s + 1) a₀ b = 0 ∨ 2 ^ (s + 1) - k ≤ laver (s + 1) a₀ b := by
                  rcases laver_zero_or_gt ha₀_pos hat b with hz | hgt
                  · exact Or.inl hz
                  · exact Or.inr (by omega)
                rw [ih (by omega) (laver (s + 1) a₀ b) hv_or hv_lt ((a₀ + 1) % 2 ^ (s + 1))]
                rw [← laver_mod_left s (laver (s + 1) a₀ b), ihb]
                rw [← hmod_b_s (laver s a₀ b) ((a₀ + 1) % 2 ^ (s + 1))]
                rw [hmod_step (a₀ + 1), hmod_b_s]
                conv => rhs; rw [← laver_mod_left s a₀ (b + 1)]
                rw [laver_succ_right_lt (Nat.mod_lt a₀ (pow2_pos s))]
                rw [laver_mod_left s a₀ b]
                rw [← hmod_b_s (laver s a₀ b) ((a₀ % 2 ^ s + 1) % 2 ^ s)]
                rw [Nat.mod_mod, Nat.mod_add_mod, hmod_b_s]
            · exact ih (by omega) a (Or.inr (by omega)) hat
      intro a b
      rw [← laver_mod_left (s + 1) a b, ← laver_mod_left s a b,
        ← hmod_step a, laver_mod_left s (a % 2 ^ (s + 1)) b]
      have hlt : a % 2 ^ (s + 1) < 2 ^ (s + 1) := Nat.mod_lt a (pow2_pos (s + 1))
      have hor : a % 2 ^ (s + 1) = 0 ∨ 2 ^ (s + 1) - (2 ^ (s + 1) - 1) ≤ a % 2 ^ (s + 1) := by
        rcases Nat.eq_zero_or_pos (a % 2 ^ (s + 1)) with hz | hpos
        · exact Or.inl hz
        · exact Or.inr (by omega)
      exact hdesc (2 ^ (s + 1) - 1) (Nat.le_refl _) (a % 2 ^ (s + 1)) hor hlt b
    have hper_step : ∀ a, period (s + 1) a = period s a ∨ period (s + 1) a = 2 * period s a := by
      intro a
      rw [← period_mod_left (s + 1) a, ← period_mod_left s a,
        ← hmod_step a, period_mod_left s (a % 2 ^ (s + 1))]
      generalize h_a' : a % 2 ^ (s + 1) = a'
      have ha'_lt : a' < 2 ^ (s + 1) := by rw [← h_a']; exact Nat.mod_lt a (pow2_pos (s + 1))
      rcases Nat.eq_zero_or_pos a' with rfl | ha'_pos
      · rw [period_zero_row (s + 1), period_zero_row s, Nat.pow_succ, Nat.mul_comm]
        exact Or.inr rfl
      · let p := period s a'
        have hp_pos : 1 ≤ p := period_pos s a'
        have hnz_lt_p : ∀ c, 1 ≤ c → c < p → laver (s + 1) a' c ≠ 0 := by
          intro c hc1 hcp h0
          have h0s : laver s a' c = 0 := by
            rw [← hproj a' c, h0, Nat.zero_mod]
          exact laver_ne_zero_lt_period hc1 hcp h0s
        have hmod_p : (laver (s + 1) a' p) % 2 ^ s = 0 := by
          rw [hproj a' p]
          exact laver_period_zero s a'
        have hlt_p : laver (s + 1) a' p < 2 ^ (s + 1) := laver_lt (s + 1) a' p
        have hval_p : laver (s + 1) a' p = 0 ∨ laver (s + 1) a' p = 2 ^ s := by
          have hdvd := Nat.dvd_of_mod_eq_zero hmod_p
          rcases hdvd with ⟨q, hq⟩
          rw [Nat.pow_succ] at hlt_p
          rcases q with _ | _ | q'
          · rw [Nat.mul_zero] at hq; exact Or.inl hq
          · rw [Nat.mul_one] at hq; exact Or.inr hq
          · exfalso
            have hge : 2 ^ s * 2 ≤ 2 ^ s * (q' + 1 + 1) :=
              Nat.mul_le_mul_left (2 ^ s) (by omega)
            omega
        rcases hval_p with hp0 | hp_half
        · left
          have hle : period (s + 1) a' ≤ p := period_le_of_zero hp_pos hp0
          rcases Nat.eq_or_lt_of_le hle with heq | hlt
          · exact heq
          · exact False.elim (hnz_lt_p (period (s + 1) a') (period_pos (s + 1) a') hlt
              (laver_period_zero (s + 1) a'))
        · right
          have hnz_lt_2p : ∀ c, 1 ≤ c → c < 2 * p → laver (s + 1) a' c ≠ 0 := by
            intro c hc1 hc2p
            rcases Nat.lt_trichotomy c p with hlt | rfl | hgt
            · exact hnz_lt_p c hc1 hlt
            · rw [hp_half]; have := pow2_pos s; omega
            · intro h0
              have h0s : laver s a' c = 0 := by rw [← hproj a' c, h0, Nat.zero_mod]
              have heq_sub : c = (c - p) + p := by omega
              rw [heq_sub, laver_add_period s a'] at h0s
              exact laver_ne_zero_lt_period (by omega) (by omega) h0s
          have hge_2p : 2 * p ≤ period (s + 1) a' := by
            rcases Nat.lt_or_ge (period (s + 1) a') (2 * p) with hlt | hge
            · exact False.elim (hnz_lt_2p (period (s + 1) a') (period_pos (s + 1) a') hlt
                (laver_period_zero (s + 1) a'))
            · exact hge
          rcases Nat.eq_or_lt_of_le hge_2p with heq | hgt_2p
          · exact heq.symm
          · exfalso
            have hinc : laver (s + 1) a' p < laver (s + 1) a' (2 * p) :=
              laver_strictMono_before_period ha'_pos ha'_lt hp_pos (by omega) hgt_2p
            have hmod_2p : (laver (s + 1) a' (2 * p)) % 2 ^ s = 0 := by
              rw [hproj a' (2 * p), show 2 * p = p + p by omega,
                laver_add_period s a', laver_period_zero s a']
            rcases Nat.dvd_of_mod_eq_zero hmod_2p with ⟨q, hq⟩
            have hlt_2p : laver (s + 1) a' (2 * p) < 2 ^ s * 2 := by
              rw [← Nat.pow_succ]; exact laver_lt (s + 1) a' (2 * p)
            rw [hp_half, hq] at hinc
            rw [hq] at hlt_2p
            rcases q with _ | _ | q'
            · rw [Nat.mul_zero] at hinc; omega
            · rw [Nat.mul_one] at hinc; omega
            · have hge : 2 ^ s * 2 ≤ 2 ^ s * (q' + 1 + 1) :=
                Nat.mul_le_mul_left (2 ^ s) (by omega)
              omega
    have hdvd_next : ∀ a, period (s + 1) a ∣ 2 ^ (s + 1) := by
      intro a
      rcases hper_step a with heq | hdbl
      · rw [heq]
        exact Nat.dvd_trans (hdvd_s a) (pow2_dvd_pow2 (Nat.le_succ s))
      · rw [hdbl, Nat.pow_succ, Nat.mul_comm (2 ^ s) 2]
        rcases hdvd_s a with ⟨m, hm⟩
        refine ⟨m, ?_⟩
        rw [hm, Nat.mul_assoc]
    have hmod_b_next : ∀ a b, laver (s + 1) a (b % 2 ^ (s + 1)) = laver (s + 1) a b := by
      intro a b
      rw [laver_mod_period (s + 1) a (b % 2 ^ (s + 1)), laver_mod_period (s + 1) a b]
      rw [Nat.mod_mod_of_dvd b (hdvd_next a)]
    exact ⟨hdvd_next, hmod_b_next, fun _ => hproj, fun _ => hper_step⟩

theorem period_dvd_pow2 (s a : Nat) : period s a ∣ 2 ^ s :=
  (laver_lift_core s).1 a

theorem period_isPow2 (s a : Nat) : ∃ k ≤ s, period s a = 2 ^ k :=
  dvd_pow2_isPow2 s (period s a) (period_dvd_pow2 s a)

theorem laver_mod_right (s a b : Nat) : laver s a (b % 2 ^ s) = laver s a b :=
  (laver_lift_core s).2.1 a b

theorem laver_succ_right (s a b : Nat) :
    laver s a (b + 1) = laver s (laver s a b) (a + 1) := by
  rw [← laver_mod_left s a (b + 1), ← laver_mod_left s a b]
  rw [laver_succ_right_lt (Nat.mod_lt a (pow2_pos s)) b]
  rw [Nat.mod_add_mod, laver_mod_right]

theorem laver_proj_succ (s a b : Nat) :
    (laver (s + 1) a b) % 2 ^ s = laver s a b :=
  (laver_lift_core (s + 1)).2.2.1 (Nat.succ_pos s) a b

theorem laver_proj_le {h s : Nat} (hhs : h ≤ s) (a b : Nat) :
    (laver s a b) % 2 ^ h = laver h a b := by
  induction s with
  | zero =>
    have hh0 : h = 0 := by omega
    subst hh0
    exact Nat.mod_eq_of_lt (laver_lt 0 a b)
  | succ s ih =>
    rcases Nat.eq_or_lt_of_le hhs with rfl | hlt
    · exact Nat.mod_eq_of_lt (laver_lt (s + 1) a b)
    · have hle : h ≤ s := by omega
      rw [← ih hle, ← laver_proj_succ s a b]
      exact (Nat.mod_mod_of_dvd (laver (s + 1) a b) (pow2_dvd_pow2 hle)).symm

theorem period_lift_succ (s a : Nat) :
    period (s + 1) a = period s a ∨ period (s + 1) a = 2 * period s a :=
  (laver_lift_core (s + 1)).2.2.2 (Nat.succ_pos s) a

/-- Left-distributivity in `A_s` (`tables.tex` lines 61–75): `a * (b * c) = (a * b) * (a * c)`. -/
theorem laver_left_distrib (s a b c : Nat) :
    laver s a (laver s b c) = laver s (laver s a b) (laver s a c) := by
  have hdesc_a : ∀ ka : Nat, ka ≤ 2 ^ s - 1 →
      ∀ a, (a = 0 ∨ 2 ^ s - ka ≤ a) → a < 2 ^ s →
        ∀ b, b < 2 ^ s → ∀ c, laver s a (laver s b c) = laver s (laver s a b) (laver s a c) := by
    intro ka hka
    induction ka with
    | zero =>
      intro a ha _ b hb_lt c
      have ha0 : a = 0 := by rcases ha with rfl | hge <;> omega
      subst ha0
      rw [laver_zero_left, laver_zero_left, laver_zero_left,
        Nat.mod_eq_of_lt (laver_lt s b c), Nat.mod_eq_of_lt hb_lt, laver_mod_right]
    | succ ka iha =>
      intro a ha ha_lt
      rcases ha with rfl | _
      · intro b hb_lt c
        rw [laver_zero_left, laver_zero_left, laver_zero_left,
          Nat.mod_eq_of_lt (laver_lt s b c), Nat.mod_eq_of_lt hb_lt, laver_mod_right]
      · rcases Nat.eq_or_lt_of_le (show 2 ^ s - 1 - ka ≤ a by omega) with ha_eq | ha_gt
        · have ha_eq' : a = 2 ^ s - 1 - ka := ha_eq.symm
          subst ha_eq'
          let a₀ := 2 ^ s - 1 - ka
          have ha₀_pos : 1 ≤ a₀ := by omega
          have hdesc_b : ∀ kb : Nat, kb ≤ 2 ^ s - 1 →
              ∀ b, (b = 0 ∨ 2 ^ s - kb ≤ b) → b < 2 ^ s →
                ∀ c, laver s a₀ (laver s b c) = laver s (laver s a₀ b) (laver s a₀ c) := by
            intro kb hkb
            induction kb with
            | zero =>
              intro b hb _ c
              have hb0 : b = 0 := by rcases hb with rfl | hge <;> omega
              subst hb0
              rw [laver_zero_left, laver_mod_right, laver_zero_right, laver_zero_left,
                Nat.mod_eq_of_lt (laver_lt s a₀ c)]
            | succ kb ihb =>
              intro b hb hb_lt
              rcases hb with rfl | _
              · intro c
                rw [laver_zero_left, laver_mod_right, laver_zero_right, laver_zero_left,
                  Nat.mod_eq_of_lt (laver_lt s a₀ c)]
              · rcases Nat.eq_or_lt_of_le (show 2 ^ s - 1 - kb ≤ b by omega) with hb_eq | hb_gt
                · have hb_eq' : b = 2 ^ s - 1 - kb := hb_eq.symm
                  subst hb_eq'
                  let b₀ := 2 ^ s - 1 - kb
                  have hb₀_pos : 1 ≤ b₀ := by omega
                  intro c
                  induction c with
                  | zero =>
                    rw [laver_zero_right, laver_zero_right, laver_zero_right]
                  | succ c ihc =>
                    have h1 : laver s a₀ (laver s b₀ (c + 1)) =
                        laver s (laver s a₀ (laver s b₀ c)) (laver s a₀ (b₀ + 1)) := by
                      rw [laver_succ_right s b₀ c]
                      have hbc_lt : laver s b₀ c < 2 ^ s := laver_lt s b₀ c
                      have hbc_or : laver s b₀ c = 0 ∨ 2 ^ s - kb ≤ laver s b₀ c := by
                        rcases laver_zero_or_gt hb₀_pos hb_lt c with hz | hgt
                        · exact Or.inl hz
                        · exact Or.inr (by omega)
                      exact ihb (by omega) (laver s b₀ c) hbc_or hbc_lt (b₀ + 1)
                    rw [h1, ihc, laver_succ_right s a₀ b₀]
                    have hab_lt : laver s a₀ b₀ < 2 ^ s := laver_lt s a₀ b₀
                    have hab_or : laver s a₀ b₀ = 0 ∨ 2 ^ s - ka ≤ laver s a₀ b₀ := by
                      rcases laver_zero_or_gt ha₀_pos ha_lt b₀ with hz | hgt
                      · exact Or.inl hz
                      · exact Or.inr (by omega)
                    have h2 := iha (by omega) (laver s a₀ b₀) hab_or hab_lt
                      (laver s a₀ c) (laver_lt s a₀ c) (a₀ + 1)
                    rw [← h2, ← laver_succ_right s a₀ c]
                · exact ihb (by omega) b (Or.inr (by omega)) hb_lt
          intro b hb_lt c
          have hor_b : b = 0 ∨ 2 ^ s - (2 ^ s - 1) ≤ b := by
            rcases Nat.eq_zero_or_pos b with rfl | hpos
            · exact Or.inl rfl
            · exact Or.inr (by omega)
          exact hdesc_b (2 ^ s - 1) (Nat.le_refl _) b hor_b hb_lt c
        · exact iha (by omega) a (Or.inr (by omega)) ha_lt
  have ha_lt : a % 2 ^ s < 2 ^ s := Nat.mod_lt a (pow2_pos s)
  have hb_lt : b % 2 ^ s < 2 ^ s := Nat.mod_lt b (pow2_pos s)
  have hor_a : a % 2 ^ s = 0 ∨ 2 ^ s - (2 ^ s - 1) ≤ a % 2 ^ s := by
    rcases Nat.eq_zero_or_pos (a % 2 ^ s) with hz | hpos
    · exact Or.inl hz
    · exact Or.inr (by omega)
  have hres := hdesc_a (2 ^ s - 1) (Nat.le_refl _) (a % 2 ^ s) hor_a ha_lt (b % 2 ^ s) hb_lt c
  have h1 : laver s (a % 2 ^ s) (b % 2 ^ s) = laver s a b := by
    rw [laver_mod_left, laver_mod_right]
  rw [h1, laver_mod_left, laver_mod_left, laver_mod_left] at hres
  exact hres

/-- Uniqueness of `A_s` (`Lemma 3.1`, `tables.tex` lines 32–36). -/
theorem laver_unique (s : Nat) (op : Nat → Nat → Nat)
    (_h_lt : ∀ a b, a < 2 ^ s → b < 2 ^ s → op a b < 2 ^ s)
    (h_zero_right : ∀ a, a < 2 ^ s → op a 0 = 0)
    (h_one_right : ∀ a, a < 2 ^ s → op a 1 = (a + 1) % 2 ^ s)
    (h_ld : ∀ a b c, a < 2 ^ s → b < 2 ^ s → c < 2 ^ s →
      op a (op b c) = op (op a b) (op a c)) :
    ∀ a b, a < 2 ^ s → b < 2 ^ s → op a b = laver s a b := by
  rcases Nat.eq_zero_or_pos s with rfl | hs_pos
  · intro a b ha hb
    have ha0 : a = 0 := by omega
    have hb0 : b = 0 := by omega
    subst ha0; subst hb0
    rw [h_zero_right 0 ha, laver_zero_right]
  · have h1_lt : 1 < 2 ^ s := by
      have := pow2_strictMono hs_pos
      simpa using this
    have hop0 : ∀ b, b < 2 ^ s → op 0 b = b := by
      intro b hb
      induction b with
      | zero => exact h_zero_right 0 (pow2_pos s)
      | succ b ih =>
        have hb_lt : b < 2 ^ s := by omega
        have hb1_eq : op b 1 = b + 1 := by
          rw [h_one_right b hb_lt, Nat.mod_eq_of_lt hb]
        rw [← hb1_eq, h_ld 0 b 1 (pow2_pos s) hb_lt h1_lt,
          ih hb_lt, h_one_right 0 (pow2_pos s), Nat.mod_eq_of_lt h1_lt, hb1_eq]
    have hdesc : ∀ k : Nat, k ≤ 2 ^ s - 1 →
        ∀ a, (a = 0 ∨ 2 ^ s - k ≤ a) → a < 2 ^ s →
          ∀ b, b < 2 ^ s → op a b = laver s a b := by
      intro k hk
      induction k with
      | zero =>
        intro a ha _ b hb
        have ha0 : a = 0 := by rcases ha with rfl | hge <;> omega
        subst ha0
        rw [hop0 b hb, laver_zero_left, Nat.mod_eq_of_lt hb]
      | succ k ih =>
        intro a ha ha_lt
        rcases ha with rfl | _
        · intro b hb
          rw [hop0 b hb, laver_zero_left, Nat.mod_eq_of_lt hb]
        · rcases Nat.eq_or_lt_of_le (show 2 ^ s - 1 - k ≤ a by omega) with ha_eq | ha_gt
          · have ha_eq' : a = 2 ^ s - 1 - k := ha_eq.symm
            subst ha_eq'
            let a₀ := 2 ^ s - 1 - k
            have ha₀_pos : 1 ≤ a₀ := by omega
            intro b hb
            induction b with
            | zero => rw [h_zero_right a₀ ha_lt, laver_zero_right]
            | succ b ihb =>
              have hb_lt : b < 2 ^ s := by omega
              have hb1_eq : op b 1 = b + 1 := by
                rw [h_one_right b hb_lt, Nat.mod_eq_of_lt hb]
              have hlhs : op a₀ (b + 1) = op (op a₀ b) (op a₀ 1) := by
                conv => lhs; rw [← hb1_eq]
                exact h_ld a₀ b 1 ha_lt hb_lt h1_lt
              rw [hlhs, ihb hb_lt, h_one_right a₀ ha_lt]
              have hv_lt : laver s a₀ b < 2 ^ s := laver_lt s a₀ b
              have hv_or : laver s a₀ b = 0 ∨ 2 ^ s - k ≤ laver s a₀ b := by
                rcases laver_zero_or_gt ha₀_pos ha_lt b with hz | hgt
                · exact Or.inl hz
                · exact Or.inr (by omega)
              rw [ih (by omega) (laver s a₀ b) hv_or hv_lt ((a₀ + 1) % 2 ^ s)
                (Nat.mod_lt _ (pow2_pos s))]
              rw [← laver_succ_right_lt ha_lt b]
          · exact ih (by omega) a (Or.inr (by omega)) ha_lt
    intro a b ha hb
    have hor : a = 0 ∨ 2 ^ s - (2 ^ s - 1) ≤ a := by
      rcases Nat.eq_zero_or_pos a with rfl | hpos
      · exact Or.inl rfl
      · exact Or.inr (by omega)
    exact hdesc (2 ^ s - 1) (Nat.le_refl _) a hor ha b hb

/-! ### 4. Section 3.1: Truncated Valuation Action `J_a` and Row Operations -/

/-- Action of row `a` on `{0, ..., s}` (`tables.tex` line 83): `J_a(t) = v_s(a * 2^t)`. -/
def J (s a t : Nat) : Nat :=
  vTrunc s (laver s a (2 ^ t))

theorem J_le (s a t : Nat) : J s a t ≤ s :=
  vTrunc_le s _

theorem J_mod_left (s a t : Nat) : J s (a % 2 ^ s) t = J s a t := by
  simp only [J, laver_mod_left]

/-- Fundamental valuation identity `v_s(a * y) = J_a(v_s(y))` (`tables.tex` line 87). -/
theorem vTrunc_laver_eq_J_vTrunc (s a y : Nat) :
    vTrunc s (laver s a y) = J s a (vTrunc s y) := by
  let vy := vTrunc s y
  have hdvd_iff : ∀ h, h ≤ s → (2 ^ h ∣ laver s a y ↔ 2 ^ h ∣ laver s a (2 ^ vy)) := by
    intro h hhs
    have hmod_iff : ∀ z, 2 ^ h ∣ z ↔ z % 2 ^ h = 0 :=
      fun z => ⟨Nat.mod_eq_zero_of_dvd, Nat.dvd_of_mod_eq_zero⟩
    rw [hmod_iff, hmod_iff, laver_proj_le hhs, laver_proj_le hhs,
      laver_eq_zero_iff_period_dvd, laver_eq_zero_iff_period_dvd]
    rcases period_isPow2 h a with ⟨k, hkh, hpk⟩
    rw [hpk, pow2_dvd_iff_le_vTrunc s y k (Nat.le_trans hkh hhs)]
    exact ⟨pow2_dvd_pow2, le_of_pow2_dvd_pow2⟩
  have hJ_le : J s a vy ≤ s := J_le s a vy
  apply (vTrunc_eq_iff hJ_le).mpr
  refine ⟨(hdvd_iff (J s a vy) hJ_le).mpr (dvd_pow_vTrunc s (laver s a (2 ^ vy))), ?_⟩
  intro hlt hbad
  exact not_dvd_succ_vTrunc hlt ((hdvd_iff (J s a vy + 1) hlt).mp hbad)

/-- Projection of row actions (`h ≤ s`): `J_h(a, t) = min(h, J_s(a, t))`. -/
theorem J_proj_le {h s : Nat} (hhs : h ≤ s) (a t : Nat) :
    J h a t = min h (J s a t) := by
  simp only [J, ← laver_proj_le hhs a (2 ^ t)]
  exact vTrunc_mod_le hhs (laver s a (2 ^ t))

theorem J_zero_row (s t : Nat) : J s 0 t = min s t := by
  simp only [J, laver_zero_left, vTrunc_mod_pow2, vTrunc_two_pow]

theorem J_zero_row_of_le {s t : Nat} (ht : t ≤ s) : J s 0 t = t := by
  rw [J_zero_row]; omega

theorem J_eq_s_of_ge {s t : Nat} (a : Nat) (ht : s ≤ t) : J s a t = s := by
  simp only [J]
  rcases pow2_dvd_pow2 ht with ⟨m, hm⟩
  rw [← laver_mod_right s a (2 ^ t), hm, Nat.mul_mod_right, laver_zero_right, vTrunc_zero]

theorem min_le_J (s a t : Nat) : min s t ≤ J s a t := by
  rcases Nat.lt_or_ge t s with hlt | hge
  · have ht_le : t ≤ s := Nat.le_of_lt hlt
    have hm : min s t = t := by omega
    rw [hm]
    apply (pow2_dvd_iff_le_vTrunc s (laver s a (2 ^ t)) t ht_le).mp
    apply Nat.dvd_of_mod_eq_zero
    rw [laver_proj_le ht_le, laver_eq_zero_iff_period_dvd]
    exact period_dvd_pow2 t a
  · rw [J_eq_s_of_ge a hge]
    omega

theorem le_J {s t : Nat} (a : Nat) (ht : t ≤ s) : t ≤ J s a t := by
  have := min_le_J s a t
  omega

/-- Strict increase before saturation (`tables.tex` lines 88–90). -/
theorem J_strictMono_step {s a t : Nat} (hunsat : J s a t < s) :
    J s a t < J s a (t + 1) := by
  let h := J s a t
  have hh1 : h + 1 ≤ s := hunsat
  have hJh : vTrunc h (laver h a (2 ^ t)) = h := by
    change J h a t = h
    rw [J_proj_le (Nat.le_of_lt hunsat)]
    omega
  have hlh0 : laver h a (2 ^ t) = 0 := by
    have hdvd : 2 ^ h ∣ laver h a (2 ^ t) :=
      (pow2_dvd_iff_le_vTrunc h (laver h a (2 ^ t)) h (Nat.le_refl h)).mpr (by omega)
    have hlt := laver_lt h a (2 ^ t)
    rcases hdvd with ⟨q, hq⟩
    rcases q with _ | q'
    · rw [Nat.mul_zero] at hq; exact hq
    · exfalso
      have : 2 ^ h * 1 ≤ 2 ^ h * (q' + 1) := Nat.mul_le_mul_left (2 ^ h) (by omega)
      omega
  have hper_h : period h a ∣ 2 ^ t := (laver_eq_zero_iff_period_dvd h a (2 ^ t)).mp hlh0
  have hper_h1 : period (h + 1) a ∣ 2 ^ (t + 1) := by
    rcases period_lift_succ h a with heq | hdbl
    · rw [heq]
      exact Nat.dvd_trans hper_h (pow2_dvd_pow2 (Nat.le_succ t))
    · rw [hdbl, Nat.pow_succ, Nat.mul_comm (2 ^ t) 2]
      rcases hper_h with ⟨m, hm⟩
      refine ⟨m, ?_⟩
      rw [hm, Nat.mul_assoc]
  have hlh1 : laver (h + 1) a (2 ^ (t + 1)) = 0 :=
    (laver_eq_zero_iff_period_dvd (h + 1) a (2 ^ (t + 1))).mpr hper_h1
  have hdvd_s : 2 ^ (h + 1) ∣ laver s a (2 ^ (t + 1)) := by
    apply Nat.dvd_of_mod_eq_zero
    rw [laver_proj_le hh1, hlh1]
  exact (pow2_dvd_iff_le_vTrunc s (laver s a (2 ^ (t + 1))) (h + 1) hh1).mp hdvd_s

theorem J_sat_step {s a t : Nat} (hsat : J s a t = s) :
    J s a (t + 1) = s := by
  have hvs : vTrunc s (laver s a (2 ^ t)) = s := hsat
  have hdvd : 2 ^ s ∣ laver s a (2 ^ t) :=
    (pow2_dvd_iff_le_vTrunc s (laver s a (2 ^ t)) s (Nat.le_refl s)).mpr (by omega)
  have hl0 : laver s a (2 ^ t) = 0 := by
    have hlt := laver_lt s a (2 ^ t)
    rcases hdvd with ⟨q, hq⟩
    rcases q with _ | q'
    · rw [Nat.mul_zero] at hq; exact hq
    · exfalso
      have : 2 ^ s * 1 ≤ 2 ^ s * (q' + 1) := Nat.mul_le_mul_left (2 ^ s) (by omega)
      omega
  have hper : period s a ∣ 2 ^ t := (laver_eq_zero_iff_period_dvd s a (2 ^ t)).mp hl0
  have hper1 : period s a ∣ 2 ^ (t + 1) :=
    Nat.dvd_trans hper (pow2_dvd_pow2 (Nat.le_succ t))
  have hl1 : laver s a (2 ^ (t + 1)) = 0 :=
    (laver_eq_zero_iff_period_dvd s a (2 ^ (t + 1))).mpr hper1
  simp only [J, hl1, vTrunc_zero]

theorem J_mono (s a : Nat) {t₁ t₂ : Nat} (h : t₁ ≤ t₂) :
    J s a t₁ ≤ J s a t₂ := by
  induction t₂ with
  | zero =>
    have ht0 : t₁ = 0 := by omega
    subst ht0
    exact Nat.le_refl _
  | succ t₂ ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | hlt
    · exact Nat.le_refl _
    · have h1 : J s a t₁ ≤ J s a t₂ := ih (by omega)
      rcases Nat.lt_or_ge (J s a t₂) s with hunsat | hsat
      · have h2 := J_strictMono_step hunsat
        omega
      · have h2 : J s a t₂ = s := by have := J_le s a t₂; omega
        rw [J_sat_step h2]
        exact Nat.le_trans h1 (J_le s a t₂)

theorem J_strictMono {s a t₁ t₂ : Nat} (hlt : t₁ < t₂) (hunsat : J s a t₁ < s) :
    J s a t₁ < J s a t₂ := by
  have h1 : J s a t₁ < J s a (t₁ + 1) := J_strictMono_step hunsat
  have h2 : J s a (t₁ + 1) ≤ J s a t₂ := J_mono s a hlt
  omega

/-- If `J_a(t + k) < s`, strict increase adds at least `k`. -/
theorem J_add_le_of_unsat {s a t : Nat} :
    ∀ k : Nat, J s a (t + k) < s → J s a t + k ≤ J s a (t + k)
  | 0, _ => by simp
  | k + 1, hunsat => by
    have heq : t + (k + 1) = (t + k) + 1 := by omega
    rw [heq] at hunsat ⊢
    have hprev_unsat : J s a (t + k) < s :=
      Nat.lt_of_le_of_lt (J_mono s a (Nat.le_succ (t + k))) hunsat
    have ih := J_add_le_of_unsat k hprev_unsat
    have hstep := J_strictMono_step hprev_unsat
    omega

/-- Critical point `c_{J_a} = v_s(a)` (`tables.tex` line 93). -/
def crit (s a : Nat) : Nat :=
  vTrunc s a

/-- `Fix s a u` holds when `J_a(t) = t` for every `t < u` (`tables.tex` line 92). -/
def Fix (s a u : Nat) : Prop :=
  ∀ t, t < u → J s a t = t

theorem J_eq_of_lt_crit {s a t : Nat} (ht : t < crit s a) :
    J s a t = t := by
  let c := crit s a
  have hc_le : c ≤ s := vTrunc_le s a
  have ha_mod : a % 2 ^ c = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_vTrunc s a)
  have hJc : J c a t = t := by
    rw [← J_mod_left c a t, ha_mod, J_zero_row_of_le (Nat.le_of_lt ht)]
  rw [J_proj_le hc_le] at hJc
  omega

theorem fix_of_le_crit {s a u : Nat} (hu : u ≤ crit s a) :
    Fix s a u :=
  fun _ ht => J_eq_of_lt_crit (Nat.lt_of_lt_of_le ht hu)

theorem crit_lt_J_crit {s a : Nat} (h : crit s a < s) :
    crit s a < J s a (crit s a) := by
  have hc1_le : crit s a + 1 ≤ s := h
  have ha_nz : a % 2 ^ (crit s a + 1) ≠ 0 := by
    intro h0
    exact not_dvd_succ_vTrunc h (Nat.dvd_of_mod_eq_zero h0)
  have hper_le : period (crit s a + 1) a ≤ 2 ^ (crit s a + 1) - 1 := by
    rw [← period_mod_left (crit s a + 1) a]
    have hpos : 1 ≤ a % 2 ^ (crit s a + 1) := by omega
    have hlt : a % 2 ^ (crit s a + 1) < 2 ^ (crit s a + 1) :=
      Nat.mod_lt a (pow2_pos (crit s a + 1))
    have := period_le_sub hpos hlt
    omega
  have hper_dvd_2c : period (crit s a + 1) a ∣ 2 ^ (crit s a) := by
    rcases period_isPow2 (crit s a + 1) a with ⟨k, hkc1, hpk⟩
    have hk_le_c : k ≤ crit s a := by
      rcases Nat.eq_or_lt_of_le hkc1 with rfl | hlt
      · exfalso; rw [hpk] at hper_le; omega
      · omega
    rw [hpk]
    exact pow2_dvd_pow2 hk_le_c
  have hl0 : laver (crit s a + 1) a (2 ^ (crit s a)) = 0 :=
    (laver_eq_zero_iff_period_dvd (crit s a + 1) a (2 ^ (crit s a))).mpr hper_dvd_2c
  have hJc1 : J (crit s a + 1) a (crit s a) = crit s a + 1 := by
    simp only [J, hl0, vTrunc_zero]
  rw [J_proj_le hc1_le] at hJc1
  omega

/-- For `u ≤ s`, `Fix(J_a, u) ↔ u ≤ c_{J_a}` (`tables.tex` lines 96–97). -/
theorem fix_iff_le_crit {s a u : Nat} (hu : u ≤ s) :
    Fix s a u ↔ u ≤ crit s a := by
  constructor
  · intro hfix
    rcases Nat.lt_or_ge (crit s a) u with hlt | hge
    · exfalso
      have hc_lt_s : crit s a < s := Nat.lt_of_lt_of_le hlt hu
      have hgt := crit_lt_J_crit hc_lt_s
      have heq := hfix (crit s a) hlt
      omega
    · exact hge
  · exact fix_of_le_crit

/-! ### 5. Row Operations `J ⊳ K` (`rowApp`) and `J K` (`rowComp`), Identities (3.2)–(3.4) -/

/-- Row application index: `J_a ⊳ J_b = J_{a * b}` (`tables.tex` line 101). -/
def rowApp (s a b : Nat) : Nat :=
  laver s a b

/-- Row composition index: `J_a J_b = J_{a * (b + 1) - 1 mod 2^s}` (`tables.tex` line 101). -/
def rowComp (s a b : Nat) : Nat :=
  (laver s a (b + 1) + 2 ^ s - 1) % 2 ^ s

/-- Iterated row composition `J_a^n`, with `J_a^0 = J_0` (identity row). -/
def rowPow (s a : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => rowComp s a (rowPow s a n)

theorem rowApp_lt (s a b : Nat) : rowApp s a b < 2 ^ s :=
  laver_lt s a b

theorem rowComp_lt (s a b : Nat) : rowComp s a b < 2 ^ s :=
  Nat.mod_lt _ (pow2_pos s)

theorem rowPow_lt (s a n : Nat) : rowPow s a n < 2 ^ s := by
  cases n with
  | zero => exact pow2_pos s
  | succ n => exact rowComp_lt s a (rowPow s a n)

theorem rowComp_succ_mod (s a b : Nat) :
    (rowComp s a b + 1) % 2 ^ s = laver s a (b + 1) := by
  simp only [rowComp]
  rw [Nat.mod_add_mod]
  have hpos : 1 ≤ 2 ^ s := pow2_pos s
  have hsum : laver s a (b + 1) + 2 ^ s - 1 + 1 = laver s a (b + 1) + 2 ^ s := by omega
  rw [hsum, Nat.add_mod_right]
  exact Nat.mod_eq_of_lt (laver_lt s a (b + 1))

theorem eq_of_laver_one_eq {s r₁ r₂ : Nat} (h₁ : r₁ < 2 ^ s) (h₂ : r₂ < 2 ^ s)
    (heq : laver s r₁ 1 = laver s r₂ 1) : r₁ = r₂ := by
  rw [laver_one_right, laver_one_right] at heq
  rcases Nat.eq_or_lt_of_le (show r₁ + 1 ≤ 2 ^ s by omega) with hr₁ | hr₁
  · rcases Nat.eq_or_lt_of_le (show r₂ + 1 ≤ 2 ^ s by omega) with hr₂ | hr₂
    · omega
    · rw [hr₁, Nat.mod_self, Nat.mod_eq_of_lt hr₂] at heq
      omega
  · rcases Nat.eq_or_lt_of_le (show r₂ + 1 ≤ 2 ^ s by omega) with hr₂ | hr₂
    · rw [Nat.mod_eq_of_lt hr₁, hr₂, Nat.mod_self] at heq
      omega
    · rw [Nat.mod_eq_of_lt hr₁, Nat.mod_eq_of_lt hr₂] at heq
      omega

/-- Left translation by `rowComp s a b` is the composite of left translations by `a` and `b`. -/
theorem laver_rowComp (s a b x : Nat) :
    laver s (rowComp s a b) x = laver s a (laver s b x) := by
  induction x with
  | zero =>
    rw [laver_zero_right, laver_zero_right, laver_zero_right]
  | succ x ih =>
    rw [laver_succ_right s (rowComp s a b) x,
      ← laver_mod_right s (laver s (rowComp s a b) x) (rowComp s a b + 1),
      rowComp_succ_mod, ih, ← laver_left_distrib, ← laver_succ_right s b x]

/-- Action of `J_a J_b` on `{0, ..., s}` is functional composition `t ↦ J_a(J_b(t))`. -/
theorem J_rowComp (s a b t : Nat) :
    J s (rowComp s a b) t = J s a (J s b t) := by
  simp only [J, laver_rowComp]
  exact vTrunc_laver_eq_J_vTrunc s a (laver s b (2 ^ t))

theorem J_rowPow_zero (s a : Nat) {t : Nat} (ht : t ≤ s) :
    J s (rowPow s a 0) t = t :=
  J_zero_row_of_le ht

theorem J_rowPow_succ (s a n t : Nat) :
    J s (rowPow s a (n + 1)) t = J s a (J s (rowPow s a n) t) :=
  J_rowComp s a (rowPow s a n) t

theorem rowComp_assoc (s a b c : Nat) :
    rowComp s (rowComp s a b) c = rowComp s a (rowComp s b c) := by
  apply eq_of_laver_one_eq (rowComp_lt s _ _) (rowComp_lt s _ _)
  rw [laver_rowComp, laver_rowComp, laver_rowComp, laver_rowComp]

theorem rowComp_zero_left (s a : Nat) :
    rowComp s 0 a = a % 2 ^ s := by
  apply eq_of_laver_one_eq (rowComp_lt s 0 a) (Nat.mod_lt a (pow2_pos s))
  rw [laver_rowComp, laver_zero_left, laver_mod_left, Nat.mod_eq_of_lt (laver_lt s a 1)]

theorem rowComp_zero_right (s a : Nat) :
    rowComp s a 0 = a % 2 ^ s := by
  apply eq_of_laver_one_eq (rowComp_lt s a 0) (Nat.mod_lt a (pow2_pos s))
  rw [laver_rowComp, laver_zero_left, laver_mod_left, laver_mod_right]

theorem laver_rowPow_add (s a m n x : Nat) :
    laver s (rowPow s a (m + n)) x = laver s (rowPow s a m) (laver s (rowPow s a n) x) := by
  induction m with
  | zero =>
    rw [Nat.zero_add, rowPow, laver_zero_left, Nat.mod_eq_of_lt (laver_lt s _ _)]
  | succ m ihm =>
    rw [Nat.succ_add, rowPow, laver_rowComp, ihm, rowPow, laver_rowComp]

theorem rowPow_add_eq_rowComp (s a m n : Nat) :
    rowPow s a (m + n) = rowComp s (rowPow s a m) (rowPow s a n) := by
  apply eq_of_laver_one_eq (rowPow_lt s a (m + n)) (rowComp_lt s _ _)
  rw [laver_rowPow_add, laver_rowComp]

theorem J_rowPow_add (s a m n t : Nat) :
    J s (rowPow s a (m + n)) t = J s (rowPow s a m) (J s (rowPow s a n) t) := by
  rw [rowPow_add_eq_rowComp, J_rowComp]

/-- Identity (3.2a) (`tables.tex` line 111): `(J ⊳ K) J = J K`. -/
theorem row_acteq_comp (s a b : Nat) :
    rowComp s (rowApp s a b) a = rowComp s a b := by
  apply eq_of_laver_one_eq (rowComp_lt s _ _) (rowComp_lt s _ _)
  rw [laver_rowComp, laver_rowComp, rowApp, ← laver_left_distrib]

theorem J_rowApp_apply (s a b t : Nat) :
    J s (rowApp s a b) (J s a t) = J s a (J s b t) := by
  rw [← J_rowComp, row_acteq_comp, J_rowComp]

/-- Identity (3.2b) (`tables.tex` line 111): `c_{J ⊳ K} = J(c_K)`. -/
theorem crit_rowApp (s a b : Nat) :
    crit s (rowApp s a b) = J s a (crit s b) := by
  simp only [crit, rowApp]
  exact vTrunc_laver_eq_J_vTrunc s a b

/-- Identity (3.3) (`tables.tex` line 112): `Fix(K, u) → Fix(J ⊳ K, J(u))`. -/
theorem fix_rowApp {s a b u : Nat} (hfix : Fix s b u) :
    Fix s (rowApp s a b) (J s a u) := by
  rcases Nat.lt_or_ge s u with hgt | hle
  · have hfix_s : Fix s b s := fun t ht => hfix t (Nat.lt_trans ht hgt)
    have hcs : s ≤ crit s b := (fix_iff_le_crit (Nat.le_refl s)).mp hfix_s
    apply fix_of_le_crit
    rw [crit_rowApp]
    have hJu : J s a u ≤ s := J_le s a u
    have hJs : J s a s = s := J_eq_s_of_ge a (Nat.le_refl s)
    have hJc : J s a s ≤ J s a (crit s b) := J_mono s a hcs
    omega
  · have huc : u ≤ crit s b := (fix_iff_le_crit hle).mp hfix
    apply fix_of_le_crit
    rw [crit_rowApp]
    exact J_mono s a huc

/-- Identity (3.4a) (`tables.tex` line 113): `(J K) ⊳ P = J ⊳ (K ⊳ P)`. -/
theorem row_id_comp (s a b p : Nat) :
    rowApp s (rowComp s a b) p = rowApp s a (rowApp s b p) :=
  laver_rowComp s a b p

/-- Identity (3.4b) (`tables.tex` line 113): `J ⊳ (K ⊳ P) = (J ⊳ K) ⊳ (J ⊳ P)`. -/
theorem row_id_distrib (s a b p : Nat) :
    rowApp s a (rowApp s b p) = rowApp s (rowApp s a b) (rowApp s a p) :=
  laver_left_distrib s a b p

/-! ### 6. Period Sequence `p_n`, Hypothesis `LT`, `q(k)`, and `j_*(t)` ((3.5)) -/

/-- Period `p_n` of the first row (`a = 1`) of `A_n` (`introduction.tex` line 2). -/
def pSeq (n : Nat) : Nat :=
  period n 1

/-- Unboundedness hypothesis `LT ≡ ∀ k, ∃ n ≥ 1, p_n ≥ 2^k` (`introduction.tex` eq. (1.1)). -/
def LT : Prop :=
  ∀ k : Nat, ∃ n : Nat, 1 ≤ n ∧ 2 ^ k ≤ pSeq n

theorem pSeq_one : pSeq 1 = 1 := by
  have h1 : 1 ≤ pSeq 1 := period_pos 1 1
  have h2 : pSeq 1 ≤ 2 ^ 1 - 1 := period_le_sub (by decide) (by decide)
  omega

theorem pSeq_two : pSeq 2 = 2 := by
  have h2_le : pSeq 2 ≤ 2 := period_le_of_zero (s := 2) (a := 1) (by decide) rfl
  have h1_ne : laver 2 1 1 ≠ 0 := by decide
  have hpos : 1 ≤ pSeq 2 := period_pos 2 1
  have hne1 : pSeq 2 ≠ 1 := by
    intro h1
    have hz : laver 2 1 (pSeq 2) = 0 := laver_period_zero 2 1
    rw [h1] at hz
    exact h1_ne hz
  omega

theorem pSeq_three : pSeq 3 = 4 := by
  have h4_le : pSeq 3 ≤ 4 := period_le_of_zero (s := 3) (a := 1) (by decide) rfl
  have h1_ne : laver 3 1 1 ≠ 0 := by decide
  have h2_ne : laver 3 1 2 ≠ 0 := by decide
  have h3_ne : laver 3 1 3 ≠ 0 := by decide
  have hpos : 1 ≤ pSeq 3 := period_pos 3 1
  have hz : laver 3 1 (pSeq 3) = 0 := laver_period_zero 3 1
  have hne1 : pSeq 3 ≠ 1 := fun h => h1_ne (by rw [h] at hz; exact hz)
  have hne2 : pSeq 3 ≠ 2 := fun h => h2_ne (by rw [h] at hz; exact hz)
  have hne3 : pSeq 3 ≠ 3 := fun h => h3_ne (by rw [h] at hz; exact hz)
  omega

theorem pSeq_step (n : Nat) : pSeq (n + 1) = pSeq n ∨ pSeq (n + 1) = 2 * pSeq n :=
  period_lift_succ n 1

theorem pSeq_mono {m n : Nat} (h : m ≤ n) : pSeq m ≤ pSeq n := by
  induction n with
  | zero =>
    have hm0 : m = 0 := by omega
    subst hm0
    exact Nat.le_refl _
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | hlt
    · exact Nat.le_refl _
    · have h1 := ih (by omega)
      rcases pSeq_step n with heq | hdbl <;> omega

/-- Constructive threshold `q(k) = min {n ≥ 1 : p_n ≥ 2^k}` under `LT` (zero `Classical.choice`). -/
def qThresh (hLT : LT) (k : Nat) : Nat :=
  natFind (fun n => 1 ≤ n ∧ 2 ^ k ≤ pSeq n) (hLT k)

theorem qThresh_pos (hLT : LT) (k : Nat) : 1 ≤ qThresh hLT k :=
  (natFind_spec (hLT k)).1

theorem qThresh_spec (hLT : LT) (k : Nat) : 2 ^ k ≤ pSeq (qThresh hLT k) :=
  (natFind_spec (hLT k)).2

theorem qThresh_min (hLT : LT) (k : Nat) {n : Nat} (hn1 : 1 ≤ n) (hn : n < qThresh hLT k) :
    pSeq n < 2 ^ k := by
  rcases Nat.lt_or_ge (pSeq n) (2 ^ k) with hlt | hge
  · exact hlt
  · exact False.elim (natFind_min (hLT k) hn ⟨hn1, hge⟩)

theorem qThresh_le (hLT : LT) (k : Nat) {n : Nat} (hn1 : 1 ≤ n) (hge : 2 ^ k ≤ pSeq n) :
    qThresh hLT k ≤ n :=
  natFind_le (hLT k) ⟨hn1, hge⟩

theorem qThresh_zero (hLT : LT) : qThresh hLT 0 = 1 := by
  have h1 := qThresh_pos hLT 0
  have h2 : qThresh hLT 0 ≤ 1 := qThresh_le hLT 0 (Nat.le_refl 1) (by rw [pSeq_one]; decide)
  omega

theorem qThresh_one (hLT : LT) : qThresh hLT 1 = 2 := by
  have h_le : qThresh hLT 1 ≤ 2 := qThresh_le hLT 1 (by decide) (by rw [pSeq_two]; decide)
  have h_pos : 1 ≤ qThresh hLT 1 := qThresh_pos hLT 1
  have h_ne1 : qThresh hLT 1 ≠ 1 := by
    intro h1
    have hspec := qThresh_spec hLT 1
    rw [h1, pSeq_one] at hspec
    omega
  omega

theorem qThresh_two (hLT : LT) : qThresh hLT 2 = 3 := by
  have h_le : qThresh hLT 2 ≤ 3 := qThresh_le hLT 2 (by decide) (by rw [pSeq_three]; decide)
  have h_pos : 1 ≤ qThresh hLT 2 := qThresh_pos hLT 2
  have h_ne1 : qThresh hLT 2 ≠ 1 := by
    intro h1; have hspec := qThresh_spec hLT 2; rw [h1, pSeq_one] at hspec; omega
  have h_ne2 : qThresh hLT 2 ≠ 2 := by
    intro h2; have hspec := qThresh_spec hLT 2; rw [h2, pSeq_two] at hspec; omega
  omega

/-- Because `p_1 = 1` and `p_{n+1} ∈ {p_n, 2 p_n}`, `p_{q(k)}` hits `2^k` exactly. -/
theorem pSeq_qThresh (hLT : LT) (k : Nat) : pSeq (qThresh hLT k) = 2 ^ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · rw [qThresh_zero, pSeq_one]
  · have hq_ge2 : 2 ≤ qThresh hLT k := by
      have hpos := qThresh_pos hLT k
      rcases Nat.eq_or_lt_of_le hpos with h1 | hgt1
      · exfalso
        have hspec := qThresh_spec hLT k
        rw [← h1, pSeq_one] at hspec
        have := pow2_strictMono hk_pos
        omega
      · exact hgt1
    have hprev_lt : pSeq (qThresh hLT k - 1) < 2 ^ k :=
      qThresh_min hLT k (by omega) (by omega)
    rcases period_isPow2 (qThresh hLT k - 1) 1 with ⟨m, _, hpm⟩
    have h2prev_le : 2 * pSeq (qThresh hLT k - 1) ≤ 2 ^ k := by
      change 2 * period (qThresh hLT k - 1) 1 ≤ 2 ^ k
      rw [hpm]
      apply pow2_lt_pow2_le_half
      rw [← hpm]
      exact hprev_lt
    have hstep : pSeq (qThresh hLT k) ≤ 2 * pSeq (qThresh hLT k - 1) := by
      have heq : qThresh hLT k = (qThresh hLT k - 1) + 1 := by omega
      conv => lhs; rw [heq]
      rcases pSeq_step (qThresh hLT k - 1) with hs | hd <;> omega
    have hge : 2 ^ k ≤ pSeq (qThresh hLT k) := qThresh_spec hLT k
    omega

/-- Strict monotonicity of `q(k)`: `k₁ < k₂ → q(k₁) < q(k₂)`. -/
theorem qThresh_strictMono (hLT : LT) {k₁ k₂ : Nat} (hlt : k₁ < k₂) :
    qThresh hLT k₁ < qThresh hLT k₂ := by
  rcases Nat.lt_or_ge (qThresh hLT k₁) (qThresh hLT k₂) with h | hge
  · exact h
  · exfalso
    have hp_mono : pSeq (qThresh hLT k₂) ≤ pSeq (qThresh hLT k₁) := pSeq_mono hge
    rw [pSeq_qThresh, pSeq_qThresh] at hp_mono
    have := pow2_strictMono hlt
    omega

/-- Limit first-row valuation `j_*(t) = q(t + 1) - 1` (`tables.tex` eq. (3.5)). -/
def jStar (hLT : LT) (t : Nat) : Nat :=
  qThresh hLT (t + 1) - 1

theorem jStar_zero (hLT : LT) : jStar hLT 0 = 1 := by
  simp only [jStar, Nat.zero_add, qThresh_one]

theorem jStar_one (hLT : LT) : jStar hLT 1 = 2 := by
  simp only [jStar, Nat.reduceAdd, qThresh_two]

theorem jStar_strictMono (hLT : LT) {t₁ t₂ : Nat} (hlt : t₁ < t₂) :
    jStar hLT t₁ < jStar hLT t₂ := by
  simp only [jStar]
  have hq := qThresh_strictMono hLT (show t₁ + 1 < t₂ + 1 by omega)
  have hpos := qThresh_pos hLT (t₁ + 1)
  omega

/-- Equation (3.5) (`tables.tex` line 126): `J_1(t) = min(s, j_*(t))` at every level `s`. -/
theorem J_one_eq_min_jStar (hLT : LT) (s t : Nat) :
    J s 1 t = min s (jStar hLT t) := by
  let q := qThresh hLT (t + 1)
  have hq_ge2 : 2 ≤ q := by
    have hq0 := qThresh_zero hLT
    have hlt := qThresh_strictMono hLT (show 0 < t + 1 by omega)
    omega
  have hl_prev : laver (q - 1) 1 (2 ^ t) = 0 := by
    apply (laver_eq_zero_iff_period_dvd (q - 1) 1 (2 ^ t)).mpr
    have hlt : pSeq (q - 1) < 2 ^ (t + 1) := qThresh_min hLT (t + 1) (by omega) (by omega)
    rcases period_isPow2 (q - 1) 1 with ⟨m, _, hpm⟩
    have hm_le : m ≤ t := by
      rcases Nat.lt_or_ge t m with hgt | hle
      · exfalso
        have h1 : 2 ^ (t + 1) ≤ 2 ^ m := pow2_mono hgt
        change period (q - 1) 1 < 2 ^ (t + 1) at hlt
        omega
      · exact hle
    rw [hpm]
    exact pow2_dvd_pow2 hm_le
  have hl_q : laver q 1 (2 ^ t) = 2 ^ (q - 1) := by
    have hnz : laver q 1 (2 ^ t) ≠ 0 := by
      intro h0
      have hdvd : pSeq q ∣ 2 ^ t := (laver_eq_zero_iff_period_dvd q 1 (2 ^ t)).mp h0
      rw [pSeq_qThresh hLT (t + 1)] at hdvd
      have := le_of_pow2_dvd_pow2 hdvd
      omega
    have hmod0 : (laver q 1 (2 ^ t)) % 2 ^ (q - 1) = 0 := by
      have hq_eq : q = (q - 1) + 1 := by omega
      conv => lhs; arg 1; arg 1; rw [hq_eq]
      rw [laver_proj_succ, hl_prev]
    rcases Nat.dvd_of_mod_eq_zero hmod0 with ⟨m, hm⟩
    have hlt_q : laver q 1 (2 ^ t) < 2 ^ (q - 1) * 2 := by
      have hpow : 2 ^ q = 2 ^ (q - 1) * 2 := by
        have hq_eq : q = (q - 1) + 1 := by omega
        conv => lhs; rw [hq_eq, Nat.pow_succ]
      rw [← hpow]
      exact laver_lt q 1 (2 ^ t)
    rcases m with _ | _ | m'
    · rw [Nat.mul_zero] at hm; exact False.elim (hnz hm)
    · rw [Nat.mul_one] at hm; exact hm
    · exfalso
      have hge : 2 ^ (q - 1) * 2 ≤ 2 ^ (q - 1) * (m' + 1 + 1) :=
        Nat.mul_le_mul_left (2 ^ (q - 1)) (by omega)
      omega
  have hJq : J q 1 t = q - 1 := by
    simp only [J, hl_q, vTrunc_two_pow]
    omega
  have hj_eq : jStar hLT t = q - 1 := rfl
  rw [hj_eq]
  rcases Nat.lt_or_ge s q with hsq | hqs
  · rw [J_proj_le (Nat.le_of_lt hsq), hJq]
  · have hproj := J_proj_le hqs 1 t
    rw [hJq] at hproj
    omega

end LaverScalingEngine
