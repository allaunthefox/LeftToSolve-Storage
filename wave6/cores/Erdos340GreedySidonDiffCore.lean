/-
Copyright 2026 Left to Solve Outside-Audit Pipeline (Wave 6 Problem B).
Init-only Lean 4 formal core for Erdos Problem 340 (`Erdos340.erdos_340.variants.sub_hasPosDensity`):
  (a) Sum-Sidon <=> ordered-sum uniqueness <=> nonzero-difference injectivity over Nat,
      plus pointwise truncated `Nat.sub` set-difference decomposition `{0} U PosDiffSet`;
  (b) Exact Mian-Chowla greedy step triple-obstruction classification and unconditional
      polynomial upper bound `mcSeq n <= binom3 (n + 1) + n + 1`;
  (c) Computable fuel-certified Mian-Chowla sequence `mcSeq` (`a_0 = 1` through `a_15 = 252`,
      including `mcSeq 10 = 97` and `22 = mcSeq 14 - mcSeq 13` in `A - A`, `33` absent on prefix);
  (d) Infinite-horizon Sidon difference-counting stabilization (`pairCountUpTo <= D`) and
      near-vs-far pair decomposition (`inWindowPairCount + farPairCount`);
  (e) Explicit counterexample Sidon constructions refuting growth-alone decoys:
      base-4 lacunary Sidon sequence `pow4Seq`, far-pair sparse difference-covering step,
      and quadratic-gap cubic-growth Sidon sequence `gapGreedySeq` (`Theta(n^3)` terms,
      `Theta(N^{1/3})` counting function, yet `pairCountUpTo gapGreedySeq M (K^3) <= 4*K^2 + K`,
      proving zero natural density of `B - B`).
-/

namespace Erdos340GreedySidonDiffCore

/-! ## Section 1: Sidon Characterizations and Truncated `Nat.sub` Semantics -/

def IsSidonSet (A : Nat → Prop) : Prop :=
  ∀ a b c d, A a → A b → A c → A d → a + b = c + d →
    (a = c ∧ b = d) ∨ (a = d ∧ b = c)

def IsOrderedSidonSet (A : Nat → Prop) : Prop :=
  ∀ a b c d, A a → A b → A c → A d → a ≤ b → c ≤ d → a + b = c + d →
    a = c ∧ b = d

def HasUniquePosDiffs (A : Nat → Prop) : Prop :=
  ∀ a b c d, A a → A b → A c → A d → b < a → d < c → a - b = c - d →
    a = c ∧ b = d

def NatSubDiffSet (A : Nat → Prop) (d : Nat) : Prop :=
  ∃ a b, A a ∧ A b ∧ a - b = d

def PosDiffSet (A : Nat → Prop) (d : Nat) : Prop :=
  ∃ a b, A a ∧ A b ∧ b < a ∧ a - b = d

def StrictMonoSeq (a : Nat → Nat) : Prop :=
  ∀ i j, i < j → a i < a j

def IsSidonSeq (a : Nat → Nat) : Prop :=
  IsSidonSet (fun x => ∃ n, a n = x)

theorem isSidonSet_empty : IsSidonSet (fun _ => False) := by
  intro _ _ _ _ ha
  exact False.elim ha

theorem isSidonSet_singleton (v : Nat) : IsSidonSet (fun x => x = v) := by
  intro a b c d ha hb hc hd _
  exact Or.inl ⟨ha.trans hc.symm, hb.trans hd.symm⟩

theorem isSidonSet_pair (u v : Nat) : IsSidonSet (fun x => x = u ∨ x = v) := by
  intro a b c d ha hb hc hd hsum
  rcases ha with rfl | rfl <;>
  rcases hb with rfl | rfl <;>
  rcases hc with rfl | rfl <;>
  rcases hd with rfl | rfl <;>
  omega

theorem isSidonSet_mono {A B : Nat → Prop} (hsub : ∀ x, A x → B x) (hB : IsSidonSet B) :
    IsSidonSet A := by
  intro a b c d ha hb hc hd hsum
  exact hB a b c d (hsub a ha) (hsub b hb) (hsub c hc) (hsub d hd) hsum

theorem isSidonSet_iff_isOrderedSidonSet (A : Nat → Prop) :
    IsSidonSet A ↔ IsOrderedSidonSet A := by
  constructor
  · intro hS a b c d ha hb hc hd _ _ hsum
    rcases hS a b c d ha hb hc hd hsum with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨h1, h2⟩
    · omega
  · intro hO a b c d ha hb hc hd hsum
    by_cases hab : a ≤ b
    · by_cases hcd : c ≤ d
      · exact Or.inl (hO a b c d ha hb hc hd hab hcd hsum)
      · have hdc : d ≤ c := by omega
        have hsum' : a + b = d + c := by omega
        have ⟨h1, h2⟩ := hO a b d c ha hb hd hc hab hdc hsum'
        exact Or.inr ⟨h1, h2⟩
    · have hba : b ≤ a := by omega
      by_cases hcd : c ≤ d
      · have hsum' : b + a = c + d := by omega
        have ⟨h1, h2⟩ := hO b a c d hb ha hc hd hba hcd hsum'
        exact Or.inr ⟨h2, h1⟩
      · have hdc : d ≤ c := by omega
        have hsum' : b + a = d + c := by omega
        have ⟨h1, h2⟩ := hO b a d c hb ha hd hc hba hdc hsum'
        exact Or.inl ⟨h2, h1⟩

theorem isSidonSet_iff_hasUniquePosDiffs (A : Nat → Prop) :
    IsSidonSet A ↔ HasUniquePosDiffs A := by
  constructor
  · intro hS a b c d ha hb hc hd _ _ hdiff
    have hsum : a + d = c + b := by omega
    rcases hS a d c b ha hd hc hb hsum with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨h1, h2.symm⟩
    · omega
  · intro hD
    rw [isSidonSet_iff_isOrderedSidonSet]
    intro a b c d ha hb hc hd _ _ hsum
    by_cases hac : a = c
    · exact ⟨hac, by omega⟩
    · by_cases hlt : a < c
      · have hcb : c < b := by omega
        have had : a < d := by omega
        have hdiff : b - c = d - a := by omega
        have ⟨_, h2⟩ := hD b c d a hb hc hd ha hcb had hdiff
        omega
      · have hca : c < a := by omega
        have had : a < d := by omega
        have hcb : c < b := by omega
        have hdiff : d - a = b - c := by omega
        have ⟨_, h2⟩ := hD d a b c hd ha hb hc had hcb hdiff
        omega

theorem isSidonSet_no_three_term_ap {A : Nat → Prop} (hS : IsSidonSet A)
    {a b c : Nat} (ha : A a) (hb : A b) (hc : A c) (_hab : a < b) (_hbc : b < c) :
    a + c ≠ b + b := by
  intro heq
  rcases hS a c b b ha hc hb hb heq with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega

theorem zero_mem_natSubDiffSet_of_mem {A : Nat → Prop} {a : Nat} (ha : A a) :
    NatSubDiffSet A 0 :=
  ⟨a, a, ha, ha, Nat.sub_self a⟩

theorem zero_mem_natSubDiffSet_iff_nonempty (A : Nat → Prop) :
    (∃ a, A a) → NatSubDiffSet A 0 := by
  intro ⟨a, ha⟩
  exact zero_mem_natSubDiffSet_of_mem ha

theorem posDiffSet_pos {A : Nat → Prop} {d : Nat} (hd : PosDiffSet A d) : 0 < d := by
  rcases hd with ⟨a, b, _, _, _, rfl⟩
  omega

theorem zero_not_mem_posDiffSet (A : Nat → Prop) : ¬ PosDiffSet A 0 := by
  intro h
  have hp := posDiffSet_pos h
  omega

theorem natSubDiffSet_pos_iff_posDiffSet (A : Nat → Prop) {d : Nat} (_hd : 0 < d) :
    NatSubDiffSet A d ↔ PosDiffSet A d := by
  constructor
  · intro ⟨a, b, ha, hb, hsub⟩
    exact ⟨a, b, ha, hb, by omega, hsub⟩
  · intro ⟨a, b, ha, hb, _, hsub⟩
    exact ⟨a, b, ha, hb, hsub⟩

theorem natSubDiffSet_iff_zero_or_posDiffSet {A : Nat → Prop} (hne : ∃ x, A x) (d : Nat) :
    NatSubDiffSet A d ↔ (d = 0 ∨ PosDiffSet A d) := by
  by_cases hd : d = 0
  · subst hd
    constructor
    · intro _; exact Or.inl rfl
    · intro _; exact zero_mem_natSubDiffSet_iff_nonempty A hne
  · have hpos : 0 < d := by omega
    rw [natSubDiffSet_pos_iff_posDiffSet A hpos]
    constructor
    · intro hp; exact Or.inr hp
    · intro h
      rcases h with rfl | hp
      · omega
      · exact hp

theorem strictMonoSeq_le_of_le {a : Nat → Nat} (hm : StrictMonoSeq a) {i j : Nat} (hij : i ≤ j) :
    a i ≤ a j := by
  by_cases heq : i = j
  · subst heq; exact Nat.le_refl _
  · exact Nat.le_of_lt (hm i j (by omega))

theorem strictMonoSeq_injective {a : Nat → Nat} (hm : StrictMonoSeq a) {i j : Nat}
    (heq : a i = a j) : i = j := by
  by_cases hlt : i < j
  · have := hm i j hlt; omega
  · by_cases hgt : j < i
    · have := hm j i hgt; omega
    · omega

theorem strictMonoSeq_lt_iff {a : Nat → Nat} (hm : StrictMonoSeq a) (i j : Nat) :
    a i < a j ↔ i < j := by
  constructor
  · intro _
    by_cases hij : i < j
    · exact hij
    · have hle := strictMonoSeq_le_of_le hm (show j ≤ i by omega)
      omega
  · exact hm i j

theorem strictMonoSeq_ge_base_add {a : Nat → Nat} (hm : StrictMonoSeq a) (n : Nat) :
    a 0 + n ≤ a n := by
  induction n with
  | zero => omega
  | succ k ih =>
    have hlt : a k < a (k + 1) := hm k (k + 1) (Nat.lt_succ_self k)
    omega

theorem sidonSeq_ordered_pair_diff_inj {a : Nat → Nat} (hm : StrictMonoSeq a) (hS : IsSidonSeq a)
    {i₁ j₁ i₂ j₂ : Nat} (h1 : i₁ < j₁) (h2 : i₂ < j₂)
    (heq : a j₁ - a i₁ = a j₂ - a i₂) : i₁ = i₂ ∧ j₁ = j₂ := by
  have hD := (isSidonSet_iff_hasUniquePosDiffs _).mp hS
  have ⟨haj, hai⟩ := hD (a j₁) (a i₁) (a j₂) (a i₂)
    ⟨j₁, rfl⟩ ⟨i₁, rfl⟩ ⟨j₂, rfl⟩ ⟨i₂, rfl⟩ (hm i₁ j₁ h1) (hm i₂ j₂ h2) heq
  exact ⟨strictMonoSeq_injective hm hai, strictMonoSeq_injective hm haj⟩

theorem sidonSeq_consec_gaps_distinct {a : Nat → Nat} (hm : StrictMonoSeq a) (hS : IsSidonSeq a)
    {i₁ i₂ : Nat} (hne : i₁ ≠ i₂) :
    a (i₁ + 1) - a i₁ ≠ a (i₂ + 1) - a i₂ := by
  intro heq
  have ⟨h, _⟩ := sidonSeq_ordered_pair_diff_inj hm hS
    (Nat.lt_succ_self i₁) (Nat.lt_succ_self i₂) heq
  exact hne h

/-! ## Section 2: Binomial Arithmetic, Finite Pigeonhole, and Mian-Chowla Cubic Bound -/

def binom2 (n : Nat) : Nat := n * (n - 1) / 2

def binom3 (n : Nat) : Nat := n * (n - 1) * (n - 2) / 6

theorem two_mul_binom2 (n : Nat) : 2 * binom2 n = n * (n - 1) := by
  unfold binom2
  have hdiv : 2 ∣ n * (n - 1) := by
    rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
    · refine ⟨(n / 2) * (n - 1), ?_⟩
      have hn : n = 2 * (n / 2) := by omega
      calc n * (n - 1) = (2 * (n / 2)) * (n - 1) := by rw [← hn]
        _ = 2 * ((n / 2) * (n - 1)) := by rw [Nat.mul_assoc]
    · refine ⟨n * ((n - 1) / 2), ?_⟩
      have hn1 : n - 1 = 2 * ((n - 1) / 2) := by omega
      calc n * (n - 1) = n * (2 * ((n - 1) / 2)) := by rw [← hn1]
        _ = 2 * (n * ((n - 1) / 2)) := by
          rw [← Nat.mul_assoc, Nat.mul_comm n 2, Nat.mul_assoc]
  rcases hdiv with ⟨q, hq⟩
  rw [hq, Nat.mul_div_right q (by decide : 0 < 2)]

theorem binom2_zero : binom2 0 = 0 := rfl

theorem binom2_one : binom2 1 = 0 := rfl

theorem binom2_succ (n : Nat) : binom2 (n + 1) = binom2 n + n := by
  have h1 := two_mul_binom2 (n + 1)
  rw [Nat.add_sub_cancel] at h1
  have h2 := two_mul_binom2 n
  have hmul : (n + 1) * n = n * (n - 1) + 2 * n := by
    cases n with
    | zero => rfl
    | succ k =>
      change (k + 2) * (k + 1) = (k + 1) * k + 2 * (k + 1)
      calc (k + 2) * (k + 1) = (k + 1) * (k + 2) := Nat.mul_comm (k + 2) (k + 1)
        _ = (k + 1) * k + (k + 1) * 2 := Nat.mul_add (k + 1) k 2
        _ = (k + 1) * k + 2 * (k + 1) := by rw [Nat.mul_comm (k + 1) 2]
  omega

theorem six_mul_binom3 (n : Nat) : 6 * binom3 n = n * (n - 1) * (n - 2) := by
  unfold binom3
  have h2 : 2 ∣ n * (n - 1) := ⟨binom2 n, (two_mul_binom2 n).symm⟩
  rcases h2 with ⟨u, hu⟩
  have hprod : n * (n - 1) * (n - 2) = 2 * (u * (n - 2)) := by
    rw [hu, Nat.mul_assoc]
  have h3 : 3 ∣ n * (n - 1) * (n - 2) := by
    have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases hmod with h0 | h1 | h2m
    · refine ⟨(n / 3) * (n - 1) * (n - 2), ?_⟩
      have hn : n = 3 * (n / 3) := by omega
      have hmul : n * (n - 1) * (n - 2) = (3 * (n / 3)) * (n - 1) * (n - 2) := by
        exact congrArg (fun z => z * (n - 1) * (n - 2)) hn
      rw [hmul]
      simp only [Nat.mul_assoc]
    · have hdiv1 : 3 ∣ n - 1 := ⟨(n - 1) / 3, by omega⟩
      rcases hdiv1 with ⟨q1, hq1⟩
      refine ⟨n * q1 * (n - 2), ?_⟩
      rw [hq1, ← Nat.mul_assoc n 3 q1, Nat.mul_comm n 3, Nat.mul_assoc 3 n q1, Nat.mul_assoc 3 (n * q1) (n - 2)]
    · have hdiv2 : 3 ∣ n - 2 := ⟨(n - 2) / 3, by omega⟩
      rcases hdiv2 with ⟨q2, hq2⟩
      refine ⟨n * (n - 1) * q2, ?_⟩
      rw [hq2, ← Nat.mul_assoc (n * (n - 1)) 3 q2, Nat.mul_comm (n * (n - 1)) 3, Nat.mul_assoc 3 (n * (n - 1)) q2]
  rcases h3 with ⟨v, hv⟩
  have h6 : 6 ∣ n * (n - 1) * (n - 2) := by
    have heq : 2 * (u * (n - 2)) = 3 * v := hprod.symm.trans hv
    have hv_even : 2 ∣ v := by
      rcases Nat.mod_two_eq_zero_or_one v with hv0 | hv1
      · exact ⟨v / 2, by omega⟩
      · omega
    rcases hv_even with ⟨w, hw⟩
    refine ⟨w, ?_⟩
    rw [hv, hw, ← Nat.mul_assoc]
  rcases h6 with ⟨w, hw⟩
  rw [hw, Nat.mul_div_right w (by decide : 0 < 6)]

theorem binom3_succ (n : Nat) : binom3 (n + 1) = binom3 n + binom2 n := by
  have h1 := six_mul_binom3 (n + 1)
  have hs1 : n + 1 - 1 = n := by omega
  have hs2 : n + 1 - 2 = n - 1 := by omega
  rw [hs1, hs2] at h1
  have h2 := six_mul_binom3 n
  have h3 := two_mul_binom2 n
  have hpoly : (n + 1) * n * (n - 1) = n * (n - 1) * (n - 2) + 3 * (n * (n - 1)) := by
    cases n with
    | zero => rfl
    | succ m =>
      cases m with
      | zero => rfl
      | succ k =>
        have t1 : k + 1 + 1 - 1 = k + 1 := by omega
        have t2 : k + 1 + 1 - 2 = k := by omega
        rw [t1, t2]
        change (k + 3) * (k + 2) * (k + 1) = (k + 2) * (k + 1) * k + 3 * ((k + 2) * (k + 1))
        calc (k + 3) * (k + 2) * (k + 1)
          _ = (k + 3) * ((k + 2) * (k + 1)) := by rw [Nat.mul_assoc]
          _ = ((k + 2) * (k + 1)) * (k + 3) := by rw [Nat.mul_comm]
          _ = ((k + 2) * (k + 1)) * k + ((k + 2) * (k + 1)) * 3 := by rw [Nat.mul_add]
          _ = (k + 2) * (k + 1) * k + 3 * ((k + 2) * (k + 1)) := by
            rw [Nat.mul_comm ((k + 2) * (k + 1)) 3]
  omega

/-- Exact length decrement on `List.erase` when `x ∈ L`. -/
theorem length_erase_add_one : ∀ (L : List Nat) (x : Nat), x ∈ L → (L.erase x).length + 1 = L.length
  | [], _, h => by cases h
  | y :: ys, x, h => by
    simp only [List.erase]
    by_cases hyx : (y == x) = true
    · simp [hyx]
    · simp only [hyx]
      have hne : x ≠ y := by
        intro heq; subst heq; simp at hyx
      rcases List.mem_cons.mp h with rfl | hmem
      · exact False.elim (hne rfl)
      · have ih := length_erase_add_one ys x hmem
        simp only [List.length_cons]
        omega

theorem not_mem_erase_of_nodup : ∀ (L : List Nat) (x : Nat), L.Nodup → x ∉ L.erase x
  | [], _, _ => by simp
  | y :: ys, x, hnd => by
    rcases List.nodup_cons.mp hnd with ⟨hy_not, hnd_ys⟩
    simp only [List.erase]
    by_cases hyx : (y == x) = true
    · have hyeq : y = x := eq_of_beq hyx
      simp only [hyx]
      rw [← hyeq]
      exact hy_not
    · simp only [hyx, List.mem_cons, not_or]
      refine ⟨?_, not_mem_erase_of_nodup ys x hnd_ys⟩
      intro heq; subst heq; simp at hyx

theorem mem_erase_of_ne : ∀ (L : List Nat) {x y : Nat}, x ≠ y → x ∈ L → x ∈ L.erase y
  | [], _, _, _, h => by cases h
  | z :: zs, x, y, hne, h => by
    simp only [List.erase]
    by_cases hzy : (z == y) = true
    · have hzeq : z = y := eq_of_beq hzy
      subst hzeq
      simp only [hzy]
      rcases List.mem_cons.mp h with rfl | hmem
      · exact False.elim (hne rfl)
      · exact hmem
    · simp only [hzy]
      rcases List.mem_cons.mp h with rfl | hmem
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem z (mem_erase_of_ne zs hne hmem)

theorem list_cover_pos_interval_le_length :
    ∀ (k : Nat) (L : List Nat), (∀ m, 1 ≤ m → m ≤ k → m ∈ L) → k ≤ L.length
  | 0, _, _ => Nat.zero_le _
  | k + 1, L, hcov => by
    have hk_mem : k + 1 ∈ L := hcov (k + 1) (by omega) (Nat.le_refl _)
    have hcov' : ∀ m, 1 ≤ m → m ≤ k → m ∈ L.erase (k + 1) := by
      intro m hm1 hmk
      exact mem_erase_of_ne L (by omega) (hcov m hm1 (by omega))
    have ih := list_cover_pos_interval_le_length k (L.erase (k + 1)) hcov'
    have heq := length_erase_add_one L (k + 1) hk_mem
    omega

theorem nodup_pos_bounded_length_le :
    ∀ (D : Nat) (L : List Nat), L.Nodup → (∀ x ∈ L, 1 ≤ x ∧ x ≤ D) → L.length ≤ D
  | 0, L, _, hb => by
    cases L with
    | nil => exact Nat.le_refl 0
    | cons x _ =>
      have := hb x List.mem_cons_self
      omega
  | D + 1, L, hnd, hb => by
    by_cases hmem : D + 1 ∈ L
    · have hnd' : (L.erase (D + 1)).Nodup := hnd.sublist List.erase_sublist
      have hnot : D + 1 ∉ L.erase (D + 1) := not_mem_erase_of_nodup L (D + 1) hnd
      have hb' : ∀ x ∈ L.erase (D + 1), 1 ≤ x ∧ x ≤ D := by
        intro x hx
        have hxL : x ∈ L := List.erase_sublist.subset hx
        have ⟨h1, h2⟩ := hb x hxL
        have hne : x ≠ D + 1 := fun heq => hnot (heq ▸ hx)
        exact ⟨h1, by omega⟩
      have ih := nodup_pos_bounded_length_le D (L.erase (D + 1)) hnd' hb'
      have heq := length_erase_add_one L (D + 1) hmem
      omega
    · have hb' : ∀ x ∈ L, 1 ≤ x ∧ x ≤ D := by
        intro x hx
        have ⟨h1, h2⟩ := hb x hx
        have hne : x ≠ D + 1 := fun heq => hmem (heq ▸ hx)
        exact ⟨h1, by omega⟩
      have ih := nodup_pos_bounded_length_le D L hnd hb'
      omega

/-- Finite-prefix Sidon predicate on `a 0, ..., a (n - 1)`. -/
def IsFiniteSidon (a : Nat → Nat) (n : Nat) : Prop :=
  ∀ i₁ j₁ i₂ j₂, i₁ < n → j₁ < n → i₂ < n → j₂ < n →
    a i₁ + a j₁ = a i₂ + a j₂ → (i₁ = i₂ ∧ j₁ = j₂) ∨ (i₁ = j₂ ∧ j₁ = i₂)

def StrictMonoOn (a : Nat → Nat) (n : Nat) : Prop :=
  ∀ i j, i < j → j < n → a i < a j

def extendAt (a : Nat → Nat) (n m : Nat) (idx : Nat) : Nat :=
  if idx = n then m else a idx

def IsObstructedByTriple (a : Nat → Nat) (n m : Nat) : Prop :=
  ∃ k i j, k < i ∧ i ≤ j ∧ j < n ∧ a i + a j = m + a k

theorem strictMonoOn_le_of_le {a : Nat → Nat} {n : Nat} (hm : StrictMonoOn a n)
    {i j : Nat} (hij : i ≤ j) (hj : j < n) : a i ≤ a j := by
  by_cases heq : i = j
  · subst heq; exact Nat.le_refl _
  · exact Nat.le_of_lt (hm i j (by omega) hj)

theorem strictMonoOn_injective {a : Nat → Nat} {n : Nat} (hm : StrictMonoOn a n)
    {i j : Nat} (hi : i < n) (hj : j < n) (heq : a i = a j) : i = j := by
  by_cases hlt : i < j
  · have := hm i j hlt hj; omega
  · by_cases hgt : j < i
    · have := hm j i hgt hi; omega
    · omega

theorem extendAt_eq_self (a : Nat → Nat) (n m : Nat) : extendAt a n m n = m := by
  simp [extendAt]

theorem extendAt_of_lt (a : Nat → Nat) (n m : Nat) {u : Nat} (hu : u < n) :
    extendAt a n m u = a u := by
  unfold extendAt
  have hne : u ≠ n := by omega
  simp [hne]

theorem no_triple_of_sum_eq_extend {a : Nat → Nat} {n m : Nat}
    (hm_mono : StrictMonoOn a n) (hgt : ∀ u, u < n → a u < m)
    (hno : ¬ IsObstructedByTriple a n m)
    {u i j : Nat} (hu : u < n) (hi : i < n) (hj : j < n)
    (hsum : m + a u = a i + a j) : False := by
  by_cases hord : i ≤ j
  · by_cases hui : u < i
    · exact hno ⟨u, i, j, hui, hord, hj, hsum.symm⟩
    · have hle := strictMonoOn_le_of_le hm_mono (show i ≤ u by omega) hu
      have := hgt j hj
      omega
  · have hord' : j ≤ i := by omega
    by_cases huj : u < j
    · exact hno ⟨u, j, i, huj, hord', hi, by omega⟩
    · have hle := strictMonoOn_le_of_le hm_mono (show j ≤ u by omega) hu
      have := hgt i hi
      omega

/-- Core greedy step characterization: for any candidate `m` strictly exceeding all `a 0..a (n-1)`,
    adjoining `m` at index `n` preserves `IsFiniteSidon` if and only if `m` is NOT of the form
    `a i + a j - a k` with `0 <= k < i <= j < n`. -/
theorem extend_gt_max_sidon_iff_not_obstructed {a : Nat → Nat} {n m : Nat}
    (hm_mono : StrictMonoOn a n) (hS : IsFiniteSidon a n) (hgt : ∀ u, u < n → a u < m) :
    IsFiniteSidon (extendAt a n m) (n + 1) ↔ ¬ IsObstructedByTriple a n m := by
  constructor
  · intro hext ⟨k, i, j, hki, hij, hjn, heq⟩
    have hi_lt : i < n := by omega
    have hk_lt : k < n := by omega
    have hcall := hext i j n k (by omega) (by omega) (Nat.lt_succ_self n) (by omega)
    rw [extendAt_of_lt a n m hi_lt, extendAt_of_lt a n m hjn,
        extendAt_eq_self a n m, extendAt_of_lt a n m hk_lt] at hcall
    rcases hcall heq with ⟨h1, _⟩ | ⟨_, h2⟩ <;> omega
  · intro hno i₁ j₁ i₂ j₂ hi₁ hj₁ hi₂ hj₂ hsum
    by_cases h1n : i₁ = n <;> by_cases h2n : j₁ = n <;>
    by_cases h3n : i₂ = n <;> by_cases h4n : j₂ = n
    · exact Or.inl ⟨h1n.trans h3n.symm, h2n.trans h4n.symm⟩
    · have hj₂' : j₂ < n := by omega
      rw [h1n, h2n, h3n, extendAt_eq_self, extendAt_of_lt a n m hj₂'] at hsum
      have := hgt j₂ hj₂'; omega
    · have hi₂' : i₂ < n := by omega
      rw [h1n, h2n, h4n, extendAt_eq_self, extendAt_of_lt a n m hi₂'] at hsum
      have := hgt i₂ hi₂'; omega
    · have hi₂' : i₂ < n := by omega
      have hj₂' : j₂ < n := by omega
      rw [h1n, h2n, extendAt_eq_self, extendAt_of_lt a n m hi₂', extendAt_of_lt a n m hj₂'] at hsum
      have := hgt i₂ hi₂'; have := hgt j₂ hj₂'; omega
    · have hj₁' : j₁ < n := by omega
      rw [h1n, h3n, h4n, extendAt_eq_self, extendAt_of_lt a n m hj₁'] at hsum
      have := hgt j₁ hj₁'; omega
    · have hj₁' : j₁ < n := by omega
      have hj₂' : j₂ < n := by omega
      rw [h1n, h3n, extendAt_eq_self, extendAt_of_lt a n m hj₁', extendAt_of_lt a n m hj₂'] at hsum
      exact Or.inl ⟨h1n.trans h3n.symm, strictMonoOn_injective hm_mono hj₁' hj₂' (by omega)⟩
    · have hj₁' : j₁ < n := by omega
      have hi₂' : i₂ < n := by omega
      rw [h1n, h4n, extendAt_eq_self, extendAt_of_lt a n m hj₁', extendAt_of_lt a n m hi₂'] at hsum
      exact Or.inr ⟨h1n.trans h4n.symm, strictMonoOn_injective hm_mono hj₁' hi₂' (by omega)⟩
    · have hj₁' : j₁ < n := by omega
      have hi₂' : i₂ < n := by omega
      have hj₂' : j₂ < n := by omega
      rw [h1n, extendAt_eq_self, extendAt_of_lt a n m hj₁',
          extendAt_of_lt a n m hi₂', extendAt_of_lt a n m hj₂'] at hsum
      exact False.elim (no_triple_of_sum_eq_extend hm_mono hgt hno hj₁' hi₂' hj₂' hsum)
    · have hi₁' : i₁ < n := by omega
      rw [h2n, h3n, h4n, extendAt_eq_self, extendAt_of_lt a n m hi₁'] at hsum
      have := hgt i₁ hi₁'; omega
    · have hi₁' : i₁ < n := by omega
      have hj₂' : j₂ < n := by omega
      rw [h2n, h3n, extendAt_eq_self, extendAt_of_lt a n m hi₁', extendAt_of_lt a n m hj₂'] at hsum
      exact Or.inr ⟨strictMonoOn_injective hm_mono hi₁' hj₂' (by omega), h2n.trans h3n.symm⟩
    · have hi₁' : i₁ < n := by omega
      have hi₂' : i₂ < n := by omega
      rw [h2n, h4n, extendAt_eq_self, extendAt_of_lt a n m hi₁', extendAt_of_lt a n m hi₂'] at hsum
      exact Or.inl ⟨strictMonoOn_injective hm_mono hi₁' hi₂' (by omega), h2n.trans h4n.symm⟩
    · have hi₁' : i₁ < n := by omega
      have hi₂' : i₂ < n := by omega
      have hj₂' : j₂ < n := by omega
      rw [h2n, extendAt_eq_self, extendAt_of_lt a n m hi₁',
          extendAt_of_lt a n m hi₂', extendAt_of_lt a n m hj₂'] at hsum
      exact False.elim (no_triple_of_sum_eq_extend hm_mono hgt hno hi₁' hi₂' hj₂' (by omega))
    · have hi₁' : i₁ < n := by omega
      have hj₁' : j₁ < n := by omega
      rw [h3n, h4n, extendAt_eq_self, extendAt_of_lt a n m hi₁', extendAt_of_lt a n m hj₁'] at hsum
      have := hgt i₁ hi₁'; have := hgt j₁ hj₁'; omega
    · have hi₁' : i₁ < n := by omega
      have hj₁' : j₁ < n := by omega
      have hj₂' : j₂ < n := by omega
      rw [h3n, extendAt_eq_self, extendAt_of_lt a n m hi₁',
          extendAt_of_lt a n m hj₁', extendAt_of_lt a n m hj₂'] at hsum
      exact False.elim (no_triple_of_sum_eq_extend hm_mono hgt hno hj₂' hi₁' hj₁' hsum.symm)
    · have hi₁' : i₁ < n := by omega
      have hj₁' : j₁ < n := by omega
      have hi₂' : i₂ < n := by omega
      rw [h4n, extendAt_eq_self, extendAt_of_lt a n m hi₁',
          extendAt_of_lt a n m hj₁', extendAt_of_lt a n m hi₂'] at hsum
      exact False.elim (no_triple_of_sum_eq_extend hm_mono hgt hno hi₂' hi₁' hj₁' (by omega))
    · have hi₁' : i₁ < n := by omega
      have hj₁' : j₁ < n := by omega
      have hi₂' : i₂ < n := by omega
      have hj₂' : j₂ < n := by omega
      rw [extendAt_of_lt a n m hi₁', extendAt_of_lt a n m hj₁',
          extendAt_of_lt a n m hi₂', extendAt_of_lt a n m hj₂'] at hsum
      exact hS i₁ j₁ i₂ j₂ hi₁' hj₁' hi₂' hj₂' hsum

/-- Explicit list of all values `a i + a j - a k` for `0 <= k < i` at fixed `i, j`. -/
def triplesForIJ (a : Nat → Nat) (i j : Nat) : Nat → List Nat
  | 0 => []
  | k + 1 => (a i + a j - a k) :: triplesForIJ a i j k

/-- Explicit list of all values `a i + a j - a k` for `0 <= k < i <= j` at fixed `j`. -/
def triplesForJ (a : Nat → Nat) (j : Nat) : Nat → List Nat
  | 0 => []
  | i + 1 => triplesForIJ a i j i ++ triplesForJ a j i

/-- Explicit list of all values `a i + a j - a k` for `0 <= k < i <= j < n`. -/
def obstructedList (a : Nat → Nat) : Nat → List Nat
  | 0 => []
  | j + 1 => triplesForJ a j (j + 1) ++ obstructedList a j

def initSeqList (a : Nat → Nat) : Nat → List Nat
  | 0 => []
  | k + 1 => a k :: initSeqList a k

theorem length_triplesForIJ (a : Nat → Nat) (i j k : Nat) :
    (triplesForIJ a i j k).length = k := by
  induction k with
  | zero => rfl
  | succ _ ih => simp [triplesForIJ, ih]

theorem length_triplesForJ (a : Nat → Nat) (j m : Nat) :
    (triplesForJ a j m).length = binom2 m := by
  induction m with
  | zero => rfl
  | succ i ih =>
    simp only [triplesForJ, List.length_append, length_triplesForIJ, ih, binom2_succ]
    omega

theorem length_obstructedList (a : Nat → Nat) (n : Nat) :
    (obstructedList a n).length = binom3 (n + 1) := by
  induction n with
  | zero => rfl
  | succ j ih =>
    simp only [obstructedList, List.length_append, length_triplesForJ, ih, binom3_succ (j + 1)]
    omega

theorem length_initSeqList (a : Nat → Nat) (n : Nat) :
    (initSeqList a n).length = n := by
  induction n with
  | zero => rfl
  | succ _ ih => simp [initSeqList, ih]

theorem mem_initSeqList_iff (a : Nat → Nat) (n x : Nat) :
    x ∈ initSeqList a n ↔ ∃ k, k < n ∧ a k = x := by
  induction n with
  | zero =>
    simp only [initSeqList, List.not_mem_nil, false_iff]
    intro ⟨k, hk, _⟩; omega
  | succ r ih =>
    simp only [initSeqList, List.mem_cons, ih]
    constructor
    · intro h
      rcases h with rfl | ⟨k, hk, hkx⟩
      · exact ⟨r, Nat.lt_succ_self r, rfl⟩
      · exact ⟨k, by omega, hkx⟩
    · intro ⟨k, hk, hkx⟩
      by_cases hkr : k = r
      · subst hkr; exact Or.inl hkx.symm
      · exact Or.inr ⟨k, by omega, hkx⟩

theorem mem_triplesForIJ_of_lt (a : Nat → Nat) (i j bound k : Nat) (hk : k < bound) :
    (a i + a j - a k) ∈ triplesForIJ a i j bound := by
  induction bound with
  | zero => omega
  | succ b ih =>
    simp only [triplesForIJ, List.mem_cons]
    by_cases hkb : k = b
    · subst hkb; exact Or.inl rfl
    · exact Or.inr (ih (by omega))

theorem mem_triplesForJ_of_le (a : Nat → Nat) (j bound k i : Nat) (hki : k < i) (hi : i < bound) :
    (a i + a j - a k) ∈ triplesForJ a j bound := by
  induction bound with
  | zero => omega
  | succ b ih =>
    simp only [triplesForJ, List.mem_append]
    by_cases hib : i = b
    · rw [hib] at hki ⊢
      exact Or.inl (mem_triplesForIJ_of_lt a b j b k hki)
    · exact Or.inr (ih (by omega))

theorem mem_obstructedList_of_isObstructedByTriple {a : Nat → Nat} {n m : Nat}
    (hobs : IsObstructedByTriple a n m) : m ∈ obstructedList a n := by
  induction n with
  | zero =>
    rcases hobs with ⟨_, _, _, _, _, hjn, _⟩; omega
  | succ r ih =>
    rcases hobs with ⟨k, i, j, hki, hij, hjn, heq⟩
    simp only [obstructedList, List.mem_append]
    have hm_eq : m = a i + a j - a k := by omega
    by_cases hjr : j = r
    · rw [hjr] at hij hm_eq
      rw [hm_eq]
      exact Or.inl (mem_triplesForJ_of_le a r (r + 1) k i hki (by omega))
    · exact Or.inr (ih ⟨k, i, j, hki, hij, by omega, heq⟩)

theorem isObstructedByTriple_mono {a : Nat → Nat} {r n m : Nat} (hrn : r ≤ n)
    (h : IsObstructedByTriple a r m) : IsObstructedByTriple a n m := by
  rcases h with ⟨k, i, j, hki, hij, hjr, heq⟩
  exact ⟨k, i, j, hki, hij, Nat.lt_of_lt_of_le hjr hrn, heq⟩

/-- Specification of the Mian-Chowla greedy Sidon sequence (0-indexed: `a 0 = 1`). -/
def IsMianChowlaSeq (a : Nat → Nat) : Prop :=
  a 0 = 1 ∧
  StrictMonoSeq a ∧
  (∀ n, IsFiniteSidon a n) ∧
  (∀ r m, a r < m → m < a (r + 1) → ¬ IsObstructedByTriple a (r + 1) m → False)

theorem strictMonoSeq_strictMonoOn {a : Nat → Nat} (hm : StrictMonoSeq a) (n : Nat) :
    StrictMonoOn a n :=
  fun i j hij _ => hm i j hij

/-- Locate the unique index `r < n` bracketing `a r <= m < a (r + 1)` when `a 0 <= m < a n`. -/
theorem locate_bracket_below {a : Nat → Nat} (hm : StrictMonoSeq a) :
    ∀ (n : Nat) {m : Nat}, 1 ≤ n → a 0 ≤ m → m < a n →
      ∃ r, r < n ∧ a r ≤ m ∧ (r + 1 < n → m < a (r + 1))
  | 0, _, hn, _, _ => by omega
  | 1, _, _, h0, _ => ⟨0, by omega, h0, fun h => by omega⟩
  | k + 2, m, _, h0, hlt => by
    by_cases hmk : m < a (k + 1)
    · rcases locate_bracket_below hm (k + 1) (by omega) h0 hmk with ⟨r, hr, hle, hnext⟩
      refine ⟨r, by omega, hle, ?_⟩
      intro _
      by_cases hrk : r + 1 < k + 1
      · exact hnext hrk
      · have hreq : r = k := by omega
        subst hreq
        exact hmk
    · exact ⟨k + 1, by omega, by omega, fun h => by omega⟩

theorem mianChowla_cover_below {a : Nat → Nat} (hMC : IsMianChowlaSeq a) :
    ∀ (n m : Nat), 1 ≤ m → m < a n → m ∈ initSeqList a n ++ obstructedList a n := by
  rcases hMC with ⟨ha0, hmono, _, hmin⟩
  intro n m hm1 hlt
  cases n with
  | zero => rw [ha0] at hlt; omega
  | succ k =>
    have hm0 : a 0 ≤ m := by rw [ha0]; exact hm1
    rcases locate_bracket_below hmono (k + 1) (by omega) hm0 hlt with ⟨r, hr, har, hnext⟩
    by_cases heq : m = a r
    · rw [List.mem_append]
      exact Or.inl ((mem_initSeqList_iff a (k + 1) m).mpr ⟨r, hr, heq.symm⟩)
    · have hgt : a r < m := by omega
      have hupper : m < a (r + 1) := by
        by_cases hrk : r + 1 < k + 1
        · exact hnext hrk
        · have hreq : r = k := by omega
          subst hreq
          exact hlt
      have hobs_r : IsObstructedByTriple a (r + 1) m := by
        apply Classical.byContradiction
        intro hno
        exact hmin r m hgt hupper hno
      have hobs_n : IsObstructedByTriple a (k + 1) m :=
        isObstructedByTriple_mono (by omega) hobs_r
      rw [List.mem_append]
      exact Or.inr (mem_obstructedList_of_isObstructedByTriple hobs_n)

/-- Unconditional Mian-Chowla (1944) polynomial upper bound: for EVERY `n : Nat`,
    `a n <= binom3 (n + 1) + n + 1`. -/
theorem mianChowla_cubic_upper_bound {a : Nat → Nat} (hMC : IsMianChowlaSeq a) (n : Nat) :
    a n ≤ binom3 (n + 1) + n + 1 := by
  have ha_pos : 1 ≤ a n := by
    have hge := strictMonoSeq_ge_base_add hMC.2.1 n
    rw [hMC.1] at hge
    omega
  have hcov : ∀ m, 1 ≤ m → m ≤ a n - 1 → m ∈ initSeqList a n ++ obstructedList a n :=
    fun m hm1 hle => mianChowla_cover_below hMC n m hm1 (by omega)
  have hlen := list_cover_pos_interval_le_length (a n - 1) (initSeqList a n ++ obstructedList a n) hcov
  rw [List.length_append, length_initSeqList, length_obstructedList] at hlen
  omega

/-! ## Section 3: Computable Fuel-Certified Mian-Chowla Generator `mcSeq` and Prefix Certificates -/

def isObstructedListBool (xs : List Nat) (m : Nat) : Bool :=
  xs.any fun xi =>
    xs.any fun xj =>
      (decide (xi ≤ xj)) &&
      xs.any fun xk =>
        (decide (xk < xi)) && (decide (xi + xj == m + xk))

theorem isObstructedListBool_iff (a : Nat → Nat) (n m : Nat)
    (hm : StrictMonoOn a n) :
    isObstructedListBool (initSeqList a n) m = true ↔ IsObstructedByTriple a n m := by
  unfold isObstructedListBool
  simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    mem_initSeqList_iff]
  constructor
  · rintro ⟨xi, ⟨i, hi, rfl⟩, xj, ⟨j, hj, rfl⟩, hij_val, xk, ⟨k, hk, rfl⟩, hki_val, heq⟩
    have hij : i ≤ j := by
      by_cases hgt : j < i
      · have := hm j i hgt hi; omega
      · omega
    have hki : k < i := by
      by_cases hge : i ≤ k
      · have := strictMonoOn_le_of_le hm hge hk; omega
      · omega
    exact ⟨k, i, j, hki, hij, hj, heq⟩
  · rintro ⟨k, i, j, hki, hij, hj, heq⟩
    have hi : i < n := by omega
    have hk : k < n := by omega
    exact ⟨a i, ⟨i, hi, rfl⟩, a j, ⟨j, hj, rfl⟩,
      strictMonoOn_le_of_le hm hij hj, a k, ⟨k, hk, rfl⟩,
      hm k i hki hi, heq⟩

def findLeastUnobstructed (xs : List Nat) (cand fuel : Nat) : Nat :=
  match fuel with
  | 0 => cand
  | f + 1 =>
    if isObstructedListBool xs cand then
      findLeastUnobstructed xs (cand + 1) f
    else
      cand

theorem findLeastUnobstructed_ge (xs : List Nat) (cand fuel : Nat) :
    cand ≤ findLeastUnobstructed xs cand fuel := by
  induction fuel generalizing cand with
  | zero => exact Nat.le_refl cand
  | succ f ih =>
    simp only [findLeastUnobstructed]
    split
    · have := ih (cand + 1); omega
    · exact Nat.le_refl cand

theorem findLeastUnobstructed_minimal (xs : List Nat) :
    ∀ cand fuel m, cand ≤ m → m < findLeastUnobstructed xs cand fuel →
      isObstructedListBool xs m = true
  | _, 0, _, _, hlt => by
    simp only [findLeastUnobstructed] at hlt; omega
  | cand, f + 1, m, hle, hlt => by
    simp only [findLeastUnobstructed] at hlt
    split at hlt
    · rename_i hobs
      by_cases hmc : m = cand
      · subst hmc; exact hobs
      · exact findLeastUnobstructed_minimal xs (cand + 1) f m (by omega) hlt
    · omega

theorem findLeastUnobstructed_valid_of_witness (xs : List Nat) :
    ∀ cand fuel w, cand ≤ w → w ≤ cand + fuel → isObstructedListBool xs w = false →
      isObstructedListBool xs (findLeastUnobstructed xs cand fuel) = false ∧
      findLeastUnobstructed xs cand fuel ≤ w
  | cand, 0, w, hcw, hwf, hw => by
    have heq : w = cand := by omega
    subst heq
    exact ⟨hw, Nat.le_refl _⟩
  | cand, f + 1, w, hcw, hwf, hw => by
    simp only [findLeastUnobstructed]
    by_cases hobs : isObstructedListBool xs cand = true
    · simp only [hobs, ite_true]
      have hne : w ≠ cand := by
        intro heq; subst heq; rw [hw] at hobs; cases hobs
      exact findLeastUnobstructed_valid_of_witness xs (cand + 1) f w (by omega) (by omega) hw
    · have hfalse : isObstructedListBool xs cand = false := by
        cases h : isObstructedListBool xs cand <;> simp_all
      simp only [hfalse]
      exact ⟨hfalse, hcw⟩

def maxList : List Nat → Nat
  | [] => 0
  | x :: xs => max x (maxList xs)

theorem le_maxList : ∀ (xs : List Nat) (x : Nat), x ∈ xs → x ≤ maxList xs
  | [], _, h => by cases h
  | y :: ys, x, h => by
    simp only [maxList]
    rcases List.mem_cons.mp h with hxy | hmem
    · rw [hxy]; exact Nat.le_max_left y (maxList ys)
    · exact Nat.le_trans (le_maxList ys x hmem) (Nat.le_max_right y (maxList ys))

theorem unobstructed_of_gt_two_mul_maxList (xs : List Nat) {m : Nat}
    (hm : 2 * maxList xs < m) : isObstructedListBool xs m = false := by
  apply Classical.byContradiction
  intro hne
  have htrue : isObstructedListBool xs m = true := by
    cases h : isObstructedListBool xs m <;> simp_all
  unfold isObstructedListBool at htrue
  simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at htrue
  rcases htrue with ⟨xi, hxi, xj, hxj, _, _, _, _, heq⟩
  have h1 := le_maxList xs xi hxi
  have h2 := le_maxList xs xj hxj
  omega

/-- General greedy Sidon step starting from any prescribed lower bound `lb`. -/
def greedyNextFrom (xs : List Nat) (lb : Nat) : Nat :=
  let hi := max lb (2 * maxList xs + 1)
  findLeastUnobstructed xs lb (hi - lb)

/-- Prefix accumulator `[a_n, a_{n-1}, ..., a_0]` for Mian-Chowla (`lb = head + 1`). -/
def mcSteps : Nat → List Nat
  | 0 => [1]
  | k + 1 =>
    let xs := mcSteps k
    let prev := xs.headD 1
    greedyNextFrom xs (prev + 1) :: xs

def mcSeq (n : Nat) : Nat := (mcSteps n).headD 1

theorem greedyNextFrom_ge (xs : List Nat) (lb : Nat) :
    lb ≤ greedyNextFrom xs lb :=
  findLeastUnobstructed_ge xs lb _

theorem greedyNextFrom_unobstructed (xs : List Nat) (lb : Nat) :
    isObstructedListBool xs (greedyNextFrom xs lb) = false := by
  unfold greedyNextFrom
  by_cases hle : 2 * maxList xs + 1 ≤ lb
  · have hobs := unobstructed_of_gt_two_mul_maxList xs (show 2 * maxList xs < lb by omega)
    exact (findLeastUnobstructed_valid_of_witness xs lb (max lb (2 * maxList xs + 1) - lb)
      lb (Nat.le_refl lb) (by omega) hobs).1
  · have hlt : lb ≤ 2 * maxList xs + 1 := by omega
    have hobs := unobstructed_of_gt_two_mul_maxList xs (show 2 * maxList xs < 2 * maxList xs + 1 by omega)
    exact (findLeastUnobstructed_valid_of_witness xs lb (max lb (2 * maxList xs + 1) - lb)
      (2 * maxList xs + 1) hlt (by omega) hobs).1

theorem greedyNextFrom_minimal (xs : List Nat) (lb m : Nat)
    (hlb : lb ≤ m) (hlt : m < greedyNextFrom xs lb) :
    isObstructedListBool xs m = true :=
  findLeastUnobstructed_minimal xs lb _ m hlb hlt

theorem mcSteps_eq_initSeqList (n : Nat) : mcSteps n = initSeqList mcSeq (n + 1) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change greedyNextFrom (mcSteps k) ((mcSteps k).headD 1 + 1) :: mcSteps k =
      mcSeq (k + 1) :: initSeqList mcSeq (k + 1)
    have hhead : mcSeq (k + 1) = greedyNextFrom (mcSteps k) ((mcSteps k).headD 1 + 1) := rfl
    rw [hhead, ih]

theorem mcSeq_succ_eq (n : Nat) :
    mcSeq (n + 1) = greedyNextFrom (initSeqList mcSeq (n + 1)) (mcSeq n + 1) := by
  have h1 : mcSeq (n + 1) = greedyNextFrom (mcSteps n) ((mcSteps n).headD 1 + 1) := rfl
  have h2 : (mcSteps n).headD 1 = mcSeq n := rfl
  rw [h1, h2, mcSteps_eq_initSeqList n]

theorem mcSeq_zero : mcSeq 0 = 1 := rfl
theorem mcSeq_one : mcSeq 1 = 2 := by decide
theorem mcSeq_two : mcSeq 2 = 4 := by decide
theorem mcSeq_three : mcSeq 3 = 8 := by decide
theorem mcSeq_four : mcSeq 4 = 13 := by decide
theorem mcSeq_five : mcSeq 5 = 21 := by decide
theorem mcSeq_six : mcSeq 6 = 31 := by decide
theorem mcSeq_seven : mcSeq 7 = 45 := by decide
theorem mcSeq_eight : mcSeq 8 = 66 := by decide
theorem mcSeq_nine : mcSeq 9 = 81 := by decide
theorem mcSeq_ten : mcSeq 10 = 97 := by decide
theorem mcSeq_eleven : mcSeq 11 = 123 := by decide
theorem mcSeq_twelve : mcSeq 12 = 148 := by decide
theorem mcSeq_thirteen : mcSeq 13 = 182 := by decide
theorem mcSeq_fourteen : mcSeq 14 = 204 := by decide
theorem mcSeq_fifteen : mcSeq 15 = 252 := by decide

theorem mcSeq_step_lt (n : Nat) : mcSeq n < mcSeq (n + 1) := by
  rw [mcSeq_succ_eq]
  have hge := greedyNextFrom_ge (initSeqList mcSeq (n + 1)) (mcSeq n + 1)
  omega

theorem mcSeq_strictMono : StrictMonoSeq mcSeq := by
  intro i j hij
  induction j with
  | zero => omega
  | succ k ih =>
    by_cases hik : i = k
    · subst hik; exact mcSeq_step_lt i
    · exact Nat.lt_trans (ih (by omega)) (mcSeq_step_lt k)

theorem isFiniteSidon_congr {a b : Nat → Nat} {n : Nat}
    (heq : ∀ i, i < n → a i = b i) (ha : IsFiniteSidon a n) : IsFiniteSidon b n := by
  intro i₁ j₁ i₂ j₂ h1 h2 h3 h4 hsum
  rw [← heq i₁ h1, ← heq j₁ h2, ← heq i₂ h3, ← heq j₂ h4] at hsum
  exact ha i₁ j₁ i₂ j₂ h1 h2 h3 h4 hsum

theorem mcSeq_isFiniteSidon (n : Nat) : IsFiniteSidon mcSeq n := by
  induction n with
  | zero => exact fun _ _ _ _ h => by omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0
      intro i₁ j₁ i₂ j₂ h1 h2 h3 h4 _
      exact Or.inl ⟨by omega, by omega⟩
    · rcases Nat.exists_eq_succ_of_ne_zero hk0 with ⟨r, rfl⟩
      have hmono : StrictMonoOn mcSeq (r + 1) :=
        strictMonoSeq_strictMonoOn mcSeq_strictMono (r + 1)
      have hgt : ∀ u, u < r + 1 → mcSeq u < mcSeq (r + 1) :=
        fun u hu => mcSeq_strictMono u (r + 1) hu
      have hbool : isObstructedListBool (initSeqList mcSeq (r + 1)) (mcSeq (r + 1)) = false := by
        rw [mcSeq_succ_eq r]
        exact greedyNextFrom_unobstructed (initSeqList mcSeq (r + 1)) (mcSeq r + 1)
      have hno : ¬ IsObstructedByTriple mcSeq (r + 1) (mcSeq (r + 1)) := by
        intro hobs
        have htrue := (isObstructedListBool_iff mcSeq (r + 1) (mcSeq (r + 1)) hmono).mpr hobs
        rw [hbool] at htrue
        cases htrue
      have hext := (extend_gt_max_sidon_iff_not_obstructed hmono ih hgt).mpr hno
      refine isFiniteSidon_congr (fun i _ => ?_) hext
      unfold extendAt
      by_cases hir : i = r + 1 <;> simp [hir]

theorem mcSeq_isMianChowlaSeq : IsMianChowlaSeq mcSeq := by
  refine ⟨mcSeq_zero, mcSeq_strictMono, mcSeq_isFiniteSidon, ?_⟩
  intro r m hgt hlt hno
  rw [mcSeq_succ_eq r] at hlt
  have hbool := greedyNextFrom_minimal (initSeqList mcSeq (r + 1)) (mcSeq r + 1) m (by omega) hlt
  have hmono : StrictMonoOn mcSeq (r + 1) := strictMonoSeq_strictMonoOn mcSeq_strictMono (r + 1)
  exact hno ((isObstructedListBool_iff mcSeq (r + 1) m hmono).mp hbool)

theorem mcSeq_isSidonSeq : IsSidonSeq mcSeq := by
  rintro a b c d ⟨i₁, rfl⟩ ⟨j₁, rfl⟩ ⟨i₂, rfl⟩ ⟨j₂, rfl⟩ hsum
  let N := max (max i₁ j₁) (max i₂ j₂) + 1
  rcases mcSeq_isFiniteSidon N i₁ j₁ i₂ j₂
    (by omega) (by omega) (by omega) (by omega) hsum with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨congrArg mcSeq h1, congrArg mcSeq h2⟩
  · exact Or.inr ⟨congrArg mcSeq h1, congrArg mcSeq h2⟩

/-- Unconditional polynomial upper bound on the actual Mian-Chowla sequence `mcSeq`. -/
theorem mcSeq_cubic_upper_bound (n : Nat) :
    mcSeq n ≤ binom3 (n + 1) + n + 1 :=
  mianChowla_cubic_upper_bound mcSeq_isMianChowlaSeq n

theorem mcSeq_cubic_bound_tight_three :
    mcSeq 3 = binom3 4 + 3 + 1 := by decide

theorem mcSeq_cubic_bound_strict_four :
    mcSeq 4 < binom3 5 + 4 + 1 := by decide

/-- Uniqueness of the Mian-Chowla greedy Sidon sequence: any sequence satisfying
    `IsMianChowlaSeq` equals `mcSeq` term-for-term. -/
theorem isMianChowlaSeq_unique {a : Nat → Nat} (ha : IsMianChowlaSeq a) (n : Nat) :
    a n = mcSeq n := by
  have hstrong : ∀ N k, k ≤ N → a k = mcSeq k := by
    intro N
    induction N with
    | zero =>
      intro k hk
      have : k = 0 := by omega
      subst this
      exact ha.1.trans mcSeq_zero.symm
    | succ r ihr =>
      intro k hk
      by_cases hkr : k ≤ r
      · exact ihr k hkr
      · have hkeq : k = r + 1 := by omega
        subst hkeq
        have hobs_eq : ∀ m, IsObstructedByTriple a (r + 1) m ↔ IsObstructedByTriple mcSeq (r + 1) m := by
          intro m
          constructor
          · rintro ⟨u, i, j, hui, hij, hj, heq⟩
            rw [ihr i (by omega), ihr j (by omega), ihr u (by omega)] at heq
            exact ⟨u, i, j, hui, hij, hj, heq⟩
          · rintro ⟨u, i, j, hui, hij, hj, heq⟩
            rw [← ihr i (by omega), ← ihr j (by omega), ← ihr u (by omega)] at heq
            exact ⟨u, i, j, hui, hij, hj, heq⟩
        have har : a r = mcSeq r := ihr r (Nat.le_refl r)
        have ha_no : ¬ IsObstructedByTriple a (r + 1) (a (r + 1)) := by
          have hmono_a := strictMonoSeq_strictMonoOn ha.2.1 (r + 1)
          have hgt_a : ∀ u, u < r + 1 → a u < a (r + 1) := fun u hu => ha.2.1 u (r + 1) hu
          have hext_a : IsFiniteSidon (extendAt a (r + 1) (a (r + 1))) (r + 2) := by
            refine isFiniteSidon_congr (fun u _ => ?_) (ha.2.2.1 (r + 2))
            unfold extendAt
            by_cases hur : u = r + 1 <;> simp [hur]
          exact (extend_gt_max_sidon_iff_not_obstructed hmono_a (ha.2.2.1 (r + 1)) hgt_a).mp hext_a
        have hmc_no : ¬ IsObstructedByTriple mcSeq (r + 1) (mcSeq (r + 1)) := by
          have hMC := mcSeq_isMianChowlaSeq
          have hmono_m := strictMonoSeq_strictMonoOn hMC.2.1 (r + 1)
          have hgt_m : ∀ u, u < r + 1 → mcSeq u < mcSeq (r + 1) := fun u hu => hMC.2.1 u (r + 1) hu
          have hext_m : IsFiniteSidon (extendAt mcSeq (r + 1) (mcSeq (r + 1))) (r + 2) := by
            refine isFiniteSidon_congr (fun u _ => ?_) (hMC.2.2.1 (r + 2))
            unfold extendAt
            by_cases hur : u = r + 1 <;> simp [hur]
          exact (extend_gt_max_sidon_iff_not_obstructed hmono_m (hMC.2.2.1 (r + 1)) hgt_m).mp hext_m
        by_cases hlt1 : a (r + 1) < mcSeq (r + 1)
        · have hgt1 : mcSeq r < a (r + 1) := by
            rw [← har]; exact ha.2.1 r (r + 1) (Nat.lt_succ_self r)
          have hnot_mc : ¬ IsObstructedByTriple mcSeq (r + 1) (a (r + 1)) :=
            fun h => ha_no ((hobs_eq (a (r + 1))).mpr h)
          exact False.elim (mcSeq_isMianChowlaSeq.2.2.2 r (a (r + 1)) hgt1 hlt1 hnot_mc)
        · by_cases hlt2 : mcSeq (r + 1) < a (r + 1)
          · have hgt2 : a r < mcSeq (r + 1) := by
              rw [har]; exact mcSeq_strictMono r (r + 1) (Nat.lt_succ_self r)
            have hnot_a : ¬ IsObstructedByTriple a (r + 1) (mcSeq (r + 1)) :=
              fun h => hmc_no ((hobs_eq (mcSeq (r + 1))).mp h)
            exact False.elim (ha.2.2.2 r (mcSeq (r + 1)) hgt2 hlt2 hnot_a)
          · omega
  exact hstrong n n (Nat.le_refl n)

theorem mcSeq_22_witness : mcSeq 14 - mcSeq 13 = 22 := by decide

theorem mcSeq_22_mem_posDiffSet : PosDiffSet (fun x => ∃ n, mcSeq n = x) 22 := by
  refine ⟨mcSeq 14, mcSeq 13, ⟨14, rfl⟩, ⟨13, rfl⟩, ?_, mcSeq_22_witness⟩
  exact mcSeq_strictMono 13 14 (by decide)

theorem mcSeq_22_mem_natSubDiffSet : NatSubDiffSet (fun x => ∃ n, mcSeq n = x) 22 :=
  (natSubDiffSet_pos_iff_posDiffSet _ (by decide)).mpr mcSeq_22_mem_posDiffSet

def hasDiffInInit16 (d : Nat) : Bool :=
  (initSeqList mcSeq 16).any fun x =>
    (initSeqList mcSeq 16).any fun y =>
      (decide (y < x)) && (decide (x - y == d))

theorem mcSeq_33_not_in_init16 : hasDiffInInit16 33 = false := by decide

/-! ## Section 4: Infinite-Horizon Sidon Difference Counting and Near-vs-Far Decomposition -/

def pairDiffsForJ (a : Nat → Nat) (j D : Nat) : Nat → List Nat
  | 0 => []
  | i + 1 =>
    let rest := pairDiffsForJ a j D i
    if a j - a i ≤ D then (a j - a i) :: rest else rest

def pairDiffListUpTo (a : Nat → Nat) (D : Nat) : Nat → List Nat
  | 0 => []
  | j + 1 => pairDiffsForJ a j D j ++ pairDiffListUpTo a D j

def pairCountUpTo (a : Nat → Nat) (M D : Nat) : Nat :=
  (pairDiffListUpTo a D M).length

def inWindowPairsForJ (a : Nat → Nat) (j D : Nat) : Nat → Nat
  | 0 => 0
  | i + 1 =>
    inWindowPairsForJ a j D i + (if a j ≤ D ∧ a j - a i ≤ D then 1 else 0)

def farPairsForJ (a : Nat → Nat) (j D : Nat) : Nat → Nat
  | 0 => 0
  | i + 1 =>
    farPairsForJ a j D i + (if D < a j ∧ a j - a i ≤ D then 1 else 0)

def inWindowPairCount (a : Nat → Nat) (M D : Nat) : Nat :=
  match M with
  | 0 => 0
  | j + 1 => inWindowPairsForJ a j D j + inWindowPairCount a j D

def farPairCount (a : Nat → Nat) (M D : Nat) : Nat :=
  match M with
  | 0 => 0
  | j + 1 => farPairsForJ a j D j + farPairCount a j D

def countElemUpTo (a : Nat → Nat) (D : Nat) : Nat → Nat
  | 0 => 0
  | j + 1 => countElemUpTo a D j + (if a j ≤ D then 1 else 0)

theorem pairCountUpTo_step_le (a : Nat → Nat) (D j : Nat) :
    pairCountUpTo a j D ≤ pairCountUpTo a (j + 1) D := by
  unfold pairCountUpTo
  simp only [pairDiffListUpTo, List.length_append]
  omega

theorem pairCountUpTo_mono_M (a : Nat → Nat) (D : Nat) {M₁ M₂ : Nat} (h : M₁ ≤ M₂) :
    pairCountUpTo a M₁ D ≤ pairCountUpTo a M₂ D := by
  induction M₂ with
  | zero =>
    have : M₁ = 0 := by omega
    subst this
    exact Nat.le_refl _
  | succ j ih =>
    by_cases h1 : M₁ = j + 1
    · subst h1; exact Nat.le_refl _
    · exact Nat.le_trans (ih (by omega)) (pairCountUpTo_step_le a D j)

theorem mem_pairDiffsForJ_iff (a : Nat → Nat) (j D bound d : Nat) :
    d ∈ pairDiffsForJ a j D bound ↔ ∃ i, i < bound ∧ a j - a i ≤ D ∧ a j - a i = d := by
  induction bound with
  | zero =>
    simp only [pairDiffsForJ, List.not_mem_nil, false_iff]
    intro ⟨i, hi, _⟩; omega
  | succ r ih =>
    simp only [pairDiffsForJ]
    by_cases hle : a j - a r ≤ D
    · simp only [hle, ite_true, List.mem_cons, ih]
      constructor
      · intro h
        rcases h with h | ⟨i, hi, hle', heq⟩
        · exact ⟨r, Nat.lt_succ_self r, hle, h.symm⟩
        · exact ⟨i, by omega, hle', heq⟩
      · intro ⟨i, hi, hle', heq⟩
        by_cases hir : i = r
        · subst hir; exact Or.inl heq.symm
        · exact Or.inr ⟨i, by omega, hle', heq⟩
    · simp only [hle, ite_false, ih]
      constructor
      · intro ⟨i, hi, hle', heq⟩
        exact ⟨i, by omega, hle', heq⟩
      · intro ⟨i, hi, hle', heq⟩
        have hne : i ≠ r := fun heq_r => hle (heq_r ▸ hle')
        exact ⟨i, by omega, hle', heq⟩

theorem mem_pairDiffListUpTo_iff (a : Nat → Nat) (D M d : Nat) :
    d ∈ pairDiffListUpTo a D M ↔ ∃ i j, i < j ∧ j < M ∧ a j - a i ≤ D ∧ a j - a i = d := by
  induction M with
  | zero =>
    simp only [pairDiffListUpTo, List.not_mem_nil, false_iff]
    intro ⟨_, j, _, hj, _⟩; omega
  | succ r ih =>
    simp only [pairDiffListUpTo, List.mem_append, mem_pairDiffsForJ_iff, ih]
    constructor
    · intro h
      rcases h with ⟨i, hi, hle, heq⟩ | ⟨i, j, hij, hj, hle, heq⟩
      · exact ⟨i, r, hi, Nat.lt_succ_self r, hle, heq⟩
      · exact ⟨i, j, hij, by omega, hle, heq⟩
    · intro ⟨i, j, hij, hj, hle, heq⟩
      by_cases hjr : j = r
      · subst hjr; exact Or.inl ⟨i, hij, hle, heq⟩
      · exact Or.inr ⟨i, j, hij, by omega, hle, heq⟩

theorem nodup_pairDiffsForJ {a : Nat → Nat} (hm : StrictMonoSeq a) (j D bound : Nat)
    (hle : bound ≤ j) : (pairDiffsForJ a j D bound).Nodup := by
  induction bound with
  | zero => exact List.nodup_nil
  | succ r ih =>
    simp only [pairDiffsForJ]
    have ihr := ih (by omega)
    by_cases hcond : a j - a r ≤ D
    · simp only [hcond, ite_true, List.nodup_cons]
      refine ⟨?_, ihr⟩
      rw [mem_pairDiffsForJ_iff]
      intro ⟨i, hi, _, heq⟩
      have hlt_ir : a i < a r := hm i r hi
      have hlt_rj : a r < a j := hm r j (by omega)
      omega
    · simp [hcond, ihr]

theorem nodup_pairDiffListUpTo {a : Nat → Nat} (hm : StrictMonoSeq a) (hS : IsSidonSeq a)
    (D M : Nat) : (pairDiffListUpTo a D M).Nodup := by
  induction M with
  | zero => exact List.nodup_nil
  | succ r ih =>
    simp only [pairDiffListUpTo]
    refine List.nodup_append.mpr ⟨nodup_pairDiffsForJ hm r D r (Nat.le_refl r), ih, ?_⟩
    intro d hd1 d' hd2 heq
    subst heq
    rw [mem_pairDiffsForJ_iff] at hd1
    rw [mem_pairDiffListUpTo_iff] at hd2
    rcases hd1 with ⟨i₁, hi₁, _, heq1⟩
    rcases hd2 with ⟨i₂, j₂, hij₂, hj₂, _, heq2⟩
    have ⟨_, hjeq⟩ := sidonSeq_ordered_pair_diff_inj hm hS hi₁ hij₂ (heq1.trans heq2.symm)
    omega

/-- Fundamental Sidon Horizon Bound: for ANY strictly increasing Sidon sequence `a` and ANY
    difference cap `D` and prefix horizon `M`, `#{(i, j) : i < j < M and a_j - a_i <= D} <= D`! -/
theorem sidonSeq_pairCountUpTo_le_D {a : Nat → Nat} (hm : StrictMonoSeq a) (hS : IsSidonSeq a)
    (M D : Nat) : pairCountUpTo a M D ≤ D := by
  unfold pairCountUpTo
  refine nodup_pos_bounded_length_le D (pairDiffListUpTo a D M)
    (nodup_pairDiffListUpTo hm hS D M) ?_
  intro d hd
  rw [mem_pairDiffListUpTo_iff] at hd
  rcases hd with ⟨i, j, hij, _, hle, rfl⟩
  have hlt := hm i j hij
  exact ⟨by omega, hle⟩

theorem nondec_ge_zero (f : Nat → Nat) (hmono : ∀ m, f m ≤ f (m + 1)) (M : Nat) :
    f 0 ≤ f M := by
  induction M with
  | zero => exact Nat.le_refl _
  | succ k ih => exact Nat.le_trans ih (hmono k)

/-- Monotone bounded `Nat` sequence stabilization: every nondecreasing `f : Nat -> Nat`
    bounded above by `f 0 + R` eventually stabilizes at some horizon `M₀`. -/
theorem monotone_bounded_nat_stabilizes :
    ∀ (R : Nat) (f : Nat → Nat),
      (∀ m, f m ≤ f (m + 1)) → (∀ m, f m ≤ f 0 + R) →
      ∃ M₀, ∀ M, M₀ ≤ M → f M = f M₀
  | 0, f, hmono, hb => by
    refine ⟨0, fun M _ => ?_⟩
    have hge := nondec_ge_zero f hmono M
    have hle := hb M
    omega
  | r + 1, f, hmono, hb => by
    by_cases hconst : ∀ M, f M = f 0
    · exact ⟨0, fun M _ => hconst M⟩
    · have hex : ∃ m, f 0 < f m := by
        apply Classical.byContradiction
        intro hno
        apply hconst
        intro M
        have hge := nondec_ge_zero f hmono M
        have hnot : ¬ f 0 < f M := fun hlt => hno ⟨M, hlt⟩
        omega
      rcases hex with ⟨m₁, hm₁⟩
      let g : Nat → Nat := fun t => f (m₁ + t)
      have hg_mono : ∀ t, g t ≤ g (t + 1) := fun t => hmono (m₁ + t)
      have hg0_ge : f 0 + 1 ≤ f m₁ := by omega
      have hg_b : ∀ t, g t ≤ g 0 + r := by
        intro t
        have hbt := hb (m₁ + t)
        dsimp only [g]
        rw [Nat.add_zero]
        omega
      rcases monotone_bounded_nat_stabilizes r g hg_mono hg_b with ⟨T₀, hT₀⟩
      refine ⟨m₁ + T₀, fun M hM => ?_⟩
      have hsub : M = m₁ + (M - m₁) := by omega
      have hcall := hT₀ (M - m₁) (by omega)
      dsimp only [g] at hcall
      rw [← hsub] at hcall
      exact hcall

/-- Infinite-horizon stabilization theorem: for every strictly increasing Sidon sequence `a`
    and every `D : Nat`, `pairCountUpTo a M D` stabilizes at a finite prefix `M₀` so the infinite
    ordered-pair set `{(i, j) | i < j and a j - a i <= D}` is finite of size `<= D`. -/
theorem sidonSeq_pairCountUpTo_stabilizes {a : Nat → Nat} (hm : StrictMonoSeq a) (hS : IsSidonSeq a)
    (D : Nat) :
    ∃ M₀, pairCountUpTo a M₀ D ≤ D ∧ ∀ M, M₀ ≤ M → pairCountUpTo a M D = pairCountUpTo a M₀ D := by
  have hmono : ∀ m, pairCountUpTo a m D ≤ pairCountUpTo a (m + 1) D :=
    fun m => pairCountUpTo_mono_M a D (Nat.le_succ m)
  have hzero : pairCountUpTo a 0 D = 0 := rfl
  have hb : ∀ m, pairCountUpTo a m D ≤ pairCountUpTo a 0 D + D := by
    intro m
    rw [hzero, Nat.zero_add]
    exact sidonSeq_pairCountUpTo_le_D hm hS m D
  rcases monotone_bounded_nat_stabilizes D (fun m => pairCountUpTo a m D) hmono hb with ⟨M₀, hM₀⟩
  exact ⟨M₀, sidonSeq_pairCountUpTo_le_D hm hS M₀ D, hM₀⟩

theorem pairsForJ_eq_inWindow_add_far (a : Nat → Nat) (j D bound : Nat) :
    (pairDiffsForJ a j D bound).length =
      inWindowPairsForJ a j D bound + farPairsForJ a j D bound := by
  induction bound with
  | zero => rfl
  | succ i ih =>
    simp only [pairDiffsForJ, inWindowPairsForJ, farPairsForJ]
    by_cases hdiff : a j - a i ≤ D <;> by_cases hwin : a j ≤ D
    · have hnot : ¬ D < a j := by omega
      simp [hdiff, hwin, hnot, ih]
      omega
    · have hgt : D < a j := by omega
      simp [hdiff, hwin, hgt, ih]
      omega
    · have hnot : ¬ D < a j := by omega
      simp [hdiff, hwin, hnot, ih]
    · simp [hdiff, hwin, ih]

/-- Exact near-vs-far pair decomposition: every difference `a j - a i <= D` comes either from
    an in-window pair (`a j <= D`) or a far-horizon pair (`a j > D`). -/
theorem pairCountUpTo_eq_inWindow_add_far (a : Nat → Nat) (M D : Nat) :
    pairCountUpTo a M D = inWindowPairCount a M D + farPairCount a M D := by
  induction M with
  | zero => rfl
  | succ j ih =>
    unfold pairCountUpTo at *
    simp only [pairDiffListUpTo, List.length_append, inWindowPairCount, farPairCount]
    rw [pairsForJ_eq_inWindow_add_far a j D j, ih]
    omega

theorem inWindowPairsForJ_eq_of_le {a : Nat → Nat} (hm : StrictMonoSeq a) {j D : Nat}
    (haj : a j ≤ D) (bound : Nat) (hle : bound ≤ j) :
    inWindowPairsForJ a j D bound = bound := by
  induction bound with
  | zero => rfl
  | succ i ih =>
    simp only [inWindowPairsForJ]
    have hai : a i < a j := hm i j (by omega)
    have hsub : a j - a i ≤ D := by omega
    simp only [haj, hsub, and_self, ite_true]
    rw [ih (by omega)]

theorem inWindowPairsForJ_eq_zero_of_gt (a : Nat → Nat) {j D : Nat} (hgt : ¬ a j ≤ D)
    (bound : Nat) : inWindowPairsForJ a j D bound = 0 := by
  induction bound with
  | zero => rfl
  | succ _ ih => simp [inWindowPairsForJ, hgt, ih]

theorem countElemUpTo_eq_of_le {a : Nat → Nat} (hm : StrictMonoSeq a) {j D : Nat}
    (haj : a j ≤ D) : countElemUpTo a D j = j := by
  induction j with
  | zero => rfl
  | succ r ih =>
    simp only [countElemUpTo]
    have har : a r ≤ D := by
      have := hm r (r + 1) (Nat.lt_succ_self r)
      omega
    simp [har, ih har]

/-- In-window pairs equal `binom2 (|A_M cap [1, D]|)`: elements `<= D` contribute ONLY
    `binom(|A cap [1, D]|, 2)` differences `<= D`! -/
theorem inWindowPairCount_eq_binom2_countElemUpTo {a : Nat → Nat} (hm : StrictMonoSeq a)
    (M D : Nat) : inWindowPairCount a M D = binom2 (countElemUpTo a D M) := by
  induction M with
  | zero => simp [inWindowPairCount, countElemUpTo, binom2]
  | succ j ih =>
    simp only [inWindowPairCount, countElemUpTo]
    by_cases haj : a j ≤ D
    · simp only [haj, ite_true]
      have hcnt : countElemUpTo a D j = j := countElemUpTo_eq_of_le hm haj
      rw [inWindowPairsForJ_eq_of_le hm haj j (Nat.le_refl j), ih, hcnt, binom2_succ]
      omega
    · simp only [haj, ite_false, Nat.add_zero]
      rw [inWindowPairsForJ_eq_zero_of_gt a haj j, Nat.zero_add, ih]

theorem farPairCount_lower_of_total {a : Nat → Nat} (hm : StrictMonoSeq a)
    (M D K : Nat) (hcnt : countElemUpTo a D M ≤ K) :
    pairCountUpTo a M D - binom2 K ≤ farPairCount a M D := by
  have hpart := pairCountUpTo_eq_inWindow_add_far a M D
  have hwin := inWindowPairCount_eq_binom2_countElemUpTo hm M D
  have hbm : binom2 (countElemUpTo a D M) ≤ binom2 K := by
    have h1 := two_mul_binom2 (countElemUpTo a D M)
    have h2 := two_mul_binom2 K
    have hmul : countElemUpTo a D M * (countElemUpTo a D M - 1) ≤ K * (K - 1) :=
      Nat.mul_le_mul hcnt (by omega)
    omega
  omega

/-! ## Section 5: Explicit Counterexamples Refuting Growth-Alone & Polynomial Decoys -/

/-- Decoy Negative Control 1: Ramanujan taxicab cubes `1^3 + 12^3 = 9^3 + 10^3 = 1729`
    refute the naive claim that `n -> (n + 1)^3` is a Sidon sequence. -/
def posCubeSeq (n : Nat) : Nat := (n + 1) * (n + 1) * (n + 1)

theorem posCubeSeq_taxicab_collision :
    posCubeSeq 0 + posCubeSeq 11 = posCubeSeq 8 + posCubeSeq 9 ∧
    posCubeSeq 0 + posCubeSeq 11 = 1729 := by decide

theorem posCubeSeq_not_isSidonSeq : ¬ IsSidonSeq posCubeSeq := by
  intro hS
  have hcoll := (posCubeSeq_taxicab_collision).1
  rcases hS (posCubeSeq 0) (posCubeSeq 11) (posCubeSeq 8) (posCubeSeq 9)
    ⟨0, rfl⟩ ⟨11, rfl⟩ ⟨8, rfl⟩ ⟨9, rfl⟩ hcoll with ⟨h1, _⟩ | ⟨h1, _⟩
  · revert h1; decide
  · revert h1; decide

/-- Decoy Negative Control 2: Dyadic parabola cross-block collision `77066` refutes
    `f(k, x) = 16 * 8^k + 4 * 4^k * x + x^2`. -/
def dyadicParabolaElem (k x : Nat) : Nat :=
  16 * (8 ^ k) + 4 * (4 ^ k) * x + x * x

theorem dyadicParabola_cross_block_collision :
    dyadicParabolaElem 1 1 + dyadicParabolaElem 4 11 =
      dyadicParabolaElem 3 1 + dyadicParabolaElem 4 3 ∧
    dyadicParabolaElem 1 1 + dyadicParabolaElem 4 11 = 77066 := by decide

/-- Decoy Negative Control 3: Base-5 `{0, 1}`-digit set `{0, 1, 5, 6}` is not Sidon (`0 + 6 = 1 + 5`). -/
theorem base5_zero_one_quadruple_not_sidon :
    ¬ IsSidonSet (fun x => x = 0 ∨ x = 1 ∨ x = 5 ∨ x = 6) := by
  intro hS
  rcases hS 0 6 1 5 (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl)))
    (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl))) rfl with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega

/-- Base-4 lacunary sequence `pow4Seq n = 4^n` (`{1, 4, 16, 64, ...}`). -/
def pow4Seq (n : Nat) : Nat := 4 ^ n

theorem pow4Seq_pos (n : Nat) : 0 < pow4Seq n := by
  unfold pow4Seq
  induction n with
  | zero => decide
  | succ _ ih =>
    rw [Nat.pow_succ]
    omega

theorem pow4Seq_strictMono : StrictMonoSeq pow4Seq := by
  intro i j hij
  induction j with
  | zero => omega
  | succ k ih =>
    have hstep : pow4Seq k < pow4Seq (k + 1) := by
      unfold pow4Seq
      rw [Nat.pow_succ]
      have hp := pow4Seq_pos k
      unfold pow4Seq at hp
      omega
    by_cases hik : i = k
    · subst hik; exact hstep
    · exact Nat.lt_trans (ih (by omega)) hstep

theorem two_mul_pow4_lt_succ (i j : Nat) (hij : i < j) :
    2 * pow4Seq i < pow4Seq j := by
  have hle : pow4Seq (i + 1) ≤ pow4Seq j :=
    strictMonoSeq_le_of_le pow4Seq_strictMono (by omega)
  have hstep : 2 * pow4Seq i < pow4Seq (i + 1) := by
    unfold pow4Seq
    rw [Nat.pow_succ]
    have hp := pow4Seq_pos i
    unfold pow4Seq at hp
    omega
  omega

theorem pow4Seq_ordered_sum_unique {i₁ j₁ i₂ j₂ : Nat}
    (h1 : i₁ ≤ j₁) (h2 : i₂ ≤ j₂)
    (hsum : pow4Seq i₁ + pow4Seq j₁ = pow4Seq i₂ + pow4Seq j₂) :
    i₁ = i₂ ∧ j₁ = j₂ := by
  have hj : j₁ = j₂ := by
    by_cases hlt : j₁ < j₂
    · have h_le : pow4Seq i₁ ≤ pow4Seq j₁ := strictMonoSeq_le_of_le pow4Seq_strictMono h1
      have h_ub : 2 * pow4Seq j₁ < pow4Seq j₂ := two_mul_pow4_lt_succ j₁ j₂ hlt
      omega
    · by_cases hgt : j₂ < j₁
      · have h_le : pow4Seq i₂ ≤ pow4Seq j₂ := strictMonoSeq_le_of_le pow4Seq_strictMono h2
        have h_ub : 2 * pow4Seq j₂ < pow4Seq j₁ := two_mul_pow4_lt_succ j₂ j₁ hgt
        omega
      · omega
  subst hj
  have hi_eq : pow4Seq i₁ = pow4Seq i₂ := by omega
  exact ⟨strictMonoSeq_injective pow4Seq_strictMono hi_eq, rfl⟩

theorem pow4Seq_isSidonSeq : IsSidonSeq pow4Seq := by
  rw [IsSidonSeq, isSidonSet_iff_isOrderedSidonSet]
  rintro a b c d ⟨i₁, rfl⟩ ⟨j₁, rfl⟩ ⟨i₂, rfl⟩ ⟨j₂, rfl⟩ hab hcd hsum
  have h1 : i₁ ≤ j₁ := by
    by_cases hgt : j₁ < i₁
    · have := pow4Seq_strictMono j₁ i₁ hgt; omega
    · omega
  have h2 : i₂ ≤ j₂ := by
    by_cases hgt : j₂ < i₂
    · have := pow4Seq_strictMono j₂ i₂ hgt; omega
    · omega
  rcases pow4Seq_ordered_sum_unique h1 h2 hsum with ⟨h_i, h_j⟩
  exact ⟨congrArg pow4Seq h_i, congrArg pow4Seq h_j⟩

/-- Ordered-pair membership classification for `S U {x, x + d}` when `2 * s + d < x` on `S`. -/
theorem far_pair_ordered_cases {S : Nat → Prop} {d x u v : Nat}
    (_hd : 0 < d) (hfar : ∀ s, S s → 2 * s + d < x)
    (hu : S u ∨ u = x ∨ u = x + d) (hv : S v ∨ v = x ∨ v = x + d) (huv : u ≤ v) :
    (S u ∧ S v ∧ u + v < x) ∨
    (S u ∧ (v = x ∨ v = x + d) ∧ x ≤ u + v ∧ u + v < 2 * x) ∨
    (u = x ∧ v = x) ∨
    (u = x ∧ v = x + d) ∨
    (u = x + d ∧ v = x + d) := by
  rcases hu with huS | hu1 | hu2 <;> rcases hv with hvS | hv1 | hv2
  · have h1 := hfar u huS; have h2 := hfar v hvS
    exact Or.inl ⟨huS, hvS, by omega⟩
  · have h1 := hfar u huS
    exact Or.inr (Or.inl ⟨huS, Or.inl hv1, by omega, by omega⟩)
  · have h1 := hfar u huS
    exact Or.inr (Or.inl ⟨huS, Or.inr hv2, by omega, by omega⟩)
  · have h2 := hfar v hvS; omega
  · exact Or.inr (Or.inr (Or.inl ⟨hu1, hv1⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hu1, hv2⟩)))
  · have h2 := hfar v hvS; omega
  · omega
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hu2, hv2⟩)))

/-- Decoy B Refutation Lemma (Cilleruelo-Nathanson far-pair Sidon step):
    Adjoining `{x, x + d}` far beyond `S` (`2 * s + d < x` for all `s in S`) when `d > 0`
    is not yet a positive difference of `S` preserves `IsSidonSet` and inserts `d` into `PosDiffSet`,
    showing NO upper sparsity bound alone can prevent `S - S` from covering all of `Nat`. -/
theorem sidon_adjoin_far_pair {S : Nat → Prop} {d x : Nat}
    (hS : IsSidonSet S) (hd_pos : 0 < d)
    (hd_miss : ¬ PosDiffSet S d)
    (hfar : ∀ s, S s → 2 * s + d < x) :
    IsSidonSet (fun z => S z ∨ z = x ∨ z = x + d) ∧
    PosDiffSet (fun z => S z ∨ z = x ∨ z = x + d) d := by
  refine ⟨?_, ⟨x + d, x, Or.inr (Or.inr rfl), Or.inr (Or.inl rfl), by omega, by omega⟩⟩
  rw [isSidonSet_iff_isOrderedSidonSet]
  have hO := (isSidonSet_iff_isOrderedSidonSet S).mp hS
  intro a b c e ha hb hc he hab hce hsum
  rcases far_pair_ordered_cases hd_pos hfar ha hb hab with
    ⟨haS, hbS, hsum_lt1⟩ | ⟨haS, hb_hi, hsum_lo1, hsum_hi1⟩ |
    ⟨ha1, hb1⟩ | ⟨ha1, hb2⟩ | ⟨ha2, hb2⟩ <;>
  rcases far_pair_ordered_cases hd_pos hfar hc he hce with
    ⟨hcS, heS, hsum_lt2⟩ | ⟨hcS, he_hi, hsum_lo2, hsum_hi2⟩ |
    ⟨hc1, he1⟩ | ⟨hc1, he2⟩ | ⟨hc2, he2⟩
  · exact hO a b c e haS hbS hcS heS hab hce hsum
  · omega
  · omega
  · omega
  · omega
  · omega
  · rcases hb_hi with hb1 | hb2 <;> rcases he_hi with he1 | he2
    · exact ⟨by omega, hb1.trans he1.symm⟩
    · exfalso; exact hd_miss ⟨a, c, haS, hcS, by omega, by omega⟩
    · exfalso; exact hd_miss ⟨c, a, hcS, haS, by omega, by omega⟩
    · exact ⟨by omega, hb2.trans he2.symm⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨ha1.trans hc1.symm, hb1.trans he1.symm⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨ha1.trans hc1.symm, hb2.trans he2.symm⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨ha2.trans hc2.symm, hb2.trans he2.symm⟩

/-! ### Decoy A Counterexample: Quadratic-Gap Cubic-Growth Sidon Sequence (`gapGreedySeq`) -/

def sumSq : Nat → Nat
  | 0 => 0
  | k + 1 => sumSq k + (k + 1) * (k + 1)

theorem six_mul_sumSq (n : Nat) : 6 * sumSq n = n * (n + 1) * (2 * n + 1) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [sumSq, Nat.mul_add 6 (sumSq k) ((k + 1) * (k + 1)), ih]
    have hp1 : k * (k + 1) * (2 * k + 1) = (k + 1) * (k * (2 * k + 1)) := by
      rw [Nat.mul_comm k (k + 1), Nat.mul_assoc (k + 1) k (2 * k + 1)]
    have hp2 : 6 * ((k + 1) * (k + 1)) = (k + 1) * (6 * (k + 1)) := by
      simp only [Nat.mul_assoc, Nat.mul_comm]
    have hinner : k * (2 * k + 1) + 6 * (k + 1) = (k + 2) * (2 * (k + 1) + 1) := by
      have e1 : k * (2 * k + 1) = 2 * (k * k) + k := by
        rw [Nat.mul_add k (2 * k) 1, Nat.mul_one]
        simp only [Nat.mul_assoc, Nat.mul_comm]
      have e2 : 6 * (k + 1) = 6 * k + 6 := by omega
      have e3 : 2 * (k + 1) + 1 = 2 * k + 3 := by omega
      have e4 : (k + 2) * (2 * k + 3) = 2 * (k * k) + 7 * k + 6 := by
        rw [Nat.mul_add (k + 2) (2 * k) 3, Nat.add_mul k 2 (2 * k)]
        have e5 : k * (2 * k) = 2 * (k * k) := by
          rw [← Nat.mul_assoc k 2 k, Nat.mul_comm k 2, Nat.mul_assoc 2 k k]
        rw [e5]
        omega
      rw [e1, e2, e3, e4]
      omega
    rw [hp1, hp2, ← Nat.mul_add, hinner, ← Nat.mul_assoc]

def gapGreedySteps : Nat → List Nat
  | 0 => [1]
  | k + 1 =>
    let xs := gapGreedySteps k
    let prev := xs.headD 1
    greedyNextFrom xs (prev + (k + 1) * (k + 1)) :: xs

def gapGreedySeq (n : Nat) : Nat := (gapGreedySteps n).headD 1

theorem gapGreedySteps_eq_initSeqList (n : Nat) :
    gapGreedySteps n = initSeqList gapGreedySeq (n + 1) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change greedyNextFrom (gapGreedySteps k) ((gapGreedySteps k).headD 1 + (k + 1) * (k + 1)) ::
      gapGreedySteps k = gapGreedySeq (k + 1) :: initSeqList gapGreedySeq (k + 1)
    have hhead : gapGreedySeq (k + 1) =
      greedyNextFrom (gapGreedySteps k) ((gapGreedySteps k).headD 1 + (k + 1) * (k + 1)) := rfl
    rw [hhead, ih]

theorem gapGreedySeq_zero : gapGreedySeq 0 = 1 := rfl
theorem gapGreedySeq_one : gapGreedySeq 1 = 2 := by decide
theorem gapGreedySeq_two : gapGreedySeq 2 = 6 := by decide
theorem gapGreedySeq_three : gapGreedySeq 3 = 15 := by decide
theorem gapGreedySeq_four : gapGreedySeq 4 = 31 := by decide
theorem gapGreedySeq_five : gapGreedySeq 5 = 57 := by decide

theorem gapGreedySeq_succ_eq (k : Nat) :
    gapGreedySeq (k + 1) =
      greedyNextFrom (initSeqList gapGreedySeq (k + 1)) (gapGreedySeq k + (k + 1) * (k + 1)) := by
  have h1 : gapGreedySeq (k + 1) =
    greedyNextFrom (gapGreedySteps k) ((gapGreedySteps k).headD 1 + (k + 1) * (k + 1)) := rfl
  have h2 : (gapGreedySteps k).headD 1 = gapGreedySeq k := rfl
  rw [h1, h2, gapGreedySteps_eq_initSeqList k]

theorem gapGreedySeq_step_gap (k : Nat) :
    gapGreedySeq k + (k + 1) * (k + 1) ≤ gapGreedySeq (k + 1) := by
  rw [gapGreedySeq_succ_eq k]
  exact greedyNextFrom_ge _ _

theorem gapGreedySeq_strictMono : StrictMonoSeq gapGreedySeq := by
  intro i j hij
  induction j with
  | zero => omega
  | succ k ih =>
    have hstep : gapGreedySeq k < gapGreedySeq (k + 1) := by
      have hg := gapGreedySeq_step_gap k
      have hsq : 1 ≤ (k + 1) * (k + 1) := Nat.mul_le_mul (Nat.succ_pos k) (Nat.succ_pos k)
      omega
    by_cases hik : i = k
    · subst hik; exact hstep
    · exact Nat.lt_trans (ih (by omega)) hstep

theorem gapGreedySeq_isFiniteSidon (n : Nat) : IsFiniteSidon gapGreedySeq n := by
  induction n with
  | zero => exact fun _ _ _ _ h => by omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0
      intro i₁ j₁ i₂ j₂ h1 h2 h3 h4 _
      exact Or.inl ⟨by omega, by omega⟩
    · rcases Nat.exists_eq_succ_of_ne_zero hk0 with ⟨r, rfl⟩
      have hmono : StrictMonoOn gapGreedySeq (r + 1) :=
        strictMonoSeq_strictMonoOn gapGreedySeq_strictMono (r + 1)
      have hgt : ∀ u, u < r + 1 → gapGreedySeq u < gapGreedySeq (r + 1) :=
        fun u hu => gapGreedySeq_strictMono u (r + 1) hu
      have hbool : isObstructedListBool (initSeqList gapGreedySeq (r + 1))
          (gapGreedySeq (r + 1)) = false := by
        rw [gapGreedySeq_succ_eq r]
        exact greedyNextFrom_unobstructed _ _
      have hno : ¬ IsObstructedByTriple gapGreedySeq (r + 1) (gapGreedySeq (r + 1)) := by
        intro hobs
        have htrue := (isObstructedListBool_iff gapGreedySeq (r + 1)
          (gapGreedySeq (r + 1)) hmono).mpr hobs
        rw [hbool] at htrue
        cases htrue
      have hext := (extend_gt_max_sidon_iff_not_obstructed hmono ih hgt).mpr hno
      refine isFiniteSidon_congr (fun i _ => ?_) hext
      unfold extendAt
      by_cases hir : i = r + 1 <;> simp [hir]

theorem gapGreedySeq_isSidonSeq : IsSidonSeq gapGreedySeq := by
  rintro a b c d ⟨i₁, rfl⟩ ⟨j₁, rfl⟩ ⟨i₂, rfl⟩ ⟨j₂, rfl⟩ hsum
  let N := max (max i₁ j₁) (max i₂ j₂) + 1
  rcases gapGreedySeq_isFiniteSidon N i₁ j₁ i₂ j₂
    (by omega) (by omega) (by omega) (by omega) hsum with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨congrArg gapGreedySeq h1, congrArg gapGreedySeq h2⟩
  · exact Or.inr ⟨congrArg gapGreedySeq h1, congrArg gapGreedySeq h2⟩

theorem gapGreedySeq_ge_one_add_sumSq (n : Nat) :
    1 + sumSq n ≤ gapGreedySeq n := by
  induction n with
  | zero => decide
  | succ k ih =>
    have hg := gapGreedySeq_step_gap k
    simp only [sumSq]
    omega

theorem gapGreedySeq_cubic_lower_bound (n : Nat) :
    6 + n * (n + 1) * (2 * n + 1) ≤ 6 * gapGreedySeq n := by
  have h1 := gapGreedySeq_ge_one_add_sumSq n
  have h2 := six_mul_sumSq n
  omega

def gapWindow (base len : Nat) : List Nat :=
  match len with
  | 0 => []
  | t + 1 => (base + t + 1) :: gapWindow base t

def allGapWindows (b : Nat → Nat) : Nat → List Nat
  | 0 => []
  | k + 1 => gapWindow (b k) ((k + 1) * (k + 1) - 1) ++ allGapWindows b k

theorem length_gapWindow (base len : Nat) : (gapWindow base len).length = len := by
  induction len with
  | zero => rfl
  | succ _ ih => simp [gapWindow, ih]

theorem mem_gapWindow_of_range (base len m : Nat) (h1 : base < m) (h2 : m ≤ base + len) :
    m ∈ gapWindow base len := by
  induction len with
  | zero => omega
  | succ t ih =>
    simp only [gapWindow, List.mem_cons]
    by_cases hmt : m = base + t + 1
    · exact Or.inl hmt
    · exact Or.inr (ih (by omega))

theorem length_allGapWindows_add_n (b : Nat → Nat) (n : Nat) :
    (allGapWindows b n).length + n = sumSq n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [allGapWindows, List.length_append, length_gapWindow, sumSq]
    have hpos : 1 ≤ (k + 1) * (k + 1) := by
      have h1 : 1 ≤ k + 1 := by omega
      exact Nat.mul_le_mul h1 h1
    omega

theorem mem_allGapWindows_of_step (b : Nat → Nat) (n r m : Nat)
    (hr : r < n) (h1 : b r < m) (h2 : m < b r + (r + 1) * (r + 1)) :
    m ∈ allGapWindows b n := by
  induction n with
  | zero => omega
  | succ k ih =>
    simp only [allGapWindows, List.mem_append]
    by_cases hrk : r = k
    · rw [hrk] at h1 h2
      exact Or.inl (mem_gapWindow_of_range (b k) ((k + 1) * (k + 1) - 1) m h1 (by omega))
    · exact Or.inr (ih (by omega))

theorem gapGreedySeq_le_sumSq_add_binom3 (n : Nat) :
    gapGreedySeq n ≤ 1 + sumSq n + binom3 (n + 1) := by
  let L := initSeqList gapGreedySeq n ++ allGapWindows gapGreedySeq n ++
    obstructedList gapGreedySeq n
  have hcov : ∀ m, 1 ≤ m → m ≤ gapGreedySeq n - 1 → m ∈ L := by
    intro m hm1 hle
    cases n with
    | zero =>
      rw [gapGreedySeq_zero] at hle
      omega
    | succ k =>
      have hm0 : gapGreedySeq 0 ≤ m := by rw [gapGreedySeq_zero]; exact hm1
      have hlt : m < gapGreedySeq (k + 1) := by
        have := gapGreedySeq_ge_one_add_sumSq (k + 1)
        omega
      rcases locate_bracket_below gapGreedySeq_strictMono (k + 1) (by omega) hm0 hlt with
        ⟨r, hr, har, hnext⟩
      by_cases heq : m = gapGreedySeq r
      · dsimp only [L]
        rw [List.mem_append, List.mem_append]
        exact Or.inl (Or.inl ((mem_initSeqList_iff _ _ _).mpr ⟨r, hr, heq.symm⟩))
      · have hgt : gapGreedySeq r < m := by omega
        have hupper : m < gapGreedySeq (r + 1) := by
          by_cases hrk : r + 1 < k + 1
          · exact hnext hrk
          · have hreq : r = k := by omega
            subst hreq
            exact hlt
        by_cases hgap : m < gapGreedySeq r + (r + 1) * (r + 1)
        · dsimp only [L]
          rw [List.mem_append, List.mem_append]
          exact Or.inl (Or.inr (mem_allGapWindows_of_step gapGreedySeq (k + 1) r m hr hgt hgap))
        · rw [gapGreedySeq_succ_eq r] at hupper
          have hbool := greedyNextFrom_minimal (initSeqList gapGreedySeq (r + 1))
            (gapGreedySeq r + (r + 1) * (r + 1)) m (by omega) hupper
          have hmono := strictMonoSeq_strictMonoOn gapGreedySeq_strictMono (r + 1)
          have hobs_r := (isObstructedListBool_iff gapGreedySeq (r + 1) m hmono).mp hbool
          have hobs_n := isObstructedByTriple_mono (by omega : r + 1 ≤ k + 1) hobs_r
          dsimp only [L]
          rw [List.mem_append]
          exact Or.inr (mem_obstructedList_of_isObstructedByTriple hobs_n)
  have hlen := list_cover_pos_interval_le_length (gapGreedySeq n - 1) L hcov
  dsimp only [L] at hlen
  rw [List.length_append, List.length_append, length_initSeqList, length_obstructedList] at hlen
  have hgw := length_allGapWindows_add_n gapGreedySeq n
  have hpos := gapGreedySeq_ge_one_add_sumSq n
  omega

theorem gapGreedySeq_cubic_upper_bound (n : Nat) :
    2 * gapGreedySeq n ≤ 2 + n * n * (n + 1) := by
  have h1 := gapGreedySeq_le_sumSq_add_binom3 n
  have h2 := six_mul_sumSq n
  have h3 := six_mul_binom3 (n + 1)
  have hs1 : n + 1 - 1 = n := by omega
  have hs2 : n + 1 - 2 = n - 1 := by omega
  rw [hs1, hs2] at h3
  have hpoly : n * (n + 1) * (2 * n + 1) + (n + 1) * n * (n - 1) = 3 * (n * n * (n + 1)) := by
    cases n with
    | zero => rfl
    | succ k =>
      have tk : k + 1 - 1 = k := by omega
      rw [tk]
      change (k + 1) * (k + 2) * (2 * k + 3) + (k + 2) * (k + 1) * k =
        3 * ((k + 1) * (k + 1) * (k + 2))
      have hcomm : (k + 2) * (k + 1) = (k + 1) * (k + 2) := Nat.mul_comm _ _
      rw [hcomm, ← Nat.mul_add]
      have hsum : (2 * k + 3) + k = 3 * (k + 1) := by omega
      rw [hsum]
      calc ((k + 1) * (k + 2)) * (3 * (k + 1))
        _ = 3 * (((k + 1) * (k + 2)) * (k + 1)) := by
          rw [← Nat.mul_assoc, Nat.mul_comm ((k + 1) * (k + 2)) 3, Nat.mul_assoc]
        _ = 3 * ((k + 1) * (k + 1) * (k + 2)) := by
          rw [Nat.mul_assoc (k + 1) (k + 2) (k + 1), Nat.mul_comm (k + 2) (k + 1),
              ← Nat.mul_assoc (k + 1) (k + 1) (k + 2)]
  omega

/-! ### Exact `O(D^{2/3})` Difference-Count Upper Bound (`<= 4*K^2 + K` at `D = K^3`) -/

theorem quadGap_diff_lower_mul {b : Nat → Nat}
    (hgap : ∀ k, b k + (k + 1) * (k + 1) ≤ b (k + 1))
    {i j : Nat} (hij : i ≤ j) :
    b i + (j - i) * ((i + 1) * (i + 1)) ≤ b j := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst this
    rw [Nat.sub_self, Nat.zero_mul, Nat.add_zero]
    exact Nat.le_refl _
  | succ r ih =>
    by_cases hir : i = r + 1
    · subst hir
      rw [Nat.sub_self, Nat.zero_mul, Nat.add_zero]
      exact Nat.le_refl _
    · have ih' := ih (by omega)
      have hstep := hgap r
      have hmono_sq : (i + 1) * (i + 1) ≤ (r + 1) * (r + 1) :=
        Nat.mul_le_mul (by omega) (by omega)
      have hsub : r + 1 - i = (r - i) + 1 := by omega
      rw [hsub, Nat.add_mul, Nat.one_mul]
      omega

theorem pairDiffsForJ_length_le_bound (a : Nat → Nat) (j D bound : Nat) :
    (pairDiffsForJ a j D bound).length ≤ bound := by
  induction bound with
  | zero => exact Nat.le_refl 0
  | succ r ih =>
    simp only [pairDiffsForJ]
    by_cases hc : a j - a r ≤ D
    · simp only [hc, ite_true, List.length_cons]; omega
    · simp only [hc, ite_false]; omega

theorem pairDiffsForJ_eq_zero_of_gt {b : Nat → Nat} (j D bound : Nat)
    (hgt : ∀ i, i < bound → D < b j - b i) :
    (pairDiffsForJ b j D bound).length = 0 := by
  induction bound with
  | zero => rfl
  | succ r ih =>
    simp only [pairDiffsForJ]
    have hr : ¬ b j - b r ≤ D := by
      have := hgt r (Nat.lt_succ_self r)
      omega
    simp [hr, ih (fun i hi => hgt i (by omega))]

theorem pairDiffsForJ_tail_count {b : Nat → Nat} (j D bound lo : Nat)
    (hlo : lo ≤ bound) (hgt : ∀ i, i < lo → D < b j - b i) :
    (pairDiffsForJ b j D bound).length ≤ bound - lo := by
  induction bound with
  | zero =>
    have : lo = 0 := by omega
    subst this
    exact Nat.le_refl 0
  | succ r ih =>
    by_cases hrl : r + 1 = lo
    · subst hrl
      rw [Nat.sub_self, pairDiffsForJ_eq_zero_of_gt j D (r + 1) hgt]
      exact Nat.le_refl 0
    · simp only [pairDiffsForJ]
      have ihr := ih (by omega)
      by_cases hc : b j - b r ≤ D
      · simp only [hc, ite_true, List.length_cons]; omega
      · simp only [hc, ite_false]; omega

theorem quadGap_far_j_pair_cap {b : Nat → Nat}
    (hgap : ∀ k, b k + (k + 1) * (k + 1) ≤ b (k + 1))
    {K D j : Nat} (hK : 1 ≤ K) (hD : D ≤ K * K * K) (hj : 2 * K < j) :
    (pairDiffsForJ b j D j).length ≤ (4 * K * K * K) / (j * (j + 1)) := by
  generalize hq_def : (4 * K * K * K) / (j * (j + 1)) = q
  by_cases hqj : j ≤ q
  · exact Nat.le_trans (pairDiffsForJ_length_le_bound b j D j) hqj
  · have hq_lt_j : q < j := by omega
    have hsub_len : j - (j - q) = q := by omega
    refine Nat.le_trans (pairDiffsForJ_tail_count j D j (j - q) (by omega) ?_) (by omega)
    intro i hi
    have hq_lt_ji : q < j - i := by omega
    by_cases hmK : K < j - i
    · have hi_le : i ≤ j - (K + 1) := by omega
      have h1 := quadGap_diff_lower_mul hgap hi_le
      have h2 := quadGap_diff_lower_mul hgap (show j - (K + 1) ≤ j by omega)
      have hsub_j : j - (j - (K + 1)) = K + 1 := by omega
      rw [hsub_j] at h2
      have hbase_ge : K + 1 ≤ j - (K + 1) + 1 := by omega
      have hcube : (K + 1) * ((K + 1) * (K + 1)) ≤
          (K + 1) * ((j - (K + 1) + 1) * (j - (K + 1) + 1)) :=
        Nat.mul_le_mul_left (K + 1) (Nat.mul_le_mul hbase_ge hbase_ge)
      have hstrict : K * K * K < (K + 1) * ((K + 1) * (K + 1)) := by
        calc K * K * K = K * (K * K) := Nat.mul_assoc K K K
          _ < (K + 1) * ((K + 1) * (K + 1)) :=
            Nat.mul_lt_mul_of_lt_of_le (Nat.lt_succ_self K)
              (Nat.mul_le_mul (Nat.le_succ K) (Nat.le_succ K))
              (Nat.mul_pos (Nat.succ_pos K) (Nat.succ_pos K))
      have hbi_le_mid : b i ≤ b (j - (K + 1)) :=
        Nat.le_trans (Nat.le_add_right (b i) _) h1
      have hbj_gt : b i + K * K * K < b j := by omega
      omega
    · have hji_le_K : j - i ≤ K := by omega
      have h_two_i : j + 1 ≤ 2 * (i + 1) := by omega
      have h_four_sq : (j + 1) * (j + 1) ≤ 4 * ((i + 1) * (i + 1)) := by
        calc (j + 1) * (j + 1) ≤ (2 * (i + 1)) * (2 * (i + 1)) := Nat.mul_le_mul h_two_i h_two_i
          _ = 4 * ((i + 1) * (i + 1)) := by
            have e : (2 * (i + 1)) * (2 * (i + 1)) = (2 * 2) * ((i + 1) * (i + 1)) := by
              simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
            exact e
      have hjj1 : j * (j + 1) < (j + 1) * (j + 1) :=
        Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self j) (by omega)
      have hdiff := quadGap_diff_lower_mul hgap (show i ≤ j by omega)
      have hji_pos : 0 < j - i := by omega
      have hmul4 : (j - i) * (j * (j + 1)) < 4 * ((j - i) * ((i + 1) * (i + 1))) := by
        calc (j - i) * (j * (j + 1))
          _ < (j - i) * ((j + 1) * (j + 1)) :=
            Nat.mul_lt_mul_of_pos_left hjj1 hji_pos
          _ ≤ (j - i) * (4 * ((i + 1) * (i + 1))) :=
            Nat.mul_le_mul_left (j - i) h_four_sq
          _ = 4 * ((j - i) * ((i + 1) * (i + 1))) := by
            simp only [Nat.mul_assoc, Nat.mul_comm]
      have hq_succ : 4 * K * K * K < (q + 1) * (j * (j + 1)) := by
        have hpos : 0 < j * (j + 1) := Nat.mul_pos (by omega) (by omega)
        have hmod := Nat.div_add_mod (4 * K * K * K) (j * (j + 1))
        have hlt_mod := Nat.mod_lt (4 * K * K * K) hpos
        rw [hq_def] at hmod
        have hmul_comm : (j * (j + 1)) * q = q * (j * (j + 1)) := Nat.mul_comm _ _
        rw [hmul_comm] at hmod
        rw [Nat.add_mul, Nat.one_mul]
        omega
      have hmq : (q + 1) * (j * (j + 1)) ≤ (j - i) * (j * (j + 1)) :=
        Nat.mul_le_mul_right (j * (j + 1)) (by omega)
      have h4k_eq : 4 * (K * K * K) = 4 * K * K * K := by
        simp only [Nat.mul_assoc]
      have h4d_le : 4 * D ≤ 4 * K * K * K := by
        rw [← h4k_eq]
        exact Nat.mul_le_mul_left 4 hD
      have hsub_ge : (j - i) * ((i + 1) * (i + 1)) ≤ b j - b i := by omega
      have h4sub : 4 * ((j - i) * ((i + 1) * (i + 1))) ≤ 4 * (b j - b i) :=
        Nat.mul_le_mul_left 4 hsub_ge
      omega

def teleFloorSum (N A : Nat) : Nat → Nat
  | 0 => 0
  | j + 1 =>
    teleFloorSum N A j + (if A < j + 1 then N / ((j + 1) * (j + 2)) else 0)

theorem teleFloorSum_zero_below (N A J : Nat) (hle : J ≤ A) :
    teleFloorSum N A J = 0 := by
  induction J with
  | zero => rfl
  | succ r ih =>
    simp only [teleFloorSum]
    have hnot : ¬ A < r + 1 := by omega
    simp [hnot, ih (by omega)]

theorem teleFloorSum_scaled_bound (N A J : Nat) (hA : A ≤ J) :
    A * (J + 1) * teleFloorSum N A J ≤ N * (J - A) := by
  induction J with
  | zero =>
    have hA0 : A = 0 := by omega
    subst hA0
    simp
  | succ r ih =>
    by_cases heq : r + 1 = A
    · subst heq
      rw [teleFloorSum_zero_below N (r + 1) (r + 1) (Nat.le_refl _)]
      simp
    · have hrA : A ≤ r := by omega
      have ihr := ih hrA
      have hgt : A < r + 1 := by omega
      simp only [teleFloorSum, hgt, ite_true]
      generalize hq_def : N / ((r + 1) * (r + 2)) = q
      have hq : q * ((r + 1) * (r + 2)) ≤ N := by
        rw [← hq_def]
        exact Nat.div_mul_le_self N ((r + 1) * (r + 2))
      have h1 : (r + 2) * (A * (r + 1) * teleFloorSum N A r) ≤ (r + 2) * (N * (r - A)) :=
        Nat.mul_le_mul_left (r + 2) ihr
      have h2 : A * (q * ((r + 1) * (r + 2))) ≤ A * N :=
        Nat.mul_le_mul_left A hq
      have hlhs : (r + 1) * (A * (r + 2) * (teleFloorSum N A r + q)) =
          (r + 2) * (A * (r + 1) * teleFloorSum N A r) + A * (q * ((r + 1) * (r + 2))) := by
        rw [Nat.mul_add (A * (r + 2)), Nat.mul_add (r + 1)]
        have p1 : (r + 1) * (A * (r + 2) * teleFloorSum N A r) =
            (r + 2) * (A * (r + 1) * teleFloorSum N A r) := by
          rw [Nat.mul_assoc A (r + 2), Nat.mul_assoc A (r + 1),
              Nat.mul_left_comm (r + 1) A, Nat.mul_left_comm (r + 2) A,
              Nat.mul_left_comm (r + 1) (r + 2)]
        have p2 : (r + 1) * (A * (r + 2) * q) = A * (q * ((r + 1) * (r + 2))) := by
          simp only [Nat.mul_left_comm, Nat.mul_comm]
        rw [p1, p2]
      have hrhs : (r + 2) * (N * (r - A)) + A * N ≤ (r + 1) * (N * (r + 1 - A)) := by
        have halg : (r + 2) * (r - A) + A ≤ (r + 1) * (r + 1 - A) := by
          have hd : r + 1 - A = (r - A) + 1 := by omega
          rw [hd, Nat.mul_add (r + 1), Nat.mul_one, Nat.add_mul r 1 (r - A), Nat.one_mul,
              Nat.add_mul r 2 (r - A)]
          have _hle_ra : r - A ≤ r := Nat.sub_le r A
          omega
        have hmulN := Nat.mul_le_mul_left N halg
        have e1 : N * ((r + 2) * (r - A) + A) = (r + 2) * (N * (r - A)) + A * N := by
          rw [Nat.mul_add]
          have e1a : N * ((r + 2) * (r - A)) = (r + 2) * (N * (r - A)) := by
            simp only [Nat.mul_left_comm]
          rw [e1a, Nat.mul_comm N A]
        have e2 : N * ((r + 1) * (r + 1 - A)) = (r + 1) * (N * (r + 1 - A)) := by
          simp only [Nat.mul_left_comm]
        rw [← e1, ← e2]
        exact hmulN
      have hcomb : (r + 1) * (A * (r + 2) * (teleFloorSum N A r + q)) ≤
          (r + 1) * (N * (r + 1 - A)) := by
        rw [hlhs]
        exact Nat.le_trans (Nat.add_le_add h1 h2) hrhs
      exact Nat.le_of_mul_le_mul_left hcomb (by omega : 0 < r + 1)

theorem teleFloorSum_le_div (N A J : Nat) (hA : 1 ≤ A) :
    teleFloorSum N A J ≤ N / A := by
  by_cases hJA : J ≤ A
  · rw [teleFloorSum_zero_below N A J hJA]
    exact Nat.zero_le _
  · have hsc := teleFloorSum_scaled_bound N A J (by omega)
    have hub : N * (J - A) ≤ N * (J + 1) := Nat.mul_le_mul_left N (by omega)
    have hcomb : A * (J + 1) * teleFloorSum N A J ≤ N * (J + 1) := Nat.le_trans hsc hub
    have hrewrite : (J + 1) * (A * teleFloorSum N A J) ≤ (J + 1) * N := by
      have e1 : (J + 1) * (A * teleFloorSum N A J) = A * (J + 1) * teleFloorSum N A J := by
        simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      have e2 : (J + 1) * N = N * (J + 1) := Nat.mul_comm _ _
      rw [e1, e2]
      exact hcomb
    have hA_le : A * teleFloorSum N A J ≤ N :=
      Nat.le_of_mul_le_mul_left hrewrite (by omega : 0 < J + 1)
    rw [Nat.mul_comm] at hA_le
    exact (Nat.le_div_iff_mul_le hA).mpr hA_le

theorem pairCountUpTo_le_binom2 (b : Nat → Nat) (D M : Nat) :
    pairCountUpTo b M D ≤ binom2 M := by
  induction M with
  | zero => exact Nat.le_refl 0
  | succ t iht =>
    unfold pairCountUpTo at *
    simp only [pairDiffListUpTo, List.length_append, binom2_succ]
    have hb_t := pairDiffsForJ_length_le_bound b t D t
    omega

theorem quadGap_pairCount_le_binom_add_tele {b : Nat → Nat}
    (hgap : ∀ k, b k + (k + 1) * (k + 1) ≤ b (k + 1))
    {K D : Nat} (hK : 1 ≤ K) (hD : D ≤ K * K * K) (M : Nat) :
    pairCountUpTo b M D ≤ binom2 (2 * K + 1) + teleFloorSum (4 * K * K * K) (2 * K) (M - 1) := by
  induction M with
  | zero => exact Nat.zero_le _
  | succ m ihm =>
    cases m with
    | zero =>
      unfold pairCountUpTo pairDiffListUpTo pairDiffsForJ
      exact Nat.zero_le _
    | succ r =>
      by_cases hr : r + 1 ≤ 2 * K
      · have hsmall : pairCountUpTo b (r + 2) D ≤ binom2 (r + 2) :=
          pairCountUpTo_le_binom2 b D (r + 2)
        have hbm : binom2 (r + 2) ≤ binom2 (2 * K + 1) := by
          have e1 := two_mul_binom2 (r + 2)
          have e2 := two_mul_binom2 (2 * K + 1)
          have t1 : r + 2 - 1 = r + 1 := by omega
          have t2 : 2 * K + 1 - 1 = 2 * K := by omega
          rw [t1] at e1; rw [t2] at e2
          have hm := Nat.mul_le_mul (show r + 2 ≤ 2 * K + 1 by omega) hr
          omega
        exact Nat.le_trans (Nat.le_trans hsmall hbm) (Nat.le_add_right _ _)
      · have hgt : 2 * K < r + 1 := by omega
        have hcap := quadGap_far_j_pair_cap hgap hK hD hgt
        have hsub0 : r + 1 - 1 = r := by omega
        have hsub1 : r + 1 + 1 - 1 = r + 1 := by omega
        rw [hsub0] at ihm
        rw [hsub1]
        have htele : teleFloorSum (4 * K * K * K) (2 * K) (r + 1) =
            teleFloorSum (4 * K * K * K) (2 * K) r + (4 * K * K * K) / ((r + 1) * (r + 2)) := by
          simp [teleFloorSum, hgt]
        rw [htele]
        have hstep_eq : pairCountUpTo b (r + 1 + 1) D =
            (pairDiffsForJ b (r + 1) D (r + 1)).length + pairCountUpTo b (r + 1) D := by
          unfold pairCountUpTo
          simp only [pairDiffListUpTo, List.length_append]
        rw [hstep_eq]
        have hcap' : (pairDiffsForJ b (r + 1) D (r + 1)).length ≤
            (4 * K * K * K) / ((r + 1) * (r + 2)) := hcap
        omega

/-- Master Sublinear Difference-Set Theorem (Refuting Decoy A!):
    For EVERY `K >= 1`, EVERY `D <= K^3`, and EVERY prefix horizon `M : Nat`,
    `pairCountUpTo gapGreedySeq M D <= 4 * K^2 + K`!
    Thus `gapGreedySeq` is a strictly increasing Sidon sequence of exact `Theta(N^{1/3})`
    counting growth (`2 * b_n <= 2 + n^2(n+1)`) whose difference set `B - B` has at most
    `4 * K^2 + K` positive elements `<= K^3` (`(4*K^2 + K) / K^3 -> 0`, natural density ZERO!). -/
theorem gapGreedySeq_pairCount_sublinear_bound {K D : Nat} (hK : 1 ≤ K) (hD : D ≤ K * K * K)
    (M : Nat) :
    pairCountUpTo gapGreedySeq M D ≤ 4 * K * K + K := by
  have h1 := quadGap_pairCount_le_binom_add_tele gapGreedySeq_step_gap hK hD M
  have h2 := teleFloorSum_le_div (4 * K * K * K) (2 * K) (M - 1) (by omega)
  have hbm : binom2 (2 * K + 1) = 2 * (K * K) + K := by
    have e := two_mul_binom2 (2 * K + 1)
    rw [Nat.add_sub_cancel] at e
    have hmul : (2 * K + 1) * (2 * K) = 2 * (2 * (K * K) + K) := by
      rw [Nat.add_mul (2 * K) 1 (2 * K), Nat.one_mul]
      have e4 : (2 * K) * (2 * K) = 4 * (K * K) := by
        change (2 * K) * (2 * K) = (2 * 2) * (K * K)
        simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      rw [e4]
      omega
    omega
  have hdiv : (4 * K * K * K) / (2 * K) = 2 * (K * K) := by
    have hprod : 4 * K * K * K = (2 * K) * (2 * (K * K)) := by
      change (2 * 2) * K * K * K = (2 * K) * (2 * (K * K))
      simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    rw [hprod, Nat.mul_div_right (2 * (K * K)) (by omega : 0 < 2 * K)]
  rw [hbm] at h1
  rw [hdiv] at h2
  have hassoc : 4 * K * K = 4 * (K * K) := Nat.mul_assoc 4 K K
  rw [hassoc]
  omega

end Erdos340GreedySidonDiffCore
