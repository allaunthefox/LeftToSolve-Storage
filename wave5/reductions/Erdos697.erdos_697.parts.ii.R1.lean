import FormalConjectures.ErdosProblems.«697»
import Mathlib

open scoped Topology

namespace OMA.R_Erdos697_erdos_697_parts_ii_R1

/-- Step 1 (Erdos-Renyi 1965 finite-group non-empty subset-product hitting lower bound):
    For every modulus m >= 1 and tuple length k >= 1, the number of k-tuples in
    (Units (ZMod m))^k admitting a non-empty subset product equal to 1 is at least
    (1 - phi(m) / 2^k) * phi(m)^k. -/
def H1 : Prop :=
  ∀ m k : ℕ, 1 ≤ m → 1 ≤ k →
    (1 - (Nat.totient m : ℝ) / (2 : ℝ) ^ k) * ((Nat.totient m : ℝ) ^ k) ≤
      (Nat.card {g : Fin k → Units (ZMod m) //
        ∃ s : Finset (Fin k), s.Nonempty ∧ s.prod g = 1} : ℝ)

/-- Step 2 (Hall 1992 / Siegel-Walfisz and Turan-CRT periodic prime-factor transfer):
    For supercritical alpha > 1 / log 2 and every tolerance eps > 0, all sufficiently large
    moduli m admit a prime-divisor threshold k >= 1 and a squarefree prime-product period L > 0
    with phi(m) / 2^k <= eps and an L-periodic witness subset W of the Erdos 697 multiples set
    transferring any k-tuple hitting proportion eta on Units (ZMod m) to periodic proportion
    at least eta - eps on [0, L). -/
def H2 : Prop :=
  ∀ α : ℝ, 1 / Real.log (2 : ℝ) < α →
    ∀ ε : ℝ, 0 < ε →
      ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
        ∃ k L : ℕ, ∃ W : Set ℕ,
          1 ≤ k ∧ 0 < L ∧
          (Nat.totient m : ℝ) / (2 : ℝ) ^ k ≤ ε ∧
          W ⊆ {n : ℕ | ∃ d : ℕ, d ≡ 1 [MOD m] ∧
            (d : ℝ) ∈ Set.Ioo 1 (Real.exp ((m : ℝ) ^ α)) ∧ d ∣ n} ∧
          (∀ n : ℕ, n + L ∈ W ↔ n ∈ W) ∧
          ∀ η : ℝ,
            η * ((Nat.totient m : ℝ) ^ k) ≤
              (Nat.card {g : Fin k → Units (ZMod m) //
                ∃ s : Finset (Fin k), s.Nonempty ∧ s.prod g = 1} : ℝ) →
            (η - ε) * (L : ℝ) ≤ ((W ∩ Set.Iio L).ncard : ℝ)

/-- Step 3 (Periodic witness subset HasDensity squeeze, delta-free):
    Any set S of natural numbers with natural density d containing an L-periodic subset W
    (L > 0) of periodic density at least c satisfies c <= d <= 1. -/
def H3 : Prop :=
  ∀ (S W : Set ℕ) (L : ℕ) (c d : ℝ),
    0 < L →
    W ⊆ S →
    (∀ n : ℕ, n + L ∈ W ↔ n ∈ W) →
    c * (L : ℝ) ≤ ((W ∩ Set.Iio L).ncard : ℝ) →
    Set.HasDensity S d →
    c ≤ d ∧ d ≤ 1

theorem main : H1 → H2 → H3 → type_of% @Erdos697.erdos_697.parts.ii := by
  intro h1 h2 h3 α hα
  rw [tendsto_order]
  constructor
  · intro b hb
    have hε : 0 < (1 - b) / 3 := by linarith
    rcases h2 α hα ((1 - b) / 3) hε with ⟨M, hM⟩
    refine Filter.eventually_atTop.mpr ⟨max M 1, ?_⟩
    intro m hm
    change b < Erdos697.δ m α
    have hmM : M ≤ m := le_trans (le_max_left M 1) hm
    have hm1 : 1 ≤ m := le_trans (le_max_right M 1) hm
    rcases hM m hmM with ⟨k, L, W, hk1, hL, hratio, hWsub, hWper, htrans⟩
    have hcard := h1 m k hm1 hk1
    have hWcnt := htrans (1 - (Nat.totient m : ℝ) / (2 : ℝ) ^ k) hcard
    have hdens : Set.HasDensity
        {n : ℕ | ∃ d : ℕ, d ≡ 1 [MOD m] ∧
          (d : ℝ) ∈ Set.Ioo 1 (Real.exp ((m : ℝ) ^ α)) ∧ d ∣ n}
        (Erdos697.δ m α) :=
      (Erdos697.density_exists m α).choose_spec
    have hbounds := h3
      {n : ℕ | ∃ d : ℕ, d ≡ 1 [MOD m] ∧
        (d : ℝ) ∈ Set.Ioo 1 (Real.exp ((m : ℝ) ^ α)) ∧ d ∣ n}
      W L ((1 - (Nat.totient m : ℝ) / (2 : ℝ) ^ k) - (1 - b) / 3) (Erdos697.δ m α)
      hL hWsub hWper hWcnt hdens
    linarith [hbounds.1, hratio]
  · intro b hb
    have hε : (0 : ℝ) < 1 := zero_lt_one
    rcases h2 α hα 1 hε with ⟨M, hM⟩
    refine Filter.eventually_atTop.mpr ⟨max M 1, ?_⟩
    intro m hm
    change Erdos697.δ m α < b
    have hmM : M ≤ m := le_trans (le_max_left M 1) hm
    have hm1 : 1 ≤ m := le_trans (le_max_right M 1) hm
    rcases hM m hmM with ⟨k, L, W, hk1, hL, _, hWsub, hWper, htrans⟩
    have hcard := h1 m k hm1 hk1
    have hWcnt := htrans (1 - (Nat.totient m : ℝ) / (2 : ℝ) ^ k) hcard
    have hdens : Set.HasDensity
        {n : ℕ | ∃ d : ℕ, d ≡ 1 [MOD m] ∧
          (d : ℝ) ∈ Set.Ioo 1 (Real.exp ((m : ℝ) ^ α)) ∧ d ∣ n}
        (Erdos697.δ m α) :=
      (Erdos697.density_exists m α).choose_spec
    have hbounds := h3
      {n : ℕ | ∃ d : ℕ, d ≡ 1 [MOD m] ∧
        (d : ℝ) ∈ Set.Ioo 1 (Real.exp ((m : ℝ) ^ α)) ∧ d ∣ n}
      W L ((1 - (Nat.totient m : ℝ) / (2 : ℝ) ^ k) - 1) (Erdos697.δ m α)
      hL hWsub hWper hWcnt hdens
    linarith [hbounds.2, hb]

end OMA.R_Erdos697_erdos_697_parts_ii_R1
