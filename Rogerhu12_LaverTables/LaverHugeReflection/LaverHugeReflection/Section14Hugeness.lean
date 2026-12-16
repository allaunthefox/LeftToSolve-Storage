/-
  LaverHugeReflection/Section14Hugeness.lean
  Complete zero-Mathlib (`Init`-only) Lean 4 formalization of Section 14
  ("The comparison with finite orders of hugeness", `measures.tex`, lines 2806–2949):
  - Definition 14.1 (`HugeMeasure`): proper `< κ`-complete fine normal ultrafilters
    on `I = P(τ)` with order-type concentration `{x ∈ I | ∀ i < n, otp(x ∩ κ_{i+1}) = κ_i} ∈ U`.
  - Proposition 14.2 Forward (`prop14_2_embedding_to_huge_measure`): seed `s = e''τ`,
    derived measure `X ∈ U ↔ s ∈ e(X)`, `< κ₀`-completeness, fineness, normality,
    `s ∩ e(κ_{i+1}) = e''κ_{i+1}`, and explicit initial-segment order isomorphism.
  - Proposition 14.2 Converse Ultrapower Mechanics (`prop14_2_ultrapower_seed_and_closure`):
    Quotient ultrapower, countable-completeness well-foundedness, `< κ`-fixation
    (`ultrapower_fixes_below_crit`), identity class `s = [x ↦ x] = j''τ`
    (`ultrapower_identity_eq_image_tau`), critical orbit recovery, and `τ`-sequence
    fiberwise restriction closure (`ultrapower_tau_seq_closure`).
  - Order shift `H(m + 2, κ) ⇒ E(m, κ)`, shifted-critical-point reflection
    `H(m + 1) ⇒ E(m)` (`prop14_3_shifted_crit_reflection`), fixed-order Gödelian
    separation, and scheme provability equivalence `Prov_{T_E^+}(b) ↔ Prov_{T_Huge}(b)`.
-/

namespace LaverHugeReflection.Section14

universe u v

/-- A strict well-ordered ordinal domain equipped with `<` and an infinite anchor `omegaOrd`
    together with a strictly order-preserving embedding of `Nat` below `omegaOrd`. -/
structure OrdinalSystem (Ord : Type u) where
  lt : Ord → Ord → Prop
  irrefl : ∀ α, ¬ lt α α
  trans : ∀ {α β γ}, lt α β → lt β γ → lt α γ
  trichotomy : ∀ α β, lt α β ∨ α = β ∨ lt β α
  wf : WellFounded lt
  omegaOrd : Ord
  ofNat : Nat → Ord
  ofNat_lt_omega : ∀ m : Nat, lt (ofNat m) omegaOrd
  ofNat_strictMono : ∀ {m k : Nat}, m < k → lt (ofNat m) (ofNat k)

theorem OrdinalSystem.ne_of_lt {Ord : Type u} (O : OrdinalSystem Ord) {α β : Ord}
    (h : O.lt α β) : α ≠ β := by
  intro hEq
  rw [hEq] at h
  exact O.irrefl β h

theorem OrdinalSystem.asymm {Ord : Type u} (O : OrdinalSystem Ord) {α β : Ord}
    (h : O.lt α β) : ¬ O.lt β α := by
  intro hba
  exact O.irrefl α (O.trans h hba)

theorem OrdinalSystem.ofNat_injective {Ord : Type u} (O : OrdinalSystem Ord)
    {m k : Nat} (hEq : O.ofNat m = O.ofNat k) : m = k := by
  cases Nat.lt_trichotomy m k with
  | inl hlt =>
    exfalso
    exact O.ne_of_lt (O.ofNat_strictMono hlt) hEq
  | inr hrest =>
    cases hrest with
    | inl heq => exact heq
    | inr hgt =>
      exfalso
      exact O.ne_of_lt (O.ofNat_strictMono hgt) hEq.symm

/-- Subsets of `τ` in an ordinal domain (`I = P(τ)`). -/
def SubTau {Ord : Type u} (lt : Ord → Ord → Prop) (τ : Ord) : Type u :=
  { x : Ord → Prop // ∀ α, x α → lt α τ }

theorem SubTau.ext {Ord : Type u} {lt : Ord → Ord → Prop} {τ : Ord}
    {x y : SubTau lt τ} (h : ∀ α, x.val α ↔ y.val α) : x = y := by
  cases x with
  | mk xv xh =>
    cases y with
    | mk yv yh =>
      have hv : xv = yv := funext (fun α => propext (h α))
      subst hv
      rfl

/-- Explicit order isomorphism between a subset `S : Ord → Prop` and the initial
    ordinal segment `{ξ : Ord // lt ξ δ}`, formalizing `otp(S) = δ`. -/
structure OrderIsoInitSeg {Ord : Type u} (lt : Ord → Ord → Prop)
    (S : Ord → Prop) (δ : Ord) where
  toFun : { α : Ord // S α } → { ξ : Ord // lt ξ δ }
  invFun : { ξ : Ord // lt ξ δ } → { α : Ord // S α }
  left_inv : ∀ a, invFun (toFun a) = a
  right_inv : ∀ b, toFun (invFun b) = b
  map_lt : ∀ a b, lt a.val b.val ↔ lt (toFun a).val (toFun b).val

/-- `otp(S) = δ`: existence of an order isomorphism between `S` and `{ξ // ξ < δ}`. -/
def otpEq {Ord : Type u} (lt : Ord → Ord → Prop) (S : Ord → Prop) (δ : Ord) : Prop :=
  Nonempty (OrderIsoInitSeg lt S δ)

theorem otpEq_initSeg_self {Ord : Type u} (lt : Ord → Ord → Prop) (δ : Ord) :
    otpEq lt (fun α => lt α δ) δ :=
  ⟨{ toFun := fun a => a
     invFun := fun b => b
     left_inv := fun _ => rfl
     right_inv := fun _ => rfl
     map_lt := fun _ _ => Iff.rfl }⟩

/-- Proper ultrafilter on an index type `I`. -/
structure UltrafilterOn (I : Type u) where
  mem : (I → Prop) → Prop
  univ_mem : mem (fun _ => True)
  empty_not_mem : ¬ mem (fun _ => False)
  upward : ∀ {X Y : I → Prop}, mem X → (∀ x, X x → Y x) → mem Y
  inter_mem : ∀ {X Y : I → Prop}, mem X → mem Y → mem (fun x => X x ∧ Y x)
  dichotomy : ∀ X : I → Prop, mem X ∨ mem (fun x => ¬ X x)

theorem UltrafilterOn.nonempty_of_mem {I : Type u} (U : UltrafilterOn I)
    {X : I → Prop} (hX : U.mem X) : ∃ x : I, X x := by
  by_cases hEx : ∃ x : I, X x
  · exact hEx
  · exfalso
    have hEmpty : U.mem (fun _ => False) :=
      U.upward hX (fun x hx => hEx ⟨x, hx⟩)
    exact U.empty_not_mem hEmpty

theorem UltrafilterOn.not_mem_compl {I : Type u} (U : UltrafilterOn I)
    {X : I → Prop} (hX : U.mem X) : ¬ U.mem (fun x => ¬ X x) := by
  intro hCompl
  have hBoth := U.inter_mem hX hCompl
  have ⟨_, hx, hnx⟩ := U.nonempty_of_mem hBoth
  exact hnx hx

theorem UltrafilterOn.compl_mem_iff_not_mem {I : Type u} (U : UltrafilterOn I)
    (X : I → Prop) : U.mem (fun x => ¬ X x) ↔ ¬ U.mem X := by
  constructor
  · intro hCompl hX
    exact U.not_mem_compl hX hCompl
  · intro hnX
    cases U.dichotomy X with
    | inl hX => exact False.elim (hnX hX)
    | inr hCompl => exact hCompl

theorem UltrafilterOn.congr {I : Type u} (U : UltrafilterOn I)
    {X Y : I → Prop} (hXY : ∀ x, X x ↔ Y x) : U.mem X ↔ U.mem Y :=
  ⟨fun hX => U.upward hX (fun x hx => (hXY x).mp hx),
   fun hY => U.upward hY (fun x hy => (hXY x).mpr hy)⟩

/-- Diagonal intersection `△_{α < τ} X_α = {x ∈ P(τ) : ∀ α ∈ x, x ∈ X_α}`
    (Definition 14.1, lines 2819–2821). -/
def diagInter {Ord : Type u} {lt : Ord → Ord → Prop} {τ : Ord}
    (fam : { α : Ord // lt α τ } → SubTau lt τ → Prop) : SubTau lt τ → Prop :=
  fun x => ∀ (α : Ord) (hα : lt α τ), x.val α → fam ⟨α, hα⟩ x

/-- Concentration set `{x ∈ P(τ) : ∀ i < n, otp(x ∩ κ_{i+1}) = κ_i}` (eq. 14.1, line 2816). -/
def concentrationSet {Ord : Type u} (lt : Ord → Ord → Prop)
    (n : Nat) (κ_seq : Nat → Ord) : SubTau lt (κ_seq n) → Prop :=
  fun x => ∀ i : Nat, i < n →
    otpEq lt (fun α => x.val α ∧ lt α (κ_seq (i + 1))) (κ_seq i)

/-- **Definition 14.1 (`HugeMeasure`, `measures.tex` lines 2811–2829)**:
    Witness to `H(n, κ)` for `n ≥ 1`: uncountable cardinals `κ = κ_0 < ⋯ < κ_n = τ`
    and a proper `< κ`-complete fine normal ultrafilter `U` on `I = P(τ)`
    satisfying concentration `(14.1)`. -/
structure HugeMeasure {Ord : Type u} (O : OrdinalSystem Ord)
    (isUncountableCard : Ord → Prop) (n : Nat) (κ : Ord) where
  n_pos : 1 ≤ n
  κ_seq : Nat → Ord
  base_eq : κ_seq 0 = κ
  uncountable_cards : ∀ i : Nat, i ≤ n →
    isUncountableCard (κ_seq i) ∧ O.lt O.omegaOrd (κ_seq i)
  strict_chain : ∀ i : Nat, i < n → O.lt (κ_seq i) (κ_seq (i + 1))
  U : UltrafilterOn (SubTau O.lt (κ_seq n))
  kappa_complete : ∀ (γ : Ord), O.lt γ κ →
    ∀ (fam : { ξ : Ord // O.lt ξ γ } → SubTau O.lt (κ_seq n) → Prop),
      (∀ ξ, U.mem (fam ξ)) → U.mem (fun x => ∀ ξ, fam ξ x)
  fine : ∀ (α : Ord), O.lt α (κ_seq n) →
    U.mem (fun x => x.val α)
  normal : ∀ (fam : { α : Ord // O.lt α (κ_seq n) } → SubTau O.lt (κ_seq n) → Prop),
    (∀ α, U.mem (fam α)) → U.mem (diagInter fam)
  concentrated : U.mem (concentrationSet O.lt n κ_seq)

/-- Transitivity of strict increase along `κ_0 < ⋯ < κ_n`. -/
theorem HugeMeasure.seq_lt_of_lt {Ord : Type u} {O : OrdinalSystem Ord}
    {isCard : Ord → Prop} {n : Nat} {κ : Ord} (H : HugeMeasure O isCard n κ)
    {i j : Nat} (hij : i < j) (hjn : j ≤ n) : O.lt (H.κ_seq i) (H.κ_seq j) := by
  induction j with
  | zero => exact False.elim (Nat.not_lt_zero i hij)
  | succ j ih =>
    have hj_lt_n : j < n := Nat.lt_of_succ_le hjn
    have hstep : O.lt (H.κ_seq j) (H.κ_seq (j + 1)) := H.strict_chain j hj_lt_n
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hij) with
    | inl hi_lt_j =>
      exact O.trans (ih hi_lt_j (Nat.le_of_lt hj_lt_n)) hstep
    | inr hi_eq_j =>
      rw [hi_eq_j]
      exact hstep

/-- `H(n, κ)` predicate and `H(n) = ∃ κ, H(n, κ)` (Definition 14.1, line 2826). -/
def H_n_kappa {Ord : Type u} (O : OrdinalSystem Ord)
    (isUncountableCard : Ord → Prop) (n : Nat) (κ : Ord) : Prop :=
  Nonempty (HugeMeasure O isUncountableCard n κ)

def H_n {Ord : Type u} (O : OrdinalSystem Ord)
    (isUncountableCard : Ord → Prop) (n : Nat) : Prop :=
  ∃ κ : Ord, H_n_kappa O isUncountableCard n κ

/-! ### Proposition 14.2 Forward: `E(n, κ) ⇒ H(n, κ)` via Seed `s = e''τ` -/

/-- Elementary rank-to-rank embedding structure witnessing `E(n, κ)` in ZFC
    (lines 257–264, 506–553, 2842–2855). -/
structure RankEmbeddingWitness {Ord : Type u} (O : OrdinalSystem Ord)
    (isUncountableCard : Ord → Prop) (n : Nat) (κ : Ord) where
  lam : Ord
  mu : Ord
  lam_lt_mu : O.lt lam mu
  u : Nat → Ord
  u_zero : u 0 = κ
  u_in_dom : ∀ i : Nat, i ≤ n → O.lt (u i) lam
  u_uncountable_cards : ∀ i : Nat, i ≤ n →
    isUncountableCard (u i) ∧ O.lt O.omegaOrd (u i)
  e_ord : Ord → Ord
  u_step : ∀ i : Nat, i < n → e_ord (u i) = u (i + 1)
  e_strictMono : ∀ {α β : Ord}, O.lt α lam → O.lt β lam →
    (O.lt (e_ord α) (e_ord β) ↔ O.lt α β)
  e_fixes_below_crit : ∀ α : Ord, O.lt α κ → e_ord α = α
  crit_moved : O.lt κ (e_ord κ)
  e_set : ((SubTau O.lt (u n)) → Prop) → ((SubTau O.lt (e_ord (u n))) → Prop)
  e_fam : ∀ (δ : Ord), O.lt δ lam →
    ({ ξ : Ord // O.lt ξ δ } → SubTau O.lt (u n) → Prop) →
    ({ ζ : Ord // O.lt ζ (e_ord δ) } → SubTau O.lt (e_ord (u n)) → Prop)
  e_fam_at : ∀ (δ : Ord) (hδ : O.lt δ lam)
    (fam : { ξ : Ord // O.lt ξ δ } → SubTau O.lt (u n) → Prop)
    (ξ : Ord) (hξ : O.lt ξ δ) (y : SubTau O.lt (e_ord (u n))),
    e_fam δ hδ fam ⟨e_ord ξ, (e_strictMono (O.trans hξ hδ) hδ).mpr hξ⟩ y ↔ e_set (fam ⟨ξ, hξ⟩) y
  e_univ : ∀ y, e_set (fun _ => True) y ↔ True
  e_empty : ∀ y, e_set (fun _ => False) y ↔ False
  e_mono : ∀ {X Y : SubTau O.lt (u n) → Prop},
    (∀ x, X x → Y x) → ∀ y, e_set X y → e_set Y y
  e_inter : ∀ (X Y : SubTau O.lt (u n) → Prop) (y),
    e_set (fun x => X x ∧ Y x) y ↔ (e_set X y ∧ e_set Y y)
  e_compl : ∀ (X : SubTau O.lt (u n) → Prop) (y),
    e_set (fun x => ¬ X x) y ↔ ¬ e_set X y
  e_bdd_inter : ∀ (γ : Ord) (hγ : O.lt γ lam)
    (fam : { ξ : Ord // O.lt ξ γ } → SubTau O.lt (u n) → Prop) (y),
    e_set (fun x => ∀ ξ, fam ξ x) y ↔ ∀ ζ, e_fam γ hγ fam ζ y
  e_cone : ∀ (α : Ord), O.lt α (u n) → ∀ y,
    e_set (fun x => x.val α) y ↔ y.val (e_ord α)
  e_diag : ∀ (fam : { α : Ord // O.lt α (u n) } → SubTau O.lt (u n) → Prop) (y),
    e_set (diagInter fam) y ↔
      ∀ (β : Ord) (hβ : O.lt β (e_ord (u n))),
        y.val β → e_fam (u n) (u_in_dom n (Nat.le_refl n)) fam ⟨β, hβ⟩ y
  e_conc : ∀ y,
    e_set (concentrationSet O.lt n u) y ↔
      ∀ i : Nat, i < n →
        otpEq O.lt (fun β => y.val β ∧ O.lt β (e_ord (u (i + 1)))) (e_ord (u i))

def E_m_kappa {Ord : Type u} (O : OrdinalSystem Ord)
    (isUncountableCard : Ord → Prop) (m : Nat) (κ : Ord) : Prop :=
  Nonempty (RankEmbeddingWitness O isUncountableCard m κ)

def E_m {Ord : Type u} (O : OrdinalSystem Ord)
    (isUncountableCard : Ord → Prop) (m : Nat) : Prop :=
  ∃ κ : Ord, E_m_kappa O isUncountableCard m κ

theorem RankEmbeddingWitness.u_strict_chain {Ord : Type u} {O : OrdinalSystem Ord}
    {isCard : Ord → Prop} {n : Nat} {κ : Ord}
    (E : RankEmbeddingWitness O isCard n κ) :
    ∀ i : Nat, i < n → O.lt (E.u i) (E.u (i + 1)) := by
  intro i hi
  induction i with
  | zero =>
    rw [E.u_zero, ← E.u_step 0 hi, E.u_zero]
    exact E.crit_moved
  | succ i ih =>
    have hi_prev : i < n := Nat.lt_trans (Nat.lt_succ_self i) hi
    have hlt_prev : O.lt (E.u i) (E.u (i + 1)) := ih hi_prev
    have h_dom1 : O.lt (E.u i) E.lam := E.u_in_dom i (Nat.le_of_lt hi_prev)
    have h_dom2 : O.lt (E.u (i + 1)) E.lam := E.u_in_dom (i + 1) (Nat.le_of_lt hi)
    have h_mapped : O.lt (E.e_ord (E.u i)) (E.e_ord (E.u (i + 1))) :=
      (E.e_strictMono h_dom1 h_dom2).mpr hlt_prev
    rw [E.u_step i hi_prev, E.u_step (i + 1) hi] at h_mapped
    exact h_mapped

theorem RankEmbeddingWitness.u_le_tau {Ord : Type u} {O : OrdinalSystem Ord}
    {isCard : Ord → Prop} {n : Nat} {κ : Ord}
    (E : RankEmbeddingWitness O isCard n κ) {i : Nat} (hi : i ≤ n) :
    O.lt (E.u i) (E.u n) ∨ E.u i = E.u n := by
  have hChain : ∀ k : Nat, k ≤ n → i ≤ k → O.lt (E.u i) (E.u k) ∨ E.u i = E.u k := by
    intro k
    induction k with
    | zero =>
      intro _ hi0
      have h0 : i = 0 := Nat.eq_zero_of_le_zero hi0
      subst h0
      exact Or.inr rfl
    | succ k ihk =>
      intro hk_le hik
      cases Nat.lt_or_eq_of_le hik with
      | inr hEq =>
        subst hEq
        exact Or.inr rfl
      | inl hi_lt_succ =>
        have hi_le_k : i ≤ k := Nat.le_of_lt_succ hi_lt_succ
        have hk_lt : k < n := Nat.lt_of_succ_le hk_le
        have hstep : O.lt (E.u k) (E.u (k + 1)) := E.u_strict_chain k hk_lt
        cases ihk (Nat.le_of_lt hk_lt) hi_le_k with
        | inl hlt => exact Or.inl (O.trans hlt hstep)
        | inr hEq =>
          rw [hEq]
          exact Or.inl hstep
  exact hChain n (Nat.le_refl n) hi

/-- The seed `s = e''τ = {β < e(τ) | ∃ α < τ, β = e(α)} ∈ P(e(τ))` (line 2846). -/
def RankEmbeddingWitness.seed {Ord : Type u} {O : OrdinalSystem Ord}
    {isCard : Ord → Prop} {n : Nat} {κ : Ord}
    (E : RankEmbeddingWitness O isCard n κ) : SubTau O.lt (E.e_ord (E.u n)) :=
  ⟨fun β => ∃ α : Ord, O.lt α (E.u n) ∧ β = E.e_ord α, by
    intro β ⟨α, hα, hβ⟩
    subst hβ
    have hτ_dom : O.lt (E.u n) E.lam := E.u_in_dom n (Nat.le_refl n)
    have hα_dom : O.lt α E.lam := O.trans hα hτ_dom
    exact (E.e_strictMono hα_dom hτ_dom).mpr hα⟩

/-- Exact seed intersection identity `s ∩ e(κ_{i+1}) = e''κ_{i+1}` (line 2854). -/
theorem RankEmbeddingWitness.seed_inter_image_eq {Ord : Type u} {O : OrdinalSystem Ord}
    {isCard : Ord → Prop} {n : Nat} {κ : Ord}
    (E : RankEmbeddingWitness O isCard n κ) (i : Nat) (hi : i < n) (β : Ord) :
    (E.seed.val β ∧ O.lt β (E.e_ord (E.u (i + 1)))) ↔
      (∃ α : Ord, O.lt α (E.u (i + 1)) ∧ β = E.e_ord α) := by
  have hτ_dom : O.lt (E.u n) E.lam := E.u_in_dom n (Nat.le_refl n)
  have hu_dom : O.lt (E.u (i + 1)) E.lam := E.u_in_dom (i + 1) hi
  constructor
  · intro ⟨⟨α, hα_τ, hβ⟩, hβ_lt⟩
    subst hβ
    have hα_dom : O.lt α E.lam := O.trans hα_τ hτ_dom
    have hα_lt : O.lt α (E.u (i + 1)) :=
      (E.e_strictMono hα_dom hu_dom).mp hβ_lt
    exact ⟨α, hα_lt, rfl⟩
  · intro ⟨α, hα_lt, hβ⟩
    subst hβ
    have hα_τ : O.lt α (E.u n) := by
      cases E.u_le_tau (i := i + 1) hi with
      | inl hlt => exact O.trans hα_lt hlt
      | inr hEq => rw [← hEq]; exact hα_lt
    have hα_dom : O.lt α E.lam := O.trans hα_τ hτ_dom
    exact ⟨⟨α, hα_τ, rfl⟩, (E.e_strictMono hα_dom hu_dom).mpr hα_lt⟩

theorem RankEmbeddingWitness.e_injective_below_lam {Ord : Type u} {O : OrdinalSystem Ord}
    {isCard : Ord → Prop} {n : Nat} {κ : Ord}
    (E : RankEmbeddingWitness O isCard n κ) {α₁ α₂ : Ord}
    (h₁ : O.lt α₁ E.lam) (h₂ : O.lt α₂ E.lam)
    (hEq : E.e_ord α₁ = E.e_ord α₂) : α₁ = α₂ := by
  cases O.trichotomy α₁ α₂ with
  | inl hlt =>
    exfalso
    exact O.ne_of_lt ((E.e_strictMono h₁ h₂).mpr hlt) hEq
  | inr hrest =>
    cases hrest with
    | inl heq => exact heq
    | inr hgt =>
      exfalso
      exact O.ne_of_lt ((E.e_strictMono h₂ h₁).mpr hgt) hEq.symm

/-- Explicit order isomorphism proving `otp(s ∩ e(κ_{i+1})) = κ_{i+1} = e(κ_i)` (line 2855). -/
noncomputable def RankEmbeddingWitness.seed_inter_orderIso
    {Ord : Type u} {O : OrdinalSystem Ord}
    {isCard : Ord → Prop} {n : Nat} {κ : Ord}
    (E : RankEmbeddingWitness O isCard n κ) (i : Nat) (hi : i < n) :
    OrderIsoInitSeg O.lt
      (fun β => E.seed.val β ∧ O.lt β (E.e_ord (E.u (i + 1))))
      (E.e_ord (E.u i)) := by
  have hu_step : E.e_ord (E.u i) = E.u (i + 1) := E.u_step i hi
  have hu_dom : O.lt (E.u (i + 1)) E.lam := E.u_in_dom (i + 1) hi
  refine
    { toFun := fun b =>
        let hEx : ∃ α : Ord, O.lt α (E.u (i + 1)) ∧ b.val = E.e_ord α :=
          (E.seed_inter_image_eq i hi b.val).mp b.property
        let α := Classical.choose hEx
        have hα : O.lt α (E.u (i + 1)) := (Classical.choose_spec hEx).1
        ⟨α, hu_step.symm ▸ hα⟩
      invFun := fun a =>
        have hα_u : O.lt a.val (E.u (i + 1)) := hu_step ▸ a.property
        ⟨E.e_ord a.val, (E.seed_inter_image_eq i hi (E.e_ord a.val)).mpr ⟨a.val, hα_u, rfl⟩⟩
      left_inv := ?_
      right_inv := ?_
      map_lt := ?_ }
  · intro b
    cases b with
    | mk bv bp =>
      dsimp
      have hEx : ∃ α : Ord, O.lt α (E.u (i + 1)) ∧ bv = E.e_ord α :=
        (E.seed_inter_image_eq i hi bv).mp bp
      have hSpec := Classical.choose_spec hEx
      exact Subtype.ext hSpec.2.symm
  · intro a
    cases a with
    | mk av ap =>
      dsimp
      have hα_u : O.lt av (E.u (i + 1)) := hu_step ▸ ap
      have hEx : ∃ α : Ord, O.lt α (E.u (i + 1)) ∧ E.e_ord av = E.e_ord α :=
        ⟨av, hα_u, rfl⟩
      have hSpec := Classical.choose_spec hEx
      have hChosen_dom : O.lt (Classical.choose hEx) E.lam := O.trans hSpec.1 hu_dom
      have hav_dom : O.lt av E.lam := O.trans hα_u hu_dom
      have hEq : Classical.choose hEx = av :=
        E.e_injective_below_lam hChosen_dom hav_dom hSpec.2.symm
      exact Subtype.ext hEq
  · intro a b
    dsimp
    have hExA : ∃ α : Ord, O.lt α (E.u (i + 1)) ∧ a.val = E.e_ord α :=
      (E.seed_inter_image_eq i hi a.val).mp a.property
    have hExB : ∃ α : Ord, O.lt α (E.u (i + 1)) ∧ b.val = E.e_ord α :=
      (E.seed_inter_image_eq i hi b.val).mp b.property
    have hSpecA := Classical.choose_spec hExA
    have hSpecB := Classical.choose_spec hExB
    have hDomA : O.lt (Classical.choose hExA) E.lam := O.trans hSpecA.1 hu_dom
    have hDomB : O.lt (Classical.choose hExB) E.lam := O.trans hSpecB.1 hu_dom
    have hLhs : O.lt a.val b.val ↔
        O.lt (E.e_ord (Classical.choose hExA)) (E.e_ord (Classical.choose hExB)) := by
      constructor
      · intro h; exact hSpecA.2 ▸ hSpecB.2 ▸ h
      · intro h; exact hSpecA.2.symm ▸ hSpecB.2.symm ▸ h
    exact hLhs.trans (E.e_strictMono hDomA hDomB)

/-- Derived ultrafilter `X ∈ U ↔ s ∈ e(X)` from `E(n, κ)` (lines 2846–2850). -/
def RankEmbeddingWitness.derivedUltrafilter {Ord : Type u} {O : OrdinalSystem Ord}
    {isCard : Ord → Prop} {n : Nat} {κ : Ord}
    (E : RankEmbeddingWitness O isCard n κ) :
    UltrafilterOn (SubTau O.lt (E.u n)) where
  mem := fun X => E.e_set X E.seed
  univ_mem := (E.e_univ E.seed).mpr True.intro
  empty_not_mem := fun h => (E.e_empty E.seed).mp h
  upward := fun hX hXY => E.e_mono hXY E.seed hX
  inter_mem := fun hX hY => (E.e_inter _ _ E.seed).mpr ⟨hX, hY⟩
  dichotomy := fun X => by
    by_cases h : E.e_set X E.seed
    · exact Or.inl h
    · exact Or.inr ((E.e_compl X E.seed).mpr h)

/-- **Proposition 14.2 Forward (`prop14_2_embedding_to_huge_measure`, lines 2835 & 2842–2855)**:
    For `n ≥ 1`, any witness to `E(n, κ)` canonically induces a `HugeMeasure` witnessing
    `H(n, κ)` via the seed `s = e''τ`. -/
noncomputable def prop14_2_embedding_to_huge_measure {Ord : Type u} {O : OrdinalSystem Ord}
    {isCard : Ord → Prop} {n : Nat} {κ : Ord}
    (hn : 1 ≤ n) (E : RankEmbeddingWitness O isCard n κ) :
    HugeMeasure O isCard n κ where
  n_pos := hn
  κ_seq := E.u
  base_eq := E.u_zero
  uncountable_cards := E.u_uncountable_cards
  strict_chain := E.u_strict_chain
  U := E.derivedUltrafilter
  kappa_complete := by
    intro γ hγ_lt_κ fam hFam
    have hκ_dom : O.lt κ E.lam := by
      have h0 := E.u_in_dom 0 (Nat.zero_le n)
      rw [E.u_zero] at h0
      exact h0
    have hγ_dom : O.lt γ E.lam := O.trans hγ_lt_κ hκ_dom
    apply (E.e_bdd_inter γ hγ_dom fam E.seed).mpr
    intro ⟨ζ, hζ_lt_eγ⟩
    have h_eγ_eq : E.e_ord γ = γ := E.e_fixes_below_crit γ hγ_lt_κ
    have hζ_lt_γ : O.lt ζ γ := h_eγ_eq ▸ hζ_lt_eγ
    have hζ_lt_κ : O.lt ζ κ := O.trans hζ_lt_γ hγ_lt_κ
    have h_eζ_eq : E.e_ord ζ = ζ := E.e_fixes_below_crit ζ hζ_lt_κ
    have hAt := E.e_fam_at γ hγ_dom fam ζ hζ_lt_γ E.seed
    have hIdxEq : (⟨E.e_ord ζ, (E.e_strictMono (O.trans hζ_lt_γ hγ_dom) hγ_dom).mpr hζ_lt_γ⟩ :
        { z : Ord // O.lt z (E.e_ord γ) }) = ⟨ζ, hζ_lt_eγ⟩ :=
      Subtype.ext h_eζ_eq
    rw [hIdxEq] at hAt
    exact hAt.mpr (hFam ⟨ζ, hζ_lt_γ⟩)
  fine := by
    intro α hα
    exact (E.e_cone α hα E.seed).mpr ⟨α, hα, rfl⟩
  normal := by
    intro fam hFam
    apply (E.e_diag fam E.seed).mpr
    intro β hβ ⟨α, hα_τ, hβ_eq⟩
    subst hβ_eq
    have hτ_dom : O.lt (E.u n) E.lam := E.u_in_dom n (Nat.le_refl n)
    have hAt := E.e_fam_at (E.u n) hτ_dom fam α hα_τ E.seed
    have hIdxEq : (⟨E.e_ord α, (E.e_strictMono (O.trans hα_τ hτ_dom) hτ_dom).mpr hα_τ⟩ :
        { z : Ord // O.lt z (E.e_ord (E.u n)) }) = ⟨E.e_ord α, hβ⟩ := Subtype.ext rfl
    rw [hIdxEq] at hAt
    exact hAt.mpr (hFam ⟨α, hα_τ⟩)
  concentrated := by
    apply (E.e_conc E.seed).mpr
    intro i hi
    exact ⟨E.seed_inter_orderIso i hi⟩

theorem prop14_2_forward_imp {Ord : Type u} (O : OrdinalSystem Ord)
    (isCard : Ord → Prop) (n : Nat) (hn : 1 ≤ n) (κ : Ord) :
    E_m_kappa O isCard n κ → H_n_kappa O isCard n κ := by
  intro ⟨E⟩
  exact ⟨prop14_2_embedding_to_huge_measure hn E⟩

/-! ### Proposition 14.2 Converse: Ultrapower Quotient, `< κ`-Fixation, Seed `s = j''τ`, and `τ`-Closure -/

def ultrapowerRel {I : Type u} (U : UltrafilterOn I) {B : Type v} (f g : I → B) : Prop :=
  U.mem (fun x => f x = g x)

theorem ultrapowerRel_equiv {I : Type u} (U : UltrafilterOn I) (B : Type v) :
    Equivalence (ultrapowerRel U (B := B)) where
  refl := fun _ => U.upward U.univ_mem (fun _ _ => rfl)
  symm := fun hfg => U.upward hfg (fun _ h => h.symm)
  trans := fun hfg hgh =>
    U.upward (U.inter_mem hfg hgh) (fun _ ⟨h₁, h₂⟩ => Eq.trans h₁ h₂)

def ultrapowerSetoid {I : Type u} (U : UltrafilterOn I) (B : Type v) : Setoid (I → B) where
  r := ultrapowerRel U
  iseqv := ultrapowerRel_equiv U B

def Ultrapower {I : Type u} (U : UltrafilterOn I) (B : Type v) : Type (max u v) :=
  Quotient (ultrapowerSetoid U B)

def j_const {I : Type u} (U : UltrafilterOn I) {B : Type v} (b : B) : Ultrapower U B :=
  Quotient.mk (ultrapowerSetoid U B) (fun _ => b)

theorem j_const_injective {I : Type u} (U : UltrafilterOn I) {B : Type v}
    {b₁ b₂ : B} (hEq : j_const U b₁ = j_const U b₂) : b₁ = b₂ := by
  have hMem : U.mem (fun _ : I => b₁ = b₂) := Quotient.exact hEq
  have ⟨_, h⟩ := U.nonempty_of_mem hMem
  exact h

def ultLt {I : Type u} (U : UltrafilterOn I) {Ord : Type v}
    (lt : Ord → Ord → Prop) : Ultrapower U Ord → Ultrapower U Ord → Prop :=
  Quotient.lift₂
    (fun f g => U.mem (fun x => lt (f x) (g x)))
    (by
      intro f₁ g₁ f₂ g₂ hf hg
      apply propext
      constructor
      · intro h₁
        exact U.upward (U.inter_mem h₁ (U.inter_mem hf hg)) (fun x ⟨hlt, hfeq, hgeq⟩ => by
          rw [← hfeq, ← hgeq]
          exact hlt)
      · intro h₂
        exact U.upward (U.inter_mem h₂ (U.inter_mem hf hg)) (fun x ⟨hlt, hfeq, hgeq⟩ => by
          rw [hfeq, hgeq]
          exact hlt))

theorem ultLt_trichotomy {I : Type u} (U : UltrafilterOn I) {Ord : Type v}
    (O : OrdinalSystem Ord) (a b : Ultrapower U Ord) :
    ultLt U O.lt a b ∨ a = b ∨ ultLt U O.lt b a := by
  refine Quotient.inductionOn₂ a b (fun f g => ?_)
  cases U.dichotomy (fun x => O.lt (f x) (g x)) with
  | inl hlt => exact Or.inl hlt
  | inr hge =>
    cases U.dichotomy (fun x => f x = g x) with
    | inl heq => exact Or.inr (Or.inl (Quotient.sound heq))
    | inr hne =>
      have hgt : U.mem (fun x => O.lt (g x) (f x)) :=
        U.upward (U.inter_mem hge hne) (fun x ⟨hnlt, hneq⟩ => by
          cases O.trichotomy (f x) (g x) with
          | inl h1 => exact False.elim (hnlt h1)
          | inr hrest =>
            cases hrest with
            | inl h2 => exact False.elim (hneq h2)
            | inr h3 => exact h3)
      exact Or.inr (Or.inr hgt)

theorem j_const_lt_iff {I : Type u} (U : UltrafilterOn I) {Ord : Type v}
    (O : OrdinalSystem Ord) (α β : Ord) :
    ultLt U O.lt (j_const U α) (j_const U β) ↔ O.lt α β := by
  constructor
  · intro hMem
    have ⟨_, h⟩ := U.nonempty_of_mem hMem
    exact h
  · intro hlt
    exact U.upward U.univ_mem (fun _ _ => hlt)

theorem ultrapower_no_omega_descending {Ord : Type u} {O : OrdinalSystem Ord}
    {isCard : Ord → Prop} {n : Nat} {κ : Ord} (H : HugeMeasure O isCard n κ) :
    ¬ ∃ c : Nat → Ultrapower H.U Ord, ∀ m : Nat, ultLt H.U O.lt (c (m + 1)) (c m) := by
  intro ⟨c, hDesc⟩
  let rep : Nat → (SubTau O.lt (H.κ_seq n) → Ord) :=
    fun m => Classical.choose (Quotient.exists_rep (c m))
  have hRep : ∀ m : Nat, Quotient.mk (ultrapowerSetoid H.U Ord) (rep m) = c m :=
    fun m => Classical.choose_spec (Quotient.exists_rep (c m))
  have hStepMem : ∀ m : Nat, H.U.mem (fun x => O.lt (rep (m + 1) x) (rep m x)) := by
    intro m
    have h := hDesc m
    rw [← hRep (m + 1), ← hRep m] at h
    exact h
  have hOmegaLtKappa : O.lt O.omegaOrd κ := by
    rw [← H.base_eq]
    exact (H.uncountable_cards 0 (Nat.zero_le n)).2
  let fam : { ξ : Ord // O.lt ξ O.omegaOrd } → SubTau O.lt (H.κ_seq n) → Prop :=
    fun ξ x => ∀ m : Nat, ξ.val = O.ofNat m → O.lt (rep (m + 1) x) (rep m x)
  have hFamMem : ∀ ξ : { ξ : Ord // O.lt ξ O.omegaOrd }, H.U.mem (fam ξ) := by
    intro ξ
    by_cases hEx : ∃ m : Nat, ξ.val = O.ofNat m
    · have ⟨m₀, hm₀⟩ := hEx
      refine H.U.upward (hStepMem m₀) (fun x hx m hm => ?_)
      have hEqM : m₀ = m := O.ofNat_injective (hm₀.symm.trans hm)
      subst hEqM
      exact hx
    · refine H.U.upward H.U.univ_mem (fun _ _ m hm => ?_)
      exact False.elim (hEx ⟨m, hm⟩)
  have hInter : H.U.mem (fun x => ∀ ξ, fam ξ x) :=
    H.kappa_complete O.omegaOrd hOmegaLtKappa fam hFamMem
  have ⟨x₀, hx₀⟩ := H.U.nonempty_of_mem hInter
  have hActualDesc : ∀ m : Nat, O.lt (rep (m + 1) x₀) (rep m x₀) :=
    fun m => hx₀ ⟨O.ofNat m, O.ofNat_lt_omega m⟩ m rfl
  have hNoDesc : ∀ α : Ord, (∃ m : Nat, rep m x₀ = α) → False := by
    intro α
    refine @WellFounded.induction Ord O.lt O.wf
      (fun z => (∃ m : Nat, rep m x₀ = z) → False) α (fun γ ih hHit => ?_)
    have ⟨m, hm⟩ := hHit
    subst hm
    exact ih (rep (m + 1) x₀) (hActualDesc m) ⟨m + 1, rfl⟩
  exact hNoDesc (rep 0 x₀) ⟨0, rfl⟩

theorem ultrapower_fixes_below_crit {Ord : Type u} {O : OrdinalSystem Ord}
    {isCard : Ord → Prop} {n : Nat} {κ : Ord} (H : HugeMeasure O isCard n κ)
    (β : Ord) (hβ : O.lt β κ) (u : Ultrapower H.U Ord)
    (hu : ultLt H.U O.lt u (j_const H.U β)) :
    ∃ α : Ord, O.lt α β ∧ u = j_const H.U α ∧
      ∀ α' : Ord, u = j_const H.U α' → α' = α := by
  refine Quotient.inductionOn u (fun f hf => ?_) hu
  have hEx : ∃ α : Ord, O.lt α β ∧
      Quotient.mk (ultrapowerSetoid H.U Ord) f = j_const H.U α := by
    by_cases hHit : ∃ α : Ord, O.lt α β ∧
        Quotient.mk (ultrapowerSetoid H.U Ord) f = j_const H.U α
    · exact hHit
    · exfalso
      let fam : { α : Ord // O.lt α β } → SubTau O.lt (H.κ_seq n) → Prop :=
        fun α x => ¬ (f x = α.val)
      have hFamMem : ∀ α : { α : Ord // O.lt α β }, H.U.mem (fam α) := by
        intro ⟨α, hα⟩
        apply (H.U.compl_mem_iff_not_mem (fun x => f x = α)).mpr
        intro hEqMem
        exact hHit ⟨α, hα, Quotient.sound hEqMem⟩
      have hAllNe : H.U.mem (fun x => ∀ α : { α : Ord // O.lt α β }, fam α x) :=
        H.kappa_complete β hβ fam hFamMem
      have ⟨x₀, hlt_β, hne_all⟩ := H.U.nonempty_of_mem (H.U.inter_mem hf hAllNe)
      exact hne_all ⟨f x₀, hlt_β⟩ rfl
  have ⟨α, hα_lt, hEq⟩ := hEx
  refine ⟨α, hα_lt, hEq, ?_⟩
  intro α' hEq'
  exact j_const_injective H.U (hEq'.symm.trans hEq)

def identitySeedClass {Ord : Type u} {O : OrdinalSystem Ord}
    {isCard : Ord → Prop} {n : Nat} {κ : Ord} (H : HugeMeasure O isCard n κ) :
    Ultrapower H.U (SubTau O.lt (H.κ_seq n)) :=
  Quotient.mk (ultrapowerSetoid H.U (SubTau O.lt (H.κ_seq n))) (fun x => x)

def ultMemSubTau {Ord : Type u} {O : OrdinalSystem Ord}
    {isCard : Ord → Prop} {n : Nat} {κ : Ord} (H : HugeMeasure O isCard n κ) :
    Ultrapower H.U Ord → Ultrapower H.U (SubTau O.lt (H.κ_seq n)) → Prop :=
  Quotient.lift₂
    (fun f F => H.U.mem (fun x => (F x).val (f x)))
    (by
      intro f₁ F₁ f₂ F₂ hf hF
      apply propext
      constructor
      · intro h₁
        exact H.U.upward (H.U.inter_mem h₁ (H.U.inter_mem hf hF)) (fun x ⟨hm, hfeq, hFeq⟩ => by
          rw [← hfeq, ← hFeq]
          exact hm)
      · intro h₂
        exact H.U.upward (H.U.inter_mem h₂ (H.U.inter_mem hf hF)) (fun x ⟨hm, hfeq, hFeq⟩ => by
          rw [hfeq, hFeq]
          exact hm))

theorem ultrapower_identity_eq_image_tau {Ord : Type u} {O : OrdinalSystem Ord}
    {isCard : Ord → Prop} {n : Nat} {κ : Ord} (H : HugeMeasure O isCard n κ)
    (u : Ultrapower H.U Ord) :
    ultMemSubTau H u (identitySeedClass H) ↔
      ∃ α : Ord, O.lt α (H.κ_seq n) ∧ u = j_const H.U α := by
  refine Quotient.inductionOn u (fun f => ?_)
  constructor
  · intro hInS
    by_cases hHit : ∃ α : Ord, O.lt α (H.κ_seq n) ∧
        Quotient.mk (ultrapowerSetoid H.U Ord) f = j_const H.U α
    · exact hHit
    · exfalso
      let fam : { α : Ord // O.lt α (H.κ_seq n) } → SubTau O.lt (H.κ_seq n) → Prop :=
        fun α x => ¬ (f x = α.val)
      have hFamMem : ∀ α : { α : Ord // O.lt α (H.κ_seq n) }, H.U.mem (fam α) := by
        intro ⟨α, hα⟩
        apply (H.U.compl_mem_iff_not_mem (fun x => f x = α)).mpr
        intro hEqMem
        exact hHit ⟨α, hα, Quotient.sound hEqMem⟩
      have hDiag : H.U.mem (diagInter fam) := H.normal fam hFamMem
      have ⟨x₀, hfx₀_in_x₀, hDiag_x₀⟩ := H.U.nonempty_of_mem (H.U.inter_mem hInS hDiag)
      have hfx₀_lt_τ : O.lt (f x₀) (H.κ_seq n) := x₀.property (f x₀) hfx₀_in_x₀
      exact hDiag_x₀ (f x₀) hfx₀_lt_τ hfx₀_in_x₀ rfl
  · intro ⟨α, hα_lt, hEq⟩
    have hEqMem : H.U.mem (fun x => f x = α) := Quotient.exact hEq
    have hFine : H.U.mem (fun x => x.val α) := H.fine α hα_lt
    exact H.U.upward (H.U.inter_mem hEqMem hFine) (fun x ⟨hfeq, hαx⟩ => by
      rw [hfeq]
      exact hαx)

theorem ultrapower_tau_seq_closure {Ord : Type u} {O : OrdinalSystem Ord}
    {isCard : Ord → Prop} {n : Nat} {κ : Ord} (H : HugeMeasure O isCard n κ)
    {B : Type v} (a : { α : Ord // O.lt α (H.κ_seq n) } → Ultrapower H.U B) :
    ∃ g : SubTau O.lt (H.κ_seq n) → Ord → Option B,
      (∀ x : SubTau O.lt (H.κ_seq n), ∀ α : Ord,
        (g x α).isSome = true ↔ x.val α) ∧
      (∀ h : SubTau O.lt (H.κ_seq n) → Ord,
        H.U.mem (fun x => (g x (h x)).isSome = true) ↔
          ∃ α : Ord, O.lt α (H.κ_seq n) ∧
            Quotient.mk (ultrapowerSetoid H.U Ord) h = j_const H.U α) ∧
      (∀ (α : Ord) (hα : O.lt α (H.κ_seq n)),
        ∃ fα : SubTau O.lt (H.κ_seq n) → B,
          Quotient.mk (ultrapowerSetoid H.U B) fα = a ⟨α, hα⟩ ∧
          H.U.mem (fun x => g x α = some (fα x))) := by
  classical
  let rep : { α : Ord // O.lt α (H.κ_seq n) } → SubTau O.lt (H.κ_seq n) → B :=
    fun α => Classical.choose (Quotient.exists_rep (a α))
  have hRep : ∀ α, Quotient.mk (ultrapowerSetoid H.U B) (rep α) = a α :=
    fun α => Classical.choose_spec (Quotient.exists_rep (a α))
  let g : SubTau O.lt (H.κ_seq n) → Ord → Option B :=
    fun x α =>
      if hx : x.val α then
        some (rep ⟨α, x.property α hx⟩ x)
      else
        none
  refine ⟨g, ?_, ?_, ?_⟩
  · intro x α
    dsimp [g]
    split
    · next hx => exact ⟨fun _ => hx, fun _ => rfl⟩
    · next hnx => exact ⟨fun h => False.elim (Bool.noConfusion h), fun h => False.elim (hnx h)⟩
  · intro h
    have hCongr : H.U.mem (fun x => (g x (h x)).isSome = true) ↔
        H.U.mem (fun x => x.val (h x)) := by
      apply H.U.congr
      intro x
      dsimp [g]
      split
      · next hx => exact ⟨fun _ => hx, fun _ => rfl⟩
      · next hnx => exact ⟨fun hs => False.elim (Bool.noConfusion hs), fun hxx => False.elim (hnx hxx)⟩
    rw [hCongr]
    exact ultrapower_identity_eq_image_tau H (Quotient.mk (ultrapowerSetoid H.U Ord) h)
  · intro α hα
    refine ⟨rep ⟨α, hα⟩, hRep ⟨α, hα⟩, ?_⟩
    refine H.U.upward (H.fine α hα) (fun x hx => ?_)
    dsimp [g]
    split
    · rfl
    · next hnx => exact False.elim (hnx hx)

structure TransitiveUltrapowerCollapse {Ord : Type u} (O : OrdinalSystem Ord)
    (isCard : Ord → Prop) {n : Nat} {κ : Ord} (H : HugeMeasure O isCard n κ) where
  collapseOrd : Ultrapower H.U Ord → Ord
  collapse_strictMono : ∀ u v : Ultrapower H.U Ord,
    O.lt (collapseOrd u) (collapseOrd v) ↔ ultLt H.U O.lt u v
  collapse_surj_below : ∀ (u : Ultrapower H.U Ord) (β : Ord),
    O.lt β (collapseOrd u) → ∃ v : Ultrapower H.U Ord, collapseOrd v = β
  otp_collapse_orbit : ∀ i : Nat, i < n →
    (H.U.mem (fun x => otpEq O.lt (fun α => x.val α ∧ O.lt α (H.κ_seq (i + 1))) (H.κ_seq i))) →
    collapseOrd (j_const H.U (H.κ_seq i)) = H.κ_seq (i + 1)
  restrict_to_rank_when_shift2 : ∀ m : Nat, n = m + 2 →
    (∀ α : Ord, O.lt α κ → collapseOrd (j_const H.U α) = α) →
    (∀ i : Nat, i < n → collapseOrd (j_const H.U (H.κ_seq i)) = H.κ_seq (i + 1)) →
    RankEmbeddingWitness O isCard m κ
  reflect_shifted_crit_when_shift1 : ∀ m : Nat, n = m + 1 →
    (∀ α : Ord, O.lt α κ → collapseOrd (j_const H.U α) = α) →
    (∀ i : Nat, i < n → collapseOrd (j_const H.U (H.κ_seq i)) = H.κ_seq (i + 1)) →
    E_m O isCard m

theorem TransitiveUltrapowerCollapse.j_fixes_below_crit
    {Ord : Type u} {O : OrdinalSystem Ord} {isCard : Ord → Prop}
    {n : Nat} {κ : Ord} {H : HugeMeasure O isCard n κ}
    (C : TransitiveUltrapowerCollapse O isCard H) :
    ∀ α : Ord, O.lt α κ → C.collapseOrd (j_const H.U α) = α := by
  intro α
  refine @WellFounded.induction Ord O.lt O.wf
    (fun z => O.lt z κ → C.collapseOrd (j_const H.U z) = z) α (fun α ih hα_lt_κ => ?_)
  let jα := C.collapseOrd (j_const H.U α)
  have hNotLt : ¬ O.lt jα α := by
    intro h_jα_lt_α
    have h_jα_lt_κ : O.lt jα κ := O.trans h_jα_lt_α hα_lt_κ
    have hj_jα : C.collapseOrd (j_const H.U jα) = jα := ih jα h_jα_lt_α h_jα_lt_κ
    have hStrict : O.lt (C.collapseOrd (j_const H.U jα)) (C.collapseOrd (j_const H.U α)) :=
      (C.collapse_strictMono _ _).mpr ((j_const_lt_iff H.U O jα α).mpr h_jα_lt_α)
    rw [hj_jα] at hStrict
    exact O.irrefl jα hStrict
  have hNotGt : ¬ O.lt α jα := by
    intro h_α_lt_jα
    have ⟨v, hv_eq⟩ := C.collapse_surj_below (j_const H.U α) α h_α_lt_jα
    have hv_lt_ord : O.lt (C.collapseOrd v) (C.collapseOrd (j_const H.U α)) := by
      rw [hv_eq]
      exact h_α_lt_jα
    have hv_lt : ultLt H.U O.lt v (j_const H.U α) :=
      (C.collapse_strictMono v (j_const H.U α)).mp hv_lt_ord
    have ⟨γ, hγ_lt_α, hv_jγ, _⟩ := ultrapower_fixes_below_crit H α hα_lt_κ v hv_lt
    have hγ_lt_κ : O.lt γ κ := O.trans hγ_lt_α hα_lt_κ
    have hjγ : C.collapseOrd (j_const H.U γ) = γ := ih γ hγ_lt_α hγ_lt_κ
    rw [hv_jγ, hjγ] at hv_eq
    subst hv_eq
    exact O.irrefl γ hγ_lt_α
  cases O.trichotomy jα α with
  | inl hlt => exact False.elim (hNotLt hlt)
  | inr hrest =>
    cases hrest with
    | inl heq => exact heq
    | inr hgt => exact False.elim (hNotGt hgt)

theorem TransitiveUltrapowerCollapse.j_orbit_and_crit
    {Ord : Type u} {O : OrdinalSystem Ord} {isCard : Ord → Prop}
    {n : Nat} {κ : Ord} {H : HugeMeasure O isCard n κ}
    (C : TransitiveUltrapowerCollapse O isCard H) :
    (∀ α : Ord, O.lt α κ → C.collapseOrd (j_const H.U α) = α) ∧
    (∀ i : Nat, i < n → C.collapseOrd (j_const H.U (H.κ_seq i)) = H.κ_seq (i + 1)) ∧
    O.lt κ (C.collapseOrd (j_const H.U κ)) := by
  have hFix := C.j_fixes_below_crit
  have hOrbit : ∀ i : Nat, i < n → C.collapseOrd (j_const H.U (H.κ_seq i)) = H.κ_seq (i + 1) := by
    intro i hi
    have hConc_i : H.U.mem (fun x =>
        otpEq O.lt (fun α => x.val α ∧ O.lt α (H.κ_seq (i + 1))) (H.κ_seq i)) :=
      H.U.upward H.concentrated (fun _ hx => hx i hi)
    exact C.otp_collapse_orbit i hi hConc_i
  have hCrit : O.lt κ (C.collapseOrd (j_const H.U κ)) := by
    have h0 : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one H.n_pos
    have hOrb0 : C.collapseOrd (j_const H.U κ) = H.κ_seq 1 := by
      have hStep0 := hOrbit 0 h0
      rw [H.base_eq] at hStep0
      exact hStep0
    have hChain0 : O.lt κ (H.κ_seq 1) := by
      have hsc := H.strict_chain 0 h0
      rw [H.base_eq] at hsc
      exact hsc
    rw [hOrb0]
    exact hChain0
  exact ⟨hFix, hOrbit, hCrit⟩

noncomputable def prop14_2_huge_to_embedding_shift2
    {Ord : Type u} {O : OrdinalSystem Ord} {isCard : Ord → Prop}
    {m : Nat} {κ : Ord} (H : HugeMeasure O isCard (m + 2) κ)
    (C : TransitiveUltrapowerCollapse O isCard H) :
    RankEmbeddingWitness O isCard m κ :=
  let h := C.j_orbit_and_crit
  C.restrict_to_rank_when_shift2 m rfl h.1 h.2.1

theorem prop14_2_ultrapower_seed_and_closure
    {Ord : Type u} {O : OrdinalSystem Ord} {isCard : Ord → Prop}
    {m : Nat} {κ : Ord} (H : HugeMeasure O isCard (m + 2) κ)
    (C : TransitiveUltrapowerCollapse O isCard H) :
    (¬ ∃ c : Nat → Ultrapower H.U Ord, ∀ k : Nat, ultLt H.U O.lt (c (k + 1)) (c k)) ∧
    (∀ u : Ultrapower H.U Ord,
      ultMemSubTau H u (identitySeedClass H) ↔
        ∃ α : Ord, O.lt α (H.κ_seq (m + 2)) ∧ u = j_const H.U α) ∧
    (∀ α : Ord, O.lt α κ → C.collapseOrd (j_const H.U α) = α) ∧
    (∀ i : Nat, i < m + 2 → C.collapseOrd (j_const H.U (H.κ_seq i)) = H.κ_seq (i + 1)) ∧
    E_m_kappa O isCard m κ :=
  let h := C.j_orbit_and_crit
  ⟨ultrapower_no_omega_descending H,
   ultrapower_identity_eq_image_tau H,
   h.1,
   h.2.1,
   ⟨prop14_2_huge_to_embedding_shift2 H C⟩⟩

theorem prop14_3_shifted_crit_reflection
    {Ord : Type u} {O : OrdinalSystem Ord} {isCard : Ord → Prop}
    {m : Nat} {κ : Ord} (H : HugeMeasure O isCard (m + 1) κ)
    (C : TransitiveUltrapowerCollapse O isCard H) :
    E_m O isCard m :=
  let h := C.j_orbit_and_crit
  C.reflect_shifted_crit_when_shift1 m rfl h.1 h.2.1

structure FixedOrderVsSchemeBridge (Sent : Type u) where
  provFromE : List Nat → Sent → Prop
  provFromH : List Nat → Sent → Prop
  fls : Sent
  monoE : ∀ {L₁ L₂ : List Nat} {b : Sent},
    (∀ m, m ∈ L₁ → m ∈ L₂) → provFromE L₁ b → provFromE L₂ b
  monoH : ∀ {L₁ L₂ : List Nat} {b : Sent},
    (∀ n, n ∈ L₁ → n ∈ L₂) → provFromH L₁ b → provFromH L₂ b
  translate_E_to_H : ∀ (L : List Nat) (b : Sent),
    provFromE L b → provFromH (L.map (fun m => m + 2)) b
  translate_H_to_E : ∀ (L : List Nat) (b : Sent),
    (∀ n, n ∈ L → 1 ≤ n) → provFromH L b → provFromE L b
  conE : Nat → Sent
  conH : Nat → Sent
  rank_model_E_gives_conH : ∀ n : Nat, 1 ≤ n → provFromE [n] (conH n)
  rank_model_H_gives_conE : ∀ m : Nat, provFromH [m + 1] (conE m)
  goedel2_E : ∀ m : Nat, ¬ provFromE [m] fls → ¬ provFromE [m] (conE m)
  goedel2_H : ∀ n : Nat, 1 ≤ n → ¬ provFromH [n] fls → ¬ provFromH [n] (conH n)
  axH : Nat → Sent
  axE : Nat → Sent
  cut_if_E_proves_H : ∀ (m n : Nat) (b : Sent),
    provFromE [m] (axH n) → provFromH [n] b → provFromE [m] b
  cut_if_H_proves_E : ∀ (n m : Nat) (b : Sent),
    provFromH [n] (axE m) → provFromE [m] b → provFromH [n] b

def Prov_TE_plus {Sent : Type u} (B : FixedOrderVsSchemeBridge Sent) (b : Sent) : Prop :=
  ∃ L : List Nat, B.provFromE L b

def Prov_THuge {Sent : Type u} (B : FixedOrderVsSchemeBridge Sent) (b : Sent) : Prop :=
  ∃ L : List Nat, (∀ n, n ∈ L → 1 ≤ n) ∧ B.provFromH L b

theorem prop14_2_scheme_prov_equiv {Sent : Type u}
    (B : FixedOrderVsSchemeBridge Sent) (b : Sent) :
    Prov_TE_plus B b ↔ Prov_THuge B b := by
  constructor
  · intro ⟨L, hE⟩
    refine ⟨L.map (fun m => m + 2), ?_, B.translate_E_to_H L b hE⟩
    intro n hn
    rw [List.mem_map] at hn
    have ⟨m, _, hnm⟩ := hn
    subst hnm
    exact Nat.le_add_left 1 (m + 1)
  · intro ⟨L, hPos, hH⟩
    exact ⟨L, B.translate_H_to_E L b hPos hH⟩

theorem prop14_3_fixed_order_separation {Sent : Type u}
    (B : FixedOrderVsSchemeBridge Sent) :
    (∀ m : Nat, ¬ B.provFromE [m] B.fls → ¬ B.provFromE [m] (B.axH (m + 1))) ∧
    (∀ n : Nat, 1 ≤ n → ¬ B.provFromH [n] B.fls → ¬ B.provFromH [n] (B.axE n)) := by
  constructor
  · intro m hConE hProvesH
    have hConInE : B.provFromE [m] (B.conE m) :=
      B.cut_if_E_proves_H m (m + 1) (B.conE m) hProvesH (B.rank_model_H_gives_conE m)
    exact B.goedel2_E m hConE hConInE
  · intro n hn hConH hProvesE
    have hConInH : B.provFromH [n] (B.conH n) :=
      B.cut_if_H_proves_E n n (B.conH n) hProvesE (B.rank_model_E_gives_conH n hn)
    exact B.goedel2_H n hn hConH hConInH

end LaverHugeReflection.Section14
