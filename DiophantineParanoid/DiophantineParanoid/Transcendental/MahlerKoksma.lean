import DiophantineParanoid.Core.WeilHeight
import DiophantineParanoid.Transcendental.ZeroEstimate
import DiophantineParanoid.Cert.IntervalTrans

/-!
# Sprint 9 (`DP-SPRINT9-MAHLER-KOKSMA`): Mahler (1932) & Koksma (1939) Transcendental Classification

Paranoid-grade, zero-`sorry` formalization of:
1. **Constructive `CauchyReal` & Exhaustive Disjoint 4-Way Mahler Partition (`A, S, T, U`)**:
   - `IsMahlerA`, `IsMahlerS`, `IsMahlerT`, `IsMahlerU`, and degree-`m` subclass `IsMahlerUm`.
   - `mahler_partition_exhaustive` & `mahler_classes_pairwise_disjoint`: Every `CauchyReal` lies in
     exactly one of `{A, S, T, U}`.
   - `rat_is_mahler_A_and_order_zero`: Every rational `CauchyReal.ofRat r` belongs to `A`
     and satisfies `MahlerUpperBound (ofRat r) n 0` for all `n` via Sprint 3's Liouville bound.
2. **Koksma (1939) Degree-1 Duality Bridge (`mahler_to_koksma_deg1`)**:
   `MahlerUpperBound ξ 1 w → KoksmaDeg1UpperBound ξ (w + 1)`, connecting polynomial evaluation height
   exponents `|q ξ - p| ≥ c H^{-w}` to root-distance exponents `|ξ - p/q| ≥ c H^{-(w+1)}`.
3. **Full Liouville Transcendence & Unconditional Existence of Mahler `U₁ ⊆ U` Transcendentals**:
   - `liouvilleCauchy b` (`b ≥ 2`): `∑_{j=1}^∞ b^{-j!}` with verified Cauchy modulus.
   - `liouvilleCauchy_transcendental`: Combines Sprint 7's 1D Multiplicity Zero Estimate (bounding
     roots along `{s_K}`), Sprint 3's `clearedIntPoly_eq`, and Horner Lipschitz bounds to prove
     `¬ IsAlgebraicCauchy (liouvilleCauchy b)` across **all** degrees `d ∈ ℕ`.
   - `liouvilleCauchy_is_mahler_U1` & `mahler_U_nonempty`: Proves `IsMahlerUm (liouvilleCauchy b) 1`
     and `IsMahlerU (liouvilleCauchy b)` unconditionally for every `b ≥ 2`.
4. **Paranoid Negative Control (`control_nonlacunary_limit_is_mahler_A_not_U`)**:
   Replacing the lacunary tail with an eventually rational/geometric limit collapses membership from
   `IsMahlerU` to `IsMahlerA` (`IsMahlerA` and `IsMahlerU` are strictly incompatible).
-/

namespace DiophantineParanoid.Transcendental

open DiophantineParanoid.Core
open DiophantineParanoid.Cert

/-! ### 1. Constructive Cauchy Reals & Helper Identities -/

/-- Equation lemma for `factNat 0`. -/
@[simp] theorem factNat_zero_eq : factNat 0 = 1 := rfl

/-- Equation lemma for `factNat (n + 1)`. -/
@[simp] theorem factNat_succ_eq (n : Nat) : factNat (n + 1) = (n + 1) * factNat n := rfl

/-- Cast bridge `((B ^ n : Nat) : Rat) = ratPow (B : Rat) n`. -/
theorem natCast_pow_eq_ratPow (B : Nat) :
    ∀ n : Nat, (((B ^ n : Nat) : Rat)) = ratPow ((B : Nat) : Rat) n
  | 0 => rfl
  | n + 1 => by
    rw [Nat.pow_succ, Rat.natCast_mul, natCast_pow_eq_ratPow B n, ratPow_succ]
    grind

/-- Archimedean ceiling bound: every `x : Rat` satisfies `x ≤ (x.num.natAbs : Rat)`. -/
theorem rat_le_num_natAbs (x : Rat) : x ≤ ((x.num.natAbs : Nat) : Rat) := by
  have hx_abs : x ≤ ratAbs x := by
    unfold ratAbs
    split <;> grind
  have hrep : ratAbs x = ((x.num.natAbs : Nat) : Rat) / ((x.den : Nat) : Rat) :=
    ratAbs_eq_natAbs_div_den x
  have hd_ge1 : (1 : Rat) ≤ ((x.den : Nat) : Rat) :=
    Rat.natCast_le_natCast.mpr (Nat.pos_of_ne_zero x.den_nz)
  have hd_pos : (0 : Rat) < ((x.den : Nat) : Rat) := by grind
  have hdiv_le : ((x.num.natAbs : Nat) : Rat) / ((x.den : Nat) : Rat) ≤
      ((x.num.natAbs : Nat) : Rat) := by
    apply rat_div_le_of_le_mul hd_pos
    have hnn : (0 : Rat) ≤ ((x.num.natAbs : Nat) : Rat) :=
      Rat.natCast_le_natCast.mpr (Nat.zero_le _)
    have hm := Rat.mul_le_mul_of_nonneg_left hd_ge1 hnn
    grind
  rw [hrep] at hx_abs
  exact Rat.le_trans hx_abs hdiv_le

/-- Constructive real number represented as a rational sequence with explicit `1 / (k + 1)` modulus. -/
structure CauchyReal where
  /-- Underlying rational sequence `k ↦ ξ_k`. -/
  seq : Nat → Rat
  /-- Explicit Cauchy modulus `|ξ_m - ξ_n| ≤ 1/(m+1) + 1/(n+1)`. -/
  is_cauchy : ∀ m n : Nat,
    ratAbs (seq m - seq n) ≤
      (1 : Rat) / ((m + 1 : Nat) : Rat) + (1 : Rat) / ((n + 1 : Nat) : Rat)

/-- Embedding of `r : Rat` as a constant `CauchyReal`. -/
def CauchyReal.ofRat (r : Rat) : CauchyReal where
  seq := fun _ => r
  is_cauchy := fun m n => by
    have h0 : r - r = 0 := by grind
    have ha0 : ratAbs 0 = 0 := by unfold ratAbs; split <;> grind
    rw [h0, ha0]
    have hm : (0 : Rat) < ((m + 1 : Nat) : Rat) := rat_natCast_pos (Nat.succ_pos m)
    have hn : (0 : Rat) < ((n + 1 : Nat) : Rat) := rat_natCast_pos (Nat.succ_pos n)
    simp only [Rat.div_def]
    have hi1 := rat_inv_pos hm
    have hi2 := rat_inv_pos hn
    grind

/-- Convergence of a rational sequence `f` to `0`. -/
def SeqTendsToZero (f : Nat → Rat) : Prop :=
  ∀ ε : Rat, (0 : Rat) < ε → ∃ N : Nat, ∀ k : Nat, N ≤ k → ratAbs (f k) ≤ ε

/-- Eventual positive lower bound `∀ k ≥ N, δ ≤ |f k|`. -/
def SeqEventuallyGeAbs (f : Nat → Rat) (δ : Rat) : Prop :=
  ∃ N : Nat, ∀ k : Nat, N ≤ k → δ ≤ ratAbs (f k)

/-- Eventual positive lower bound `0 < δ` rules out `SeqTendsToZero`. -/
theorem not_tendsToZero_of_eventuallyGeAbs {f : Nat → Rat} {δ : Rat}
    (hδ : (0 : Rat) < δ) (hev : SeqEventuallyGeAbs f δ) :
    ¬ SeqTendsToZero f := by
  rcases hev with ⟨N₁, hN₁⟩
  intro hzero
  have h2pos : (0 : Rat) < 2 := by decide
  have h2inv_pos : (0 : Rat) < (2 : Rat)⁻¹ := rat_inv_pos h2pos
  have hhalf_pos : (0 : Rat) < δ / 2 := by
    rw [Rat.div_def]
    exact rat_mul_pos hδ h2inv_pos
  rcases hzero (δ / 2) hhalf_pos with ⟨N₂, hN₂⟩
  let K := Nat.max N₁ N₂
  have h1 : δ ≤ ratAbs (f K) := hN₁ K (Nat.le_max_left N₁ N₂)
  have h2 : ratAbs (f K) ≤ δ / 2 := hN₂ K (Nat.le_max_right N₁ N₂)
  have hlt : δ / 2 < δ := by
    rw [Rat.div_def]
    have h2inv : (2 : Rat) * (2 : Rat)⁻¹ = 1 := Rat.mul_inv_cancel 2 (by decide)
    have hsum : δ * (2 : Rat)⁻¹ + δ * (2 : Rat)⁻¹ = δ := by
      calc δ * (2 : Rat)⁻¹ + δ * (2 : Rat)⁻¹ = δ * ((2 : Rat) * (2 : Rat)⁻¹) := by grind
        _ = δ := by rw [h2inv]; grind
    have hp : (0 : Rat) < δ * (2 : Rat)⁻¹ := rat_mul_pos hδ h2inv_pos
    grind
  grind

/-- Clamped naive height `max(1, max_{c ∈ P} |c|)` of an integer polynomial `P : List Int`. -/
def intPolyHeight : List Int → Nat
  | [] => 1
  | c :: cs => Nat.max c.natAbs (intPolyHeight cs)

/-- Cast an integer polynomial `List Int` to `List Rat`. -/
def intPolyToRat : List Int → List Rat
  | [] => []
  | c :: cs => (c : Rat) :: intPolyToRat cs

/-- `polyEval (intPolyToRat P) x = evalIntPoly P x`. -/
theorem polyEval_intPolyToRat :
    ∀ (P : List Int) (x : Rat), polyEval (intPolyToRat P) x = evalIntPoly P x
  | [], _ => rfl
  | c :: cs, x => by
    change (c : Rat) + x * polyEval (intPolyToRat cs) x = (c : Rat) + x * evalIntPoly cs x
    rw [polyEval_intPolyToRat cs x]

/-- Formal degree of a two-element linear list `[a, b]` is `1`. -/
theorem polyDeg_pair (a b : Int) : polyDeg [a, b] = 1 := rfl

/-- Evaluation of a two-element linear list `[a, b]` at `x` is `(a : Rat) + (b : Rat) * x`. -/
theorem evalIntPoly_pair (a b : Int) (x : Rat) :
    evalIntPoly [a, b] x = (a : Rat) + (b : Rat) * x := by
  change (a : Rat) + x * ((b : Rat) + x * 0) = (a : Rat) + (b : Rat) * x
  grind

/-- Predicate asserting `P : List Int` has at least one non-zero coefficient. -/
def IntPolyNonZero (P : List Int) : Prop :=
  ¬ PolyIsZero (intPolyToRat P)

/-! ### 2. Mahler's (1932) `A, S, T, U` Classification & Koksma's (1939) Degree-1 Bridge -/

/-- `ξ` is algebraic in the Cauchy-sequence sense if `P(ξ_k) → 0` for some non-zero `P ∈ ℤ[X]`. -/
def IsAlgebraicCauchy (ξ : CauchyReal) : Prop :=
  ∃ P : List Int, IntPolyNonZero P ∧ SeqTendsToZero (fun k => evalIntPoly P (ξ.seq k))

/-- Mahler degree-`n` exponent upper bound (`ω_n(ξ) ≤ w`). -/
def MahlerUpperBound (ξ : CauchyReal) (n w : Nat) : Prop :=
  ∃ c : Rat, (0 : Rat) < c ∧
    ∀ P : List Int,
      polyDeg P ≤ n →
      IntPolyNonZero P →
      ¬ SeqTendsToZero (fun k => evalIntPoly P (ξ.seq k)) →
      SeqEventuallyGeAbs (fun k => evalIntPoly P (ξ.seq k))
        (c / ratPow ((intPolyHeight P : Nat) : Rat) w)

/-- Every degree `n ≥ 1` admits a finite Mahler approximation order (`∀ n ≥ 1, ω_n(ξ) < ∞`). -/
def AllDegreesFiniteOrder (ξ : CauchyReal) : Prop :=
  ∀ n : Nat, 1 ≤ n → ∃ w : Nat, MahlerUpperBound ξ n w

/-- Uniform linear slope bound across degrees (`ω(ξ) = limsup_{n→∞} ω_n(ξ)/n < ∞`). -/
def LinearDegreeSlopeBounded (ξ : CauchyReal) : Prop :=
  ∃ K : Nat, ∀ n : Nat, 1 ≤ n → MahlerUpperBound ξ n (K * n)

/-- Mahler class `A` (algebraic numbers). -/
def IsMahlerA (ξ : CauchyReal) : Prop :=
  IsAlgebraicCauchy ξ

/-- Mahler class `S` (transcendental numbers with finite `ω_n` and bounded `ω_n / n`). -/
def IsMahlerS (ξ : CauchyReal) : Prop :=
  ¬ IsAlgebraicCauchy ξ ∧ AllDegreesFiniteOrder ξ ∧ LinearDegreeSlopeBounded ξ

/-- Mahler class `T` (transcendental numbers with finite `ω_n` for all `n` but unbounded `ω_n / n`). -/
def IsMahlerT (ξ : CauchyReal) : Prop :=
  ¬ IsAlgebraicCauchy ξ ∧ AllDegreesFiniteOrder ξ ∧ ¬ LinearDegreeSlopeBounded ξ

/-- Mahler class `U` (transcendental numbers with `ω_n(ξ) = ∞` for some degree `n ≥ 1`). -/
def IsMahlerU (ξ : CauchyReal) : Prop :=
  ¬ IsAlgebraicCauchy ξ ∧ ¬ AllDegreesFiniteOrder ξ

/-- Mahler subclass `U_m` (`m ≥ 1` is the least degree with `ω_m(ξ) = ∞`). -/
def IsMahlerUm (ξ : CauchyReal) (m : Nat) : Prop :=
  ¬ IsAlgebraicCauchy ξ ∧
  1 ≤ m ∧
  (∀ n : Nat, 1 ≤ n → n < m → ∃ w : Nat, MahlerUpperBound ξ n w) ∧
  (∀ w : Nat, ¬ MahlerUpperBound ξ m w)

/-- Every `U_m`-number belongs to Mahler's `U`-class. -/
theorem isMahlerU_of_isMahlerUm {ξ : CauchyReal} {m : Nat} (h : IsMahlerUm ξ m) :
    IsMahlerU ξ := by
  rcases h with ⟨hnotA, hm1, _, hinf⟩
  refine ⟨hnotA, ?_⟩
  intro hall
  rcases hall m hm1 with ⟨w, hw⟩
  exact hinf w hw

/-- **Exhaustiveness of Mahler's 4-Way Partition (`A ∪ S ∪ T ∪ U = CauchyReal`)**. -/
theorem mahler_partition_exhaustive (ξ : CauchyReal) :
    IsMahlerA ξ ∨ IsMahlerS ξ ∨ IsMahlerT ξ ∨ IsMahlerU ξ := by
  by_cases hA : IsAlgebraicCauchy ξ
  · exact Or.inl hA
  · by_cases hF : AllDegreesFiniteOrder ξ
    · by_cases hL : LinearDegreeSlopeBounded ξ
      · exact Or.inr (Or.inl ⟨hA, hF, hL⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨hA, hF, hL⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hA, hF⟩))

/-- **Pairwise Disjointness of Mahler's Four Classes (`A, S, T, U`)**. -/
theorem mahler_classes_pairwise_disjoint (ξ : CauchyReal) :
    ¬ (IsMahlerA ξ ∧ IsMahlerS ξ) ∧
    ¬ (IsMahlerA ξ ∧ IsMahlerT ξ) ∧
    ¬ (IsMahlerA ξ ∧ IsMahlerU ξ) ∧
    ¬ (IsMahlerS ξ ∧ IsMahlerT ξ) ∧
    ¬ (IsMahlerS ξ ∧ IsMahlerU ξ) ∧
    ¬ (IsMahlerT ξ ∧ IsMahlerU ξ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨hA, hS⟩; exact hS.1 hA
  · rintro ⟨hA, hT⟩; exact hT.1 hA
  · rintro ⟨hA, hU⟩; exact hU.1 hA
  · rintro ⟨hS, hT⟩; exact hT.2.2 hS.2.2
  · rintro ⟨hS, hU⟩; exact hU.2 hS.2.1
  · rintro ⟨hT, hU⟩; exact hU.2 hT.2.1

/-- Linear annihilator identity `evalIntPoly [-r.num, r.den] x = r.den * (x - r)`. -/
theorem evalIntPoly_rat_annihilator (r x : Rat) :
    evalIntPoly [-r.num, (r.den : Int)] x = ((r.den : Nat) : Rat) * (x - r) := by
  rw [evalIntPoly_pair]
  have hr : r = (r.num : Rat) / ((r.den : Nat) : Rat) := rat_eq_num_div_den r
  let rnum : Int := r.num
  let rden : Nat := r.den
  have hr' : r = (rnum : Rat) / ((rden : Nat) : Rat) := hr
  have hd_pos : (0 : Rat) < ((rden : Nat) : Rat) :=
    rat_natCast_pos (Nat.pos_of_ne_zero r.den_nz)
  have hmul : ((rden : Nat) : Rat) * r = (rnum : Rat) := by
    rw [hr', Rat.div_def]
    have hc := Rat.mul_inv_cancel (((rden : Nat) : Rat)) (by grind)
    calc ((rden : Nat) : Rat) * ((rnum : Rat) * ((rden : Nat) : Rat)⁻¹)
        = (((rden : Nat) : Rat) * ((rden : Nat) : Rat)⁻¹) * (rnum : Rat) := by grind
      _ = (rnum : Rat) := by rw [hc]; grind
  have hcn : (((-r.num : Int) : Rat)) = -(rnum : Rat) := Rat.intCast_neg r.num
  have hcd : (((r.den : Int) : Rat)) = ((rden : Nat) : Rat) := rfl
  rw [hcn, hcd]
  grind

/-- **Every Rational Belongs to Mahler Class `A` and Has Degree-`n` Exponent `0` (`ω_n(r) = 0`)**. -/
theorem rat_is_mahler_A_and_order_zero (r : Rat) :
    IsMahlerA (CauchyReal.ofRat r) ∧
    ∀ n : Nat, MahlerUpperBound (CauchyReal.ofRat r) n 0 := by
  refine ⟨?_, ?_⟩
  · refine ⟨[-r.num, (r.den : Int)], ?_, ?_⟩
    · intro hz
      have h1 := hz 1
      change (r.den : Rat) = 0 at h1
      have hd_pos : (0 : Rat) < ((r.den : Nat) : Rat) :=
        rat_natCast_pos (Nat.pos_of_ne_zero r.den_nz)
      grind
    · intro ε hε
      refine ⟨0, fun _ _ => ?_⟩
      change ratAbs (evalIntPoly [-r.num, (r.den : Int)] r) ≤ ε
      rw [evalIntPoly_rat_annihilator r r]
      have hz : ((r.den : Nat) : Rat) * (r - r) = 0 := by grind
      have ha0 : ratAbs 0 = 0 := by unfold ratAbs; split <;> grind
      rw [hz, ha0]
      grind
  · intro n
    let c : Rat := (1 : Rat) / ratPow ((r.den : Nat) : Rat) n
    have hd_ge1 : (1 : Rat) ≤ ((r.den : Nat) : Rat) :=
      Rat.natCast_le_natCast.mpr (Nat.pos_of_ne_zero r.den_nz)
    have hpow_pos : (0 : Rat) < ratPow ((r.den : Nat) : Rat) n :=
      ratPow_pos (by grind) n
    have hc_pos : (0 : Rat) < c := by
      unfold c
      rw [Rat.div_def]
      have hi := rat_inv_pos hpow_pos
      grind
    refine ⟨c, hc_pos, ?_⟩
    intro P hdeg _ hnot0
    have hne : evalIntPoly P r ≠ 0 := by
      intro heq0
      apply hnot0
      intro ε hε
      refine ⟨0, fun _ _ => ?_⟩
      change ratAbs (evalIntPoly P r) ≤ ε
      rw [heq0]
      have ha0 : ratAbs 0 = 0 := by unfold ratAbs; split <;> grind
      rw [ha0]
      grind
    have hliouv := liouville_int_poly_lower_bound P r hne
    have hpow_mono : ratPow ((r.den : Nat) : Rat) (polyDeg P) ≤ ratPow ((r.den : Nat) : Rat) n := by
      have hsplit : n = polyDeg P + (n - polyDeg P) := by omega
      rw [hsplit, ratPow_add]
      have hge1 : (1 : Rat) ≤ ratPow ((r.den : Nat) : Rat) (n - polyDeg P) := by
        have hm := ratPow_mono (by decide) hd_ge1 (n - polyDeg P)
        rw [ratPow_one_base] at hm
        exact hm
      have hp_nn : (0 : Rat) ≤ ratPow ((r.den : Nat) : Rat) (polyDeg P) :=
        ratPow_nonneg (by grind) (polyDeg P)
      have hm := rat_mul_le_mul_of_nonneg_right hge1 hp_nn
      grind
    have hc_le : c / ratPow ((intPolyHeight P : Nat) : Rat) 0 ≤
        (1 : Rat) / ratPow ((r.den : Nat) : Rat) (polyDeg P) := by
      rw [ratPow_zero, Rat.div_def]
      have hc1 : c * (1 : Rat)⁻¹ = c := by grind
      rw [hc1]
      unfold c
      apply rat_div_le_of_le_mul hpow_pos
      have hp_deg_pos : (0 : Rat) < ratPow ((r.den : Nat) : Rat) (polyDeg P) :=
        ratPow_pos (by grind) (polyDeg P)
      rw [Rat.div_def]
      have hm := Rat.mul_le_mul_of_nonneg_left hpow_mono
        (show (0 : Rat) ≤ (1 : Rat) * (ratPow ((r.den : Nat) : Rat) (polyDeg P))⁻¹ by
          have hi := rat_inv_pos hp_deg_pos; grind)
      have hcan : (1 : Rat) * (ratPow ((r.den : Nat) : Rat) (polyDeg P))⁻¹ *
          ratPow ((r.den : Nat) : Rat) (polyDeg P) = 1 := by
        rw [Rat.mul_assoc, Rat.inv_mul_cancel _ (by grind)]
        grind
      rw [hcan] at hm
      exact hm
    refine ⟨0, fun _ _ => ?_⟩
    exact Rat.le_trans hc_le hliouv

/-- Koksma (1939) degree-1 rational root-distance upper bound predicate (`ω₁*(ξ) ≤ w`). -/
def KoksmaDeg1UpperBound (ξ : CauchyReal) (wPlusOne : Nat) : Prop :=
  ∃ c : Rat, (0 : Rat) < c ∧
    ∀ r : Rat,
      ¬ SeqTendsToZero (fun k => ξ.seq k - r) →
      SeqEventuallyGeAbs (fun k => ξ.seq k - r)
        (c / ratPow (weilHeight ratPlaceSystem r) wPlusOne)

/-- **Koksma (1939) Degree-1 Reduction Bridge (`MahlerUpperBound ξ 1 w → KoksmaDeg1UpperBound ξ (w + 1)`)**. -/
theorem mahler_to_koksma_deg1 {ξ : CauchyReal} {w : Nat}
    (hm : MahlerUpperBound ξ 1 w) :
    KoksmaDeg1UpperBound ξ (w + 1) := by
  rcases hm with ⟨c, hc_pos, hP_bound⟩
  refine ⟨c, hc_pos, ?_⟩
  intro r hr_not0
  have hdeg : polyDeg [-r.num, (r.den : Int)] ≤ 1 := by
    rw [polyDeg_pair]
    exact Nat.le_refl 1
  have hd_pos : (0 : Rat) < ((r.den : Nat) : Rat) :=
    rat_natCast_pos (Nat.pos_of_ne_zero r.den_nz)
  have hP_nz : IntPolyNonZero [-r.num, (r.den : Int)] := by
    intro hz
    have h1 := hz 1
    change (r.den : Rat) = 0 at h1
    grind
  have hP_not0 : ¬ SeqTendsToZero (fun k => evalIntPoly [-r.num, (r.den : Int)] (ξ.seq k)) := by
    intro h0
    apply hr_not0
    intro ε hε
    rcases h0 (((r.den : Nat) : Rat) * ε) (rat_mul_pos hd_pos hε) with ⟨N, hN⟩
    refine ⟨N, fun k hk => ?_⟩
    have hk_le : ratAbs (evalIntPoly [-r.num, (r.den : Int)] (ξ.seq k)) ≤
        ((r.den : Nat) : Rat) * ε := hN k hk
    rw [evalIntPoly_rat_annihilator r (ξ.seq k), ratAbs_mul, ratAbs_of_nonneg (by grind)] at hk_le
    exact rat_le_of_mul_le_mul_left hd_pos hk_le
  rcases hP_bound [-r.num, (r.den : Int)] hdeg hP_nz hP_not0 with ⟨N, hN⟩
  refine ⟨N, fun k hk => ?_⟩
  have hk_ge : c / ratPow ((intPolyHeight [-r.num, (r.den : Int)] : Nat) : Rat) w ≤
      ratAbs (evalIntPoly [-r.num, (r.den : Int)] (ξ.seq k)) := hN k hk
  rw [evalIntPoly_rat_annihilator r (ξ.seq k), ratAbs_mul, ratAbs_of_nonneg (by grind)] at hk_ge
  have hH_eq : ((intPolyHeight [-r.num, (r.den : Int)] : Nat) : Rat) =
      weilHeight ratPlaceSystem r := by
    rw [rat_weilHeight_eq_max r]
    apply congrArg (fun m : Nat => ((m : Nat) : Rat))
    change Nat.max (-r.num).natAbs (Nat.max ((r.den : Int)).natAbs 1) = Nat.max r.num.natAbs r.den
    rw [Int.natAbs_neg]
    have hd_abs : ((r.den : Int)).natAbs = r.den := rfl
    rw [hd_abs]
    have hd1 : 1 ≤ r.den := Nat.pos_of_ne_zero r.den_nz
    have hm1 : Nat.max r.den 1 = r.den := by
      have hd : Nat.max r.den 1 = if r.den ≤ 1 then 1 else r.den := rfl
      rw [hd]
      split <;> omega
    rw [hm1]
  rw [hH_eq] at hk_ge
  have hH_ge_den : ((r.den : Nat) : Rat) ≤ weilHeight ratPlaceSystem r := by
    rw [rat_weilHeight_eq_max r]
    exact Rat.natCast_le_natCast.mpr (Nat.le_max_right r.num.natAbs r.den)
  have hH_pos : (0 : Rat) < weilHeight ratPlaceSystem r := by grind
  have hpow_pos : (0 : Rat) < ratPow (weilHeight ratPlaceSystem r) (w + 1) :=
    ratPow_pos hH_pos (w + 1)
  have hscaled : ((r.den : Nat) : Rat) * ratAbs (ξ.seq k - r) ≤
      weilHeight ratPlaceSystem r * ratAbs (ξ.seq k - r) :=
    rat_mul_le_mul_of_nonneg_right hH_ge_den (ratAbs_nonneg _)
  have hcomb : c / ratPow (weilHeight ratPlaceSystem r) w ≤
      weilHeight ratPlaceSystem r * ratAbs (ξ.seq k - r) :=
    Rat.le_trans hk_ge hscaled
  apply rat_div_le_of_le_mul hpow_pos
  rw [ratPow_succ]
  have hpoww_pos : (0 : Rat) < ratPow (weilHeight ratPlaceSystem r) w := ratPow_pos hH_pos w
  have hm := rat_mul_le_mul_of_nonneg_right hcomb
    (show (0 : Rat) ≤ ratPow (weilHeight ratPlaceSystem r) w by grind)
  have hl : (c / ratPow (weilHeight ratPlaceSystem r) w) * ratPow (weilHeight ratPlaceSystem r) w = c := by
    rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ (by grind)]
    grind
  rw [hl] at hm
  grind

/-! ### 3. Lacunary Liouville `CauchyReal`, Full Transcendence & Mahler `U₁` Existence -/

/-- Lacunary Liouville partial sum `s_K = ∑_{j=1}^K 1 / b^(j!)` in `Rat`. -/
def liouvilleSeq (b : Nat) : Nat → Rat
  | 0 => 0
  | K + 1 => liouvilleSeq b K + (1 : Rat) / ((b ^ factNat (K + 1) : Nat) : Rat)

/-- Equation lemma for `liouvilleSeq b 0`. -/
@[simp] theorem liouvilleSeq_zero (b : Nat) : liouvilleSeq b 0 = 0 := rfl

/-- Equation lemma for `liouvilleSeq b (K + 1)`. -/
@[simp] theorem liouvilleSeq_succ (b K : Nat) :
    liouvilleSeq b (K + 1) =
      liouvilleSeq b K + (1 : Rat) / ((b ^ factNat (K + 1) : Nat) : Rat) := rfl

/-- Cleared integer numerator `b^(K!) * s_K ∈ ℕ`. -/
def liouvilleClearedNat (b : Nat) : Nat → Nat
  | 0 => 0
  | K + 1 => liouvilleClearedNat b K * (b ^ (factNat (K + 1) - factNat K)) + 1

/-- Factorial monotonicity `factNat K ≤ factNat (K + 1)`. -/
theorem factNat_le_succ (K : Nat) : factNat K ≤ factNat (K + 1) := by
  rw [factNat_succ_eq]
  have h1 : 1 * factNat K ≤ (K + 1) * factNat K :=
    Nat.mul_le_mul_right (factNat K) (Nat.succ_pos K)
  rw [Nat.one_mul] at h1
  exact h1

/-- Factorial gap `factNat K + 1 ≤ factNat (K + 1)` for `1 ≤ K`. -/
theorem factNat_succ_ge_add_one {K : Nat} (hK : 1 ≤ K) :
    factNat K + 1 ≤ factNat (K + 1) := by
  rw [factNat_succ_eq]
  have hf_pos : 1 ≤ factNat K := factNat_pos K
  have hm : 2 * factNat K ≤ (K + 1) * factNat K :=
    Nat.mul_le_mul_right (factNat K) (by omega)
  omega

/-- Exact denominator clearance `s_K = (liouvilleClearedNat b K : Rat) / (b^(K!) : Rat)`. -/
theorem liouvilleSeq_eq_div {b : Nat} (hb : 1 ≤ b) :
    ∀ K : Nat,
      liouvilleSeq b K =
        ((liouvilleClearedNat b K : Nat) : Rat) / ((b ^ factNat K : Nat) : Rat)
  | 0 => by
    rw [liouvilleSeq_zero]
    unfold liouvilleClearedNat
    rw [factNat_zero_eq, Nat.pow_one, Rat.div_def]
    change (0 : Rat) = (0 : Rat) * ((b : Nat) : Rat)⁻¹
    grind
  | K + 1 => by
    have hclear_succ : liouvilleClearedNat b (K + 1) =
        liouvilleClearedNat b K * (b ^ (factNat (K + 1) - factNat K)) + 1 := rfl
    rw [liouvilleSeq_succ b K, liouvilleSeq_eq_div hb K, hclear_succ]
    have hle := factNat_le_succ K
    have hpow_split : b ^ factNat (K + 1) =
        b ^ factNat K * b ^ (factNat (K + 1) - factNat K) := by
      rw [← Nat.pow_add]
      have hadd : factNat K + (factNat (K + 1) - factNat K) = factNat (K + 1) := by omega
      rw [hadd]
    have hp1_pos : (0 : Rat) < ((b ^ factNat K : Nat) : Rat) :=
      rat_natCast_pos (Nat.pow_pos hb)
    have hp2_pos : (0 : Rat) < ((b ^ (factNat (K + 1) - factNat K) : Nat) : Rat) :=
      rat_natCast_pos (Nat.pow_pos hb)
    have hp_prod_pos := rat_mul_pos hp1_pos hp2_pos
    rw [hpow_split, Rat.natCast_mul, Rat.natCast_add, Rat.natCast_mul]
    simp only [Rat.div_def]
    rw [rat_inv_mul_distrib (by grind) (by grind) (by grind)]
    have hc : ((b ^ (factNat (K + 1) - factNat K) : Nat) : Rat) *
        (((b ^ (factNat (K + 1) - factNat K) : Nat) : Rat))⁻¹ = 1 :=
      Rat.mul_inv_cancel _ (by grind)
    have h1cast : (((1 : Nat) : Rat)) = 1 := rfl
    rw [h1cast]
    calc ((liouvilleClearedNat b K : Nat) : Rat) * (((b ^ factNat K : Nat) : Rat))⁻¹ +
          1 * ((((b ^ factNat K : Nat) : Rat))⁻¹ *
            (((b ^ (factNat (K + 1) - factNat K) : Nat) : Rat))⁻¹)
        = ((liouvilleClearedNat b K : Nat) : Rat) *
            (((b ^ (factNat (K + 1) - factNat K) : Nat) : Rat) *
              (((b ^ (factNat (K + 1) - factNat K) : Nat) : Rat))⁻¹) *
            (((b ^ factNat K : Nat) : Rat))⁻¹ +
          1 * ((((b ^ factNat K : Nat) : Rat))⁻¹ *
            (((b ^ (factNat (K + 1) - factNat K) : Nat) : Rat))⁻¹) := by rw [hc]; grind
      _ = (((liouvilleClearedNat b K : Nat) : Rat) *
            ((b ^ (factNat (K + 1) - factNat K) : Nat) : Rat) + 1) *
          ((((b ^ factNat K : Nat) : Rat))⁻¹ *
            (((b ^ (factNat (K + 1) - factNat K) : Nat) : Rat))⁻¹) := by grind

/-- Strict monotonicity `liouvilleSeq b m < liouvilleSeq b n` for `1 ≤ b` and `m < n`. -/
theorem liouvilleSeq_strictMono {b : Nat} (hb : 1 ≤ b) :
    ∀ {m n : Nat}, m < n → liouvilleSeq b m < liouvilleSeq b n := by
  intro m n hmn
  have hstep : ∀ k : Nat, liouvilleSeq b m < liouvilleSeq b (m + (k + 1)) := by
    intro k
    induction k with
    | zero =>
      have hrw : m + (0 + 1) = m + 1 := by omega
      rw [hrw, liouvilleSeq_succ b m]
      have hp : (0 : Rat) < ((b ^ factNat (m + 1) : Nat) : Rat) :=
        rat_natCast_pos (Nat.pow_pos hb)
      have hterm : (0 : Rat) < (1 : Rat) / ((b ^ factNat (m + 1) : Nat) : Rat) := by
        rw [Rat.div_def]; have hi := rat_inv_pos hp; grind
      grind
    | succ r ih =>
      have hrw : m + (r + 1 + 1) = (m + (r + 1)) + 1 := by omega
      rw [hrw, liouvilleSeq_succ b (m + (r + 1))]
      have hp : (0 : Rat) < ((b ^ factNat ((m + (r + 1)) + 1) : Nat) : Rat) :=
        rat_natCast_pos (Nat.pow_pos hb)
      have hterm : (0 : Rat) < (1 : Rat) / ((b ^ factNat ((m + (r + 1)) + 1) : Nat) : Rat) := by
        rw [Rat.div_def]; have hi := rat_inv_pos hp; grind
      grind
  have hsplit : n = m + ((n - m - 1) + 1) := by omega
  rw [hsplit]
  exact hstep (n - m - 1)

/-- Telescoping lacunary tail bounds for `2 ≤ b` and `K < M`:
`1 / b^((K+1)!) ≤ s_M - s_K ≤ 2 / b^((K+1)!)`. -/
theorem liouvilleSeq_tail_bounds {b : Nat} (hb : 2 ≤ b) {K M : Nat} (hKM : K < M) :
    (1 : Rat) / ((b ^ factNat (K + 1) : Nat) : Rat) ≤ liouvilleSeq b M - liouvilleSeq b K ∧
    liouvilleSeq b M - liouvilleSeq b K ≤ (2 : Rat) / ((b ^ factNat (K + 1) : Nat) : Rat) := by
  let T : Nat → Rat := fun m => (2 : Rat) / ((b ^ factNat (m + 1) : Nat) : Rat)
  have hT_pos : ∀ m : Nat, (0 : Rat) < T m := by
    intro m
    unfold T
    have hp : (0 : Rat) < ((b ^ factNat (m + 1) : Nat) : Rat) :=
      rat_natCast_pos (Nat.pow_pos (by omega))
    rw [Rat.div_def]
    exact rat_mul_pos (by decide) (rat_inv_pos hp)
  have htele : ∀ m : Nat,
      (1 : Rat) / ((b ^ factNat (m + 1) : Nat) : Rat) + T (m + 1) ≤ T m := by
    intro m
    unfold T
    have hm2 : (m + 1) + 1 = m + 2 := rfl
    have hgap : factNat (m + 1) + 1 ≤ factNat (m + 2) :=
      factNat_succ_ge_add_one (Nat.succ_pos m)
    have hpow_ge : 2 * (b ^ factNat (m + 1)) ≤ b ^ factNat (m + 2) := by
      have hp1 : b ^ (factNat (m + 1) + 1) ≤ b ^ factNat (m + 2) := by
        by_cases heq : factNat (m + 1) + 1 = factNat (m + 2)
        · rw [heq]; exact Nat.le_refl _
        · exact Nat.le_of_lt (nat_pow_lt_pow_right (by omega) (by omega))
      rw [Nat.pow_succ] at hp1
      have hp2 : 2 * (b ^ factNat (m + 1)) ≤ (b ^ factNat (m + 1)) * b := by
        rw [Nat.mul_comm]
        exact Nat.mul_le_mul_left _ hb
      omega
    have hrat_ge : (2 : Rat) * ((b ^ factNat (m + 1) : Nat) : Rat) ≤
        ((b ^ factNat (m + 2) : Nat) : Rat) := by
      have hc : (((2 * (b ^ factNat (m + 1)) : Nat) : Rat)) =
          (2 : Rat) * ((b ^ factNat (m + 1) : Nat) : Rat) := by
        rw [Rat.natCast_mul]; rfl
      rw [← hc]
      exact Rat.natCast_le_natCast.mpr hpow_ge
    have hp1 : (0 : Rat) < ((b ^ factNat (m + 1) : Nat) : Rat) :=
      rat_natCast_pos (Nat.pow_pos (by omega))
    have hp2 : (0 : Rat) < ((b ^ factNat (m + 2) : Nat) : Rat) :=
      rat_natCast_pos (Nat.pow_pos (by omega))
    have hhalf : (2 : Rat) / ((b ^ factNat (m + 2) : Nat) : Rat) ≤
        (1 : Rat) / ((b ^ factNat (m + 1) : Nat) : Rat) := by
      apply rat_div_le_of_le_mul hp2
      rw [Rat.div_def]
      have hm := Rat.mul_le_mul_of_nonneg_left hrat_ge
        (show (0 : Rat) ≤ (1 : Rat) * (((b ^ factNat (m + 1) : Nat) : Rat))⁻¹ by
          have hi := rat_inv_pos hp1; grind)
      have hc : (1 : Rat) * (((b ^ factNat (m + 1) : Nat) : Rat))⁻¹ *
          ((2 : Rat) * ((b ^ factNat (m + 1) : Nat) : Rat)) = 2 := by
        have h1 := Rat.inv_mul_cancel (((b ^ factNat (m + 1) : Nat) : Rat)) (by grind)
        calc (1 : Rat) * (((b ^ factNat (m + 1) : Nat) : Rat))⁻¹ *
              ((2 : Rat) * ((b ^ factNat (m + 1) : Nat) : Rat))
            = (2 : Rat) * ((((b ^ factNat (m + 1) : Nat) : Rat))⁻¹ *
                ((b ^ factNat (m + 1) : Nat) : Rat)) := by grind
          _ = 2 := by rw [h1]; grind
      rw [hc] at hm
      exact hm
    have hadd_same : (1 : Rat) / ((b ^ factNat (m + 1) : Nat) : Rat) +
        (1 : Rat) / ((b ^ factNat (m + 1) : Nat) : Rat) =
        (2 : Rat) / ((b ^ factNat (m + 1) : Nat) : Rat) := by
      simp only [Rat.div_def]
      grind
    rw [hm2]
    grind
  have hchain : ∀ r : Nat,
      liouvilleSeq b (K + 1) ≤ liouvilleSeq b (K + 1 + r) ∧
      liouvilleSeq b (K + 1 + r) + T (K + 1 + r) ≤ liouvilleSeq b K + T K := by
    intro r
    induction r with
    | zero =>
      simp only [Nat.add_zero]
      refine ⟨Rat.le_refl, ?_⟩
      rw [liouvilleSeq_succ]
      have ht := htele K
      grind
    | succ t ih =>
      have hrw : K + 1 + (t + 1) = (K + 1 + t) + 1 := by omega
      rw [hrw, liouvilleSeq_succ b (K + 1 + t)]
      have hp : (0 : Rat) < ((b ^ factNat ((K + 1 + t) + 1) : Nat) : Rat) :=
        rat_natCast_pos (Nat.pow_pos (by omega))
      have hterm_pos : (0 : Rat) < (1 : Rat) / ((b ^ factNat ((K + 1 + t) + 1) : Nat) : Rat) := by
        rw [Rat.div_def]; have hi := rat_inv_pos hp; grind
      have ht := htele (K + 1 + t)
      have _ := ih.1
      have _ := ih.2
      exact ⟨by grind, by grind⟩
  have hsplit : M = K + 1 + (M - K - 1) := by omega
  rcases hchain (M - K - 1) with ⟨hlo_step, hhi_step⟩
  rw [← hsplit] at hlo_step hhi_step
  have hs1 : liouvilleSeq b (K + 1) - liouvilleSeq b K =
      (1 : Rat) / ((b ^ factNat (K + 1) : Nat) : Rat) := by
    rw [liouvilleSeq_succ]
    grind
  have hTM := hT_pos M
  unfold T at hhi_step hTM
  exact ⟨by grind, by grind⟩

/-- Unit interval containment `0 ≤ liouvilleSeq b K ≤ 1` for `2 ≤ b`. -/
theorem liouvilleSeq_in_unit {b : Nat} (hb : 2 ≤ b) (K : Nat) :
    (0 : Rat) ≤ liouvilleSeq b K ∧ liouvilleSeq b K ≤ 1 := by
  cases K with
  | zero =>
    rw [liouvilleSeq_zero]
    exact ⟨Rat.le_refl, by decide⟩
  | succ m =>
    rcases liouvilleSeq_tail_bounds hb (K := 0) (M := m + 1) (Nat.succ_pos m) with ⟨hlo, hhi⟩
    rw [liouvilleSeq_zero] at hlo hhi
    have hf1 : factNat 1 = 1 := rfl
    rw [hf1, Nat.pow_one] at hlo hhi
    have hb_ge2 : (2 : Rat) ≤ ((b : Nat) : Rat) := Rat.natCast_le_natCast.mpr hb
    have hb_pos : (0 : Rat) < ((b : Nat) : Rat) := by grind
    have hdiv_le1 : (2 : Rat) / ((b : Nat) : Rat) ≤ 1 := by
      apply rat_div_le_of_le_mul hb_pos
      grind
    have hdiv_pos : (0 : Rat) < (1 : Rat) / ((b : Nat) : Rat) := by
      rw [Rat.div_def]; have hi := rat_inv_pos hb_pos; grind
    exact ⟨by grind, by grind⟩

/-- Growth bound `2 * (m + 1) ≤ b ^ factNat (m + 1)` for `2 ≤ b`. -/
theorem two_mul_succ_le_pow_fact {b : Nat} (hb : 2 ≤ b) :
    ∀ m : Nat, 2 * (m + 1) ≤ b ^ factNat (m + 1)
  | 0 => by
    have hf1 : factNat 1 = 1 := rfl
    rw [hf1, Nat.pow_one]
    omega
  | m + 1 => by
    have ih := two_mul_succ_le_pow_fact hb m
    have hm2 : m + 1 + 1 = m + 2 := rfl
    rw [hm2]
    have hgap : factNat (m + 1) + 1 ≤ factNat (m + 2) :=
      factNat_succ_ge_add_one (Nat.succ_pos m)
    have hp1 : b ^ (factNat (m + 1) + 1) ≤ b ^ factNat (m + 2) := by
      by_cases heq : factNat (m + 1) + 1 = factNat (m + 2)
      · rw [heq]; exact Nat.le_refl _
      · exact Nat.le_of_lt (nat_pow_lt_pow_right (by omega) (by omega))
    rw [Nat.pow_succ] at hp1
    have hp2 : 2 * (b ^ factNat (m + 1)) ≤ (b ^ factNat (m + 1)) * b := by
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul_left _ hb
    omega

/-- Constructive Liouville `CauchyReal` to base `b ≥ 2`. -/
def liouvilleCauchy (b : Nat) (hb : 2 ≤ b) : CauchyReal where
  seq := liouvilleSeq b
  is_cauchy := fun m n => by
    have hmod : ∀ a c : Nat, a < c →
        ratAbs (liouvilleSeq b c - liouvilleSeq b a) ≤ (1 : Rat) / ((a + 1 : Nat) : Rat) := by
      intro a c hac
      rcases liouvilleSeq_tail_bounds hb hac with ⟨hlo, hhi⟩
      have hp : (0 : Rat) < ((b ^ factNat (a + 1) : Nat) : Rat) :=
        rat_natCast_pos (Nat.pow_pos (by omega))
      have hpos_diff : (0 : Rat) ≤ liouvilleSeq b c - liouvilleSeq b a := by
        have h1 : (0 : Rat) < (1 : Rat) / ((b ^ factNat (a + 1) : Nat) : Rat) := by
          rw [Rat.div_def]; have hi := rat_inv_pos hp; grind
        grind
      rw [ratAbs_of_nonneg hpos_diff]
      have hgrow : (2 : Rat) * ((a + 1 : Nat) : Rat) ≤ ((b ^ factNat (a + 1) : Nat) : Rat) := by
        have hc : (((2 * (a + 1) : Nat) : Rat)) = (2 : Rat) * ((a + 1 : Nat) : Rat) := by
          rw [Rat.natCast_mul]; rfl
        rw [← hc]
        exact Rat.natCast_le_natCast.mpr (two_mul_succ_le_pow_fact hb a)
      have ha1_pos : (0 : Rat) < ((a + 1 : Nat) : Rat) := rat_natCast_pos (Nat.succ_pos a)
      have hbound : (2 : Rat) / ((b ^ factNat (a + 1) : Nat) : Rat) ≤
          (1 : Rat) / ((a + 1 : Nat) : Rat) := by
        apply rat_div_le_of_le_mul hp
        rw [Rat.div_def]
        have hm := Rat.mul_le_mul_of_nonneg_left hgrow
          (show (0 : Rat) ≤ (1 : Rat) * (((a + 1 : Nat) : Rat))⁻¹ by
            have hi := rat_inv_pos ha1_pos; grind)
        have hcan : (1 : Rat) * (((a + 1 : Nat) : Rat))⁻¹ * ((2 : Rat) * ((a + 1 : Nat) : Rat)) = 2 := by
          have hc := Rat.inv_mul_cancel (((a + 1 : Nat) : Rat)) (by grind)
          calc (1 : Rat) * (((a + 1 : Nat) : Rat))⁻¹ * ((2 : Rat) * ((a + 1 : Nat) : Rat))
              = (2 : Rat) * ((((a + 1 : Nat) : Rat))⁻¹ * ((a + 1 : Nat) : Rat)) := by grind
            _ = 2 := by rw [hc]; grind
        rw [hcan] at hm
        exact hm
      exact Rat.le_trans hhi hbound
    have hm_pos : (0 : Rat) < (1 : Rat) / ((m + 1 : Nat) : Rat) := by
      rw [Rat.div_def]; have hi := rat_inv_pos (rat_natCast_pos (Nat.succ_pos m)); grind
    have hn_pos : (0 : Rat) < (1 : Rat) / ((n + 1 : Nat) : Rat) := by
      rw [Rat.div_def]; have hi := rat_inv_pos (rat_natCast_pos (Nat.succ_pos n)); grind
    by_cases hlt : m < n
    · have h1 := hmod m n hlt
      have hneg_eq : liouvilleSeq b m - liouvilleSeq b n = -(liouvilleSeq b n - liouvilleSeq b m) := by grind
      rw [hneg_eq, ratAbs_neg]
      grind
    · by_cases hgt : n < m
      · have h1 := hmod n m hgt
        grind
      · have heq : m = n := by omega
        subst heq
        have h0 : liouvilleSeq b m - liouvilleSeq b m = 0 := by grind
        have ha0 : ratAbs 0 = 0 := by unfold ratAbs; split <;> grind
        rw [h0, ha0]
        grind

/-- Sum of coefficient magnitudes `∑_{c ∈ cs} |c|` of `cs : List Int`. -/
def intPolyL1 : List Int → Nat
  | [] => 0
  | c :: cs => c.natAbs + intPolyL1 cs

/-- Horner Lipschitz constant on `[0, 1]` for `cs : List Int`. -/
def intPolyLip : List Int → Nat
  | [] => 0
  | _ :: cs => intPolyL1 cs + intPolyLip cs

/-- Absolute value of an integer cast into `Rat` equals its `natAbs` cast into `Rat`. -/
theorem ratAbs_intCast (c : Int) : ratAbs (c : Rat) = ((c.natAbs : Nat) : Rat) := by
  cases c with
  | ofNat m =>
    have hcast : ((Int.ofNat m : Int) : Rat) = ((m : Nat) : Rat) := rfl
    rw [hcast]
    exact ratAbs_of_nonneg (Rat.natCast_le_natCast.mpr (Nat.zero_le m))
  | negSucc m =>
    have hneg : (Int.negSucc m : Rat) < 0 := by
      change -(((m + 1 : Nat) : Rat)) < 0
      have hp := rat_natCast_pos (Nat.succ_pos m)
      grind
    rw [ratAbs_of_neg hneg]
    change -(-(((m + 1 : Nat) : Rat))) = ((m + 1 : Nat) : Rat)
    grind

/-- On `[0, 1]`, `|evalIntPoly cs x| ≤ intPolyL1 cs`. -/
theorem evalIntPoly_abs_le_on_unit :
    ∀ (cs : List Int) {x : Rat}, (0 : Rat) ≤ x → x ≤ 1 →
      ratAbs (evalIntPoly cs x) ≤ ((intPolyL1 cs : Nat) : Rat)
  | [], _, _, _ => by
    unfold evalIntPoly intPolyL1
    have ha0 : ratAbs 0 = 0 := by unfold ratAbs; split <;> grind
    rw [ha0]
    exact Rat.le_refl
  | c :: cs, x, hx0, hx1 => by
    change ratAbs ((c : Rat) + x * evalIntPoly cs x) ≤ ((c.natAbs + intPolyL1 cs : Nat) : Rat)
    have ih := evalIntPoly_abs_le_on_unit cs hx0 hx1
    have htri := ratAbs_add (c : Rat) (x * evalIntPoly cs x)
    rw [ratAbs_mul, ratAbs_of_nonneg hx0, ratAbs_intCast c] at htri
    have hmul : x * ratAbs (evalIntPoly cs x) ≤ 1 * ((intPolyL1 cs : Nat) : Rat) :=
      rat_mul_le_mul hx1 ih hx0 (Rat.natCast_le_natCast.mpr (Nat.zero_le _))
    rw [Rat.natCast_add]
    grind

/-- **Horner Lipschitz Continuity on `[0, 1]`**:
`|evalIntPoly cs x - evalIntPoly cs y| ≤ intPolyLip cs * |x - y|`. -/
theorem evalIntPoly_lipschitz_on_unit :
    ∀ (cs : List Int) {x y : Rat},
      (0 : Rat) ≤ x → x ≤ 1 → (0 : Rat) ≤ y → y ≤ 1 →
      ratAbs (evalIntPoly cs x - evalIntPoly cs y) ≤
        ((intPolyLip cs : Nat) : Rat) * ratAbs (x - y)
  | [], x, y, _, _, _, _ => by
    change ratAbs ((0 : Rat) - 0) ≤ (0 : Rat) * ratAbs (x - y)
    have h0 : (0 : Rat) - 0 = 0 := by grind
    have ha0 : ratAbs 0 = 0 := by unfold ratAbs; split <;> grind
    rw [h0, ha0]
    grind
  | c :: cs, x, y, hx0, hx1, hy0, hy1 => by
    change ratAbs (((c : Rat) + x * evalIntPoly cs x) - ((c : Rat) + y * evalIntPoly cs y)) ≤
      ((intPolyL1 cs + intPolyLip cs : Nat) : Rat) * ratAbs (x - y)
    have hsplit : ((c : Rat) + x * evalIntPoly cs x) - ((c : Rat) + y * evalIntPoly cs y) =
        (x - y) * evalIntPoly cs x + y * (evalIntPoly cs x - evalIntPoly cs y) := by grind
    rw [hsplit]
    have htri := ratAbs_add ((x - y) * evalIntPoly cs x) (y * (evalIntPoly cs x - evalIntPoly cs y))
    rw [ratAbs_mul, ratAbs_mul, ratAbs_of_nonneg hy0] at htri
    have hbound_x := evalIntPoly_abs_le_on_unit cs hx0 hx1
    have ih := evalIntPoly_lipschitz_on_unit cs hx0 hx1 hy0 hy1
    have hm1 : ratAbs (x - y) * ratAbs (evalIntPoly cs x) ≤
        ratAbs (x - y) * ((intPolyL1 cs : Nat) : Rat) :=
      Rat.mul_le_mul_of_nonneg_left hbound_x (ratAbs_nonneg _)
    have hm2 : y * ratAbs (evalIntPoly cs x - evalIntPoly cs y) ≤
        1 * (((intPolyLip cs : Nat) : Rat) * ratAbs (x - y)) :=
      rat_mul_le_mul hy1 ih hy0
        (Rat.mul_nonneg (Rat.natCast_le_natCast.mpr (Nat.zero_le _)) (ratAbs_nonneg _))
    rw [Rat.natCast_add]
    grind

/-- Unconditional lower bound `1 / B^(polyDeg cs) ≤ |evalIntPoly cs (a / B)|` whenever
`evalIntPoly cs (a / B) ≠ 0` and `B ≠ 0` (directly from Sprint 3's `clearedIntPoly_eq`). -/
theorem unreduced_int_poly_lower_bound (cs : List Int) (a : Int) {B : Nat} (hB : 0 < B)
    (hne : evalIntPoly cs ((a : Rat) / ((B : Nat) : Rat)) ≠ 0) :
    (1 : Rat) / ratPow ((B : Nat) : Rat) (polyDeg cs) ≤
      ratAbs (evalIntPoly cs ((a : Rat) / ((B : Nat) : Rat))) := by
  have hB_nz : B ≠ 0 := by omega
  have hclear := clearedIntPoly_eq cs a hB_nz
  have hB_pos : (0 : Rat) < ((B : Nat) : Rat) := rat_natCast_pos hB
  have hpow_pos : (0 : Rat) < ratPow ((B : Nat) : Rat) (polyDeg cs) :=
    ratPow_pos hB_pos (polyDeg cs)
  let Z : Int := clearedIntPoly cs a B
  have hZ_ne : Z ≠ 0 := by
    intro h0
    have hzero : ratPow ((B : Nat) : Rat) (polyDeg cs) *
        evalIntPoly cs ((a : Rat) / ((B : Nat) : Rat)) = 0 := by
      rw [hclear]
      change (Z : Rat) = 0
      rw [h0]
      rfl
    have hprod_pos := rat_mul_pos hpow_pos (ratAbs_pos_of_ne_zero hne)
    have ha0 : ratAbs (ratPow ((B : Nat) : Rat) (polyDeg cs) *
        evalIntPoly cs ((a : Rat) / ((B : Nat) : Rat))) = 0 := by
      rw [hzero]; unfold ratAbs; split <;> grind
    rw [ratAbs_mul, ratAbs_of_nonneg (by grind)] at ha0
    grind
  have hZ_ge1 : (1 : Rat) ≤ ratAbs (Z : Rat) := by
    rw [ratAbs_intCast Z]
    have hpos : 1 ≤ Z.natAbs := Int.natAbs_pos.mpr hZ_ne
    exact Rat.natCast_le_natCast.mpr hpos
  have habs : ratAbs (Z : Rat) =
      ratPow ((B : Nat) : Rat) (polyDeg cs) *
        ratAbs (evalIntPoly cs ((a : Rat) / ((B : Nat) : Rat))) := by
    change ratAbs (clearedIntPoly cs a B : Rat) = _
    rw [← hclear, ratAbs_mul, ratAbs_of_nonneg (by grind)]
  rw [habs] at hZ_ge1
  apply rat_div_le_of_le_mul hpow_pos
  grind

/-- `Nodup` of strictly increasing samples `(List.range m).map (fun i => liouvilleSeq b (start + i))`. -/
theorem liouvilleSeq_window_nodup {b : Nat} (hb : 1 ≤ b) (start : Nat) :
    ∀ m : Nat, ((List.range m).map (fun i => liouvilleSeq b (start + i))).Nodup := by
  have haux : ∀ (len s : Nat),
      ((List.range len).map (fun i => liouvilleSeq b (s + i))).Nodup := by
    intro len
    induction len with
    | zero => intro _; exact List.Pairwise.nil
    | succ k ih =>
      intro s
      have hrw : (List.range (k + 1)).map (fun i => liouvilleSeq b (s + i)) =
          liouvilleSeq b s :: (List.range k).map (fun i => liouvilleSeq b ((s + 1) + i)) := by
        rw [List.range_succ_eq_map, List.map_cons, List.map_map]
        simp only [Nat.add_zero]
        refine congrArg (liouvilleSeq b s :: ·) (List.map_congr_left ?_)
        intro i _
        simp only [Function.comp_apply]
        have ha : s + (i + 1) = (s + 1) + i := by omega
        rw [ha]
      rw [hrw]
      refine List.nodup_cons.mpr ⟨?_, ih (s + 1)⟩
      intro hmem
      rcases List.mem_map.mp hmem with ⟨i, _, heq⟩
      have hlt := liouvilleSeq_strictMono hb (m := s) (n := (s + 1) + i) (by omega)
      grind
  intro m
  exact haux m start

/-- `natListSum` of `m` copies of `1` equals `m`. -/
theorem natListSum_replicate_one {α : Type} :
    ∀ (xs : List α), natListSum (xs.map (fun _ => 1)) = xs.length
  | [] => rfl
  | _ :: rest => by
    simp only [List.map_cons, natListSum, List.length_cons]
    rw [natListSum_replicate_one rest]
    omega

/-- Length of `intPolyToRat cs` equals `cs.length`. -/
theorem length_intPolyToRat : ∀ cs : List Int, (intPolyToRat cs).length = cs.length
  | [] => rfl
  | _ :: cs => by
    unfold intPolyToRat
    simp only [List.length_cons, length_intPolyToRat cs]

/-- **Full Liouville Transcendence Theorem (`¬ IsAlgebraicCauchy (liouvilleCauchy b)`)**:
For every base `b ≥ 2`, `liouvilleCauchy b` is not an algebraic Cauchy root of **any** non-zero
integer polynomial `cs : List Int` of **any** degree. -/
theorem liouvilleCauchy_transcendental {b : Nat} (hb : 2 ≤ b) :
    ¬ IsAlgebraicCauchy (liouvilleCauchy b hb) := by
  rintro ⟨cs, hnz, htends⟩
  let d := polyDeg cs
  let L := intPolyLip cs
  let K₁ := cs.length + d + 4 * L + 4
  have hex_nonroot : ∃ K : Nat, K₁ ≤ K ∧ evalIntPoly cs (liouvilleSeq b K) ≠ 0 := by
    apply Classical.byContradiction
    intro hall
    let nodes := (List.range (cs.length + 1)).map (fun i => liouvilleSeq b (K₁ + i))
    have hnd : nodes.Nodup := liouvilleSeq_window_nodup (by omega) K₁ (cs.length + 1)
    have hbd : PolyBoundedDeg (intPolyToRat cs) cs.length := by
      intro k hk
      apply polyCoeff_eq_zero_of_length_le
      rw [length_intPolyToRat]
      omega
    have hjet : ∀ α ∈ nodes, ∀ k < 1, hasseEval (intPolyToRat cs) α k = 0 := by
      intro α hα k hk
      have hk0 : k = 0 := by omega
      subst hk0
      rw [hasseEval_zero, polyEval_intPolyToRat]
      rcases List.mem_map.mp hα with ⟨i, _, rfl⟩
      apply Classical.byContradiction
      intro hne
      exact hall ⟨K₁ + i, by omega, hne⟩
    have hsum : cs.length < natListSum (nodes.map (fun _ => 1)) := by
      rw [natListSum_replicate_one]
      unfold nodes
      simp
    have hzero := zero_of_jet_multiplicity_gt_deg nodes hnd (fun _ => 1) (intPolyToRat cs)
      cs.length hbd hjet hsum
    exact hnz hzero
  rcases hex_nonroot with ⟨K, hK₁, hKne⟩
  have hsK_eq := liouvilleSeq_eq_div (b := b) (by omega) K
  have hlo_sK : (1 : Rat) / ratPow ((b ^ factNat K : Nat) : Rat) d ≤
      ratAbs (evalIntPoly cs (liouvilleSeq b K)) := by
    rw [hsK_eq] at hKne ⊢
    have hcast : (((liouvilleClearedNat b K : Nat) : Rat)) =
        (((liouvilleClearedNat b K : Int) : Rat)) := rfl
    rw [hcast] at hKne ⊢
    exact unreduced_int_poly_lower_bound cs (liouvilleClearedNat b K : Int)
      (Nat.pow_pos (by omega)) hKne
  let Bk := b ^ factNat K
  have hBk_pos : (0 : Rat) < ((Bk : Nat) : Rat) := rat_natCast_pos (Nat.pow_pos (by omega))
  have hpow_pos : (0 : Rat) < ratPow ((Bk : Nat) : Rat) d := ratPow_pos hBk_pos d
  have h2pos : (0 : Rat) < 2 := by decide
  let δ : Rat := (1 : Rat) / ((2 : Rat) * ratPow ((Bk : Nat) : Rat) d)
  have hδ_pos : (0 : Rat) < δ := by
    unfold δ
    rw [Rat.div_def]
    exact rat_mul_pos (by decide) (rat_inv_pos (rat_mul_pos h2pos hpow_pos))
  have hev : SeqEventuallyGeAbs (fun M => evalIntPoly cs ((liouvilleCauchy b hb).seq M)) δ := by
    refine ⟨K + 1, fun M hM => ?_⟩
    change δ ≤ ratAbs (evalIntPoly cs (liouvilleSeq b M))
    rcases liouvilleSeq_in_unit hb M with ⟨hM0, hM1⟩
    rcases liouvilleSeq_in_unit hb K with ⟨hK0, hK1⟩
    have hlip := evalIntPoly_lipschitz_on_unit cs hM0 hM1 hK0 hK1
    rcases liouvilleSeq_tail_bounds hb (K := K) (M := M) (by omega) with ⟨ht_lo, ht_hi⟩
    have hpos_diff : (0 : Rat) ≤ liouvilleSeq b M - liouvilleSeq b K := by
      have hp : (0 : Rat) < ((b ^ factNat (K + 1) : Nat) : Rat) :=
        rat_natCast_pos (Nat.pow_pos (by omega))
      have h1 : (0 : Rat) < (1 : Rat) / ((b ^ factNat (K + 1) : Nat) : Rat) := by
        rw [Rat.div_def]; have hi := rat_inv_pos hp; grind
      grind
    rw [ratAbs_of_nonneg hpos_diff] at hlip
    have hdiff_le : ratAbs (evalIntPoly cs (liouvilleSeq b M) - evalIntPoly cs (liouvilleSeq b K)) ≤
        ((L : Nat) : Rat) * ((2 : Rat) / ((b ^ factNat (K + 1) : Nat) : Rat)) :=
      Rat.le_trans hlip (Rat.mul_le_mul_of_nonneg_left ht_hi (Rat.natCast_le_natCast.mpr (Nat.zero_le L)))
    have hBk_gt_4L : 4 * L ≤ Bk := by
      have hK_ge : cs.length + d + 4 * L + 4 ≤ K := hK₁
      have h1 : 2 * K ≤ b ^ factNat K := by
        have hk_pos : K = (K - 1) + 1 := by omega
        rw [hk_pos]
        exact two_mul_succ_le_pow_fact hb (K - 1)
      have h2 : 4 * L ≤ 2 * K := by omega
      exact Nat.le_trans h2 h1
    have hfact_dom : factNat K + factNat K * d ≤ factNat (K + 1) := by
      rw [factNat_succ_eq]
      have hd1 : d + 1 ≤ K + 1 := by omega
      have hm := Nat.mul_le_mul_right (factNat K) hd1
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm d (factNat K), Nat.add_comm] at hm
      exact hm
    have hpow_dom_nat : (4 * L) * (Bk ^ d) ≤ b ^ factNat (K + 1) := by
      have hp1 : Bk * (Bk ^ d) ≤ b ^ factNat (K + 1) := by
        have heq_pow : Bk * (Bk ^ d) = b ^ (factNat K + factNat K * d) := by
          unfold Bk
          rw [← Nat.pow_mul, ← Nat.pow_add]
        rw [heq_pow]
        by_cases he : factNat K + factNat K * d = factNat (K + 1)
        · rw [he]; exact Nat.le_refl _
        · exact Nat.le_of_lt (nat_pow_lt_pow_right (by omega) (by omega))
      exact Nat.le_trans (Nat.mul_le_mul_right (Bk ^ d) hBk_gt_4L) hp1
    have hpow_dom_rat : (4 : Rat) * ((L : Nat) : Rat) * ratPow ((Bk : Nat) : Rat) d ≤
        ((b ^ factNat (K + 1) : Nat) : Rat) := by
      rw [← natCast_pow_eq_ratPow Bk d]
      have hc : ((((4 * L) * (Bk ^ d) : Nat) : Rat)) =
          (4 : Rat) * ((L : Nat) : Rat) * (((Bk ^ d : Nat) : Rat)) := by
        rw [Rat.natCast_mul, Rat.natCast_mul]; rfl
      rw [← hc]
      exact Rat.natCast_le_natCast.mpr hpow_dom_nat
    have hpert_le_δ : ((L : Nat) : Rat) * ((2 : Rat) / ((b ^ factNat (K + 1) : Nat) : Rat)) ≤ δ := by
      have hp_next : (0 : Rat) < ((b ^ factNat (K + 1) : Nat) : Rat) :=
        rat_natCast_pos (Nat.pow_pos (by omega))
      have heq_div : ((L : Nat) : Rat) * ((2 : Rat) / ((b ^ factNat (K + 1) : Nat) : Rat)) =
          ((2 : Rat) * ((L : Nat) : Rat)) / ((b ^ factNat (K + 1) : Nat) : Rat) := by
        simp only [Rat.div_def]; grind
      rw [heq_div]
      apply rat_div_le_of_le_mul hp_next
      unfold δ
      rw [Rat.div_def]
      have h2B_pos : (0 : Rat) < (2 : Rat) * ratPow ((Bk : Nat) : Rat) d :=
        rat_mul_pos h2pos hpow_pos
      have hm := Rat.mul_le_mul_of_nonneg_left hpow_dom_rat
        (show (0 : Rat) ≤ (1 : Rat) * ((2 : Rat) * ratPow ((Bk : Nat) : Rat) d)⁻¹ by
          have hi := rat_inv_pos h2B_pos; grind)
      have hcan : (1 : Rat) * ((2 : Rat) * ratPow ((Bk : Nat) : Rat) d)⁻¹ *
          ((4 : Rat) * ((L : Nat) : Rat) * ratPow ((Bk : Nat) : Rat) d) =
          (2 : Rat) * ((L : Nat) : Rat) := by
        have hc := Rat.inv_mul_cancel ((2 : Rat) * ratPow ((Bk : Nat) : Rat) d) (by grind)
        calc (1 : Rat) * ((2 : Rat) * ratPow ((Bk : Nat) : Rat) d)⁻¹ *
              ((4 : Rat) * ((L : Nat) : Rat) * ratPow ((Bk : Nat) : Rat) d)
            = ((2 : Rat) * ((L : Nat) : Rat)) *
              (((2 : Rat) * ratPow ((Bk : Nat) : Rat) d)⁻¹ *
                ((2 : Rat) * ratPow ((Bk : Nat) : Rat) d)) := by grind
          _ = (2 : Rat) * ((L : Nat) : Rat) := by rw [hc]; grind
      rw [hcan] at hm
      exact hm
    have hrev : ratAbs (evalIntPoly cs (liouvilleSeq b K)) ≤
        ratAbs (evalIntPoly cs (liouvilleSeq b M)) +
          ratAbs (evalIntPoly cs (liouvilleSeq b M) - evalIntPoly cs (liouvilleSeq b K)) := by
      have hsplit : evalIntPoly cs (liouvilleSeq b K) =
          evalIntPoly cs (liouvilleSeq b M) +
            (-(evalIntPoly cs (liouvilleSeq b M) - evalIntPoly cs (liouvilleSeq b K))) := by grind
      have ht := ratAbs_add (evalIntPoly cs (liouvilleSeq b M))
        (-(evalIntPoly cs (liouvilleSeq b M) - evalIntPoly cs (liouvilleSeq b K)))
      rw [← hsplit, ratAbs_neg] at ht
      exact ht
    have htwo_δ : δ + δ = (1 : Rat) / ratPow ((Bk : Nat) : Rat) d := by
      unfold δ
      have h2inv : (2 : Rat) * (2 : Rat)⁻¹ = 1 := Rat.mul_inv_cancel 2 (by decide)
      simp only [Rat.div_def]
      rw [rat_inv_mul_distrib (by decide) (by grind) (by grind)]
      calc 1 * ((2 : Rat)⁻¹ * (ratPow ((Bk : Nat) : Rat) d)⁻¹) +
            1 * ((2 : Rat)⁻¹ * (ratPow ((Bk : Nat) : Rat) d)⁻¹)
          = ((2 : Rat) * (2 : Rat)⁻¹) * (ratPow ((Bk : Nat) : Rat) d)⁻¹ := by grind
        _ = 1 * (ratPow ((Bk : Nat) : Rat) d)⁻¹ := by rw [h2inv]
    have h1 : (1 : Rat) / ratPow ((Bk : Nat) : Rat) d ≤
        ratAbs (evalIntPoly cs (liouvilleSeq b K)) := hlo_sK
    have h2 := Rat.le_trans hdiff_le hpert_le_δ
    rw [← htwo_δ] at h1
    grind
  exact not_tendsToZero_of_eventuallyGeAbs hδ_pos hev htends

/-- Cleared numerator bound `liouvilleClearedNat b K ≤ b ^ factNat K` for `2 ≤ b`. -/
theorem liouvilleClearedNat_le_pow {b : Nat} (hb : 2 ≤ b) (K : Nat) :
    liouvilleClearedNat b K ≤ b ^ factNat K := by
  have h1 := (liouvilleSeq_in_unit hb K).2
  rw [liouvilleSeq_eq_div (by omega) K] at h1
  have hp : (0 : Rat) < ((b ^ factNat K : Nat) : Rat) := rat_natCast_pos (Nat.pow_pos (by omega))
  have hm := rat_mul_le_mul_of_nonneg_right h1 (show (0 : Rat) ≤ ((b ^ factNat K : Nat) : Rat) by grind)
  have hl : (((liouvilleClearedNat b K : Nat) : Rat) / ((b ^ factNat K : Nat) : Rat)) *
      ((b ^ factNat K : Nat) : Rat) = ((liouvilleClearedNat b K : Nat) : Rat) := by
    rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ (by grind)]
    grind
  rw [hl] at hm
  have hr : (1 : Rat) * ((b ^ factNat K : Nat) : Rat) = ((b ^ factNat K : Nat) : Rat) := by grind
  rw [hr] at hm
  exact Rat.natCast_le_natCast.mp hm

/-- Degree-1 super-polynomial Mahler approximation of `liouvilleCauchy b`:
`∀ w : Nat, ¬ MahlerUpperBound (liouvilleCauchy b hb) 1 w`. -/
theorem liouvilleCauchy_not_mahler_deg1_bounded {b : Nat} (hb : 2 ≤ b) (w : Nat) :
    ¬ MahlerUpperBound (liouvilleCauchy b hb) 1 w := by
  rintro ⟨c, hc_pos, hbound⟩
  let cInvNat : Nat := ((1 : Rat) / c).num.natAbs + 1
  let K : Nat := w + 2 * cInvNat + 3
  let qK : Nat := b ^ factNat K
  let pK : Nat := liouvilleClearedNat b K
  have hK_ge3 : 3 ≤ K := by unfold K; omega
  have hK_ge_w2 : w + 2 ≤ K + 1 := by unfold K; omega
  have hK_ge_c : 2 * cInvNat + 2 ≤ 2 * K := by unfold K; omega
  have hdeg : polyDeg [-(pK : Int), (qK : Int)] ≤ 1 := by
    rw [polyDeg_pair]
    exact Nat.le_refl 1
  have hqK_pos : 0 < qK := Nat.pow_pos (by omega)
  have hqK_rpos : (0 : Rat) < ((qK : Nat) : Rat) := rat_natCast_pos hqK_pos
  have hP_nz : IntPolyNonZero [-(pK : Int), (qK : Int)] := by
    intro hz
    have h1 := hz 1
    change (qK : Rat) = 0 at h1
    grind
  have heval_sM : ∀ M : Nat, evalIntPoly [-(pK : Int), (qK : Int)] (liouvilleSeq b M) =
      ((qK : Nat) : Rat) * (liouvilleSeq b M - liouvilleSeq b K) := by
    intro M
    rw [evalIntPoly_pair]
    have hsK := liouvilleSeq_eq_div (b := b) (by omega) K
    have hmul : ((qK : Nat) : Rat) * liouvilleSeq b K = ((pK : Nat) : Rat) := by
      rw [hsK]
      change ((qK : Nat) : Rat) * (((pK : Nat) : Rat) / ((qK : Nat) : Rat)) = _
      rw [Rat.div_def]
      have hc1 := Rat.mul_inv_cancel (((qK : Nat) : Rat)) (by grind)
      calc ((qK : Nat) : Rat) * (((pK : Nat) : Rat) * ((qK : Nat) : Rat)⁻¹)
          = (((qK : Nat) : Rat) * ((qK : Nat) : Rat)⁻¹) * ((pK : Nat) : Rat) := by grind
        _ = ((pK : Nat) : Rat) := by rw [hc1]; grind
    have hcn : (((-(pK : Int) : Int) : Rat)) = -((pK : Nat) : Rat) := by
      rw [Rat.intCast_neg]; rfl
    have hcq : (((qK : Int) : Rat)) = ((qK : Nat) : Rat) := rfl
    rw [hcn, hcq]
    grind
  have hnot0 : ¬ SeqTendsToZero
      (fun M => evalIntPoly [-(pK : Int), (qK : Int)] ((liouvilleCauchy b hb).seq M)) := by
    let δ₀ : Rat := ((qK : Nat) : Rat) * ((1 : Rat) / ((b ^ factNat (K + 1) : Nat) : Rat))
    have hp2 := rat_natCast_pos (Nat.pow_pos (a := b) (n := factNat (K + 1)) (by omega))
    have hδ₀_pos : (0 : Rat) < δ₀ := by
      unfold δ₀
      rw [Rat.div_def]
      exact rat_mul_pos hqK_rpos (by have hi := rat_inv_pos hp2; grind)
    apply not_tendsToZero_of_eventuallyGeAbs hδ₀_pos
    refine ⟨K + 1, fun M hM => ?_⟩
    change δ₀ ≤ ratAbs (evalIntPoly [-(pK : Int), (qK : Int)] (liouvilleSeq b M))
    rw [heval_sM M]
    rcases liouvilleSeq_tail_bounds hb (K := K) (M := M) (by omega) with ⟨hlo, _⟩
    have hdiff_nn : (0 : Rat) ≤ liouvilleSeq b M - liouvilleSeq b K := by
      have h1 : (0 : Rat) < (1 : Rat) / ((b ^ factNat (K + 1) : Nat) : Rat) := by
        rw [Rat.div_def]; have hi := rat_inv_pos hp2; grind
      grind
    rw [ratAbs_mul, ratAbs_of_nonneg (by grind), ratAbs_of_nonneg hdiff_nn]
    exact Rat.mul_le_mul_of_nonneg_left hlo (by grind)
  rcases hbound [-(pK : Int), (qK : Int)] hdeg hP_nz hnot0 with ⟨N₀, hN₀⟩
  let M := Nat.max N₀ (K + 1)
  have hKM : K < M := by
    have hle : K + 1 ≤ M := Nat.le_max_right N₀ (K + 1)
    omega
  have hlower : c / ratPow ((intPolyHeight [-(pK : Int), (qK : Int)] : Nat) : Rat) w ≤
      ratAbs (evalIntPoly [-(pK : Int), (qK : Int)] (liouvilleSeq b M)) :=
    hN₀ M (Nat.le_max_left N₀ (K + 1))
  have hH_eq : intPolyHeight [-(pK : Int), (qK : Int)] = qK := by
    change Nat.max (-(pK : Int)).natAbs (Nat.max ((qK : Int)).natAbs 1) = qK
    rw [Int.natAbs_neg]
    have hp_abs : ((pK : Int)).natAbs = pK := rfl
    have hq_abs : ((qK : Int)).natAbs = qK := rfl
    rw [hp_abs, hq_abs]
    have hp_le_q : pK ≤ qK := liouvilleClearedNat_le_pow hb K
    have hm1 : Nat.max qK 1 = qK := by
      have hd : Nat.max qK 1 = if qK ≤ 1 then 1 else qK := rfl
      rw [hd]; split <;> omega
    rw [hm1]
    have hm2 : Nat.max pK qK = qK := by
      have hd : Nat.max pK qK = if pK ≤ qK then qK else pK := rfl
      rw [hd]; simp [hp_le_q]
    exact hm2
  rw [hH_eq, heval_sM M] at hlower
  rcases liouvilleSeq_tail_bounds hb hKM with ⟨_, hhi⟩
  have hp2 := rat_natCast_pos (Nat.pow_pos (a := b) (n := factNat (K + 1)) (by omega))
  have hdiff_nn : (0 : Rat) ≤ liouvilleSeq b M - liouvilleSeq b K := by
    have hlt := liouvilleSeq_strictMono (b := b) (by omega) hKM
    grind
  rw [ratAbs_mul, ratAbs_of_nonneg (by grind), ratAbs_of_nonneg hdiff_nn] at hlower
  have hupper : ((qK : Nat) : Rat) * (liouvilleSeq b M - liouvilleSeq b K) ≤
      ((qK : Nat) : Rat) * ((2 : Rat) / ((b ^ factNat (K + 1) : Nat) : Rat)) :=
    Rat.mul_le_mul_of_nonneg_left hhi (by grind)
  have hpow_dom : qK * (qK * (qK ^ w)) ≤ b ^ factNat (K + 1) := by
    have heq_lhs : qK * (qK * (qK ^ w)) = b ^ (factNat K + (factNat K + factNat K * w)) := by
      change b ^ factNat K * (b ^ factNat K * (b ^ factNat K) ^ w) = _
      rw [← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_add]
    rw [heq_lhs]
    have hexp_le : factNat K + (factNat K + factNat K * w) ≤ factNat (K + 1) := by
      rw [factNat_succ_eq K]
      have hm := Nat.mul_le_mul_right (factNat K) hK_ge_w2
      have hdist : (w + 2) * factNat K = factNat K + (factNat K + factNat K * w) := by
        have hw2_eq : w + 2 = 1 + (1 + w) := by omega
        rw [hw2_eq, Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.mul_comm w (factNat K)]
      rw [← hdist]
      exact hm
    by_cases he : factNat K + (factNat K + factNat K * w) = factNat (K + 1)
    · rw [he]; exact Nat.le_refl _
    · exact Nat.le_of_lt (nat_pow_lt_pow_right (by omega) (by omega))
  have hqK_gt : 2 * cInvNat + 2 ≤ qK := by
    have h1 : 2 * K ≤ b ^ factNat K := by
      have hk : K = (K - 1) + 1 := by omega
      rw [hk]
      exact two_mul_succ_le_pow_fact hb (K - 1)
    exact Nat.le_trans hK_ge_c h1
  have hcInv_ge : (1 : Rat) / c ≤ ((cInvNat : Nat) : Rat) := by
    have h1 := rat_le_num_natAbs ((1 : Rat) / c)
    have h2 : ((((1 : Rat) / c).num.natAbs : Nat) : Rat) ≤ ((cInvNat : Nat) : Rat) :=
      Rat.natCast_le_natCast.mpr (Nat.le_succ _)
    exact Rat.le_trans h1 h2
  have htwo_lt_cqK : (2 : Rat) < c * ((qK : Nat) : Rat) := by
    have hmul_c := Rat.mul_le_mul_of_nonneg_left hcInv_ge (show (0 : Rat) ≤ c by grind)
    have hcan : c * ((1 : Rat) / c) = 1 := by
      rw [Rat.div_def]
      have hc1 := Rat.mul_inv_cancel c (by grind)
      grind
    rw [hcan] at hmul_c
    have hq_rat : (2 : Rat) * ((cInvNat : Nat) : Rat) + 2 ≤ ((qK : Nat) : Rat) := by
      have hc1 : (((2 * cInvNat + 2 : Nat) : Rat)) = (2 : Rat) * ((cInvNat : Nat) : Rat) + 2 := by
        rw [Rat.natCast_add, Rat.natCast_mul]; rfl
      rw [← hc1]
      exact Rat.natCast_le_natCast.mpr hqK_gt
    have hmul_q := Rat.mul_le_mul_of_nonneg_left hq_rat (show (0 : Rat) ≤ c by grind)
    grind
  have hcomb : c / ratPow ((qK : Nat) : Rat) w ≤
      ((qK : Nat) : Rat) * ((2 : Rat) / ((b ^ factNat (K + 1) : Nat) : Rat)) :=
    Rat.le_trans hlower hupper
  have hpow_dom_rat : ((qK : Nat) : Rat) * (((qK : Nat) : Rat) * ratPow ((qK : Nat) : Rat) w) ≤
      ((b ^ factNat (K + 1) : Nat) : Rat) := by
    rw [← natCast_pow_eq_ratPow qK w]
    have hc : (((qK * (qK * (qK ^ w)) : Nat) : Rat)) =
        ((qK : Nat) : Rat) * (((qK : Nat) : Rat) * (((qK ^ w : Nat) : Rat))) := by
      rw [Rat.natCast_mul, Rat.natCast_mul]
    rw [← hc]
    exact Rat.natCast_le_natCast.mpr hpow_dom
  have hpoww_pos : (0 : Rat) < ratPow ((qK : Nat) : Rat) w := ratPow_pos hqK_rpos w
  have hrhs_le : ((qK : Nat) : Rat) * ((2 : Rat) / ((b ^ factNat (K + 1) : Nat) : Rat)) ≤
      ((2 : Rat) / ((qK : Nat) : Rat)) / ratPow ((qK : Nat) : Rat) w := by
    have heq1 : ((qK : Nat) : Rat) * ((2 : Rat) / ((b ^ factNat (K + 1) : Nat) : Rat)) =
        ((2 : Rat) * ((qK : Nat) : Rat)) / ((b ^ factNat (K + 1) : Nat) : Rat) := by
      simp only [Rat.div_def]; grind
    rw [heq1]
    apply rat_div_le_of_le_mul hp2
    simp only [Rat.div_def]
    have hi1 := rat_inv_pos hqK_rpos
    have hi2 := rat_inv_pos hpoww_pos
    have hcoeff_nn : (0 : Rat) ≤ ((2 : Rat) * ((qK : Nat) : Rat)⁻¹) * (ratPow ((qK : Nat) : Rat) w)⁻¹ :=
      Rat.mul_nonneg (Rat.mul_nonneg (by decide) (by grind)) (by grind)
    have hm := Rat.mul_le_mul_of_nonneg_left hpow_dom_rat hcoeff_nn
    have hcan : (((2 : Rat) * ((qK : Nat) : Rat)⁻¹) * (ratPow ((qK : Nat) : Rat) w)⁻¹) *
        (((qK : Nat) : Rat) * (((qK : Nat) : Rat) * ratPow ((qK : Nat) : Rat) w)) =
        (2 : Rat) * ((qK : Nat) : Rat) := by
      have hc1 := Rat.inv_mul_cancel (((qK : Nat) : Rat)) (by grind)
      have hc2 := Rat.inv_mul_cancel (ratPow ((qK : Nat) : Rat) w) (by grind)
      calc (((2 : Rat) * ((qK : Nat) : Rat)⁻¹) * (ratPow ((qK : Nat) : Rat) w)⁻¹) *
            (((qK : Nat) : Rat) * (((qK : Nat) : Rat) * ratPow ((qK : Nat) : Rat) w))
          = ((2 : Rat) * ((qK : Nat) : Rat)) *
            ((((qK : Nat) : Rat)⁻¹ * ((qK : Nat) : Rat)) *
              ((ratPow ((qK : Nat) : Rat) w)⁻¹ * ratPow ((qK : Nat) : Rat) w)) := by grind
        _ = (2 : Rat) * ((qK : Nat) : Rat) := by rw [hc1, hc2]; grind
    rw [hcan] at hm
    exact hm
  have hc_le_2div : c / ratPow ((qK : Nat) : Rat) w ≤
      ((2 : Rat) / ((qK : Nat) : Rat)) / ratPow ((qK : Nat) : Rat) w :=
    Rat.le_trans hcomb hrhs_le
  have hm_w := rat_mul_le_mul_of_nonneg_right hc_le_2div
    (show (0 : Rat) ≤ ratPow ((qK : Nat) : Rat) w by grind)
  have hl1 : (c / ratPow ((qK : Nat) : Rat) w) * ratPow ((qK : Nat) : Rat) w = c := by
    rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ (by grind)]; grind
  have hr1 : (((2 : Rat) / ((qK : Nat) : Rat)) / ratPow ((qK : Nat) : Rat) w) *
      ratPow ((qK : Nat) : Rat) w = (2 : Rat) / ((qK : Nat) : Rat) := by
    rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ (by grind)]; grind
  rw [hl1, hr1] at hm_w
  have hm_q := rat_mul_le_mul_of_nonneg_right hm_w (show (0 : Rat) ≤ ((qK : Nat) : Rat) by grind)
  have hr2 : ((2 : Rat) / ((qK : Nat) : Rat)) * ((qK : Nat) : Rat) = 2 := by
    rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ (by grind)]; grind
  rw [hr2] at hm_q
  grind

/-- **Unconditional Existence of Mahler `U₁`-Numbers (`liouvilleCauchy_is_mahler_U1`)**:
For every integer base `b ≥ 2`, `liouvilleCauchy b hb` belongs to `IsMahlerUm · 1` and `IsMahlerU`. -/
theorem liouvilleCauchy_is_mahler_U1 {b : Nat} (hb : 2 ≤ b) :
    IsMahlerUm (liouvilleCauchy b hb) 1 ∧ IsMahlerU (liouvilleCauchy b hb) := by
  have hum : IsMahlerUm (liouvilleCauchy b hb) 1 := by
    refine ⟨liouvilleCauchy_transcendental hb, Nat.le_refl 1, ?_, ?_⟩
    · intro n hn1 hlt
      omega
    · exact liouvilleCauchy_not_mahler_deg1_bounded hb
  exact ⟨hum, isMahlerU_of_isMahlerUm hum⟩

/-- **Mahler's `U`-Class is Non-Empty (`mahler_U_nonempty`)**. -/
theorem mahler_U_nonempty : ∃ ξ : CauchyReal, IsMahlerUm ξ 1 ∧ IsMahlerU ξ :=
  ⟨liouvilleCauchy 2 (by decide), liouvilleCauchy_is_mahler_U1 (b := 2) (by decide)⟩

/-! ### 4. Paranoid Negative Control -/

/-- **Negative Control (`user:math-conjecture-audit` Witness)**:
Dropping lacunarity (e.g. the geometric limit `∑_{j=1}^∞ 2^{-j} = 1`, represented as
`CauchyReal.ofRat 1`) collapses the number into `IsMahlerA` with `MahlerUpperBound · 1 0`,
and **cannot** belong to `IsMahlerU`. -/
theorem control_nonlacunary_limit_is_mahler_A_not_U :
    IsMahlerA (CauchyReal.ofRat 1) ∧
    MahlerUpperBound (CauchyReal.ofRat 1) 1 0 ∧
    ¬ IsMahlerU (CauchyReal.ofRat 1) := by
  rcases rat_is_mahler_A_and_order_zero 1 with ⟨hA, hord⟩
  refine ⟨hA, hord 1, ?_⟩
  intro hU
  exact (mahler_classes_pairwise_disjoint (CauchyReal.ofRat 1)).2.2.1 ⟨hA, hU⟩

end DiophantineParanoid.Transcendental
