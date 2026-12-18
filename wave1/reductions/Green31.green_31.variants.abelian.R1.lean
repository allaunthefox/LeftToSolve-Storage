import FormalConjectures.GreensOpenProblems.«31»

-- Problem: Ben Green's Open Problem 31 (finite commutative groups variant)
-- Checked Sylow 2-primary / 2-torsion-free decomposition into H1 (strict IsSidon on 2-torsion-free
-- groups at constant 0.02) and H2 (twisted 2-primary lift across 2^k-torsion to A x B at 0.01).

namespace OMA.R_Green31_green_31_variants_abelian_R1

/-- `H1`: Every finite commutative group `B` on which doubling `b ↦ b + b` is injective
(equivalently, every finite commutative group of odd order, where `Green31.IsGroupSidon` and
strict `IsSidon` coincide) admits a strict `IsSidon` subset `T` satisfying `|B| <= 2500 * |T|^2`
(i.e. `0.02 * sqrt(|B|) <= |T|`). -/
def H1 : Prop :=
  ∀ (B : Type) [AddCommGroup B] [Fintype B],
    Function.Injective (fun b : B ↦ b + b) →
      ∃ T : Finset B, IsSidon (T : Set B) ∧
        Fintype.card B ≤ 2500 * T.card ^ 2

/-- `H2`: For every finite `2^k`-torsion commutative group `A` and every finite `2`-torsion-free
commutative group `B` equipped with a strict `IsSidon` subset `T` of size `|B| <= 2500 * |T|^2`,
the product `A × B` admits a Babai-Sos `Green31.IsGroupSidon` subset `S` satisfying
`|A × B| <= 10000 * |S|^2` (i.e. `0.01 * sqrt(|A × B|) <= |S|`).
Note: `H2` deliberately avoids the false Cartesian product `S_A × T` (which contains mixed-swap
rectangles whenever `|S_A| >= 2` and `|T| >= 2`) and isolates the genuine coprime/2-Sylow lift. -/
def H2 : Prop :=
  ∀ (A B : Type) [AddCommGroup A] [Fintype A] [AddCommGroup B] [Fintype B],
    (∃ k : ℕ, ∀ a : A, (2 ^ k) • a = 0) →
    Function.Injective (fun b : B ↦ b + b) →
    (∃ T : Finset B, IsSidon (T : Set B) ∧ Fintype.card B ≤ 2500 * T.card ^ 2) →
      ∃ S : Finset (A × B), Green31.IsGroupSidon (S : Set (A × B)) ∧
        Fintype.card (A × B) ≤ 10000 * S.card ^ 2

lemma split_two_pow : ∀ n : ℕ, 0 < n → ∃ k m : ℕ, n = 2 ^ k * m ∧ m % 2 = 1 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases hodd : n % 2 = 1
    · refine ⟨0, n, ?_, hodd⟩
      simp
    · have hhalf_pos : 0 < n / 2 := by omega
      have hhalf_lt : n / 2 < n := by omega
      rcases ih (n / 2) hhalf_lt hhalf_pos with ⟨k, m, hkm, hm⟩
      refine ⟨k + 1, m, ?_, hm⟩
      have h2 : n = 2 * (n / 2) := by omega
      rw [h2, hkm, Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc]

lemma nat_bezout_two_pow_odd (k m : ℕ) (hm : m % 2 = 1) :
    ∃ u v q : ℕ, u * 2 ^ k + v * m = q * (2 ^ k * m) + 1 := by
  induction k with
  | zero =>
    exact ⟨1, 0, 0, by simp⟩
  | succ k ih =>
    rcases ih with ⟨u, v, q, hEq⟩
    have hStep1 : ∃ u1 v1 q1 : ℕ, u1 * 2 ^ (k + 1) + v1 * m = q1 * (2 ^ k * m) + 1 := by
      by_cases hu : u % 2 = 0
      · refine ⟨u / 2, v, q, ?_⟩
        rw [Nat.pow_succ, ← Nat.mul_assoc]
        have hu2 : u / 2 * 2 = u := by omega
        rw [Nat.mul_right_comm (u / 2) (2 ^ k) 2, hu2]
        exact hEq
      · refine ⟨(u + m) / 2, v, q + 1, ?_⟩
        rw [Nat.pow_succ, ← Nat.mul_assoc]
        have hum2 : (u + m) / 2 * 2 = u + m := by omega
        rw [Nat.mul_right_comm ((u + m) / 2) (2 ^ k) 2, hum2]
        have hlin : (u + m) * 2 ^ k + v * m = (u * 2 ^ k + v * m) + 2 ^ k * m := by
          rw [Nat.add_mul, Nat.mul_comm m (2 ^ k), Nat.add_right_comm]
        rw [hlin, hEq, Nat.succ_mul]
        omega
    rcases hStep1 with ⟨u1, v1, q1, hEq1⟩
    by_cases hq : q1 % 2 = 0
    · refine ⟨u1, v1, q1 / 2, ?_⟩
      have hq2 : q1 / 2 * (2 ^ (k + 1) * m) = q1 * (2 ^ k * m) := by
        rw [Nat.pow_succ, Nat.mul_assoc (2 ^ k) 2 m, Nat.mul_left_comm (2 ^ k) 2 m,
            ← Nat.mul_assoc (q1 / 2) 2 (2 ^ k * m)]
        have hq_div : q1 / 2 * 2 = q1 := by omega
        rw [hq_div]
      rw [hq2]
      exact hEq1
    · refine ⟨u1, v1 + 2 ^ k, (q1 + 1) / 2, ?_⟩
      have hq2 : (q1 + 1) / 2 * (2 ^ (k + 1) * m) = (q1 + 1) * (2 ^ k * m) := by
        rw [Nat.pow_succ, Nat.mul_assoc (2 ^ k) 2 m, Nat.mul_left_comm (2 ^ k) 2 m,
            ← Nat.mul_assoc ((q1 + 1) / 2) 2 (2 ^ k * m)]
        have hq_div : (q1 + 1) / 2 * 2 = q1 + 1 := by omega
        rw [hq_div]
      rw [hq2, Nat.add_mul v1 (2 ^ k) m, ← Nat.add_assoc, hEq1, Nat.succ_mul]
      omega

lemma card_nsmul_zero {G : Type} [AddCommGroup G] [Fintype G] (x : G) :
    Fintype.card G • x = 0 := by
  rw [← Nat.card_eq_fintype_card, card_nsmul_eq_zero']

lemma sub_coe_nsmul {G : Type} [AddCommGroup G] (H : AddSubgroup G) (n : ℕ) (x : H) :
    ((n • x : H) : G) = n • (x : G) := by
  induction n with
  | zero =>
    rw [zero_smul ℕ, zero_smul ℕ, AddSubgroup.coe_zero]
  | succ n ih =>
    rw [add_smul, one_smul ℕ, AddSubgroup.coe_add, ih, add_smul, one_smul ℕ]

lemma double_inj_of_odd_torsion {B : Type} [AddCommGroup B]
    (m : ℕ) (hm : m % 2 = 1) (htor : ∀ b : B, m • b = 0) :
    Function.Injective (fun b : B ↦ b + b) := by
  intro x y hxy
  have h2 : (2 : ℕ) • (x - y) = 0 := by
    rw [two_nsmul, ← add_sub_add_comm x x y y]
    exact sub_eq_zero.mpr hxy
  have hm_eq : m = (m / 2) * 2 + 1 := by omega
  have hmx : m • (x - y) = 0 := htor (x - y)
  rw [hm_eq, add_smul, mul_smul, h2, smul_zero, zero_add, one_smul ℕ] at hmx
  exact sub_eq_zero.mp hmx

lemma sylow_two_odd_split (G : Type) [AddCommGroup G] [Fintype G] :
    ∃ (A B : Type) (_ : AddCommGroup A) (_ : Fintype A) (_ : AddCommGroup B) (_ : Fintype B),
      (∃ k : ℕ, ∀ a : A, (2 ^ k) • a = 0) ∧
      Function.Injective (fun b : B ↦ b + b) ∧
      Nonempty (A × B ≃+ G) := by
  classical
  rcases split_two_pow (Fintype.card G) Fintype.card_pos with ⟨k, m, hcard, hm⟩
  rcases nat_bezout_two_pow_odd k m hm with ⟨u, v, q, hbez⟩
  let KA : AddSubgroup G := (nsmulAddMonoidHom (2 ^ k)).ker
  let KB : AddSubgroup G := (nsmulAddMonoidHom m).ker
  have hcard_tor : ∀ g : G, (2 ^ k * m) • g = 0 := by
    intro g
    rw [← hcard]
    exact card_nsmul_zero g
  have hA_mem : ∀ g : G, (v * m) • g ∈ KA := by
    intro g
    rw [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply, ← mul_smul,
        Nat.mul_left_comm (2 ^ k) v m, mul_smul, hcard_tor g, smul_zero]
  have hB_mem : ∀ g : G, (u * 2 ^ k) • g ∈ KB := by
    intro g
    have hmul : m * (u * 2 ^ k) = u * (2 ^ k * m) := by
      rw [Nat.mul_left_comm m u (2 ^ k), Nat.mul_comm m (2 ^ k)]
    rw [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply, ← mul_smul,
        hmul, mul_smul, hcard_tor g, smul_zero]
  have hA_tor : ∀ a : KA, (2 ^ k) • a = 0 := by
    intro a
    apply Subtype.ext
    rw [sub_coe_nsmul KA (2 ^ k) a, AddSubgroup.coe_zero]
    have ha : a.1 ∈ KA := a.2
    rw [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply] at ha
    exact ha
  have hB_tor : ∀ b : KB, m • b = 0 := by
    intro b
    apply Subtype.ext
    rw [sub_coe_nsmul KB m b, AddSubgroup.coe_zero]
    have hb : b.1 ∈ KB := b.2
    rw [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply] at hb
    exact hb
  refine ⟨KA, KB, inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨k, hA_tor⟩, double_inj_of_odd_torsion m hm hB_tor, ?_⟩
  refine ⟨{
    toFun := fun p ↦ p.1.1 + p.2.1
    invFun := fun g ↦ (⟨(v * m) • g, hA_mem g⟩, ⟨(u * 2 ^ k) • g, hB_mem g⟩)
    left_inv := by
      rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
      have ha0 : (2 ^ k) • a = 0 := by
        rw [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply] at ha
        exact ha
      have hb0 : m • b = 0 := by
        rw [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply] at hb
        exact hb
      apply Prod.ext
      · apply Subtype.ext
        dsimp
        rw [smul_add, mul_smul v m b, hb0, smul_zero, add_zero]
        have hau : (u * 2 ^ k) • a = 0 := by
          rw [mul_smul, ha0, smul_zero]
        calc (v * m) • a = (u * 2 ^ k) • a + (v * m) • a := by rw [hau, zero_add]
          _ = (u * 2 ^ k + v * m) • a := (add_smul _ _ _).symm
          _ = (q * (2 ^ k * m) + 1) • a := by rw [hbez]
          _ = q • ((2 ^ k * m) • a) + (1 : ℕ) • a := by rw [add_smul, mul_smul]
          _ = a := by rw [hcard_tor a, smul_zero, zero_add, one_smul ℕ]
      · apply Subtype.ext
        dsimp
        rw [smul_add, mul_smul u (2 ^ k) a, ha0, smul_zero, zero_add]
        have hbv : (v * m) • b = 0 := by
          rw [mul_smul, hb0, smul_zero]
        calc (u * 2 ^ k) • b = (u * 2 ^ k) • b + (v * m) • b := by rw [hbv, add_zero]
          _ = (u * 2 ^ k + v * m) • b := (add_smul _ _ _).symm
          _ = (q * (2 ^ k * m) + 1) • b := by rw [hbez]
          _ = q • ((2 ^ k * m) • b) + (1 : ℕ) • b := by rw [add_smul, mul_smul]
          _ = b := by rw [hcard_tor b, smul_zero, zero_add, one_smul ℕ]
    right_inv := by
      intro g
      dsimp
      calc (v * m) • g + (u * 2 ^ k) • g
          = (u * 2 ^ k) • g + (v * m) • g := add_comm _ _
        _ = (u * 2 ^ k + v * m) • g := (add_smul _ _ _).symm
        _ = (q * (2 ^ k * m) + 1) • g := by rw [hbez]
        _ = q • ((2 ^ k * m) • g) + (1 : ℕ) • g := by rw [add_smul, mul_smul]
        _ = g := by rw [hcard_tor g, smul_zero, zero_add, one_smul ℕ]
    map_add' := by
      rintro ⟨a1, b1⟩ ⟨a2, b2⟩
      have hfst : ((a1, b1) + (a2, b2)).1 = a1 + a2 := rfl
      have hsnd : ((a1, b1) + (a2, b2)).2 = b1 + b2 := rfl
      dsimp
      rw [hfst, hsnd, AddSubgroup.coe_add, AddSubgroup.coe_add]
      exact add_add_add_comm a1.1 a2.1 b1.1 b2.1
  }⟩

lemma sidon_map_equiv {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    (e : X ≃+ Y) (S : Finset X) (hS : Green31.IsGroupSidon (S : Set X)) :
    Green31.IsGroupSidon ((S.map e.toEquiv.toEmbedding : Finset Y) : Set Y) := by
  intro a b c d ha hb hc hd hsum
  simp only [Finset.coe_map, Equiv.coe_toEmbedding, Set.mem_image, Finset.mem_coe] at ha hb hc hd
  rcases ha with ⟨a', ha', rfl⟩
  rcases hb with ⟨b', hb', rfl⟩
  rcases hc with ⟨c', hc', rfl⟩
  rcases hd with ⟨d', hd', rfl⟩
  have hsum' : a' + b' = c' + d' := by
    apply e.injective
    simp only [map_add]
    exact hsum
  rcases hS ha' hb' hc' hd' hsum' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · exact Or.inr (Or.inr ⟨rfl, rfl⟩)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/052aae384babc286988973db5f57100fba00c07a/reductions/Green31.green_31.variants.abelian.R1.lean#L126-L130 (via LTS Wiki)
lemma size_of_square {n k : ℕ} (h : n ≤ 10000 * k ^ 2) :
    0.01 * Real.sqrt n ≤ (k : ℝ) := by
  have h' : (n : ℝ) ≤ 10000 * (k : ℝ) ^ 2 := by exact_mod_cast h
  have hs : Real.sqrt n ≤ 100 * (k : ℝ) := (Real.sqrt_le_iff).mpr ⟨by positivity, by nlinarith⟩
  linarith

theorem main : H1 → H2 → type_of% @Green31.green_31.variants.abelian := by
  intro h1 h2 G _ _
  rcases sylow_two_odd_split G with ⟨A, B, _, _, _, _, hA, hB, ⟨e⟩⟩
  have hT : ∃ T : Finset B, IsSidon (T : Set B) ∧ Fintype.card B ≤ 2500 * T.card ^ 2 :=
    h1 B hB
  rcases h2 A B hA hB hT with ⟨S, hSidon, hCard⟩
  refine ⟨S.map e.toEquiv.toEmbedding, sidon_map_equiv e S hSidon, ?_⟩
  rw [Finset.card_map]
  have hCardG : Fintype.card G = Fintype.card (A × B) :=
    (Fintype.card_congr e.toEquiv).symm
  rw [hCardG]
  exact size_of_square hCard

end OMA.R_Green31_green_31_variants_abelian_R1
