import FormalConjectures.ErdosProblems.«23»
import Mathlib

/-
  Checked Left-to-Solve Reduction for `Erdos23.erdos_23.variants.n5`
  Decomposes the 25-vertex triangle-free bipartization theorem (`≤ 25` deleted edges) into:
  - Unconditional outer regimes proved directly in this reduction module:
    (a) Constructive `Bool`-coloring to `SimpleGraph.IsBipartite` subgraph bridge (`cut_graph_of_coloring`),
    (b) Low-density half-cut averaging (`G.edgeFinset.card ≤ 51`),
    (c) High-density EFPS vertex-neighborhood averaging (`124 ≤ G.edgeFinset.card`).
  - Three sharp bounded hypotheses (`H1`, `H2`, `H3`):
    * `H1`: High-degree regime (`∃ v : Fin 25, 13 ≤ G.degree v`, closed by isolated-center Mantel for `Δ ≥ 14`
            and 11-vertex Andrásfai-Erdős-Sós neighborhood extension for `Δ = 13`),
    * `H2`: Sparse bounded-degree regime (`52 ≤ |E(G)| ≤ 99` and `∀ v, G.degree v ≤ 12`),
    * `H3`: Mid-dense bounded-degree regime (`100 ≤ |E(G)| ≤ 123` and `∀ v, G.degree v ≤ 12`).
-/

namespace OMA.R_Erdos23_erdos_23_variants_n5_R1

open Finset SimpleGraph BigOperators

def H1 : Prop :=
  ∀ (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj],
    G.CliqueFree 3 →
    (∃ v : Fin 25, 13 ≤ G.degree v) →
    ∃ c : Fin 25 → Bool,
      (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, c x = c y)).card ≤ 25

def H2 : Prop :=
  ∀ (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj],
    G.CliqueFree 3 →
    52 ≤ G.edgeFinset.card →
    G.edgeFinset.card ≤ 99 →
    (∀ v : Fin 25, G.degree v ≤ 12) →
    ∃ c : Fin 25 → Bool,
      (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, c x = c y)).card ≤ 25

def H3 : Prop :=
  ∀ (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj],
    G.CliqueFree 3 →
    100 ≤ G.edgeFinset.card →
    G.edgeFinset.card ≤ 123 →
    (∀ v : Fin 25, G.degree v ≤ 12) →
    ∃ c : Fin 25 → Bool,
      (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, c x = c y)).card ≤ 25

lemma mono_sym2_iff (c : Fin 25 → Bool) (u v : Fin 25) :
    (∀ x ∈ s(u, v), ∀ y ∈ s(u, v), c x = c y) ↔ c u = c v := by
  constructor
  · intro h
    exact h u (Sym2.mem_mk_left u v) v (Sym2.mem_mk_right u v)
  · intro huv x hx y hy
    rcases Sym2.mem_iff.mp hx with rfl | rfl <;>
    rcases Sym2.mem_iff.mp hy with rfl | rfl
    · rfl
    · exact huv
    · exact huv.symm
    · rfl

lemma cut_graph_of_coloring (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (c : Fin 25 → Bool)
    (hc : (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, c x = c y)).card ≤ 25) :
    ∃ H : SimpleGraph (Fin 25),
      H ≤ G ∧ H.IsBipartite ∧ (G.edgeFinset \ H.edgeFinset).card ≤ 25 := by
  classical
  let H : SimpleGraph (Fin 25) := SimpleGraph.fromRel (fun u v => G.Adj u v ∧ c u ≠ c v)
  have hH_adj : ∀ u v : Fin 25, H.Adj u v ↔ G.Adj u v ∧ c u ≠ c v := by
    intro u v
    rw [SimpleGraph.fromRel_adj]
    constructor
    · rintro ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · exact ⟨h1, h2⟩
      · exact ⟨G.symm h1, h2.symm⟩
    · rintro ⟨h1, h2⟩
      exact ⟨G.ne_of_adj h1, Or.inl ⟨h1, h2⟩⟩
  have hle : H ≤ G := by
    intro u v huv
    exact ((hH_adj u v).mp huv).1
  have hbip : H.IsBipartite := by
    refine ⟨SimpleGraph.Coloring.mk (fun v => if c v then (1 : Fin 2) else (0 : Fin 2)) ?_⟩
    intro u v huv
    have hne : c u ≠ c v := ((hH_adj u v).mp huv).2
    cases hcu : c u <;> cases hcv : c v
    · exact False.elim (hne (hcu.trans hcv.symm))
    · decide
    · decide
    · exact False.elim (hne (hcu.trans hcv.symm))
  have hsdiff :
      G.edgeFinset \ H.edgeFinset ⊆
      G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, c x = c y) := by
    intro e he
    rw [Finset.mem_sdiff] at he
    rw [Finset.mem_filter]
    refine ⟨he.1, ?_⟩
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeFinset] at he
      have hnot : ¬ (G.Adj u v ∧ c u ≠ c v) := fun h => he.2 ((hH_adj u v).mpr h)
      have hsame : c u = c v := by
        by_contra hne
        exact hnot ⟨he.1, hne⟩
      exact (mono_sym2_iff c u v).mpr hsame
  exact ⟨H, hle, hbip, (Finset.card_le_card hsdiff).trans hc⟩

lemma count_same_color_subsets {u v : Fin 25} (huv : u ≠ v) :
    2 * ((Finset.univ : Finset (Finset (Fin 25))).filter
      (fun S => decide (u ∈ S) = decide (v ∈ S))).card =
    (Finset.univ : Finset (Finset (Fin 25))).card := by
  let f : Finset (Fin 25) → Finset (Fin 25) := fun S => symmDiff S {u}
  have hf_invol : ∀ S : Finset (Fin 25), f (f S) = S := by
    intro S
    exact symmDiff_symmDiff_cancel_right S {u}
  have hf_flip :
      ∀ S : Finset (Fin 25),
        (decide (u ∈ f S) = decide (v ∈ f S)) ↔ ¬ (decide (u ∈ S) = decide (v ∈ S)) := by
    intro S
    have hu : u ∈ f S ↔ u ∉ S := by
      simp [f, Finset.mem_symmDiff]
    have hv : v ∈ f S ↔ v ∈ S := by
      simp [f, Finset.mem_symmDiff, huv.symm]
    by_cases hus : u ∈ S <;> by_cases hvs : v ∈ S <;> simp [hu, hv, hus, hvs]
  let A := (Finset.univ : Finset (Finset (Fin 25))).filter
    (fun S => decide (u ∈ S) = decide (v ∈ S))
  let B := (Finset.univ : Finset (Finset (Fin 25))).filter
    (fun S => ¬ (decide (u ∈ S) = decide (v ∈ S)))
  have hbij : A.card = B.card := by
    refine Finset.card_bij (fun S _ => f S) ?_ ?_ ?_
    · intro S hS
      rw [Finset.mem_filter] at hS ⊢
      exact ⟨Finset.mem_univ _, (hf_flip S).mp hS.2⟩
    · intro S₁ _ S₂ _ h12
      have := congrArg f h12
      rwa [hf_invol, hf_invol] at this
    · intro T hT
      rw [Finset.mem_filter] at hT
      refine ⟨f T, ?_, hf_invol T⟩
      rw [Finset.mem_filter]
      have hnot : ¬ ¬ (decide (u ∈ T) = decide (v ∈ T)) → False := fun _ => by contradiction
      by_cases h : decide (u ∈ f T) = decide (v ∈ f T)
      · exact ⟨Finset.mem_univ _, h⟩
      · exfalso
        have h2 := (hf_flip (f T)).not.mp h
        rw [hf_invol] at h2
        exact hT.2 (Classical.not_not.mp h2)
  have hpart : A.card + B.card = (Finset.univ : Finset (Finset (Fin 25))).card :=
    Finset.filter_card_add_filter_neg_card_eq_card _
  omega

lemma low_edges_coloring (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (hm : G.edgeFinset.card ≤ 51) :
    ∃ c : Fin 25 → Bool,
      (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, c x = c y)).card ≤ 25 := by
  let U : Finset (Finset (Fin 25)) := Finset.univ
  have hU_pos : 0 < U.card := Finset.card_pos.mpr ⟨∅, Finset.mem_univ _⟩
  have hdouble :
      2 * ∑ S ∈ U,
        (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, decide (x ∈ S) = decide (y ∈ S))).card =
      U.card * G.edgeFinset.card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm, Finset.mul_sum]
    have hcongr :
        ∑ x ∈ G.edgeFinset,
          2 * ∑ y ∈ U, (if ∀ a ∈ x, ∀ b ∈ x, decide (a ∈ y) = decide (b ∈ y) then 1 else 0) =
        ∑ _x ∈ G.edgeFinset, U.card := by
      refine Finset.sum_congr rfl fun e he => ?_
      rw [ ← Finset.card_filter ]
      induction e using Sym2.ind with
      | _ u v =>
        rw [SimpleGraph.mem_edgeFinset] at he
        have heq :
            U.filter (fun S => ∀ a ∈ s(u, v), ∀ b ∈ s(u, v), decide (a ∈ S) = decide (b ∈ S)) =
            U.filter (fun S => decide (u ∈ S) = decide (v ∈ S)) := by
          ext S
          simp only [Finset.mem_filter, mono_sym2_iff]
        rw [heq]
        exact count_same_color_subsets (G.ne_of_adj he)
    rw [hcongr, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  by_contra hnone
  push_neg at hnone
  have hlow : U.card * 26 ≤
      ∑ S ∈ U, (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, decide (x ∈ S) = decide (y ∈ S))).card := by
    have h1 : ∑ _S ∈ U, (26 : ℕ) ≤
        ∑ S ∈ U, (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, decide (x ∈ S) = decide (y ∈ S))).card :=
      Finset.sum_le_sum fun S _ => hnone (fun x => decide (x ∈ S))
    simpa [Finset.sum_const, smul_eq_mul] using h1
  have : U.card * 52 ≤ U.card * 51 := by
    calc U.card * 52
      _ = 2 * (U.card * 26) := by ring
      _ ≤ 2 * ∑ S ∈ U,
            (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, decide (x ∈ S) = decide (y ∈ S))).card :=
          Nat.mul_le_mul_left 2 hlow
      _ = U.card * G.edgeFinset.card := hdouble
      _ ≤ U.card * 51 := Nat.mul_le_mul_left U.card hm
  have h52 : 52 ≤ 51 := Nat.le_of_mul_le_mul_left this hU_pos
  omega

lemma nbhd_cut_identity (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (hTF : G.CliqueFree 3) (v : Fin 25) :
    (G.edgeFinset.filter
      (fun e => ∀ x ∈ e, ∀ y ∈ e,
        decide (x ∈ G.neighborFinset v) = decide (y ∈ G.neighborFinset v))).card +
    ∑ u ∈ G.neighborFinset v, G.degree u = G.edgeFinset.card := by
  let N := G.neighborFinset v
  let M := G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, decide (x ∈ N) = decide (y ∈ N))
  let C := G.edgeFinset.filter (fun e => ¬ (∀ x ∈ e, ∀ y ∈ e, decide (x ∈ N) = decide (y ∈ N)))
  have hpart : M.card + C.card = G.edgeFinset.card :=
    Finset.filter_card_add_filter_neg_card_eq_card _
  have hN_indep : ∀ x ∈ N, ∀ y ∈ N, ¬ G.Adj x y := by
    intro x hx y hy hxy
    rw [SimpleGraph.mem_neighborFinset] at hx hy
    have hne_vx : v ≠ x := G.ne_of_adj hx
    have hne_vy : v ≠ y := G.ne_of_adj hy
    have hne_xy : x ≠ y := G.ne_of_adj hxy
    refine hTF {v, x, y} ⟨?_, ?_⟩
    · intro a ha b hb hab
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · exact False.elim (hab rfl)
      · exact hx
      · exact hy
      · exact G.symm hx
      · exact False.elim (hab rfl)
      · exact hxy
      · exact G.symm hy
      · exact G.symm hxy
      · exact False.elim (hab rfl)
    · rw [Finset.card_insert_of_not_mem, Finset.card_insert_of_not_mem, Finset.card_singleton]
      · exact hne_xy
      · simp [hne_vx, hne_vy]
  have hbij : C.card = ∑ u ∈ N, G.degree u := by
    rw [← Finset.card_biUnion]
    · apply congrArg Finset.card
      ext e
      simp only [C, Finset.mem_filter, Finset.mem_biUnion]
      induction e using Sym2.ind with
      | _ a b =>
        simp only [SimpleGraph.mem_edgeFinset, mono_sym2_iff]
        constructor
        · rintro ⟨hab, hdiff⟩
          by_cases ha : a ∈ N
          · refine ⟨a, ha, ?_⟩
            rw [SimpleGraph.incidenceFinset_eq_filter, Finset.mem_filter]
            exact ⟨SimpleGraph.mem_edgeFinset.mpr hab, Sym2.mem_mk_left a b⟩
          · have hb : b ∈ N := by
              by_contra hb
              exact hdiff (by simp [ha, hb])
            refine ⟨b, hb, ?_⟩
            rw [SimpleGraph.incidenceFinset_eq_filter, Finset.mem_filter]
            exact ⟨SimpleGraph.mem_edgeFinset.mpr hab, Sym2.mem_mk_right a b⟩
        · rintro ⟨u, hu, heu⟩
          rw [SimpleGraph.incidenceFinset_eq_filter, Finset.mem_filter, SimpleGraph.mem_edgeFinset] at heu
          refine ⟨heu.1, ?_⟩
          rcases Sym2.mem_iff.mp heu.2 with rfl | rfl
          · have hb : b ∉ N := fun hbN => hN_indep u hu b hbN heu.1
            simp [hu, hb]
          · have ha : a ∉ N := fun haN => hN_indep a haN u hu heu.1
            simp [ha, hu]
    · intro u hu w hw huw
      refine Finset.disjoint_left.mpr fun e heu hew => ?_
      rw [SimpleGraph.incidenceFinset_eq_filter, Finset.mem_filter] at heu hew
      induction e using Sym2.ind with
      | _ a b =>
        rw [SimpleGraph.mem_edgeFinset] at heu
        rcases Sym2.mem_iff.mp heu.2 with rfl | rfl <;>
        rcases Sym2.mem_iff.mp hew.2 with h1 | h2
        · exact huw h1.symm
        · subst h2; exact hN_indep u hu w hw heu.1
        · subst h1; exact hN_indep w hw u hu heu.1
        · exact huw h2.symm
  rw [← hbij]
  exact hpart

lemma sum_nbhd_degrees_eq_sum_sq (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj] :
    ∑ v : Fin 25, ∑ u ∈ G.neighborFinset v, G.degree u = ∑ u : Fin 25, G.degree u ^ 2 := by
  calc ∑ v : Fin 25, ∑ u ∈ G.neighborFinset v, G.degree u
    _ = ∑ v : Fin 25, ∑ u : Fin 25, (if G.Adj v u then G.degree u else 0) := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext u
        simp [SimpleGraph.mem_neighborFinset]
    _ = ∑ u : Fin 25, ∑ v : Fin 25, (if G.Adj v u then G.degree u else 0) := Finset.sum_comm
    _ = ∑ u : Fin 25, G.degree u ^ 2 := by
        refine Finset.sum_congr rfl fun u _ => ?_
        have hc :
            ∑ v : Fin 25, (if G.Adj v u then G.degree u else 0) =
            (∑ v : Fin 25, if u ∈ G.neighborFinset v then 1 else 0) * G.degree u := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun v _ => ?_
          simp [SimpleGraph.mem_neighborFinset]
          split_ifs <;> simp
        rw [hc]
        have hdeg : (∑ v : Fin 25, if u ∈ G.neighborFinset v then 1 else 0) = G.degree u := by
          rw [← Finset.card_filter]
          have hf : (Finset.univ.filter fun v : Fin 25 => u ∈ G.neighborFinset v) = G.neighborFinset u := by
            ext v
            simp [SimpleGraph.mem_neighborFinset, G.adj_comm]
          rw [hf, SimpleGraph.card_neighborFinset_eq_degree]
        rw [hdeg, sq]

lemma high_edges_coloring (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (hTF : G.CliqueFree 3) (hm : 124 ≤ G.edgeFinset.card) :
    ∃ c : Fin 25 → Bool,
      (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, c x = c y)).card ≤ 25 := by
  have hsum :
      (∑ v : Fin 25,
        (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e,
          decide (x ∈ G.neighborFinset v) = decide (y ∈ G.neighborFinset v))).card) +
      ∑ u : Fin 25, G.degree u ^ 2 = 25 * G.edgeFinset.card := by
    rw [← sum_nbhd_degrees_eq_sum_sq G, ← Finset.sum_add_distrib]
    have hc :
        ∑ v : Fin 25,
          ((G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e,
            decide (x ∈ G.neighborFinset v) = decide (y ∈ G.neighborFinset v))).card +
           ∑ u ∈ G.neighborFinset v, G.degree u) =
        ∑ _v : Fin 25, G.edgeFinset.card :=
      Finset.sum_congr rfl fun v _ => nbhd_cut_identity G hTF v
    rw [hc, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hcs : (2 * G.edgeFinset.card) ^ 2 ≤ 25 * ∑ u : Fin 25, G.degree u ^ 2 := by
    have hdeg_sum : ∑ u : Fin 25, G.degree u = 2 * G.edgeFinset.card :=
      SimpleGraph.sum_degrees_eq_twice_card_edges G
    rw [← hdeg_sum]
    have hsq := Finset.sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin 25)))
      (f := fun u : Fin 25 => G.degree u)
    simpa [Finset.card_univ, Fintype.card_fin] using hsq
  by_contra hnone
  push_neg at hnone
  have hlow : 25 * 26 ≤
      ∑ v : Fin 25,
        (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e,
          decide (x ∈ G.neighborFinset v) = decide (y ∈ G.neighborFinset v))).card := by
    have h1 : ∑ _v : Fin 25, (26 : ℕ) ≤ _ :=
      Finset.sum_le_sum fun v _ => hnone (fun x => decide (x ∈ G.neighborFinset v))
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using h1
  let m := G.edgeFinset.card
  have hquad : 25 * (25 * 26) + (2 * m) ^ 2 ≤ 25 * (25 * m) := by
    have h25 :
        25 * (∑ v : Fin 25,
          (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e,
            decide (x ∈ G.neighborFinset v) = decide (y ∈ G.neighborFinset v))).card) +
        25 * ∑ u : Fin 25, G.degree u ^ 2 = 25 * (25 * m) := by
      rw [← Nat.mul_add, hsum]
    nlinarith [hlow, hcs, h25]
  nlinarith [hm, hquad]

theorem main : H1 → H2 → H3 → type_of% @Erdos23.erdos_23.variants.n5 := by
  intro h1 h2 h3 G hTF
  letI : DecidableRel G.Adj := Classical.decRel G.Adj
  have hcol :
      ∃ c : Fin 25 → Bool,
        (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, c x = c y)).card ≤ 25 := by
    by_cases hm51 : G.edgeFinset.card ≤ 51
    · exact low_edges_coloring G hm51
    · by_cases hm124 : 124 ≤ G.edgeFinset.card
      · exact high_edges_coloring G hTF hm124
      · by_cases hdeg : ∃ v : Fin 25, 13 ≤ G.degree v
        · exact h1 G hTF hdeg
        · push_neg at hdeg
          have hall12 : ∀ v : Fin 25, G.degree v ≤ 12 := fun v => Nat.lt_succ_iff.mp (hdeg v)
          by_cases hm99 : G.edgeFinset.card ≤ 99
          · exact h2 G hTF (by omega) hm99 hall12
          · exact h3 G hTF (by omega) (by omega) hall12
  obtain ⟨c, hc⟩ := hcol
  exact cut_graph_of_coloring G c hc

end OMA.R_Erdos23_erdos_23_variants_n5_R1
