/-
  Erdos23N5Core.lean
  Zero-Mathlib (`Init`-only) Kernel-Verified Core for Erdős Problem #23 (n = 5, 25 vertices).
  Toolchain: Lean 4 (`Init`-only, zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`,
  zero macros / metaprogramming).

  Proves universally over all finite graphs `G : FinGraph 25` (and general `FinGraph n`):
  1. Constructive Cut-Subgraph Bridge (`cutSubgraph_spec`):
     Every 2-coloring `c : Fin n → Bool` induces a bipartite subgraph `H ≤ G` with
     `deletedEdgeCount G H = monoEdgeCount G c`.
  2. Sequential Greedy Half-Cut (`exists_half_cut`, `erdos23_n5_of_edges_le_51`):
     Every `G : FinGraph n` admits a constructive 2-coloring `c` with `2 * monoEdgeCount G c ≤ edgeCount G`;
     for `n = 25`, `edgeCount G ≤ 51` unconditionally implies `≤ 25` deleted edges.
  3. General Finite Mantel's Theorem on Arbitrary Induced Subsets (`mantel_subset`) &
     Isolated-Center Neighborhood Cut (`erdos23_n5_of_maxDegree_ge_14`):
     In any triangle-free `G : FinGraph 25`, for every vertex `v`, all monochromatic edges of the
     neighborhood cut `nbhdColor G v` lie inside `R_v = V \ (N(v) ∪ {v})` of size `24 - degree G v`
     (sharpening naive `25 - degree G v`), so `4 * monoEdgeCount G (nbhdColor G v) ≤ (24 - degree G v)^2`.
     In particular, `14 ≤ degree G v` unconditionally implies `≤ 25` deleted edges in one step.
  4. Exact EFPS Neighborhood-Degree Double Counting & Discrete Cauchy-Schwarz (`erdos23_n5_of_edges_ge_124`):
     Summing `monoEdgeCount G (nbhdColor G v) + sumNbhdDeg G v = edgeCount G` over `v : Fin 25`
     with `(2 * edgeCount G)^2 ≤ 25 * sumSqDeg G` unconditionally closes `124 ≤ edgeCount G`.
  5. Master Reduction Theorem (`erdos23_n5_master_reduction`):
     Reduces `Erdos23N5Target` on `FinGraph 25` to the intermediate band `52 ≤ m ≤ 123 ∧ ∀ v, degree G v ≤ 13`
     (split into `SparseCore25` `52 ≤ m ≤ 99` and `MidDenseCore25` `100 ≤ m ≤ 123`).
  6. Sharpness Witness & Negative-Control Refutation (`blowupC5_25_tight`, `erdos23_n5_bound24_false`):
     Constructs the balanced 5-cycle blow-up `C_5[5,5,5,5,5]` on `Fin 25` (`125` edges, triangle-free),
     decomposes its edge set into `25` edge-disjoint Latin-line pentagons, proves every bipartite
     subgraph deletes at least `25` edges, and formally refutes the tightened bound `≤ 24`.
-/

namespace Erdos23N5Core

/-! ## 1. Exact Finite Summation over `Fin n` (`Init`-only) -/

def sumPrefix {n : Nat} : (k : Nat) → k ≤ n → (Fin n → Nat) → Nat
  | 0, _, _ => 0
  | k + 1, hk, f => sumPrefix k (Nat.le_of_succ_le hk) f + f ⟨k, hk⟩

@[simp] theorem sumPrefix_zero {n : Nat} (h0 : 0 ≤ n) (f : Fin n → Nat) :
    sumPrefix 0 h0 f = 0 := rfl

@[simp] theorem sumPrefix_succ {n : Nat} (k : Nat) (hk : k + 1 ≤ n) (f : Fin n → Nat) :
    sumPrefix (k + 1) hk f = sumPrefix k (Nat.le_of_succ_le hk) f + f ⟨k, hk⟩ := rfl

def sumFin {n : Nat} (f : Fin n → Nat) : Nat :=
  sumPrefix n (Nat.le_refl n) f

theorem sumPrefix_congr {n : Nat} :
    ∀ (k : Nat) (hk : k ≤ n) (f g : Fin n → Nat),
      (∀ i : Fin n, i.val < k → f i = g i) → sumPrefix k hk f = sumPrefix k hk g
  | 0, _, _, _, _ => rfl
  | k + 1, hk, f, g, hfg => by
      have ih := sumPrefix_congr k (Nat.le_of_succ_le hk) f g
        (fun i hi => hfg i (Nat.lt_succ_of_lt hi))
      have hlast : f ⟨k, hk⟩ = g ⟨k, hk⟩ := hfg ⟨k, hk⟩ (Nat.lt_succ_self k)
      simp [ih, hlast]

theorem sumFin_congr {n : Nat} {f g : Fin n → Nat} (h : ∀ i : Fin n, f i = g i) :
    sumFin f = sumFin g :=
  sumPrefix_congr n (Nat.le_refl n) f g (fun i _ => h i)

theorem sumPrefix_add {n : Nat} :
    ∀ (k : Nat) (hk : k ≤ n) (f g : Fin n → Nat),
      sumPrefix k hk (fun i => f i + g i) = sumPrefix k hk f + sumPrefix k hk g
  | 0, _, _, _ => rfl
  | k + 1, hk, f, g => by
      have ih := sumPrefix_add k (Nat.le_of_succ_le hk) f g
      simp [ih]
      omega

theorem sumFin_add {n : Nat} (f g : Fin n → Nat) :
    sumFin (fun i => f i + g i) = sumFin f + sumFin g :=
  sumPrefix_add n (Nat.le_refl n) f g

theorem sumPrefix_const {n : Nat} :
    ∀ (k : Nat) (hk : k ≤ n) (c : Nat),
      sumPrefix k hk (fun _ => c) = k * c
  | 0, _, _ => by simp
  | k + 1, hk, c => by
      have ih := sumPrefix_const k (Nat.le_of_succ_le hk) c
      simp [ih, Nat.add_mul]

theorem sumFin_const {n : Nat} (c : Nat) :
    sumFin (fun _ : Fin n => c) = n * c :=
  sumPrefix_const n (Nat.le_refl n) c

theorem sumPrefix_mul_left {n : Nat} :
    ∀ (k : Nat) (hk : k ≤ n) (c : Nat) (f : Fin n → Nat),
      sumPrefix k hk (fun i => c * f i) = c * sumPrefix k hk f
  | 0, _, _, _ => by simp
  | k + 1, hk, c, f => by
      have ih := sumPrefix_mul_left k (Nat.le_of_succ_le hk) c f
      simp [ih, Nat.mul_add]

theorem sumFin_mul_left {n : Nat} (c : Nat) (f : Fin n → Nat) :
    sumFin (fun i => c * f i) = c * sumFin f :=
  sumPrefix_mul_left n (Nat.le_refl n) c f

theorem sumPrefix_le {n : Nat} :
    ∀ (k : Nat) (hk : k ≤ n) (f g : Fin n → Nat),
      (∀ i : Fin n, i.val < k → f i ≤ g i) → sumPrefix k hk f ≤ sumPrefix k hk g
  | 0, _, _, _, _ => Nat.le_refl 0
  | k + 1, hk, f, g, hle => by
      have ih := sumPrefix_le k (Nat.le_of_succ_le hk) f g
        (fun i hi => hle i (Nat.lt_succ_of_lt hi))
      have hlast := hle ⟨k, hk⟩ (Nat.lt_succ_self k)
      rw [sumPrefix_succ, sumPrefix_succ]
      omega

theorem sumFin_le {n : Nat} {f g : Fin n → Nat} (h : ∀ i : Fin n, f i ≤ g i) :
    sumFin f ≤ sumFin g :=
  sumPrefix_le n (Nat.le_refl n) f g (fun i _ => h i)

theorem sumPrefix_comm {m n : Nat} :
    ∀ (k : Nat) (hk : k ≤ m) (l : Nat) (hl : l ≤ n) (f : Fin m → Fin n → Nat),
      sumPrefix k hk (fun i => sumPrefix l hl (fun j => f i j)) =
      sumPrefix l hl (fun j => sumPrefix k hk (fun i => f i j))
  | 0, _, l, hl, _ => by
      have h0 : sumPrefix l hl (fun _ : Fin n => 0) = 0 := by
        rw [sumPrefix_const]
        omega
      exact h0.symm
  | k + 1, hk, l, hl, f => by
      have ih := sumPrefix_comm k (Nat.le_of_succ_le hk) l hl f
      simp [ih, ← sumPrefix_add]

theorem sumFin_comm {m n : Nat} (f : Fin m → Fin n → Nat) :
    sumFin (fun i => sumFin (fun j => f i j)) =
    sumFin (fun j => sumFin (fun i => f i j)) :=
  sumPrefix_comm m (Nat.le_refl m) n (Nat.le_refl n) f

theorem sumPrefix_indicator_self {n : Nat} :
    ∀ (k : Nat) (hk : k ≤ n) (v : Fin n),
      sumPrefix k hk (fun x => if x = v then 1 else 0) = (if v.val < k then 1 else 0)
  | 0, _, _ => by simp
  | k + 1, hk, v => by
      have ih := sumPrefix_indicator_self k (Nat.le_of_succ_le hk) v
      rw [sumPrefix_succ, ih]
      by_cases hvk : (⟨k, hk⟩ : Fin n) = v
      · have hval : v.val = k := by rw [← hvk]
        have h1 : ¬ (v.val < k) := by omega
        have h2 : v.val < k + 1 := by omega
        simp [hvk, h1, h2]
      · have hval : v.val ≠ k := by
          intro heq
          apply hvk
          cases v with
          | mk vv hv => subst heq; rfl
        by_cases hlt : v.val < k
        · have h2 : v.val < k + 1 := by omega
          simp [hvk, hlt, h2]
        · have h2 : ¬ (v.val < k + 1) := by omega
          simp [hvk, hlt, h2]

theorem sumFin_indicator_self {n : Nat} (v : Fin n) :
    sumFin (fun x : Fin n => if x = v then 1 else 0) = 1 := by
  unfold sumFin
  rw [sumPrefix_indicator_self]
  simp [v.isLt]

theorem sumPrefix_pigeonhole_lt {n : Nat} :
    ∀ (k : Nat) (hk : k ≤ n) (f : Fin n → Nat) (c : Nat),
      sumPrefix k hk f < k * c → ∃ i : Fin n, i.val < k ∧ f i < c
  | 0, _, _, _, hlt => by simp at hlt
  | k + 1, hk, f, c, hlt => by
      rw [sumPrefix_succ] at hlt
      by_cases hlast : f ⟨k, hk⟩ < c
      · exact ⟨⟨k, hk⟩, Nat.lt_succ_self k, hlast⟩
      · have hrem : sumPrefix k (Nat.le_of_succ_le hk) f < k * c := by
          have : (k + 1) * c = k * c + c := by rw [Nat.add_mul, Nat.one_mul]
          omega
        obtain ⟨i, hi, hfi⟩ := sumPrefix_pigeonhole_lt k (Nat.le_of_succ_le hk) f c hrem
        exact ⟨i, Nat.lt_succ_of_lt hi, hfi⟩

theorem sumFin_exists_le {n : Nat} (_hn : 0 < n) (f : Fin n → Nat) (c : Nat)
    (hsum : sumFin f < n * (c + 1)) : ∃ i : Fin n, f i ≤ c := by
  obtain ⟨i, _, hfi⟩ := sumPrefix_pigeonhole_lt n (Nat.le_refl n) f (c + 1) hsum
  exact ⟨i, by omega⟩

/-! ### Discrete Cauchy-Schwarz over `Nat`: `(sumPrefix k f)^2 ≤ k * sumPrefix k (f^2)` -/

theorem two_mul_le_add_sq (u v : Nat) : 2 * (u * v) ≤ u * u + v * v := by
  by_cases h : u ≤ v
  · let d := v - u
    have hv : v = u + d := by omega
    rw [hv]
    have h1 : 2 * (u * (u + d)) = 2 * (u * u) + 2 * (u * d) := by
      rw [Nat.mul_add, Nat.mul_add]
    have h2 : u * u + (u + d) * (u + d) = 2 * (u * u) + 2 * (u * d) + d * d := by
      rw [Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.mul_comm d u]
      omega
    rw [h1, h2]
    omega
  · let d := u - v
    have hu : u = v + d := by omega
    rw [hu]
    have h1 : 2 * ((v + d) * v) = 2 * (v * v) + 2 * (d * v) := by
      rw [Nat.add_mul, Nat.mul_add]
    have h2 : (v + d) * (v + d) + v * v = 2 * (v * v) + 2 * (d * v) + d * d := by
      rw [Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.mul_comm v d]
      omega
    rw [h1, h2]
    omega

theorem sq_sum_step_pos (S a r Q : Nat) (hr_pos : 0 < r) (dih : S * S ≤ r * Q) :
    (S + a) * (S + a) ≤ (r + 1) * (Q + a * a) := by
  have hamgm : 2 * (S * (r * a)) ≤ S * S + (r * a) * (r * a) :=
    two_mul_le_add_sq S (r * a)
  have hlhs :
      r * ((S + a) * (S + a)) = r * (S * S) + 2 * (S * (r * a)) + r * (a * a) := by
    have h1 : (S + a) * (S + a) = S * S + (S * a + a * S) + a * a := by
      rw [Nat.mul_add, Nat.add_mul, Nat.add_mul]
      omega
    have h2 : S * a + a * S = 2 * (S * a) := by rw [Nat.mul_comm a S]; omega
    rw [h1, h2, Nat.mul_add, Nat.mul_add]
    have h3 : r * (2 * (S * a)) = 2 * (S * (r * a)) := by
      calc r * (2 * (S * a))
        _ = 2 * (r * (S * a)) := by rw [← Nat.mul_assoc, Nat.mul_comm r 2, Nat.mul_assoc]
        _ = 2 * (S * (r * a)) := by rw [← Nat.mul_assoc r S a, Nat.mul_comm r S, Nat.mul_assoc]
    rw [h3]
  have hrhs :
      r * ((r + 1) * (Q + a * a)) =
      (r + 1) * (r * Q) + ((r * a) * (r * a) + r * (a * a)) := by
    have h1 : r * ((r + 1) * (Q + a * a)) = r * ((r + 1) * Q) + r * ((r + 1) * (a * a)) := by
      rw [Nat.mul_add, Nat.mul_add]
    have h2 : r * ((r + 1) * Q) = (r + 1) * (r * Q) := by
      rw [← Nat.mul_assoc, Nat.mul_comm r (r + 1), Nat.mul_assoc]
    have h3 : r * ((r + 1) * (a * a)) = (r * a) * (r * a) + r * (a * a) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_add]
      have h4 : r * (r * (a * a)) = (r * a) * (r * a) := by
        calc r * (r * (a * a))
          _ = (r * r) * (a * a) := by rw [← Nat.mul_assoc]
          _ = r * (r * a) * a := by simp [Nat.mul_assoc]
          _ = r * (a * r) * a := by rw [Nat.mul_comm r a]
          _ = (r * a) * (r * a) := by simp [Nat.mul_assoc]
      rw [h4]
    rw [h1, h2, h3]
  have hQ : (r + 1) * (S * S) ≤ (r + 1) * (r * Q) :=
    Nat.mul_le_mul_left (r + 1) dih
  have hS2 : (r + 1) * (S * S) = r * (S * S) + S * S := by
    rw [Nat.add_mul, Nat.one_mul]
  have htot : r * ((S + a) * (S + a)) ≤ r * ((r + 1) * (Q + a * a)) := by
    omega
  exact Nat.le_of_mul_le_mul_left htot hr_pos

theorem sq_sum_step (S a k Q : Nat) (dih : S * S ≤ k * Q) :
    (S + a) * (S + a) ≤ (k + 1) * (Q + a * a) := by
  cases k with
  | zero =>
      have hS : S = 0 := by
        cases S with
        | zero => rfl
        | succ _ => simp at dih
      subst hS
      simp
  | succ m =>
      exact sq_sum_step_pos S a (m + 1) Q (Nat.succ_pos m) dih

theorem sumPrefix_cauchy_schwarz {n : Nat} :
    ∀ (k : Nat) (hk : k ≤ n) (f : Fin n → Nat),
      sumPrefix k hk f * sumPrefix k hk f ≤ k * sumPrefix k hk (fun i => f i * f i)
  | 0, _, _ => by simp
  | k + 1, hk, f => by
      have ih := sumPrefix_cauchy_schwarz k (Nat.le_of_succ_le hk) f
      rw [sumPrefix_succ, sumPrefix_succ]
      exact sq_sum_step _ _ k _ ih

theorem sumFin_cauchy_schwarz {n : Nat} (f : Fin n → Nat) :
    sumFin f * sumFin f ≤ n * sumFin (fun i => f i * f i) :=
  sumPrefix_cauchy_schwarz n (Nat.le_refl n) f

/-! ## 2. Exact Finite Simple Graph Model `FinGraph n` -/

structure FinGraph (n : Nat) where
  adj : Fin n → Fin n → Bool
  symm : ∀ u v : Fin n, adj u v = adj v u
  loopless : ∀ u : Fin n, adj u u = false

def TriangleFree {n : Nat} (G : FinGraph n) : Prop :=
  ∀ u v w : Fin n, G.adj u v = true → G.adj v w = true → G.adj u w = true → False

def IsSubgraph {n : Nat} (H G : FinGraph n) : Prop :=
  ∀ u v : Fin n, H.adj u v = true → G.adj u v = true

def IsBipartite {n : Nat} (H : FinGraph n) : Prop :=
  ∃ c : Fin n → Bool, ∀ u v : Fin n, H.adj u v = true → c u ≠ c v

def degree {n : Nat} (G : FinGraph n) (v : Fin n) : Nat :=
  sumFin (fun u => if G.adj v u = true then 1 else 0)

def edgeCount {n : Nat} (G : FinGraph n) : Nat :=
  sumFin (fun v => sumPrefix v.val (Nat.le_of_lt v.isLt) (fun u => if G.adj u v = true then 1 else 0))

def orderedEdges {n : Nat} (G : FinGraph n) : Nat :=
  sumFin (fun u => sumFin (fun v => if G.adj u v = true then 1 else 0))

def deletedEdgeCount {n : Nat} (G H : FinGraph n) : Nat :=
  sumFin (fun v => sumPrefix v.val (Nat.le_of_lt v.isLt)
    (fun u => if G.adj u v = true ∧ H.adj u v = false then 1 else 0))

def monoEdgeCount {n : Nat} (G : FinGraph n) (c : Fin n → Bool) : Nat :=
  sumFin (fun v => sumPrefix v.val (Nat.le_of_lt v.isLt)
    (fun u => if G.adj u v = true ∧ c u = c v then 1 else 0))

def orderedMono {n : Nat} (G : FinGraph n) (c : Fin n → Bool) : Nat :=
  sumFin (fun u => sumFin (fun v => if G.adj u v = true ∧ c u = c v then 1 else 0))

def cutSubgraph {n : Nat} (G : FinGraph n) (c : Fin n → Bool) : FinGraph n where
  adj := fun u v => G.adj u v && !(c u == c v)
  symm := fun u v => by
    rw [G.symm u v]
    cases c u <;> cases c v <;> rfl
  loopless := fun u => by
    rw [G.loopless u]
    rfl

theorem cutSubgraph_spec {n : Nat} (G : FinGraph n) (c : Fin n → Bool) :
    IsSubgraph (cutSubgraph G c) G ∧
    IsBipartite (cutSubgraph G c) ∧
    deletedEdgeCount G (cutSubgraph G c) = monoEdgeCount G c := by
  refine ⟨?_, ?_, ?_⟩
  · intro u v h
    simp [cutSubgraph] at h
    exact h.1
  · refine ⟨c, fun u v h => ?_⟩
    simp [cutSubgraph] at h
    exact h.2
  · unfold deletedEdgeCount monoEdgeCount
    apply sumFin_congr
    intro v
    apply sumPrefix_congr
    intro u _
    have hadj_def : (cutSubgraph G c).adj u v = (G.adj u v && !(c u == c v)) := rfl
    rw [hadj_def]
    cases G.adj u v <;> cases c u <;> cases c v <;> simp

/-! ### Double-Counting Symmetry Helper: `2 * ∑_{u < v} W u v = ∑_u ∑_v W u v` -/

theorem double_sum_symm_prefix {n : Nat} (W : Fin n → Fin n → Nat)
    (hsym : ∀ u v : Fin n, W u v = W v u)
    (hdiag : ∀ u : Fin n, W u u = 0) :
    ∀ (k : Nat) (hk : k ≤ n),
      2 * sumPrefix k hk (fun v => sumPrefix v.val (Nat.le_of_lt v.isLt) (fun u => W u v)) =
      sumPrefix k hk (fun u => sumPrefix k hk (fun v => W u v))
  | 0, _ => rfl
  | k + 1, hk => by
      have hk' := Nat.le_of_succ_le hk
      have ih := double_sum_symm_prefix W hsym hdiag k hk'
      have hsplit1 :
          sumPrefix (k + 1) hk (fun u => sumPrefix (k + 1) hk (fun v => W u v)) =
          sumPrefix k hk' (fun u => sumPrefix (k + 1) hk (fun v => W u v)) +
          (sumPrefix k hk' (fun v => W ⟨k, hk⟩ v) + W ⟨k, hk⟩ ⟨k, hk⟩) := by
        rw [sumPrefix_succ, sumPrefix_succ]
      have hsplit2 :
          sumPrefix k hk' (fun u => sumPrefix (k + 1) hk (fun v => W u v)) =
          sumPrefix k hk' (fun u => sumPrefix k hk' (fun v => W u v)) +
          sumPrefix k hk' (fun u => W u ⟨k, hk⟩) := by
        have hc :
            sumPrefix k hk' (fun u => sumPrefix (k + 1) hk (fun v => W u v)) =
            sumPrefix k hk' (fun u => sumPrefix k hk' (fun v => W u v) + W u ⟨k, hk⟩) := by
          apply sumPrefix_congr; intro u _; rw [sumPrefix_succ]
        rw [hc, sumPrefix_add]
      have hrow_eq_col :
          sumPrefix k hk' (fun v => W ⟨k, hk⟩ v) = sumPrefix k hk' (fun u => W u ⟨k, hk⟩) := by
        apply sumPrefix_congr
        intro u _
        exact hsym ⟨k, hk⟩ u
      have hvk_diag : W ⟨k, hk⟩ ⟨k, hk⟩ = 0 := hdiag ⟨k, hk⟩
      rw [hsplit1, hsplit2, hrow_eq_col, hvk_diag, sumPrefix_succ]
      dsimp
      omega

theorem two_mul_edgeCount_eq_orderedEdges {n : Nat} (G : FinGraph n) :
    2 * edgeCount G = orderedEdges G := by
  unfold edgeCount orderedEdges sumFin
  apply double_sum_symm_prefix
  · intro u v; rw [G.symm u v]
  · intro u; simp [G.loopless u]

theorem two_mul_monoEdgeCount_eq_orderedMono {n : Nat} (G : FinGraph n) (c : Fin n → Bool) :
    2 * monoEdgeCount G c = orderedMono G c := by
  unfold monoEdgeCount orderedMono sumFin
  apply double_sum_symm_prefix
  · intro u v
    rw [G.symm u v]
    by_cases h : c u = c v
    · simp [h]
    · have h' : c v ≠ c u := fun heq => h heq.symm
      simp [h, h']
  · intro u; simp [G.loopless u]

theorem sumFin_degrees_eq_orderedEdges {n : Nat} (G : FinGraph n) :
    sumFin (fun v => degree G v) = orderedEdges G := rfl

/-! ## 3. Sequential Greedy Half-Cut (`2 * mono ≤ m`, closing `m ≤ 51`) -/

def greedyNextColor {n : Nat} (G : FinGraph n) (k : Nat) (hk : k < n) (prev : Fin n → Bool) : Bool :=
  let vk : Fin n := ⟨k, hk⟩
  let c0 := sumPrefix k (Nat.le_of_lt hk) (fun u => if G.adj u vk = true ∧ prev u = false then 1 else 0)
  let c1 := sumPrefix k (Nat.le_of_lt hk) (fun u => if G.adj u vk = true ∧ prev u = true then 1 else 0)
  decide (c1 < c0)

def greedyColorAux {n : Nat} (G : FinGraph n) : (k : Nat) → (Fin n → Bool)
  | 0 => fun _ => false
  | k + 1 =>
      let prev := greedyColorAux G k
      if hk : k < n then
        let col := greedyNextColor G k hk prev
        fun x => if x.val = k then col else prev x
      else
        prev

theorem greedyColorAux_succ {n : Nat} (G : FinGraph n) (k : Nat) :
    greedyColorAux G (k + 1) =
      (if hk : k < n then
        fun x => if x.val = k then greedyNextColor G k hk (greedyColorAux G k) else greedyColorAux G k x
       else greedyColorAux G k) := rfl

def greedyColor {n : Nat} (G : FinGraph n) : Fin n → Bool :=
  greedyColorAux G n

theorem greedyColorAux_step_lt {n : Nat} (G : FinGraph n) (m : Nat) (x : Fin n) (hxm : x.val < m) :
    greedyColorAux G (m + 1) x = greedyColorAux G m x := by
  rw [greedyColorAux_succ]
  by_cases hm : m < n
  · have hne : x.val ≠ m := by omega
    simp [hm, hne]
  · simp [hm]

theorem greedyColorAux_stable {n : Nat} (G : FinGraph n) :
    ∀ (m k : Nat), k ≤ m → ∀ (x : Fin n), x.val < k →
      greedyColorAux G m x = greedyColorAux G k x
  | 0, 0, _, _, hx => absurd hx (Nat.not_lt_zero _)
  | m + 1, k, hkm, x, hxk => by
      by_cases hkeq : k = m + 1
      · subst hkeq; rfl
      · have hkm' : k ≤ m := by omega
        have hxm : x.val < m := by omega
        rw [greedyColorAux_step_lt G m x hxm]
        exact greedyColorAux_stable G m k hkm' x hxk

theorem greedyColorAux_at_step {n : Nat} (G : FinGraph n) (k : Nat) (hk : k < n) :
    greedyColorAux G (k + 1) ⟨k, hk⟩ = greedyNextColor G k hk (greedyColorAux G k) := by
  rw [greedyColorAux_succ]
  simp [hk]

theorem greedyColor_prefix_bound {n : Nat} (G : FinGraph n) :
    ∀ (k : Nat) (hk : k ≤ n),
      2 * sumPrefix k hk (fun v => sumPrefix v.val (Nat.le_of_lt v.isLt)
        (fun u => if G.adj u v = true ∧ greedyColor G u = greedyColor G v then 1 else 0)) ≤
      sumPrefix k hk (fun v => sumPrefix v.val (Nat.le_of_lt v.isLt)
        (fun u => if G.adj u v = true then 1 else 0))
  | 0, _ => Nat.le_refl 0
  | k + 1, hk => by
      have hk' := Nat.le_of_succ_le hk
      have ih := greedyColor_prefix_bound G k hk'
      let vk : Fin n := ⟨k, hk⟩
      let prev := greedyColorAux G k
      let c0 := sumPrefix k hk' (fun u => if G.adj u vk = true ∧ prev u = false then 1 else 0)
      let c1 := sumPrefix k hk' (fun u => if G.adj u vk = true ∧ prev u = true then 1 else 0)
      have hvk_col : greedyColor G vk = decide (c1 < c0) := by
        unfold greedyColor
        rw [greedyColorAux_stable G n (k + 1) hk vk (Nat.lt_succ_self k)]
        rw [greedyColorAux_at_step G k hk]
        rfl
      have hu_col : ∀ u : Fin n, u.val < k → greedyColor G u = prev u := by
        intro u hu
        unfold greedyColor
        exact greedyColorAux_stable G n k hk' u hu
      have hc0_add_c1 :
          c0 + c1 = sumPrefix k hk' (fun u => if G.adj u vk = true then 1 else 0) := by
        dsimp [c0, c1]
        rw [← sumPrefix_add]
        apply sumPrefix_congr
        intro u _
        cases G.adj u vk <;> cases prev u <;> rfl
      have hstep_mono :
          sumPrefix k hk' (fun u => if G.adj u vk = true ∧ greedyColor G u = greedyColor G vk then 1 else 0) =
          (if c1 < c0 then c1 else c0) := by
        by_cases hlt : c1 < c0
        · have hcol : greedyColor G vk = true := by simp [hvk_col, hlt]
          have hrhs : (if c1 < c0 then c1 else c0) = c1 := by simp [hlt]
          rw [hrhs]
          apply sumPrefix_congr
          intro u hu
          rw [hu_col u hu, hcol]
        · have hcol : greedyColor G vk = false := by simp [hvk_col, hlt]
          have hrhs : (if c1 < c0 then c1 else c0) = c0 := by simp [hlt]
          rw [hrhs]
          apply sumPrefix_congr
          intro u hu
          rw [hu_col u hu, hcol]
      rw [sumPrefix_succ, sumPrefix_succ]
      dsimp
      rw [hstep_mono, ← hc0_add_c1]
      by_cases hlt : c1 < c0
      · have hrhs : (if c1 < c0 then c1 else c0) = c1 := by simp [hlt]
        rw [hrhs]; omega
      · have hrhs : (if c1 < c0 then c1 else c0) = c0 := by simp [hlt]
        rw [hrhs]; omega

theorem exists_half_cut {n : Nat} (G : FinGraph n) :
    ∃ c : Fin n → Bool, 2 * monoEdgeCount G c ≤ edgeCount G :=
  ⟨greedyColor G, greedyColor_prefix_bound G n (Nat.le_refl n)⟩

theorem erdos23_n5_of_edges_le_51 (G : FinGraph 25) (hm : edgeCount G ≤ 51) :
    ∃ H : FinGraph 25, IsSubgraph H G ∧ IsBipartite H ∧ deletedEdgeCount G H ≤ 25 := by
  obtain ⟨c, hc⟩ := exists_half_cut G
  obtain ⟨hsub, hbip, hdel⟩ := cutSubgraph_spec G c
  exact ⟨cutSubgraph G c, hsub, hbip, by omega⟩

/-! ## 4. General Finite Mantel's Theorem on Arbitrary Subsets `S : Fin n → Bool` -/

def cardSet {n : Nat} (S : Fin n → Bool) : Nat :=
  sumFin (fun x => if S x = true then 1 else 0)

def orderedEdgesOn {n : Nat} (G : FinGraph n) (S : Fin n → Bool) : Nat :=
  sumFin (fun x => sumFin (fun y => if S x = true ∧ S y = true ∧ G.adj x y = true then 1 else 0))

theorem exists_edge_or_zero_row {n : Nat} (G : FinGraph n) (S : Fin n → Bool) (u : Fin n) :
    ∀ (l : Nat) (hl : l ≤ n),
      sumPrefix l hl (fun y => if S u = true ∧ S y = true ∧ G.adj u y = true then 1 else 0) = 0 ∨
      ∃ w : Fin n, S u = true ∧ S w = true ∧ G.adj u w = true
  | 0, _ => Or.inl rfl
  | l + 1, hl => by
      have hl' := Nat.le_of_succ_le hl
      cases exists_edge_or_zero_row G S u l hl' with
      | inr hex => exact Or.inr hex
      | inl hzl =>
          let wl : Fin n := ⟨l, hl⟩
          by_cases hcond : S u = true ∧ S wl = true ∧ G.adj u wl = true
          · exact Or.inr ⟨wl, hcond⟩
          · left
            rw [sumPrefix_succ, hzl]
            simp [wl, hcond]

theorem exists_edge_or_zero_prefix {n : Nat} (G : FinGraph n) (S : Fin n → Bool) :
    ∀ (k : Nat) (hk : k ≤ n),
      sumPrefix k hk (fun x => sumFin (fun y => if S x = true ∧ S y = true ∧ G.adj x y = true then 1 else 0)) = 0 ∨
      ∃ u w : Fin n, S u = true ∧ S w = true ∧ G.adj u w = true
  | 0, _ => Or.inl rfl
  | k + 1, hk => by
      have hk' := Nat.le_of_succ_le hk
      cases exists_edge_or_zero_prefix G S k hk' with
      | inr hex => exact Or.inr hex
      | inl hz =>
          let uk : Fin n := ⟨k, hk⟩
          cases exists_edge_or_zero_row G S uk n (Nat.le_refl n) with
          | inr hex =>
              obtain ⟨w, hcond⟩ := hex
              exact Or.inr ⟨uk, w, hcond⟩
          | inl hzn =>
              left
              rw [sumPrefix_succ, hz]
              change 0 + sumPrefix n (Nat.le_refl n) (fun y => if S uk = true ∧ S y = true ∧ G.adj uk y = true then 1 else 0) = 0
              rw [hzn]

theorem exists_edge_or_zero {n : Nat} (G : FinGraph n) (S : Fin n → Bool) :
    orderedEdgesOn G S = 0 ∨ ∃ u w : Fin n, S u = true ∧ S w = true ∧ G.adj u w = true :=
  exists_edge_or_zero_prefix G S n (Nat.le_refl n)

def removePair {n : Nat} (S : Fin n → Bool) (u w : Fin n) : Fin n → Bool :=
  fun x => S x && decide (x ≠ u) && decide (x ≠ w)

theorem cardSet_removePair {n : Nat} (S : Fin n → Bool) (u w : Fin n)
    (hu : S u = true) (hw : S w = true) (huw : u ≠ w) :
    cardSet S = cardSet (removePair S u w) + 2 := by
  have hpoint :
      ∀ x : Fin n,
        (if S x = true then 1 else 0) =
        (if removePair S u w x = true then 1 else 0) +
        ((if x = u then 1 else 0) + (if x = w then 1 else 0)) := by
    intro x
    unfold removePair
    by_cases hxu : x = u
    · subst hxu
      simp [hu, huw]
    · by_cases hxw : x = w
      · subst hxw
        simp [hw, hxu]
      · cases S x <;> simp [hxu, hxw]
  unfold cardSet
  rw [sumFin_congr hpoint, sumFin_add, sumFin_add, sumFin_indicator_self, sumFin_indicator_self]

theorem mantel_ordered_step {n : Nat} (G : FinGraph n) (hTF : TriangleFree G)
    (S : Fin n → Bool) (u w : Fin n)
    (_hu : S u = true) (_hw : S w = true) (hadj : G.adj u w = true) :
    orderedEdgesOn G S ≤
      orderedEdgesOn G (removePair S u w) + 2 * cardSet (removePair S u w) + 2 := by
  let S' := removePair S u w
  have hpair :
      ∀ x y : Fin n,
        (if S x = true ∧ S y = true ∧ G.adj x y = true then 1 else 0) ≤
        (if S' x = true ∧ S' y = true ∧ G.adj x y = true then 1 else 0) +
        (if S' x = true ∧ ((y = u ∧ G.adj x u = true) ∨ (y = w ∧ G.adj x w = true)) then 1 else 0) +
        (if S' y = true ∧ ((x = u ∧ G.adj u y = true) ∨ (x = w ∧ G.adj w y = true)) then 1 else 0) +
        ((if x = u ∧ y = w then 1 else 0) + (if x = w ∧ y = u then 1 else 0)) := by
    intro x y
    cases hxy : G.adj x y with
    | false => simp
    | true =>
        cases hSx : S x with
        | false => simp
        | true =>
            cases hSy : S y with
            | false => simp
            | true =>
                by_cases hxu : x = u
                · by_cases hyu : y = u
                  · rw [hxu, hyu, G.loopless u] at hxy; contradiction
                  · by_cases hyw : y = w
                    · simp [hxu, hyw]
                      omega
                    · have hS'y : S' y = true := by simp [S', removePair, hSy, hyu, hyw]
                      have hadj' : G.adj u y = true := by rw [← hxu]; exact hxy
                      simp [hxu, hS'y, hadj']
                      omega
                · by_cases hxw : x = w
                  · by_cases hyw : y = w
                    · rw [hxw, hyw, G.loopless w] at hxy; contradiction
                    · by_cases hyu : y = u
                      · simp [hxw, hyu]
                        omega
                      · have hS'y : S' y = true := by simp [S', removePair, hSy, hyu, hyw]
                        have hadj' : G.adj w y = true := by rw [← hxw]; exact hxy
                        simp [hxw, hS'y, hadj']
                        omega
                  · have hS'x : S' x = true := by simp [S', removePair, hSx, hxu, hxw]
                    by_cases hyu : y = u
                    · have hadj' : G.adj x u = true := by rw [← hyu]; exact hxy
                      simp [hyu, hS'x, hadj']
                      omega
                    · by_cases hyw : y = w
                      · have hadj' : G.adj x w = true := by rw [← hyw]; exact hxy
                        simp [hyw, hS'x, hadj']
                        omega
                      · have hS'y : S' y = true := by simp [S', removePair, hSy, hyu, hyw]
                        simp [hS'x, hS'y]
                        omega
  have htf_x :
      ∀ x : Fin n,
        sumFin (fun y =>
          if S' x = true ∧ ((y = u ∧ G.adj x u = true) ∨ (y = w ∧ G.adj x w = true)) then 1 else 0) ≤
        (if S' x = true then 1 else 0) := by
    intro x
    cases hS'x : S' x with
    | false =>
        have hc :
            sumFin (fun y =>
              if false = true ∧ ((y = u ∧ G.adj x u = true) ∨ (y = w ∧ G.adj x w = true)) then 1 else 0) =
            sumFin (fun _ : Fin n => 0) := by
          apply sumFin_congr; intro y; simp
        rw [hc, sumFin_const]; simp
    | true =>
        cases h1 : G.adj x u with
        | true =>
            have h2 : G.adj x w = false := by
              cases h2b : G.adj x w with
              | false => rfl
              | true =>
                  have hux : G.adj u x = true := by rw [G.symm u x]; exact h1
                  have hwx : G.adj w x = true := by rw [G.symm w x]; exact h2b
                  exact False.elim (hTF u w x hadj hwx hux)
            have hc :
                sumFin (fun y =>
                  if true = true ∧ ((y = u ∧ true = true) ∨ (y = w ∧ G.adj x w = true)) then 1 else 0) =
                sumFin (fun y => if y = u then 1 else 0) := by
              apply sumFin_congr; intro y; simp [h2]
            rw [hc, sumFin_indicator_self]; simp
        | false =>
            cases h2 : G.adj x w with
            | true =>
                have hc :
                    sumFin (fun y =>
                      if true = true ∧ ((y = u ∧ false = true) ∨ (y = w ∧ true = true)) then 1 else 0) =
                    sumFin (fun y => if y = w then 1 else 0) := by
                  apply sumFin_congr; intro y; simp
                rw [hc, sumFin_indicator_self]; simp
            | false =>
                have hc :
                    sumFin (fun y =>
                      if true = true ∧ ((y = u ∧ false = true) ∨ (y = w ∧ false = true)) then 1 else 0) =
                    sumFin (fun _ : Fin n => 0) := by
                  apply sumFin_congr; intro y; simp
                rw [hc, sumFin_const]; simp
  have htf_y :
      ∀ y : Fin n,
        sumFin (fun x =>
          if S' y = true ∧ ((x = u ∧ G.adj u y = true) ∨ (x = w ∧ G.adj w y = true)) then 1 else 0) ≤
        (if S' y = true then 1 else 0) := by
    intro y
    have hsym_eq :
        sumFin (fun x =>
          if S' y = true ∧ ((x = u ∧ G.adj u y = true) ∨ (x = w ∧ G.adj w y = true)) then 1 else 0) =
        sumFin (fun x =>
          if S' y = true ∧ ((x = u ∧ G.adj y u = true) ∨ (x = w ∧ G.adj y w = true)) then 1 else 0) := by
      apply sumFin_congr; intro x; rw [G.symm u y, G.symm w y]
    rw [hsym_eq]
    exact htf_x y
  have hsum_le :
      orderedEdgesOn G S ≤
      orderedEdgesOn G S' +
      sumFin (fun x => sumFin (fun y =>
        if S' x = true ∧ ((y = u ∧ G.adj x u = true) ∨ (y = w ∧ G.adj x w = true)) then 1 else 0)) +
      sumFin (fun x => sumFin (fun y =>
        if S' y = true ∧ ((x = u ∧ G.adj u y = true) ∨ (x = w ∧ G.adj w y = true)) then 1 else 0)) +
      sumFin (fun x => sumFin (fun y => (if x = u ∧ y = w then 1 else 0) + (if x = w ∧ y = u then 1 else 0))) := by
    unfold orderedEdgesOn
    have hrow :
        ∀ x : Fin n,
          sumFin (fun y => if S x = true ∧ S y = true ∧ G.adj x y = true then 1 else 0) ≤
          sumFin (fun y => if S' x = true ∧ S' y = true ∧ G.adj x y = true then 1 else 0) +
          sumFin (fun y => if S' x = true ∧ ((y = u ∧ G.adj x u = true) ∨ (y = w ∧ G.adj x w = true)) then 1 else 0) +
          sumFin (fun y => if S' y = true ∧ ((x = u ∧ G.adj u y = true) ∨ (x = w ∧ G.adj w y = true)) then 1 else 0) +
          sumFin (fun y => (if x = u ∧ y = w then 1 else 0) + (if x = w ∧ y = u then 1 else 0)) := by
      intro x
      rw [← sumFin_add, ← sumFin_add, ← sumFin_add]
      exact sumFin_le (fun y => hpair x y)
    have htot := sumFin_le hrow
    rw [sumFin_add, sumFin_add, sumFin_add] at htot
    exact htot
  have hb1 :
      sumFin (fun x => sumFin (fun y =>
        if S' x = true ∧ ((y = u ∧ G.adj x u = true) ∨ (y = w ∧ G.adj x w = true)) then 1 else 0)) ≤
      cardSet S' := sumFin_le htf_x
  have hb2 :
      sumFin (fun x => sumFin (fun y =>
        if S' y = true ∧ ((x = u ∧ G.adj u y = true) ∨ (x = w ∧ G.adj w y = true)) then 1 else 0)) ≤
      cardSet S' := by
    rw [sumFin_comm]
    exact sumFin_le htf_y
  have hsingle :
      ∀ a b : Fin n,
        sumFin (fun x => sumFin (fun y => if x = a ∧ y = b then 1 else 0)) = 1 := by
    intro a b
    have hinner :
        ∀ x : Fin n,
          sumFin (fun y => if x = a ∧ y = b then 1 else 0) = (if x = a then 1 else 0) := by
      intro x
      by_cases hxa : x = a
      · subst hxa
        have hc : sumFin (fun y => if x = x ∧ y = b then 1 else 0) =
            sumFin (fun y => if y = b then 1 else 0) := by
          apply sumFin_congr; intro y; simp
        rw [hc, sumFin_indicator_self]; simp
      · have hc : sumFin (fun y => if x = a ∧ y = b then 1 else 0) = sumFin (fun _ : Fin n => 0) := by
          apply sumFin_congr; intro y; simp [hxa]
        rw [hc, sumFin_const]; simp [hxa]
    rw [sumFin_congr hinner, sumFin_indicator_self]
  have hb3 :
      sumFin (fun x => sumFin (fun y => (if x = u ∧ y = w then 1 else 0) + (if x = w ∧ y = u then 1 else 0))) = 2 := by
    have hc :
        sumFin (fun x => sumFin (fun y => (if x = u ∧ y = w then 1 else 0) + (if x = w ∧ y = u then 1 else 0))) =
        sumFin (fun x => sumFin (fun y => if x = u ∧ y = w then 1 else 0)) +
        sumFin (fun x => sumFin (fun y => if x = w ∧ y = u then 1 else 0)) := by
      rw [← sumFin_add]
      apply sumFin_congr; intro x; exact sumFin_add _ _
    rw [hc, hsingle u w, hsingle w u]
  dsimp [S'] at hsum_le hb1 hb2
  omega

theorem mantel_ordered_aux {n : Nat} (G : FinGraph n) (hTF : TriangleFree G) :
    ∀ (k : Nat) (S : Fin n → Bool), cardSet S ≤ k →
      2 * orderedEdgesOn G S ≤ cardSet S * cardSet S
  | 0, S, hk => by
      have hc0 : cardSet S = 0 := by omega
      cases exists_edge_or_zero G S with
      | inl hz => rw [hz, hc0]; simp
      | inr hex =>
          obtain ⟨u, w, hu, hw, hadj⟩ := hex
          have huw : u ≠ w := by
            intro heq; subst heq; rw [G.loopless u] at hadj; contradiction
          have hcard := cardSet_removePair S u w hu hw huw
          omega
  | k + 1, S, hk => by
      by_cases hlt : cardSet S ≤ k
      · exact mantel_ordered_aux G hTF k S hlt
      · cases exists_edge_or_zero G S with
        | inl hz => rw [hz]; omega
        | inr hex =>
            obtain ⟨u, w, hu, hw, hadj⟩ := hex
            have huw : u ≠ w := by
              intro heq; subst heq; rw [G.loopless u] at hadj; contradiction
            have hcard : cardSet S = cardSet (removePair S u w) + 2 :=
              cardSet_removePair S u w hu hw huw
            have hS'_le : cardSet (removePair S u w) ≤ k := by omega
            have ih := mantel_ordered_aux G hTF k (removePair S u w) hS'_le
            have hstep := mantel_ordered_step G hTF S u w hu hw hadj
            have hsq : (cardSet (removePair S u w) + 2) * (cardSet (removePair S u w) + 2) =
                cardSet (removePair S u w) * cardSet (removePair S u w) +
                4 * cardSet (removePair S u w) + 4 := by
              rw [Nat.mul_add, Nat.add_mul, Nat.add_mul]
              omega
            rw [hcard, hsq]
            omega

theorem mantel_subset {n : Nat} (G : FinGraph n) (hTF : TriangleFree G) (S : Fin n → Bool) :
    2 * orderedEdgesOn G S ≤ cardSet S * cardSet S :=
  mantel_ordered_aux G hTF (cardSet S) S (Nat.le_refl _)

theorem mantel_global {n : Nat} (G : FinGraph n) (hTF : TriangleFree G) :
    4 * edgeCount G ≤ n * n := by
  have h1 := mantel_subset G hTF (fun _ => true)
  have hcard : cardSet (fun _ : Fin n => true) = n := by
    unfold cardSet
    simp [sumFin_const]
  have hord : orderedEdgesOn G (fun _ : Fin n => true) = orderedEdges G := by
    unfold orderedEdgesOn orderedEdges
    apply sumFin_congr; intro x; apply sumFin_congr; intro y; simp
  rw [hcard, hord, ← two_mul_edgeCount_eq_orderedEdges G] at h1
  omega

/-! ## 5. Isolated-Center Neighborhood Cut (`Δ(G) ≥ 14 ⟹ β(G) ≤ 25`) -/

def nbhdColor {n : Nat} (G : FinGraph n) (v : Fin n) : Fin n → Bool :=
  fun x => G.adj v x

def residualNonNbhd {n : Nat} (G : FinGraph n) (v : Fin n) : Fin n → Bool :=
  fun x => !G.adj v x && decide (x ≠ v)

theorem nbhd_independent {n : Nat} (G : FinGraph n) (hTF : TriangleFree G)
    (v x y : Fin n) (hx : G.adj v x = true) (hy : G.adj v y = true) :
    G.adj x y = false := by
  cases hxy : G.adj x y with
  | false => rfl
  | true => exact False.elim (hTF v x y hx hxy hy)

theorem orderedMono_nbhd_eq_residual {n : Nat} (G : FinGraph n) (hTF : TriangleFree G) (v : Fin n) :
    orderedMono G (nbhdColor G v) = orderedEdgesOn G (residualNonNbhd G v) := by
  unfold orderedMono orderedEdgesOn nbhdColor residualNonNbhd
  apply sumFin_congr
  intro x
  apply sumFin_congr
  intro y
  cases hadj : G.adj x y with
  | false => simp
  | true =>
      cases hvx : G.adj v x with
      | true =>
          cases hvy : G.adj v y with
          | true =>
              have hf := nbhd_independent G hTF v x y hvx hvy
              rw [hf] at hadj; contradiction
          | false => simp
      | false =>
          cases hvy : G.adj v y with
          | true => simp
          | false =>
              have hxv : x ≠ v := by
                intro heq
                rw [heq] at hadj
                rw [hadj] at hvy
                contradiction
              have hyv : y ≠ v := by
                intro heq
                rw [heq, G.symm x v] at hadj
                rw [hadj] at hvx
                contradiction
              simp [hxv, hyv]

theorem card_residualNonNbhd {n : Nat} (G : FinGraph n) (v : Fin n) :
    cardSet (residualNonNbhd G v) + degree G v + 1 = n := by
  have hpoint :
      ∀ x : Fin n,
        (if residualNonNbhd G v x = true then 1 else 0) +
        (if G.adj v x = true then 1 else 0) +
        (if x = v then 1 else 0) = 1 := by
    intro x
    unfold residualNonNbhd
    by_cases hxv : x = v
    · subst hxv
      simp [G.loopless x]
    · cases G.adj v x <;> simp [hxv]
  have hsum := sumFin_congr hpoint
  rw [sumFin_add, sumFin_add, sumFin_indicator_self, sumFin_const] at hsum
  unfold cardSet degree
  omega

theorem nbhd_cut_mantel_bound {n : Nat} (G : FinGraph n) (hTF : TriangleFree G) (v : Fin n) :
    4 * monoEdgeCount G (nbhdColor G v) ≤ (n - 1 - degree G v) * (n - 1 - degree G v) := by
  have hm := mantel_subset G hTF (residualNonNbhd G v)
  rw [← orderedMono_nbhd_eq_residual G hTF v, ← two_mul_monoEdgeCount_eq_orderedMono G (nbhdColor G v)] at hm
  have hcard := card_residualNonNbhd G v
  have hceq : cardSet (residualNonNbhd G v) = n - 1 - degree G v := by omega
  rw [hceq] at hm
  omega

theorem erdos23_n5_of_maxDegree_ge_14 (G : FinGraph 25) (hTF : TriangleFree G)
    (v : Fin 25) (hv : 14 ≤ degree G v) :
    ∃ H : FinGraph 25, IsSubgraph H G ∧ IsBipartite H ∧ deletedEdgeCount G H ≤ 25 := by
  have hmb := nbhd_cut_mantel_bound G hTF v
  have hrem : 25 - 1 - degree G v ≤ 10 := by omega
  have hsq : (25 - 1 - degree G v) * (25 - 1 - degree G v) ≤ 100 :=
    Nat.mul_le_mul hrem hrem
  have hmono : monoEdgeCount G (nbhdColor G v) ≤ 25 := by omega
  obtain ⟨hsub, hbip, hdel⟩ := cutSubgraph_spec G (nbhdColor G v)
  exact ⟨cutSubgraph G (nbhdColor G v), hsub, hbip, by omega⟩

/-! ## 6. EFPS Neighborhood-Degree Double Counting & High-Density Closure (`m ≥ 124`) -/

def sumNbhdDeg {n : Nat} (G : FinGraph n) (v : Fin n) : Nat :=
  sumFin (fun u => if G.adj v u = true then degree G u else 0)

theorem orderedMono_nbhd_add_two_sumNbhdDeg {n : Nat} (G : FinGraph n) (hTF : TriangleFree G) (v : Fin n) :
    orderedMono G (nbhdColor G v) + 2 * sumNbhdDeg G v = orderedEdges G := by
  have hpair :
      ∀ x y : Fin n,
        (if G.adj x y = true ∧ nbhdColor G v x = nbhdColor G v y then 1 else 0) +
        (if G.adj v x = true ∧ G.adj x y = true then 1 else 0) +
        (if G.adj v y = true ∧ G.adj x y = true then 1 else 0) =
        (if G.adj x y = true then 1 else 0) := by
    intro x y
    unfold nbhdColor
    cases hxy : G.adj x y with
    | false => simp
    | true =>
        cases hvx : G.adj v x with
        | true =>
            cases hvy : G.adj v y with
            | true =>
                have hf := nbhd_independent G hTF v x y hvx hvy
                rw [hf] at hxy; contradiction
            | false => simp
        | false =>
            cases G.adj v y <;> simp
  have hsum1 :
      sumFin (fun x => sumFin (fun y => if G.adj v x = true ∧ G.adj x y = true then 1 else 0)) =
      sumNbhdDeg G v := by
    unfold sumNbhdDeg degree
    apply sumFin_congr
    intro x
    cases G.adj v x with
    | true => simp
    | false =>
        have hc : sumFin (fun y => if false = true ∧ G.adj x y = true then 1 else 0) = sumFin (fun _ : Fin n => 0) := by
          apply sumFin_congr; intro y; simp
        rw [hc, sumFin_const]; simp
  have hsum2 :
      sumFin (fun x => sumFin (fun y => if G.adj v y = true ∧ G.adj x y = true then 1 else 0)) =
      sumNbhdDeg G v := by
    rw [sumFin_comm]
    have hc :
        sumFin (fun y => sumFin (fun x => if G.adj v y = true ∧ G.adj x y = true then 1 else 0)) =
        sumFin (fun y => sumFin (fun x => if G.adj v y = true ∧ G.adj y x = true then 1 else 0)) := by
      apply sumFin_congr; intro y; apply sumFin_congr; intro x; rw [G.symm x y]
    rw [hc]
    exact hsum1
  have htot :
      orderedMono G (nbhdColor G v) +
      sumFin (fun x => sumFin (fun y => if G.adj v x = true ∧ G.adj x y = true then 1 else 0)) +
      sumFin (fun x => sumFin (fun y => if G.adj v y = true ∧ G.adj x y = true then 1 else 0)) =
      orderedEdges G := by
    unfold orderedMono orderedEdges
    rw [← sumFin_add, ← sumFin_add]
    apply sumFin_congr; intro x
    rw [← sumFin_add, ← sumFin_add]
    exact sumFin_congr (fun y => hpair x y)
  rw [hsum1, hsum2] at htot
  omega

theorem monoEdgeCount_nbhd_identity {n : Nat} (G : FinGraph n) (hTF : TriangleFree G) (v : Fin n) :
    monoEdgeCount G (nbhdColor G v) + sumNbhdDeg G v = edgeCount G := by
  have h := orderedMono_nbhd_add_two_sumNbhdDeg G hTF v
  rw [← two_mul_monoEdgeCount_eq_orderedMono G (nbhdColor G v), ← two_mul_edgeCount_eq_orderedEdges G] at h
  omega

theorem sumFin_sumNbhdDeg_eq_sumSqDeg {n : Nat} (G : FinGraph n) :
    sumFin (fun v => sumNbhdDeg G v) = sumFin (fun u => degree G u * degree G u) := by
  unfold sumNbhdDeg
  rw [sumFin_comm]
  apply sumFin_congr
  intro u
  have hc :
      sumFin (fun v => if G.adj v u = true then degree G u else 0) =
      sumFin (fun v => degree G u * (if G.adj u v = true then 1 else 0)) := by
    apply sumFin_congr
    intro v
    rw [G.symm v u]
    cases G.adj u v <;> simp
  rw [hc, sumFin_mul_left]
  unfold degree
  exact Nat.mul_comm _ _

theorem efps_dense_quad_check :
    ∀ m : Fin 157, 124 ≤ m.val → 25 * (25 * m.val) < 25 * (25 * 26) + (2 * m.val) * (2 * m.val) := by
  decide

theorem erdos23_n5_of_edges_ge_124 (G : FinGraph 25) (hTF : TriangleFree G)
    (hm : 124 ≤ edgeCount G) :
    ∃ H : FinGraph 25, IsSubgraph H G ∧ IsBipartite H ∧ deletedEdgeCount G H ≤ 25 := by
  have hsum_id :
      sumFin (fun v : Fin 25 => monoEdgeCount G (nbhdColor G v)) +
      sumFin (fun u : Fin 25 => degree G u * degree G u) =
      25 * edgeCount G := by
    rw [← sumFin_sumNbhdDeg_eq_sumSqDeg G, ← sumFin_add]
    have hc := sumFin_congr (fun v => monoEdgeCount_nbhd_identity G hTF v)
    rw [hc, sumFin_const]
  have hcs : (2 * edgeCount G) * (2 * edgeCount G) ≤
      25 * sumFin (fun u : Fin 25 => degree G u * degree G u) := by
    have h1 := sumFin_cauchy_schwarz (fun u : Fin 25 => degree G u)
    rw [sumFin_degrees_eq_orderedEdges G, ← two_mul_edgeCount_eq_orderedEdges G] at h1
    exact h1
  have hm_top : 4 * edgeCount G ≤ 625 := mantel_global G hTF
  have hm_lt : edgeCount G < 157 := by omega
  have hquad := efps_dense_quad_check ⟨edgeCount G, hm_lt⟩ hm
  dsimp at hquad
  have h25_id :
      25 * sumFin (fun v : Fin 25 => monoEdgeCount G (nbhdColor G v)) +
      25 * sumFin (fun u : Fin 25 => degree G u * degree G u) =
      25 * (25 * edgeCount G) := by
    rw [← Nat.mul_add, hsum_id]
  have hsum_lt : sumFin (fun v : Fin 25 => monoEdgeCount G (nbhdColor G v)) < 25 * 26 := by
    omega
  obtain ⟨v, hv⟩ := sumFin_exists_le (by decide) (fun v => monoEdgeCount G (nbhdColor G v)) 25 hsum_lt
  obtain ⟨hsub, hbip, hdel⟩ := cutSubgraph_spec G (nbhdColor G v)
  exact ⟨cutSubgraph G (nbhdColor G v), hsub, hbip, by omega⟩

/-! ## 7. Master Kernel Reduction Theorem on `FinGraph 25` -/

def Erdos23N5Target : Prop :=
  ∀ G : FinGraph 25, TriangleFree G →
    ∃ H : FinGraph 25, IsSubgraph H G ∧ IsBipartite H ∧ deletedEdgeCount G H ≤ 25

def SparseCore25 : Prop :=
  ∀ G : FinGraph 25, TriangleFree G →
    52 ≤ edgeCount G → edgeCount G ≤ 99 → (∀ v : Fin 25, degree G v ≤ 13) →
    ∃ c : Fin 25 → Bool, monoEdgeCount G c ≤ 25

def MidDenseCore25 : Prop :=
  ∀ G : FinGraph 25, TriangleFree G →
    100 ≤ edgeCount G → edgeCount G ≤ 123 → (∀ v : Fin 25, degree G v ≤ 13) →
    ∃ c : Fin 25 → Bool, monoEdgeCount G c ≤ 25

theorem exists_high_deg_or_all_le_13_prefix (G : FinGraph 25) :
    ∀ (k : Nat) (_hk : k ≤ 25),
      (∃ v : Fin 25, 14 ≤ degree G v) ∨ (∀ v : Fin 25, v.val < k → degree G v ≤ 13)
  | 0, _ => Or.inr (fun _ hv => absurd hv (Nat.not_lt_zero _))
  | k + 1, hk => by
      cases exists_high_deg_or_all_le_13_prefix G k (Nat.le_of_succ_le hk) with
      | inl hex => exact Or.inl hex
      | inr hall =>
          let vk : Fin 25 := ⟨k, hk⟩
          by_cases hdeg : 14 ≤ degree G vk
          · exact Or.inl ⟨vk, hdeg⟩
          · right
            intro v hv
            by_cases hveq : v.val = k
            · have hv_eq : v = vk := by
                cases v with
                | mk vv hvv => subst hveq; rfl
              rw [hv_eq]
              omega
            · exact hall v (by omega)

theorem erdos23_n5_master_reduction (hSparse : SparseCore25) (hMidDense : MidDenseCore25) :
    Erdos23N5Target := by
  intro G hTF
  by_cases hm51 : edgeCount G ≤ 51
  · exact erdos23_n5_of_edges_le_51 G hm51
  · by_cases hm124 : 124 ≤ edgeCount G
    · exact erdos23_n5_of_edges_ge_124 G hTF hm124
    · cases exists_high_deg_or_all_le_13_prefix G 25 (Nat.le_refl 25) with
      | inl hex =>
          obtain ⟨v, hv⟩ := hex
          exact erdos23_n5_of_maxDegree_ge_14 G hTF v hv
      | inr hdeg13 =>
          have hall13 : ∀ v : Fin 25, degree G v ≤ 13 := fun v => hdeg13 v v.isLt
          by_cases hm99 : edgeCount G ≤ 99
          · obtain ⟨c, hc⟩ := hSparse G hTF (by omega) hm99 hall13
            obtain ⟨hsub, hbip, hdel⟩ := cutSubgraph_spec G c
            exact ⟨cutSubgraph G c, hsub, hbip, by omega⟩
          · obtain ⟨c, hc⟩ := hMidDense G hTF (by omega) (by omega) hall13
            obtain ⟨hsub, hbip, hdel⟩ := cutSubgraph_spec G c
            exact ⟨cutSubgraph G c, hsub, hbip, by omega⟩

/-! ## 8. Balanced `C_5[5,5,5,5,5]` Tightness Witness & Negative-Control Refutation (`¬ ≤ 24`) -/

def blowupC5Adj (u v : Fin 25) : Bool :=
  let pu := u.val / 5
  let pv := v.val / 5
  ((pu + 1) % 5 == pv) || ((pv + 1) % 5 == pu)

def blowupC5_25 : FinGraph 25 where
  adj := blowupC5Adj
  symm := by decide
  loopless := by decide

theorem blowupC5_25_triangleFree : TriangleFree blowupC5_25 := by
  unfold TriangleFree
  decide

theorem blowupC5_25_edgeCount : edgeCount blowupC5_25 = 125 := by
  decide

def pentVertex (a b t : Fin 5) : Fin 25 :=
  ⟨5 * t.val + (a.val + b.val * t.val) % 5, by omega⟩

def next5 (t : Fin 5) : Fin 5 :=
  ⟨(t.val + 1) % 5, by omega⟩

def pentagonMono (c : Fin 25 → Bool) (a b : Fin 5) : Nat :=
  sumFin (fun t : Fin 5 => if c (pentVertex a b t) = c (pentVertex a b (next5 t)) then 1 else 0)

theorem odd_cycle5_bool_mono (b0 b1 b2 b3 b4 : Bool) :
    1 ≤ 0 +
        (if b0 = b1 then 1 else 0) +
        (if b1 = b2 then 1 else 0) +
        (if b2 = b3 then 1 else 0) +
        (if b3 = b4 then 1 else 0) +
        (if b4 = b0 then 1 else 0) := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> decide

theorem pentagonMono_ge_one (c : Fin 25 → Bool) (a b : Fin 5) :
    1 ≤ pentagonMono c a b := by
  let t0 : Fin 5 := ⟨0, by decide⟩
  let t1 : Fin 5 := ⟨1, by decide⟩
  let t2 : Fin 5 := ⟨2, by decide⟩
  let t3 : Fin 5 := ⟨3, by decide⟩
  let t4 : Fin 5 := ⟨4, by decide⟩
  have hn0 : next5 t0 = t1 := by decide
  have hn1 : next5 t1 = t2 := by decide
  have hn2 : next5 t2 = t3 := by decide
  have hn3 : next5 t3 = t4 := by decide
  have hn4 : next5 t4 = t0 := by decide
  unfold pentagonMono sumFin
  rw [sumPrefix_succ, sumPrefix_succ, sumPrefix_succ, sumPrefix_succ, sumPrefix_succ, sumPrefix_zero]
  change 1 ≤ 0 +
      (if c (pentVertex a b t0) = c (pentVertex a b (next5 t0)) then 1 else 0) +
      (if c (pentVertex a b t1) = c (pentVertex a b (next5 t1)) then 1 else 0) +
      (if c (pentVertex a b t2) = c (pentVertex a b (next5 t2)) then 1 else 0) +
      (if c (pentVertex a b t3) = c (pentVertex a b (next5 t3)) then 1 else 0) +
      (if c (pentVertex a b t4) = c (pentVertex a b (next5 t4)) then 1 else 0)
  rw [hn0, hn1, hn2, hn3, hn4]
  exact odd_cycle5_bool_mono _ _ _ _ _

def pentHitCount (u w : Fin 25) : Nat :=
  sumFin (fun a : Fin 5 =>
    sumFin (fun b : Fin 5 =>
      sumFin (fun t : Fin 5 =>
        (if pentVertex a b t = u ∧ pentVertex a b (next5 t) = w then 1 else 0) +
        (if pentVertex a b (next5 t) = u ∧ pentVertex a b t = w then 1 else 0))))

theorem pentHitCount_eq_blowupAdj :
    ∀ u w : Fin 25, pentHitCount u w = (if blowupC5_25.adj u w = true then 1 else 0) := by
  decide

theorem sum_pentagonMono_eq_monoEdgeCount (c : Fin 25 → Bool) :
    sumFin (fun a : Fin 5 => sumFin (fun b : Fin 5 => pentagonMono c a b)) =
    monoEdgeCount blowupC5_25 c := by
  have hdouble :
      2 * sumFin (fun a : Fin 5 => sumFin (fun b : Fin 5 => pentagonMono c a b)) =
      orderedMono blowupC5_25 c := by
    have hpair_split :
        ∀ p q : Fin 25,
          sumFin (fun u : Fin 25 => sumFin (fun w : Fin 25 =>
            (if p = u ∧ q = w then 1 else 0) * (if c u = c w then 1 else 0))) =
          (if c p = c q then 1 else 0) := by
      intro p q
      have hinner :
          ∀ u : Fin 25,
            sumFin (fun w : Fin 25 =>
              (if p = u ∧ q = w then 1 else 0) * (if c u = c w then 1 else 0)) =
            (if c p = c q then 1 else 0) * (if u = p then 1 else 0) := by
        intro u
        by_cases hup : u = p
        · subst hup
          have hc :
              sumFin (fun w : Fin 25 =>
                (if u = u ∧ q = w then 1 else 0) * (if c u = c w then 1 else 0)) =
              sumFin (fun w : Fin 25 => (if c u = c q then 1 else 0) * (if w = q then 1 else 0)) := by
            apply sumFin_congr; intro w
            by_cases hwq : w = q
            · subst hwq; simp
            · have hqw : q ≠ w := fun heq => hwq heq.symm
              simp [hqw, hwq]
          rw [hc, sumFin_mul_left, sumFin_indicator_self]; simp
        · have hpu : p ≠ u := fun heq => hup heq.symm
          have hc :
              sumFin (fun w : Fin 25 =>
                (if p = u ∧ q = w then 1 else 0) * (if c u = c w then 1 else 0)) =
              sumFin (fun _ : Fin 25 => 0) := by
            apply sumFin_congr; intro w; simp [hpu]
          rw [hc, sumFin_const]; simp [hup]
      rw [sumFin_congr hinner, sumFin_mul_left, sumFin_indicator_self]; simp
    have hpent_expand :
        ∀ (a b t : Fin 5),
          2 * (if c (pentVertex a b t) = c (pentVertex a b (next5 t)) then 1 else 0) =
          sumFin (fun u : Fin 25 => sumFin (fun w : Fin 25 =>
            ((if pentVertex a b t = u ∧ pentVertex a b (next5 t) = w then 1 else 0) +
             (if pentVertex a b (next5 t) = u ∧ pentVertex a b t = w then 1 else 0)) *
            (if c u = c w then 1 else 0))) := by
      intro a b t
      let x := pentVertex a b t
      let y := pentVertex a b (next5 t)
      have hadd_uw :
          sumFin (fun u : Fin 25 => sumFin (fun w : Fin 25 =>
            ((if x = u ∧ y = w then 1 else 0) +
             (if y = u ∧ x = w then 1 else 0)) *
            (if c u = c w then 1 else 0))) =
          sumFin (fun u : Fin 25 => sumFin (fun w : Fin 25 =>
            (if x = u ∧ y = w then 1 else 0) * (if c u = c w then 1 else 0))) +
          sumFin (fun u : Fin 25 => sumFin (fun w : Fin 25 =>
            (if y = u ∧ x = w then 1 else 0) * (if c u = c w then 1 else 0))) := by
        rw [← sumFin_add]
        apply sumFin_congr; intro u
        rw [← sumFin_add]
        apply sumFin_congr; intro w
        exact Nat.add_mul _ _ _
      change 2 * (if c x = c y then 1 else 0) = _
      rw [hadd_uw, hpair_split x y, hpair_split y x]
      by_cases hxy : c x = c y
      · simp [hxy]
      · have hyx : c y ≠ c x := fun heq => hxy heq.symm
        simp [hxy, hyx]
    rw [← sumFin_mul_left]
    have h1 :
        sumFin (fun a : Fin 5 => 2 * sumFin (fun b : Fin 5 => pentagonMono c a b)) =
        sumFin (fun u : Fin 25 => sumFin (fun w : Fin 25 =>
          pentHitCount u w * (if c u = c w then 1 else 0))) := by
      have ha :
          ∀ a : Fin 5,
            2 * sumFin (fun b : Fin 5 => pentagonMono c a b) =
            sumFin (fun u : Fin 25 => sumFin (fun w : Fin 25 =>
              sumFin (fun b : Fin 5 => sumFin (fun t : Fin 5 =>
                ((if pentVertex a b t = u ∧ pentVertex a b (next5 t) = w then 1 else 0) +
                 (if pentVertex a b (next5 t) = u ∧ pentVertex a b t = w then 1 else 0)) *
                (if c u = c w then 1 else 0))))) := by
        intro a
        rw [← sumFin_mul_left]
        have hb :
            ∀ b : Fin 5,
              2 * pentagonMono c a b =
              sumFin (fun u : Fin 25 => sumFin (fun w : Fin 25 =>
                sumFin (fun t : Fin 5 =>
                  ((if pentVertex a b t = u ∧ pentVertex a b (next5 t) = w then 1 else 0) +
                   (if pentVertex a b (next5 t) = u ∧ pentVertex a b t = w then 1 else 0)) *
                  (if c u = c w then 1 else 0)))) := by
          intro b
          unfold pentagonMono
          rw [← sumFin_mul_left, sumFin_congr (fun t => hpent_expand a b t)]
          rw [sumFin_comm]
          apply sumFin_congr; intro u
          exact sumFin_comm _
        rw [sumFin_congr hb, sumFin_comm]
        apply sumFin_congr; intro u
        exact sumFin_comm _
      rw [sumFin_congr ha, sumFin_comm]
      apply sumFin_congr; intro u
      rw [sumFin_comm]
      apply sumFin_congr; intro w
      unfold pentHitCount
      by_cases hcuw : c u = c w
      · simp [hcuw]
      · simp [hcuw]
        have hzero3 :
            sumFin (fun _ : Fin 5 => sumFin (fun _ : Fin 5 => sumFin (fun _ : Fin 5 => 0))) = 0 := by
          decide
        exact hzero3
    rw [h1]
    unfold orderedMono
    apply sumFin_congr; intro u
    apply sumFin_congr; intro w
    rw [pentHitCount_eq_blowupAdj u w]
    cases blowupC5_25.adj u w <;> by_cases h : c u = c w <;> simp [h]
  rw [← two_mul_monoEdgeCount_eq_orderedMono blowupC5_25 c] at hdouble
  omega

theorem blowupC5_25_mono_ge_25 (c : Fin 25 → Bool) :
    25 ≤ monoEdgeCount blowupC5_25 c := by
  rw [← sum_pentagonMono_eq_monoEdgeCount c]
  have hinner : ∀ a : Fin 5, 5 ≤ sumFin (fun b : Fin 5 => pentagonMono c a b) := by
    intro a
    have hle := sumFin_le (fun b : Fin 5 => pentagonMono_ge_one c a b)
    rw [sumFin_const] at hle
    omega
  have houter := sumFin_le hinner
  rw [sumFin_const] at houter
  omega

theorem mono_le_deleted_of_bipartite {n : Nat} (G H : FinGraph n)
    (c : Fin n → Bool) (hc : ∀ u v : Fin n, H.adj u v = true → c u ≠ c v) :
    monoEdgeCount G c ≤ deletedEdgeCount G H := by
  unfold monoEdgeCount deletedEdgeCount
  apply sumFin_le; intro v
  apply sumPrefix_le; intro u _
  cases hadj : G.adj u v with
  | false => simp
  | true =>
      by_cases hsame : c u = c v
      · have hH_false : H.adj u v = false := by
          cases hHuv : H.adj u v with
          | false => rfl
          | true => exact False.elim (hc u v hHuv hsame)
        simp [hsame, hH_false]
      · simp [hsame]

theorem blowupC5_25_tight :
    ∃ G : FinGraph 25,
      TriangleFree G ∧
      ∀ H : FinGraph 25, IsSubgraph H G → IsBipartite H → 25 ≤ deletedEdgeCount G H := by
  refine ⟨blowupC5_25, blowupC5_25_triangleFree, fun H _ hBip => ?_⟩
  obtain ⟨c, hc⟩ := hBip
  have hle := mono_le_deleted_of_bipartite blowupC5_25 H c hc
  have h25 := blowupC5_25_mono_ge_25 c
  omega

theorem erdos23_n5_bound24_false :
    ¬ (∀ G : FinGraph 25, TriangleFree G →
        ∃ H : FinGraph 25, IsSubgraph H G ∧ IsBipartite H ∧ deletedEdgeCount G H ≤ 24) := by
  intro h24
  obtain ⟨H, _, hbip, hdel24⟩ := h24 blowupC5_25 blowupC5_25_triangleFree
  obtain ⟨c, hc⟩ := hbip
  have hle := mono_le_deleted_of_bipartite blowupC5_25 H c hc
  have h25 := blowupC5_25_mono_ge_25 c
  omega

end Erdos23N5Core
